-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Pi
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

/-!
# Section 2.1–2.2 Concrete `eq:warduse`, Euclidean `ContDiff ℝ (⊤ : ℕ∞)` Bridge, & Concrete `ScoreDerivAlgebra`

Proves directly in Lean, using standard Lean axioms only:
1. **Concrete `eq:warduse` (mixed Ward expectation without differentiating `subcellSqrtMat`)**:
   - `ringRotFlow_add` and `hasDerivAt_ringFieldCurrent_ringRot_at`,
   - `integral_jointCurrentOfField_mul_eq` (polarization of `integral_jointCurrentOfField_sq_eq`),
   - **`integral_score_mul_jointCurrentOfField_eq`**: exact mixed expectation `E[Z(u) J(G)]`
     combining polarization with `ConcreteScoreAlgebra29.ring_ibp_eq_score` on `j(G)`!
2. **General `ContDiff ℝ (⊤ : ℕ∞)` parametric integral & positive-definite symmetric square root**:
   - `contDiff_integral_of_contDiff_prod`: `C^∞` regularity of `x ↦ ∫ y, G (x, φ y) ∂μ` for
     `ContDiff ℝ (⊤ : ℕ∞) G` on finite-dimensional `E × E_Y` and continuous `φ` on compact `Y`,
   - `spdSqrt` & `contDiffAt_spdSqrt`: `ContDiffAt ℝ (⊤ : ℕ∞)` of the canonical symmetric
     positive-definite matrix square root on `symmMatSubspace n` at every positive-definite `M₀`
     (via `ContDiffAt.to_localInverse` + eigenbasis Sylvester injectivity + `symm_pos_sqrt_unique`),
     agreeing with `symmPosDefSqrt M_hi` on every `I ≤ M ≤ M_hi I`!
3. **Concrete `RingSmooth` & `JointSmoothPoly` algebra and `concreteScoreDerivAlgebra`**:
   - Canonical `ringDeriv` and `jointDeriv`,
   - `ringSmooth_ringFieldCurrent`, `ringSmooth_subcellHessian`, `ringSmooth_subcellSqrtMat`,
   - `gaussianReal_pow_integrable` & `gaussianReal_pow_ibp` (1D standard Gaussian monomial IBP),
   - `jointSmoothPoly_integrable` & `jointSmoothPoly_memLp_two`,
   - **`concreteScoreDerivAlgebra`**: FULL instantiation of `ScoreDerivAlgebra` on
     `jointCellMeasure M C` for ANY family of boundary-vanishing rotation directions `Dir`,
     discharging ALL 12 fields (including `ibp` via `ConcreteScoreAlgebra29.joint_ibp_eq_score`)!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact `eq:warduse` (Polarized Second Moment + Ring IBP, No `C_c` Derivative Needed) -/

section FlowGroupAndWardUse

open scoped Matrix.Norms.Operator

/-- Group-flow additivity of `ringRotFlow`:
`ringRotFlow M u hu (t + δ) ω = ringRotFlow M u hu δ (ringRotFlow M u hu t ω)`. -/
public lemma ringRotFlow_add (M : PCMGroupRep) {R L : ℕ}
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (t δ : ℝ) (ω : {x // x ∈ ringSites R L} → M.G) :
    ringRotFlow M u hu (t + δ) ω = ringRotFlow M u hu δ (ringRotFlow M u hu t ω) := by
  funext x
  apply M.ρ_faithful
  simp only [ringRotFlow, M.ρ.map_mul, rho_expGroupElem, ← Matrix.mul_assoc]
  congr 1
  have hcomm : Commute ((δ : ℂ) • u x.1) ((t : ℂ) • u x.1) :=
    (Commute.refl (u x.1)).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute ((δ : ℂ) • u x.1) ((t : ℂ) • u x.1) hcomm,
    ← add_smul, ← Complex.ofReal_add, add_comm]

/-- Entrywise derivative of `t ↦ (NormedSpace.exp ((t : ℂ) • X) * U) i j` at `t = 0`:
equals `(X * U) i j` (isolating `Matrix.Norms.Operator` cleanly from the `Pi` norm). -/
public lemma hasDerivAt_exp_smul_mul_entry {N : ℕ}
    (X U : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X) * U) i j) ((X * U) i j) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) * U) (X * U) 0 := by
    have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)).mul_const U
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
    have hfun : (fun s : ℝ => NormedSpace.exp (s • X) * U) =
        (fun s : ℝ => NormedSpace.exp ((s : ℂ) • X) * U) := funext fun s => by congr 1
    rwa [← hfun]
  let ev : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (ev.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0

end FlowGroupAndWardUse

/-- Exact ring derivative of `ringFieldCurrent M C F₁ F₂` along `ringRotFlow M u hu s ω_ring` at
ARBITRARY `t : ℝ`. -/
public theorem hasDerivAt_ringFieldCurrent_ringRot_at
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (u F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => ringFieldCurrent M C F₁ F₂ (ringRotFlow M u hu s ω_ring))
      (ringFieldCurrent M C (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2
          (ringRotFlow M u hu t ω_ring) +
       ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
         pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
           (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
           (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
           (fun q => F₁ (subcellShiftSite R c q))
           (fun q => F₂ (subcellShiftSite R c q)))
      t := by
  have h0 : HasDerivAt
      (fun δ : ℝ => ringFieldCurrent M C F₁ F₂ (ringRotFlow M u hu δ (ringRotFlow M u hu t ω_ring)))
      (ringFieldCurrent M C (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2
          (ringRotFlow M u hu t ω_ring) +
       ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
         pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
           (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
           (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
           (fun q => F₁ (subcellShiftSite R c q))
           (fun q => F₂ (subcellShiftSite R c q)))
      (t - t) := by
    rw [sub_self]
    exact hasDerivAt_ringFieldCurrent_ringRot M hR hL C u F₁ F₂ hu hbdry (ringRotFlow M u hu t ω_ring)
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t h0 hshift
  simp only [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [Function.comp_apply]
  have hs : s = t + (s - t) := by ring
  conv_lhs => rw [hs, ringRotFlow_add]

public lemma ringFieldCurrent_add (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    ringFieldCurrent M C (fun p => F₁ p + G₁ p) (fun p => F₂ p + G₂ p) ω_ring =
      ringFieldCurrent M C F₁ F₂ ω_ring + ringFieldCurrent M C G₁ G₂ ω_ring := by
  unfold ringFieldCurrent
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have hfun : pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
        (fun q => F₁ (subcellShiftSite R c q) + G₁ (subcellShiftSite R c q))
        (fun q => F₂ (subcellShiftSite R c q) + G₂ (subcellShiftSite R c q)) =
      fun ω => pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) ω +
        pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) ω :=
    funext fun ω => pinnedCellCurrentOfField_add M _ _ _ _ _ ω
  rw [hfun]
  have hcont : ∀ (H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous (fun η : {q // q ∈ cellInterior R} → M.G =>
        pinnedCellCurrentOfField M (restrictSubcell C ω_ring c) H₁ H₂
          ((restrictSubcell C ω_ring c).extendConfig η)) := by
    intro H₁ H₂
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
      have ht : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
        unfold Matrix.trace Matrix.diag
        exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact Complex.continuous_re.comp ht
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have hext : ∀ p, Continuous (fun η : {q // q ∈ cellInterior R} → M.G =>
        (restrictSubcell C ω_ring c).extendConfig η p) := fun p => by
      unfold PinnedCellData.extendConfig
      by_cases hp : p ∈ cellInterior R
      · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {q // q ∈ cellInterior R})
      · simp only [hp, dite_false]; exact continuous_const
    unfold pinnedCellCurrentOfField
    refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr.comp (((hct.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1 + 1, p.2))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr.comp (((hct.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1, p.2 + 1))))
  have hB_cont : Continuous (pinnedCellBoltzmann M (restrictSubcell C ω_ring c)) := by
    refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => restrictSubcell C ω_ring c) id
      (fun e => continuous_const (y := (restrictSubcell C ω_ring c).horizCoupling e))
      (fun e => continuous_const (y := (restrictSubcell C ω_ring c).vertCoupling e)) ?_
    intro p; unfold PinnedCellData.extendConfig
    by_cases hp : p ∈ cellInterior R
    · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {q // q ∈ cellInterior R})
    · simp only [hp, dite_false]; exact continuous_const
  unfold pinnedCellExpect
  have h1 : Integrable (fun η => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
      pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
        (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
        ((restrictSubcell C ω_ring c).extendConfig η)) (M.productHaar {q // q ∈ cellInterior R}) :=
    (hB_cont.mul (hcont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun η => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
      pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
        (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))
        ((restrictSubcell C ω_ring c).extendConfig η)) (M.productHaar {q // q ∈ cellInterior R}) :=
    (hB_cont.mul (hcont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmul : (fun η => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
        (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω_ring c).extendConfig η) +
        pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω_ring c).extendConfig η))) =
      fun η => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
        pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω_ring c).extendConfig η) +
        pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
        pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω_ring c).extendConfig η) := funext fun η => mul_add _ _ _
  rw [hmul, integral_add h1 h2, mul_add]

public lemma ringFieldCurrent_neg (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    ringFieldCurrent M C (fun p => -F₁ p) (fun p => -F₂ p) ω_ring =
      -ringFieldCurrent M C F₁ F₂ ω_ring := by
  unfold ringFieldCurrent
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold pinnedCellExpect
  rw [← mul_neg, ← integral_neg]
  congr 1; congr 1; funext η
  unfold pinnedCellCurrentOfField
  have h1 : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
      ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * (-F₁ (subcellShiftSite R c p)) *
       M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1 + 1, p.2))).trace.re) =
      -(∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
      ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * F₁ (subcellShiftSite R c p) *
       M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1 + 1, p.2))).trace.re) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]; ring
  have h2 : (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
      ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * (-F₂ (subcellShiftSite R c p)) *
       M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1, p.2 + 1))).trace.re) =
      -(∑ p ∈ cellVertEdges R, vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
      ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * F₂ (subcellShiftSite R c p) *
       M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1, p.2 + 1))).trace.re) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]; ring
  rw [h1, h2]; ring

public lemma jointCurrentOfField_add (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc G_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    jointCurrentOfField M C h T (fun q => F₁ q + G₁ q) (fun q => F₂ q + G₂ q)
        (fun c i => F_anc c i + G_anc c i) p =
      jointCurrentOfField M C h T F₁ F₂ F_anc p +
      jointCurrentOfField M C h T G₁ G₂ G_anc p := by
  unfold jointCurrentOfField
  rw [ringFieldCurrent_add]
  have hsum : (∑ idx : CellNoiseIdx M L,
      ((subcellSqrtMat M C h T p.1 idx.1).mulVec ((fun i => F_anc idx.1 i + G_anc idx.1 i) ∘ finProdFinEquiv.symm)
        (finProdFinEquiv idx.2)) * p.2 idx) =
      (∑ idx : CellNoiseIdx M L,
        ((subcellSqrtMat M C h T p.1 idx.1).mulVec ((F_anc idx.1) ∘ finProdFinEquiv.symm)
          (finProdFinEquiv idx.2)) * p.2 idx) +
      (∑ idx : CellNoiseIdx M L,
        ((subcellSqrtMat M C h T p.1 idx.1).mulVec ((G_anc idx.1) ∘ finProdFinEquiv.symm)
          (finProdFinEquiv idx.2)) * p.2 idx) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hadd : ((fun i => F_anc idx.1 i + G_anc idx.1 i) ∘ finProdFinEquiv.symm) =
        ((F_anc idx.1) ∘ finProdFinEquiv.symm) + ((G_anc idx.1) ∘ finProdFinEquiv.symm) := rfl
    rw [hadd, Matrix.mulVec_add, Pi.add_apply, add_mul]
  rw [hsum]; ring

public lemma jointCurrentOfField_sub (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc G_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    jointCurrentOfField M C h T (fun q => F₁ q - G₁ q) (fun q => F₂ q - G₂ q)
        (fun c i => F_anc c i - G_anc c i) p =
      jointCurrentOfField M C h T F₁ F₂ F_anc p -
      jointCurrentOfField M C h T G₁ G₂ G_anc p := by
  have hsub1 : (fun q => F₁ q - G₁ q) = (fun q => F₁ q + (-G₁ q)) := funext fun q => sub_eq_add_neg _ _
  have hsub2 : (fun q => F₂ q - G₂ q) = (fun q => F₂ q + (-G₂ q)) := funext fun q => sub_eq_add_neg _ _
  have hsubA : (fun c i => F_anc c i - G_anc c i) = (fun c i => F_anc c i + (-G_anc c i)) :=
    funext fun c => funext fun i => sub_eq_add_neg _ _
  rw [hsub1, hsub2, hsubA, jointCurrentOfField_add]
  have hneg : jointCurrentOfField M C h T (fun q => -G₁ q) (fun q => -G₂ q) (fun c i => -G_anc c i) p =
      -jointCurrentOfField M C h T G₁ G₂ G_anc p := by
    unfold jointCurrentOfField
    rw [ringFieldCurrent_neg]
    have hsum : (∑ idx : CellNoiseIdx M L,
        ((subcellSqrtMat M C h T p.1 idx.1).mulVec ((fun i => -G_anc idx.1 i) ∘ finProdFinEquiv.symm)
          (finProdFinEquiv idx.2)) * p.2 idx) =
        -(∑ idx : CellNoiseIdx M L,
          ((subcellSqrtMat M C h T p.1 idx.1).mulVec ((G_anc idx.1) ∘ finProdFinEquiv.symm)
            (finProdFinEquiv idx.2)) * p.2 idx) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hneg' : ((fun i => -G_anc idx.1 i) ∘ finProdFinEquiv.symm) =
          -((G_anc idx.1) ∘ finProdFinEquiv.symm) := rfl
      rw [hneg', Matrix.mulVec_neg, Pi.neg_apply, neg_mul]
    rw [hsum]; ring
  rw [hneg, sub_eq_add_neg]

private lemma ringFieldCurrent_bm_29 (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    AEStronglyMeasurable (ringFieldCurrent M C F₁ F₂)
      (M.productHaar {x // x ∈ ringSites R L}) ∧
    ∃ C_j : ℝ, ∀ ω_ring, ‖ringFieldCurrent M C F₁ F₂ ω_ring‖ ≤ C_j := by
  let μR := M.productHaar {x // x ∈ ringSites R L}
  have htr_c : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp htr
  have hct_c : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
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
        exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c q))).matrix_mul
          (continuous_const (y := F₁ (subcellShiftSite R c q)))).matrix_mul
          (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c (q.1 + 1, q.2))))
      · refine continuous_finsetSum _ fun q _ => Continuous.mul
          (continuous_const (y := vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q))) ?_
        exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c q))).matrix_mul
          (continuous_const (y := F₂ (subcellShiftSite R c q)))).matrix_mul
          (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c (q.1, q.2 + 1))))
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

private lemma pinnedCellExpect_cov_eq (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (xF xG : LatticeConfig M.G → ℝ)
    (hB_c : Continuous (pinnedCellBoltzmann M C₀))
    (hF_c : Continuous (fun η => xF (C₀.extendConfig η)))
    (hG_c : Continuous (fun η => xG (C₀.extendConfig η))) :
    pinnedCellExpect M C₀ (fun ω =>
      (xF ω - pinnedCellExpect M C₀ xF) * (xG ω - pinnedCellExpect M C₀ xG)) =
    pinnedCellExpect M C₀ (fun ω => xF ω * xG ω) -
      pinnedCellExpect M C₀ xF * pinnedCellExpect M C₀ xG := by
  let μI := M.productHaar {q // q ∈ cellInterior R}
  set Zc := pinnedCellZ M C₀
  set B := pinnedCellBoltzmann M C₀
  set f : ({q // q ∈ cellInterior R} → M.G) → ℝ := fun η => xF (C₀.extendConfig η)
  set g : ({q // q ∈ cellInterior R} → M.G) → ℝ := fun η => xG (C₀.extendConfig η)
  set mF := Zc⁻¹ * ∫ η, B η * f η ∂μI
  set mG := Zc⁻¹ * ∫ η, B η * g η ∂μI
  have hI0 : Integrable B μI := hB_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIF : Integrable (fun η => B η * f η) μI :=
    (hB_c.mul hF_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIG : Integrable (fun η => B η * g η) μI :=
    (hB_c.mul hG_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIFG : Integrable (fun η => B η * (f η * g η)) μI :=
    (hB_c.mul (hF_c.mul hG_c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun η => B η * (f η * g η) - mG * (B η * f η)) μI := hIFG.sub (hIF.const_mul mG)
  have h2 : Integrable (fun η => (B η * (f η * g η) - mG * (B η * f η)) - mF * (B η * g η)) μI :=
    h1.sub (hIG.const_mul mF)
  have hexp : (fun η => B η * ((f η - mF) * (g η - mG))) =
      fun η => ((B η * (f η * g η) - mG * (B η * f η)) - mF * (B η * g η)) + (mF * mG) * B η := by
    funext η; ring
  have hZc_ne : Zc ≠ 0 := (pinnedCellZ_pos M C₀).ne'
  have hZ_int : ∫ η, B η ∂μI = Zc := rfl
  have hIF_eq : ∫ η, B η * f η ∂μI = Zc * mF := by dsimp only [mF]; field_simp [hZc_ne]
  have hIG_eq : ∫ η, B η * g η ∂μI = Zc * mG := by dsimp only [mG]; field_simp [hZc_ne]
  change Zc⁻¹ * ∫ η, B η * ((f η - mF) * (g η - mG)) ∂μI = Zc⁻¹ * (∫ η, B η * (f η * g η) ∂μI) - mF * mG
  rw [hexp, integral_add h2 (hI0.const_mul _), integral_sub h1 (hIG.const_mul mF),
    integral_sub hIFG (hIF.const_mul mG), integral_const_mul, integral_const_mul, integral_const_mul,
    hZ_int, hIF_eq, hIG_eq]
  field_simp [hZc_ne]; ring

private lemma pinnedCellFieldHessianBilin_bm_29 (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (c : Fin L × Fin L) :
    AEStronglyMeasurable (fun ω_ring =>
      pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
        (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
        (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)))
      (M.productHaar {x // x ∈ ringSites R L}) ∧
    ∃ C_h : ℝ, ∀ ω_ring, ‖pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
        (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
        (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))‖ ≤ C_h := by
  let μR := M.productHaar {x // x ∈ ringSites R L}
  let μI := M.productHaar {q // q ∈ cellInterior R}
  have htr_c : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp htr
  have hct_c : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hcont_subB : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellBoltzmann M (restrictSubcell C p.1 c) p.2) :=
    continuous_pinnedCellBoltzmann_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hcont_X : ∀ H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        pinnedCellCurrentOfField M (restrictSubcell C p.1 c)
          (fun q => H₁ (subcellShiftSite R c q)) (fun q => H₂ (subcellShiftSite R c q))
          ((restrictSubcell C p.1 c).extendConfig p.2)) := fun H₁ H₂ => by
    unfold pinnedCellCurrentOfField
    refine Continuous.mul (continuous_const (y := -((1 : ℝ) / (R : ℝ)))) (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun q _ => Continuous.mul
        (continuous_const (y := horizEdgeWeight R q * C.horizCoupling (subcellShiftSite R c q))) ?_
      exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c q))).matrix_mul
        (continuous_const (y := H₁ (subcellShiftSite R c q)))).matrix_mul
        (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c (q.1 + 1, q.2))))
    · refine continuous_finsetSum _ fun q _ => Continuous.mul
        (continuous_const (y := vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q))) ?_
      exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c q))).matrix_mul
        (continuous_const (y := H₂ (subcellShiftSite R c q)))).matrix_mul
        (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c (q.1, q.2 + 1))))
  have hcont_K : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellFieldContactBilin M (restrictSubcell C p.1 c)
        (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
        (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))
        ((restrictSubcell C p.1 c).extendConfig p.2)) := by
    unfold pinnedCellFieldContactBilin
    refine Continuous.mul (continuous_const (y := -((1 : ℝ) / (2 * (R : ℝ) ^ 2)))) (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun q _ => Continuous.mul
        (continuous_const (y := horizEdgeWeight R q * C.horizCoupling (subcellShiftSite R c q))) ?_
      exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c q))).matrix_mul
        (continuous_const (y := F₁ (subcellShiftSite R c q) * G₁ (subcellShiftSite R c q) +
          G₁ (subcellShiftSite R c q) * F₁ (subcellShiftSite R c q)))).matrix_mul
        (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c (q.1 + 1, q.2))))
    · refine continuous_finsetSum _ fun q _ => Continuous.mul
        (continuous_const (y := vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q))) ?_
      exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c q))).matrix_mul
        (continuous_const (y := F₂ (subcellShiftSite R c q) * G₂ (subcellShiftSite R c q) +
          G₂ (subcellShiftSite R c q) * F₂ (subcellShiftSite R c q)))).matrix_mul
        (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c (q.1, q.2 + 1))))
  have hbm_Z := subcell_Z_bm M C c
  obtain ⟨c_lo, hc_lo_pos, hc_lo⟩ := hbm_Z.2.2
  have hexp_bm : ∀ (f : ({y // y ∈ ringSites R L} → M.G) → LatticeConfig M.G → ℝ),
      Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        f p.1 ((restrictSubcell C p.1 c).extendConfig p.2)) →
      AEStronglyMeasurable (fun ω_ring => pinnedCellExpect M (restrictSubcell C ω_ring c) (f ω_ring)) μR ∧
      ∃ B : ℝ, ∀ ω_ring, ‖pinnedCellExpect M (restrictSubcell C ω_ring c) (f ω_ring)‖ ≤ B := by
    intro f hf
    have hnum := bounded_measurable_integral_compact_prod μR μI
      (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
        f ω ((restrictSubcell C ω c).extendConfig η))
      (hcont_subB.mul hf)
    obtain ⟨C_num, hC_num⟩ := hnum.2
    refine ⟨hbm_Z.1.aemeasurable.inv.aestronglyMeasurable.mul hnum.1, c_lo⁻¹ * max 0 C_num, fun ω_ring => ?_⟩
    unfold pinnedCellExpect
    rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (pinnedCellZ_pos M _)]
    exact mul_le_mul (inv_anti₀ hc_lo_pos (hc_lo ω_ring))
      (le_trans (hC_num ω_ring) (le_max_right _ _)) (norm_nonneg _) (by positivity)
  have hK := hexp_bm (fun ω => pinnedCellFieldContactBilin M (restrictSubcell C ω c)
      (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
      (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))) hcont_K
  have hXF := hexp_bm (fun ω => pinnedCellCurrentOfField M (restrictSubcell C ω c)
      (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))) (hcont_X F₁ F₂)
  have hXG := hexp_bm (fun ω => pinnedCellCurrentOfField M (restrictSubcell C ω c)
      (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))) (hcont_X G₁ G₂)
  have hXFG := hexp_bm (fun ω x =>
      pinnedCellCurrentOfField M (restrictSubcell C ω c)
        (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) x *
      pinnedCellCurrentOfField M (restrictSubcell C ω c)
        (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) x)
      ((hcont_X F₁ F₂).mul (hcont_X G₁ G₂))
  have hrew : ∀ ω_ring, pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
        (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
        (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) =
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellFieldContactBilin M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q))) -
      (pinnedCellExpect M (restrictSubcell C ω_ring c)
        (fun x =>
          pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) x *
          pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)) x) -
       pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))) *
       pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)))) := by
    intro ω_ring
    unfold pinnedCellFieldHessianBilin
    congr 1
    have hcurry : ∀ {f : (({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G)) → ℝ},
        Continuous f → ∀ x, Continuous (fun y => f (x, y)) :=
      fun hf x => hf.comp (continuous_const.prodMk continuous_id)
    exact pinnedCellExpect_cov_eq M (restrictSubcell C ω_ring c)
      (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
        (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))
      (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
        (fun q => G₁ (subcellShiftSite R c q)) (fun q => G₂ (subcellShiftSite R c q)))
      (hcurry hcont_subB ω_ring) (hcurry (hcont_X F₁ F₂) ω_ring) (hcurry (hcont_X G₁ G₂) ω_ring)
  obtain ⟨BK, hBK⟩ := hK.2
  obtain ⟨BF, hBF⟩ := hXF.2
  obtain ⟨BG, hBG⟩ := hXG.2
  obtain ⟨BFG, hBFG⟩ := hXFG.2
  refine ⟨(hK.1.sub (hXFG.1.sub (hXF.1.mul hXG.1))).congr
      (Filter.Eventually.of_forall fun ω_ring => (hrew ω_ring).symm),
    max 0 BK + (max 0 BFG + max 0 BF * max 0 BG), fun ω_ring => ?_⟩
  rw [hrew ω_ring]
  refine le_trans (norm_sub_le _ _) (add_le_add (le_trans (hBK ω_ring) (le_max_right _ _)) ?_)
  refine le_trans (norm_sub_le _ _) (add_le_add (le_trans (hBFG ω_ring) (le_max_right _ _)) ?_)
  rw [norm_mul]
  exact mul_le_mul (le_trans (hBF ω_ring) (le_max_right _ _))
    (le_trans (hBG ω_ring) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)

private lemma jointCurrentOfField_sq_integrable
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (H_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) :
    Integrable (fun p => (jointCurrentOfField M C h T H₁ H₂ H_anc p) ^ 2) (jointCellMeasure M C) := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have hac : ringProbMeasure M C ≪ M.productHaar {x // x ∈ ringSites R L} :=
    withDensity_absolutelyContinuous _ _
  have hbm_j := ringFieldCurrent_bm_29 M C H₁ H₂
  obtain ⟨Cj, hCj⟩ := hbm_j.2
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  let coeff : ({x // x ∈ ringSites R L} → M.G) → CellNoiseIdx M L → ℝ := fun ω_ring idx =>
    (subcellSqrtMat M C h T ω_ring idx.1).mulVec ((H_anc idx.1) ∘ finProdFinEquiv.symm)
      (finProdFinEquiv idx.2)
  have hcoeff_ring : ∀ idx, AEStronglyMeasurable (fun ω_ring => coeff ω_ring idx) (ringProbMeasure M C) := fun idx => by
    have hm : AEStronglyMeasurable (fun ω_ring => coeff ω_ring idx) (M.productHaar {x // x ∈ ringSites R L}) := by
      dsimp only [coeff, Matrix.mulVec, dotProduct]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ =>
        ((hspec idx.1).2.2.2.1 (finProdFinEquiv idx.2) k).mul_const _
    exact hm.mono_ac hac
  let K : ℝ := Real.sqrt (subcellCovUpper M β R h) *
    ∑ c : Fin L × Fin L, ∑ k : Fin (2 * M.dim), |H_anc c (finProdFinEquiv.symm k)|
  have hcoeff_bdd : ∀ ω_ring idx, ‖coeff ω_ring idx‖ ≤ K := fun ω_ring idx => by
    rw [Real.norm_eq_abs]; dsimp only [coeff, Matrix.mulVec, dotProduct, K]
    have h1 : |∑ k : Fin (2 * M.dim),
          subcellSqrtMat M C h T ω_ring idx.1 (finProdFinEquiv idx.2) k *
            H_anc idx.1 (finProdFinEquiv.symm k)| ≤
        Real.sqrt (subcellCovUpper M β R h) *
          ∑ k : Fin (2 * M.dim), |H_anc idx.1 (finProdFinEquiv.symm k)| := by
      calc _ ≤ ∑ k, |subcellSqrtMat M C h T ω_ring idx.1 (finProdFinEquiv idx.2) k *
              H_anc idx.1 (finProdFinEquiv.symm k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, Real.sqrt (subcellCovUpper M β R h) * |H_anc idx.1 (finProdFinEquiv.symm k)| :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hspec idx.1).2.2.2.2 ω_ring _ k) (abs_nonneg _)
        _ = _ := by rw [← Finset.mul_sum]
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun c => ∑ k, |H_anc c (finProdFinEquiv.symm k)|)
        (fun c _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ idx.1))
      (Real.sqrt_nonneg _))
  unfold jointCellMeasure
  have hexp_sq : (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
      (jointCurrentOfField M C h T H₁ H₂ H_anc p) ^ 2) =
      fun p => (ringFieldCurrent M C H₁ H₂ p.1) ^ 2 +
        (2 * (L : ℝ)⁻¹) * ∑ idx : CellNoiseIdx M L, (ringFieldCurrent M C H₁ H₂ p.1 * coeff p.1 idx) * p.2 idx +
        ((L : ℝ) ^ 2)⁻¹ * ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
          (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j) := by
    funext p; unfold jointCurrentOfField
    have hlin_sq : (∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) ^ 2 =
        ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L, (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hcross : ringFieldCurrent M C H₁ H₂ p.1 * (∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) =
        ∑ idx : CellNoiseIdx M L, (ringFieldCurrent M C H₁ H₂ p.1 * coeff p.1 idx) * p.2 idx := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx _ => by ring
    change (ringFieldCurrent M C H₁ H₂ p.1 + (L : ℝ)⁻¹ * ∑ idx, coeff p.1 idx * p.2 idx) ^ 2 = _
    calc (ringFieldCurrent M C H₁ H₂ p.1 + (L : ℝ)⁻¹ * ∑ idx, coeff p.1 idx * p.2 idx) ^ 2
        = (ringFieldCurrent M C H₁ H₂ p.1) ^ 2 +
          (2 * (L : ℝ)⁻¹) * (ringFieldCurrent M C H₁ H₂ p.1 * ∑ idx, coeff p.1 idx * p.2 idx) +
          ((L : ℝ) ^ 2)⁻¹ * (∑ idx, coeff p.1 idx * p.2 idx) ^ 2 := by ring
      _ = _ := by rw [hcross, hlin_sq]
  rw [hexp_sq]
  have hT1 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
      (ringFieldCurrent M C H₁ H₂ p.1) ^ 2) ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) :=
    (Integrable.of_bound ((hbm_j.1.mono_ac hac).pow 2) ((max 0 Cj) ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        dsimp only [Pi.pow_apply]; rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hCj ω) (le_max_right _ _)) 2)).comp_fst _
  have hT2 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
      (2 * (L : ℝ)⁻¹) * ∑ idx : CellNoiseIdx M L, (ringFieldCurrent M C H₁ H₂ p.1 * coeff p.1 idx) * p.2 idx)
      ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) := by
    refine (integrable_finsetSum Finset.univ fun idx _ => ?_).const_mul _
    have hc : Integrable (fun ω => ringFieldCurrent M C H₁ H₂ ω * coeff ω idx) (ringProbMeasure M C) :=
      Integrable.of_bound ((hbm_j.1.mono_ac hac).mul (hcoeff_ring idx)) (max 0 Cj * max 0 K)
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

/-- Exact polarized second moment `E[J(F) J(G)]` on `jointCellMeasure M C` — deduced directly by
polarizing `ConcreteJointScore.integral_jointCurrentOfField_sq_eq` with ZERO differentiation of
`subcellSqrtMat`! -/
public theorem integral_jointCurrentOfField_mul_eq
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc G_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) :
    (∫ p, jointCurrentOfField M C h T F₁ F₂ F_anc p *
        jointCurrentOfField M C h T G₁ G₂ G_anc p ∂(jointCellMeasure M C)) =
      ringExpect M C (fun ω_ring =>
        ringFieldCurrent M C F₁ F₂ ω_ring * ringFieldCurrent M C G₁ G₂ ω_ring +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ((h + 1) * (∑ i : Fin 2 × Fin M.dim, F_anc c i * G_anc c i) -
            pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
              (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2
              (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2)) := by
  have hplus := integral_jointCurrentOfField_sq_eq M hM hβ hh hR hL C T hskew horth hexp hsup
    (fun q => F₁ q + G₁ q) (fun q => F₂ q + G₂ q) (fun c i => F_anc c i + G_anc c i)
  have hminus := integral_jointCurrentOfField_sq_eq M hM hβ hh hR hL C T hskew horth hexp hsup
    (fun q => F₁ q - G₁ q) (fun q => F₂ q - G₂ q) (fun c i => F_anc c i - G_anc c i)
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have hIplus := jointCurrentOfField_sq_integrable M hM hβ hh hR hL C T hskew horth hexp hsup
    (fun q => F₁ q + G₁ q) (fun q => F₂ q + G₂ q) (fun c i => F_anc c i + G_anc c i)
  have hIminus := jointCurrentOfField_sq_integrable M hM hβ hh hR hL C T hskew horth hexp hsup
    (fun q => F₁ q - G₁ q) (fun q => F₂ q - G₂ q) (fun c i => F_anc c i - G_anc c i)
  have hLHS : (∫ p, jointCurrentOfField M C h T F₁ F₂ F_anc p *
        jointCurrentOfField M C h T G₁ G₂ G_anc p ∂(jointCellMeasure M C)) =
      (1 / 4 : ℝ) * (
        (∫ p, (jointCurrentOfField M C h T (fun q => F₁ q + G₁ q) (fun q => F₂ q + G₂ q)
            (fun c i => F_anc c i + G_anc c i) p) ^ 2 ∂(jointCellMeasure M C)) -
        (∫ p, (jointCurrentOfField M C h T (fun q => F₁ q - G₁ q) (fun q => F₂ q - G₂ q)
            (fun c i => F_anc c i - G_anc c i) p) ^ 2 ∂(jointCellMeasure M C))) := by
    rw [← integral_sub hIplus hIminus, ← integral_const_mul]
    congr 1; funext p
    rw [jointCurrentOfField_add, jointCurrentOfField_sub]; ring
  rw [hLHS, hplus, hminus]
  rw [← integral_ringProbMeasure_eq_ringExpect, ← integral_ringProbMeasure_eq_ringExpect,
    ← integral_ringProbMeasure_eq_ringExpect]
  have hring_int : ∀ (H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (H_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
      Integrable (fun ω_ring => (ringFieldCurrent M C H₁ H₂ ω_ring) ^ 2 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ((h + 1) * (∑ i : Fin 2 × Fin M.dim, (H_anc c i) ^ 2) -
            pinnedCellHessian M (restrictSubcell C ω_ring c)
              (linCombPair T (H_anc c)).1 (linCombPair T (H_anc c)).2)) (ringProbMeasure M C) := by
    intro H₁ H₂ H_anc
    have hac : ringProbMeasure M C ≪ M.productHaar {x // x ∈ ringSites R L} :=
      withDensity_absolutelyContinuous _ _
    have hbm_j := ringFieldCurrent_bm_29 M C H₁ H₂
    obtain ⟨Cj, hCj⟩ := hbm_j.2
    have h1 : Integrable (fun ω_ring => (ringFieldCurrent M C H₁ H₂ ω_ring) ^ 2) (ringProbMeasure M C) :=
      Integrable.of_bound ((hbm_j.1.mono_ac hac).pow 2) ((max 0 Cj) ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hCj ω) (le_max_right _ _)) 2)
    have h2 : Integrable (fun ω_ring => ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        ((h + 1) * (∑ i : Fin 2 × Fin M.dim, (H_anc c i) ^ 2) -
          pinnedCellHessian M (restrictSubcell C ω_ring c)
            (linCombPair T (H_anc c)).1 (linCombPair T (H_anc c)).2)) (ringProbMeasure M C) := by
      refine (integrable_finsetSum Finset.univ fun c _ => (integrable_const _).sub ?_).const_mul _
      have hH := subcell_hessian_bm M C (linCombPair T (H_anc c)).1 (linCombPair T (H_anc c)).2 c
      obtain ⟨CH, hCH⟩ := hH.2
      exact Integrable.of_bound (hH.1.mono_ac hac) (max 0 CH)
        (Filter.Eventually.of_forall fun ω => le_trans (hCH ω) (le_max_right _ _))
    exact h1.add h2
  rw [← integral_sub (hring_int _ _ _) (hring_int _ _ _), ← integral_const_mul]
  congr 1; funext ω_ring
  have hsub_j : ringFieldCurrent M C (fun q => F₁ q - G₁ q) (fun q => F₂ q - G₂ q) ω_ring =
      ringFieldCurrent M C F₁ F₂ ω_ring - ringFieldCurrent M C G₁ G₂ ω_ring := by
    have h1 : (fun q => F₁ q - G₁ q) = fun q => F₁ q + (-G₁ q) := funext fun q => sub_eq_add_neg _ _
    have h2 : (fun q => F₂ q - G₂ q) = fun q => F₂ q + (-G₂ q) := funext fun q => sub_eq_add_neg _ _
    rw [h1, h2, ringFieldCurrent_add, ringFieldCurrent_neg, sub_eq_add_neg]
  rw [ringFieldCurrent_add, hsub_j]
  have hlin_add : ∀ c,
      linCombPair T (fun i => F_anc c i + G_anc c i) =
      ((linCombPair T (F_anc c)).1 + (linCombPair T (G_anc c)).1,
       (linCombPair T (F_anc c)).2 + (linCombPair T (G_anc c)).2) := fun c => by
    unfold linCombPair; ext <;> simp [add_smul, Finset.sum_add_distrib]
  have hlin_sub : ∀ c,
      linCombPair T (fun i => F_anc c i - G_anc c i) =
      ((linCombPair T (F_anc c)).1 - (linCombPair T (G_anc c)).1,
       (linCombPair T (F_anc c)).2 - (linCombPair T (G_anc c)).2) := fun c => by
    unfold linCombPair; ext <;> simp [sub_smul, Finset.sum_sub_distrib]
  have hsum_pol :
      (1 / 4 : ℝ) * (
        (∑ c : Fin L × Fin L, ((h + 1) * (∑ i, (F_anc c i + G_anc c i) ^ 2) -
          pinnedCellHessian M (restrictSubcell C ω_ring c)
            (linCombPair T (fun i => F_anc c i + G_anc c i)).1
            (linCombPair T (fun i => F_anc c i + G_anc c i)).2)) -
        (∑ c : Fin L × Fin L, ((h + 1) * (∑ i, (F_anc c i - G_anc c i) ^ 2) -
          pinnedCellHessian M (restrictSubcell C ω_ring c)
            (linCombPair T (fun i => F_anc c i - G_anc c i)).1
            (linCombPair T (fun i => F_anc c i - G_anc c i)).2))) =
      ∑ c : Fin L × Fin L, ((h + 1) * (∑ i, F_anc c i * G_anc c i) -
        pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
          (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2
          (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hlin_add c, hlin_sub c]
    have hdot : (1 / 4 : ℝ) * ((∑ i : Fin 2 × Fin M.dim, (F_anc c i + G_anc c i) ^ 2) -
        ∑ i : Fin 2 × Fin M.dim, (F_anc c i - G_anc c i) ^ 2) =
        ∑ i : Fin 2 × Fin M.dim, F_anc c i * G_anc c i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hHbil : (1 / 4 : ℝ) * (
        pinnedCellHessian M (restrictSubcell C ω_ring c)
          ((linCombPair T (F_anc c)).1 + (linCombPair T (G_anc c)).1)
          ((linCombPair T (F_anc c)).2 + (linCombPair T (G_anc c)).2) -
        pinnedCellHessian M (restrictSubcell C ω_ring c)
          ((linCombPair T (F_anc c)).1 - (linCombPair T (G_anc c)).1)
          ((linCombPair T (F_anc c)).2 - (linCombPair T (G_anc c)).2)) =
        pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
          (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2
          (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2 := rfl
    linarith [congrArg (fun x => (h + 1) * x) hdot, hHbil]
  linear_combination ((L : ℝ) ^ 2)⁻¹ * hsum_pol

/-- **Exact concrete `eq:warduse` (`v1.tex:486`)** — ZERO differentiation of `subcellSqrtMat`! -/
public theorem integral_score_mul_jointCurrentOfField_eq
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
    (dSu_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (G_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) :
    (∫ p, jointCurrentOfField M C h T (discreteGradField (R * L) u).1
          (discreteGradField (R * L) u).2 dSu_anc p *
        jointCurrentOfField M C h T G₁ G₂ G_anc p ∂(jointCellMeasure M C)) =
      (h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i) +
      ringExpect M C (ringFieldCurrent M C (endpointAvgBracketField u G₁ G₂).1
          (endpointAvgBracketField u G₁ G₂).2) +
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        ringExpect M C (fun ω_ring =>
          pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (fun q => G₁ (subcellShiftSite R c q))
            (fun q => G₂ (subcellShiftSite R c q)) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2) := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have hac : ringProbMeasure M C ≪ M.productHaar {x // x ∈ ringSites R L} :=
    withDensity_absolutelyContinuous _ _
  rw [integral_jointCurrentOfField_mul_eq M hM hβ hh hR hL C T hskew horth hexp hsup
    (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 G₁ G₂ dSu_anc G_anc]
  let dF : ({x // x ∈ ringSites R L} → M.G) → ℝ := fun ω_ring =>
    ringFieldCurrent M C (endpointAvgBracketField u G₁ G₂).1 (endpointAvgBracketField u G₁ G₂).2 ω_ring +
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
        (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
        (fun q => G₁ (subcellShiftSite R c q))
        (fun q => G₂ (subcellShiftSite R c q))
  have hbm_G := ringFieldCurrent_bm_29 M C G₁ G₂
  have hbm_Bu := ringFieldCurrent_bm_29 M C (endpointAvgBracketField u G₁ G₂).1
    (endpointAvgBracketField u G₁ G₂).2
  have hbm_Hc := fun c => pinnedCellFieldHessianBilin_bm_29 M C
    (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 G₁ G₂ c
  choose CHc hCHc using fun c => (hbm_Hc c).2
  obtain ⟨CG, hCG⟩ := hbm_G.2
  obtain ⟨CBu, hCBu⟩ := hbm_Bu.2
  have hdF_meas : AEStronglyMeasurable dF (M.productHaar {x // x ∈ ringSites R L}) :=
    hbm_Bu.1.add ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun c _ => (hbm_Hc c).1).const_mul _)
  have hdF_bdd : ∃ CdF : ℝ, ∀ ω, |dF ω| ≤ CdF := by
    refine ⟨max 0 CBu + ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, max 0 (CHc c), fun ω => ?_⟩
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_add_le _ _) (add_le_add (le_trans (hCBu ω) (le_max_right _ _)) ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => le_trans (hCHc c ω) (le_max_right _ _)))
      (by positivity)
  have hibp := ring_ibp_eq_score M hR hL C u hu hbdry (ringFieldCurrent M C G₁ G₂) dF
    hbm_G.1 hdF_meas ⟨CG, fun ω => by simpa [Real.norm_eq_abs] using hCG ω⟩ hdF_bdd
    (fun ω t _ => hasDerivAt_ringFieldCurrent_ringRot_at M hR hL C u G₁ G₂ hu hbdry ω t)
  rw [← integral_ringProbMeasure_eq_ringExpect, ← integral_ringProbMeasure_eq_ringExpect]
  simp_rw [← integral_ringProbMeasure_eq_ringExpect]
  have hbm_dSu := ringFieldCurrent_bm_29 M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2
  obtain ⟨CdSu, hCdSu⟩ := hbm_dSu.2
  have hI_jj : Integrable (fun ω_ring =>
      ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 ω_ring *
      ringFieldCurrent M C G₁ G₂ ω_ring) (ringProbMeasure M C) :=
    Integrable.of_bound ((hbm_dSu.1.mono_ac hac).mul (hbm_G.1.mono_ac hac)) (max 0 CdSu * max 0 CG)
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (le_trans (hCdSu ω) (le_max_right _ _))
          (le_trans (hCG ω) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
  have hI_Hanc : ∀ c : Fin L × Fin L, Integrable (fun ω_ring =>
      pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
        (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
        (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2) (ringProbMeasure M C) := fun c => by
    unfold pinnedCellHessianBilin
    have h1 := subcell_hessian_bm M C
      ((linCombPair T (dSu_anc c)).1 + (linCombPair T (G_anc c)).1)
      ((linCombPair T (dSu_anc c)).2 + (linCombPair T (G_anc c)).2) c
    have h2 := subcell_hessian_bm M C
      ((linCombPair T (dSu_anc c)).1 - (linCombPair T (G_anc c)).1)
      ((linCombPair T (dSu_anc c)).2 - (linCombPair T (G_anc c)).2) c
    obtain ⟨C1, hC1⟩ := h1.2; obtain ⟨C2, hC2⟩ := h2.2
    exact ((Integrable.of_bound (h1.1.mono_ac hac) (max 0 C1)
      (Filter.Eventually.of_forall fun ω => le_trans (hC1 ω) (le_max_right _ _))).sub
      (Integrable.of_bound (h2.1.mono_ac hac) (max 0 C2)
        (Filter.Eventually.of_forall fun ω => le_trans (hC2 ω) (le_max_right _ _)))).const_mul _
  have hI_Hc : ∀ c : Fin L × Fin L, Integrable (fun ω_ring =>
      pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
        (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
        (fun q => G₁ (subcellShiftSite R c q))
        (fun q => G₂ (subcellShiftSite R c q))) (ringProbMeasure M C) := fun c =>
    Integrable.of_bound ((hbm_Hc c).1.mono_ac hac) (max 0 (CHc c))
      (Filter.Eventually.of_forall fun ω => le_trans (hCHc c ω) (le_max_right _ _))
  have hI_Bu : Integrable (ringFieldCurrent M C (endpointAvgBracketField u G₁ G₂).1
      (endpointAvgBracketField u G₁ G₂).2) (ringProbMeasure M C) :=
    Integrable.of_bound (hbm_Bu.1.mono_ac hac) (max 0 CBu)
      (Filter.Eventually.of_forall fun ω => le_trans (hCBu ω) (le_max_right _ _))
  have hI_tail : Integrable (fun ω_ring => ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      ((h + 1) * (∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i) -
        pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
          (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
          (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2)) (ringProbMeasure M C) :=
    (integrable_finsetSum Finset.univ fun c _ => (integrable_const _).sub (hI_Hanc c)).const_mul _
  rw [integral_add hI_jj hI_tail, ← hibp]
  dsimp only [dF]
  rw [integral_add hI_Bu ((integrable_finsetSum Finset.univ fun c _ => hI_Hc c).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun c _ => hI_Hc c)]
  have htail_sum :
      (∫ ω_ring, ∑ c : Fin L × Fin L,
        ((h + 1) * (∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2) ∂(ringProbMeasure M C)) =
      (h + 1) * (∑ c : Fin L × Fin L, ∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i) -
      ∑ c : Fin L × Fin L, ∫ ω_ring,
        pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
          (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
          (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2 ∂(ringProbMeasure M C) := by
    have hsub_int : ∀ c : Fin L × Fin L,
        Integrable (fun ω_ring => (h + 1) * (∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2) (ringProbMeasure M C) :=
      fun c => (integrable_const _).sub (hI_Hanc c)
    rw [integral_finsetSum Finset.univ (fun c _ => hsub_int c)]
    have h1 : ∀ c : Fin L × Fin L,
        (∫ ω_ring, ((h + 1) * (∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i) -
          pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2) ∂(ringProbMeasure M C)) =
        (h + 1) * (∑ i : Fin 2 × Fin M.dim, dSu_anc c i * G_anc c i) -
        ∫ ω_ring, pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
            (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
            (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2 ∂(ringProbMeasure M C) := fun c => by
      rw [integral_sub (integrable_const _) (hI_Hanc c), integral_const, probReal_univ, one_smul]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiff : (∑ c : Fin L × Fin L, ∫ ω_ring,
        (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
          (fun q => G₁ (subcellShiftSite R c q))
          (fun q => G₂ (subcellShiftSite R c q)) -
        pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
          (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
          (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2) ∂(ringProbMeasure M C)) =
      (∑ c : Fin L × Fin L, ∫ ω_ring, pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
          (fun q => G₁ (subcellShiftSite R c q))
          (fun q => G₂ (subcellShiftSite R c q)) ∂(ringProbMeasure M C)) -
      (∑ c : Fin L × Fin L, ∫ ω_ring, pinnedCellHessianBilin M (restrictSubcell C ω_ring c)
          (linCombPair T (dSu_anc c)).1 (linCombPair T (dSu_anc c)).2
          (linCombPair T (G_anc c)).1 (linCombPair T (G_anc c)).2 ∂(ringProbMeasure M C)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => integral_sub (hI_Hc c) (hI_Hanc c)
  rw [htail_sum, hdiff]; ring

/-! ### 2. General `ContDiff ℝ (⊤ : ℕ∞)` Parametric Integral & Positive-Definite Matrix Square Root -/

private theorem contDiff_nat_integral_of_contDiff_prod
    {E E_Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (φ : Y → E_Y) (hφ : Continuous φ) :
    ∀ (n : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [SecondCountableTopology W]
      (G : E × E_Y → W), ContDiff ℝ (n : WithTop ℕ∞) G →
      ContDiff ℝ (n : WithTop ℕ∞) (fun x : E => ∫ y, G (x, φ y) ∂μ) := by
  intro n
  induction n with
  | zero =>
    intro W _ _ _ _ G hG
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro x₀
    have hcont : Continuous (fun p : E × Y => G (p.1, φ p.2)) :=
      hG.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd))
    have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ (Set.univ : Set Y)) :=
      (isCompact_closedBall x₀ 1).prod isCompact_univ
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine continuousAt_of_dominated
      (F := fun x y => G (x, φ y)) (bound := fun _ => max 0 C) (x₀ := x₀) (μ := μ)
      (Filter.Eventually.of_forall fun x =>
        (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (integrable_const (μ := μ) _)
      (Filter.Eventually.of_forall fun y =>
        (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
    exact Filter.Eventually.of_forall fun y =>
      le_trans (hC (x, y) ⟨hx, Set.mem_univ y⟩) (le_max_right _ _)
  | succ n ih =>
    intro W _ _ _ _ G hG
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    let inlL : E →L[ℝ] E × E_Y := ContinuousLinearMap.inl ℝ E E_Y
    let G' : E × E_Y → (E →L[ℝ] W) := fun p => (fderiv ℝ G p).comp inlL
    have hG_fderiv : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ G) :=
      (contDiff_succ_iff_fderiv.mp (by simpa using hG)).2.2
    have hG' : ContDiff ℝ (n : WithTop ℕ∞) G' := by
      let compR : (E × E_Y →L[ℝ] W) →L[ℝ] (E →L[ℝ] W) :=
        (ContinuousLinearMap.compL ℝ E (E × E_Y) W).flip inlL
      exact compR.contDiff.comp hG_fderiv
    have hhas : ∀ x₀ : E, HasFDerivAt (fun x : E => ∫ y, G (x, φ y) ∂μ)
        (∫ y, G' (x₀, φ y) ∂μ) x₀ := by
      intro x₀
      have hcont : Continuous (fun p : E × Y => G (p.1, φ p.2)) :=
        hG.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd))
      have hcont' : Continuous (fun p : E × Y => G' (p.1, φ p.2)) :=
        hG'.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd))
      have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ (Set.univ : Set Y)) :=
        (isCompact_closedBall x₀ 1).prod isCompact_univ
      obtain ⟨C', hC'⟩ := hcomp.exists_bound_of_continuousOn hcont'.continuousOn
      have hG_diff : Differentiable ℝ G := hG.differentiable (by simp)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
        (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
        (F := fun x y => G (x, φ y)) (F' := fun x y => G' (x, φ y))
        (bound := fun _ => max 0 C')
        (Filter.Eventually.of_forall fun x =>
          (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hcont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hcont'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y x hx =>
          le_trans (hC' (x, y) ⟨Metric.ball_subset_closedBall hx, Set.mem_univ y⟩) (le_max_right _ _))
        (integrable_const (μ := μ) _)
        (Filter.Eventually.of_forall fun y x _ => by
          have h1 := (hG_diff (x, φ y)).hasFDerivAt
          have h2 : HasFDerivAt (fun z : E => (z, φ y)) inlL x :=
            (hasFDerivAt_id x).prodMk (hasFDerivAt_const (φ y) x)
          exact h1.comp x h2)
    refine ⟨fun x => (hhas x).differentiableAt, fun h => (WithTop.coe_ne_top h).elim, ?_⟩
    have hfderiv_eq : fderiv ℝ (fun x : E => ∫ y, G (x, φ y) ∂μ) =
        fun x : E => ∫ y, G' (x, φ y) ∂μ := funext fun x => (hhas x).fderiv
    rw [hfderiv_eq]
    exact ih G' hG'

/-- `ContDiff ℝ (⊤ : ℕ∞)` (`C^∞`) parametric integral on a finite-dimensional real normed space `E`
integrated over a compact parameter space `Y` via continuous `φ : Y → E_Y`. -/
public theorem contDiff_integral_of_contDiff_prod
    {E E_Y W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [SecondCountableTopology W]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (φ : Y → E_Y) (hφ : Continuous φ)
    (G : E × E_Y → W) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E => ∫ y, G (x, φ y) ∂μ) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_nat_integral_of_contDiff_prod μ φ hφ n G
    (hG.of_le (WithTop.coe_le_coe.mpr le_top))

/-- The finite-dimensional real normed space of `n × n` real matrices (with the default `Pi`
sup-entry norm, avoiding any norm-scope diamond). -/
abbrev RealMatSpace (n : ℕ) := Fin n → Fin n → ℝ

/-- The finite-dimensional real subspace of `n × n` real symmetric matrices in `RealMatSpace n`. -/
def symmMatSubspace (n : ℕ) : Submodule ℝ (RealMatSpace n) where
  carrier := {A | ∀ i j, A j i = A i j}
  add_mem' := fun {a b} ha hb i j => by change a j i + b j i = a i j + b i j; rw [ha i j, hb i j]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun r {a} ha i j => by change r * a j i = r * a i j; rw [ha i j]

/-- Continuous linear symmetrization projection `A ↦ (A + Aᵀ) / 2` onto `symmMatSubspace n`. -/
noncomputable def symmProj (n : ℕ) : RealMatSpace n →L[ℝ] symmMatSubspace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ⟨fun i j => (1 / 2 : ℝ) * (A i j + A j i), fun i j => by
        change (1 / 2 : ℝ) * (A j i + A i j) = (1 / 2 : ℝ) * (A i j + A j i); ring⟩
      map_add' := fun A B => by
        apply Subtype.ext; funext i j
        change (1 / 2 : ℝ) * ((A i j + B i j) + (A j i + B j i)) =
          (1 / 2 : ℝ) * (A i j + A j i) + (1 / 2 : ℝ) * (B i j + B j i); ring
      map_smul' := fun r A => by
        apply Subtype.ext; funext i j
        change (1 / 2 : ℝ) * (r * A i j + r * A j i) = r * ((1 / 2 : ℝ) * (A i j + A j i)); ring }

private lemma symmProj_eq_self {n : ℕ} (C : symmMatSubspace n) : symmProj n C.1 = C := by
  apply Subtype.ext; funext i j
  change (1 / 2 : ℝ) * (C.1 i j + C.1 j i) = C.1 i j
  rw [C.2 i j]; ring

/-- Convert a `symmMatSubspace n` element to `Matrix (Fin n) (Fin n) ℝ`. -/
def symmMatToMatrix {n : ℕ} (M : symmMatSubspace n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of M.1

lemma symmMatToMatrix_transpose {n : ℕ} (M : symmMatSubspace n) :
    (symmMatToMatrix M)ᵀ = symmMatToMatrix M := by
  ext i j; exact M.2 i j

lemma symmMatToMatrix_isHermitian {n : ℕ} (M : symmMatSubspace n) :
    (symmMatToMatrix M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symmMatToMatrix_transpose M

/-- Canonical spectral square root of any real symmetric matrix `M : symmMatSubspace n`. -/
noncomputable def spdSqrt {n : ℕ} (M : symmMatSubspace n) : RealMatSpace n :=
  have hH : (symmMatToMatrix M).IsHermitian := symmMatToMatrix_isHermitian M
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  fun i j => (U * Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k)) * Uᵀ) i j

private lemma symm_pos_sqrt_unique {n : ℕ} (C₁ C₂ : Matrix (Fin n) (Fin n) ℝ)
    (hC1sym : C₁.IsHermitian) (hC2sym : C₂.IsHermitian)
    (hC1nn : ∀ x : Fin n → ℝ, 0 ≤ ∑ i : Fin n, x i * (C₁.mulVec x i))
    (hC2pos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ i : Fin n, x i * (C₂.mulVec x i))
    (hsq : C₁ * C₁ = C₂ * C₂) :
    C₁ = C₂ := by
  let U₁ : Matrix (Fin n) (Fin n) ℝ := (hC1sym.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let U₂ : Matrix (Fin n) (Fin n) ℝ := (hC2sym.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1_1 : U₁ᵀ * U₁ = 1 := by
    simpa [U₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hC1sym.eigenvectorUnitary.2
  have hU1_2 : U₁ * U₁ᵀ = 1 := by
    simpa [U₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hC1sym.eigenvectorUnitary.2
  have hU2_1 : U₂ᵀ * U₂ = 1 := by
    simpa [U₂, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hC2sym.eigenvectorUnitary.2
  have hU2_2 : U₂ * U₂ᵀ = 1 := by
    simpa [U₂, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hC2sym.eigenvectorUnitary.2
  have hdiag1 : U₁ᵀ * C₁ * U₁ = Matrix.diagonal hC1sym.eigenvalues := by
    have hCeq : C₁ = U₁ * Matrix.diagonal hC1sym.eigenvalues * U₁ᵀ := by
      simpa [U₁, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp] using hC1sym.spectral_theorem
    calc U₁ᵀ * C₁ * U₁ = U₁ᵀ * (U₁ * Matrix.diagonal hC1sym.eigenvalues * U₁ᵀ) * U₁ :=
          congrArg (fun A => U₁ᵀ * A * U₁) hCeq
      _ = (U₁ᵀ * U₁) * Matrix.diagonal hC1sym.eigenvalues * (U₁ᵀ * U₁) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hC1sym.eigenvalues := by rw [hU1_1, Matrix.one_mul, Matrix.mul_one]
  have hdiag2 : U₂ᵀ * C₂ * U₂ = Matrix.diagonal hC2sym.eigenvalues := by
    have hCeq : C₂ = U₂ * Matrix.diagonal hC2sym.eigenvalues * U₂ᵀ := by
      simpa [U₂, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp] using hC2sym.spectral_theorem
    calc U₂ᵀ * C₂ * U₂ = U₂ᵀ * (U₂ * Matrix.diagonal hC2sym.eigenvalues * U₂ᵀ) * U₂ :=
          congrArg (fun A => U₂ᵀ * A * U₂) hCeq
      _ = (U₂ᵀ * U₂) * Matrix.diagonal hC2sym.eigenvalues * (U₂ᵀ * U₂) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hC2sym.eigenvalues := by rw [hU2_1, Matrix.one_mul, Matrix.mul_one]
  have heig1 : ∀ i : Fin n, 0 ≤ hC1sym.eigenvalues i := fun i => by
    let v : Fin n → ℝ := fun k => U₁ k i
    have hq : ∑ k : Fin n, v k * (C₁.mulVec v k) = hC1sym.eigenvalues i := by
      have h1 := congrFun (congrFun hdiag1 i) i
      simp only [Matrix.diagonal_apply_eq] at h1
      rw [← h1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by dsimp only [v]; ring
    rw [← hq]; exact hC1nn v
  have heig2 : ∀ j : Fin n, 0 < hC2sym.eigenvalues j := fun j => by
    let v : Fin n → ℝ := fun k => U₂ k j
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun hU2_1 j) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
      have hv0 : ∀ k, U₂ k j = 0 := fun k => congrFun h0 k
      simp [hv0] at h1
    have hq : ∑ k : Fin n, v k * (C₂.mulVec v k) = hC2sym.eigenvalues j := by
      have h1 := congrFun (congrFun hdiag2 j) j
      simp only [Matrix.diagonal_apply_eq] at h1
      rw [← h1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by dsimp only [v]; ring
    rw [← hq]; exact hC2pos v hv_ne
  let D : Matrix (Fin n) (Fin n) ℝ := U₁ᵀ * (C₁ - C₂) * U₂
  have hD_eq : Matrix.diagonal hC1sym.eigenvalues * D + D * Matrix.diagonal hC2sym.eigenvalues = 0 := by
    have halg : C₁ * (C₁ - C₂) + (C₁ - C₂) * C₂ = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hsq]; abel
    calc Matrix.diagonal hC1sym.eigenvalues * D + D * Matrix.diagonal hC2sym.eigenvalues
        = (U₁ᵀ * C₁ * U₁) * (U₁ᵀ * (C₁ - C₂) * U₂) + (U₁ᵀ * (C₁ - C₂) * U₂) * (U₂ᵀ * C₂ * U₂) := by
          rw [hdiag1, hdiag2]
      _ = U₁ᵀ * C₁ * (U₁ * U₁ᵀ) * (C₁ - C₂) * U₂ + U₁ᵀ * (C₁ - C₂) * (U₂ * U₂ᵀ) * C₂ * U₂ := by
          simp only [Matrix.mul_assoc]
      _ = U₁ᵀ * (C₁ * (C₁ - C₂) + (C₁ - C₂) * C₂) * U₂ := by
          rw [hU1_2, hU2_2, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [halg, Matrix.mul_zero, Matrix.zero_mul]
  have hD_zero : D = 0 := by
    ext i j
    have h := congrFun (congrFun hD_eq i) j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at h
    have hsum_pos : 0 < hC1sym.eigenvalues i + hC2sym.eigenvalues j := by linarith [heig1 i, heig2 j]
    have hmul : (hC1sym.eigenvalues i + hC2sym.eigenvalues j) * D i j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsum_pos.ne'
  have hdiff : C₁ - C₂ = 0 := by
    calc C₁ - C₂ = (U₁ * U₁ᵀ) * (C₁ - C₂) * (U₂ * U₂ᵀ) := by rw [hU1_2, hU2_2, Matrix.one_mul, Matrix.mul_one]
      _ = U₁ * D * U₂ᵀ := by dsimp only [D]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hD_zero, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hdiff

private lemma spdSqrt_spec {n : ℕ} (M : symmMatSubspace n)
    (hMpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((symmMatToMatrix M).mulVec v)) :
    (Matrix.of (spdSqrt M)).IsHermitian ∧
    Matrix.of (spdSqrt M) * Matrix.of (spdSqrt M) = symmMatToMatrix M ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, v i * ((Matrix.of (spdSqrt M)).mulVec v i)) := by
  have hH : (symmMatToMatrix M).IsHermitian := symmMatToMatrix_isHermitian M
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hU2 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hMeq : symmMatToMatrix M = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp] using hH.spectral_theorem
  have hdiag : Uᵀ * symmMatToMatrix M * U = Matrix.diagonal hH.eigenvalues := by
    calc Uᵀ * symmMatToMatrix M * U = Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) * U :=
          congrArg (fun A => Uᵀ * A * U) hMeq
      _ = (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have heig : ∀ i : Fin n, 0 < hH.eigenvalues i := fun i => by
    let v : Fin n → ℝ := fun k => U k i
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun hU1 i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
      have hv0 : ∀ k, U k i = 0 := fun k => congrFun h0 k
      simp [hv0] at h1
    have hq : dotProduct v ((symmMatToMatrix M).mulVec v) = hH.eigenvalues i := by
      have h1 := congrFun (congrFun hdiag i) i
      simp only [Matrix.diagonal_apply_eq] at h1
      rw [← h1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by dsimp only [v]; ring
    rw [← hq]; exact hMpos v hv_ne
  have hmat_eq : Matrix.of (spdSqrt M) = U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ := rfl
  rw [hmat_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · have hdsq : Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) *
        Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) = Matrix.diagonal hH.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (heig i).le
    calc (U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ) *
         (U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ)
        = U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) *
          Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))) * Uᵀ := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = symmMatToMatrix M := by rw [hdsq, ← hMeq]
  · intro v hv
    let y : Fin n → ℝ := Uᵀ.mulVec v
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hv
      have h1 : U.mulVec y = v := by rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
      rw [hy0, Matrix.mulVec_zero] at h1
      exact h1.symm
    have hq : ∑ i : Fin n, v i * ((U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ).mulVec v i) =
        ∑ i : Fin n, Real.sqrt (hH.eigenvalues i) * (y i) ^ 2 := by
      have htr : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
          dotProduct a (A.mulVec b) = dotProduct (Aᵀ.mulVec a) b := by
        intro A a b
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have h1 : dotProduct v ((U * Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i)) * Uᵀ).mulVec v) =
          dotProduct y ((Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))).mulVec y) := by
        dsimp only [y]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, htr U v, ← Matrix.mulVec_mulVec]
      have h2 : dotProduct y ((Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))).mulVec y) =
          ∑ i : Fin n, Real.sqrt (hH.eigenvalues i) * (y i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
      simpa [dotProduct] using h1.trans h2
    rw [hq]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, y i₀ ≠ 0 := Function.ne_iff.mp hy_ne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (Real.sqrt_pos.mpr (heig i₀)) (sq_pos_of_ne_zero hi₀)⟩

/-- On every symmetric matrix `M` with `I ≤ M ≤ M_hi • I`, `Matrix.of (spdSqrt M) = symmPosDefSqrt M_hi (symmMatToMatrix M)`! -/
public theorem spdSqrt_eq_symmPosDefSqrt {n : ℕ} (M_hi : ℝ) (hMhi : 1 ≤ M_hi)
    (M : symmMatSubspace n)
    (hMlo : ∀ v : Fin n → ℝ, dotProduct v v ≤ dotProduct v ((symmMatToMatrix M).mulVec v))
    (hMhi_le : ∀ v : Fin n → ℝ, dotProduct v ((symmMatToMatrix M).mulVec v) ≤ M_hi * dotProduct v v) :
    Matrix.of (spdSqrt M) = symmPosDefSqrt M_hi (symmMatToMatrix M) := by
  have hMpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((symmMatToMatrix M).mulVec v) := fun v hv => by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hvv : 0 < dotProduct v v :=
      Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    linarith [hMlo v]
  have hH : (symmMatToMatrix M).IsHermitian := symmMatToMatrix_isHermitian M
  have h1 := spdSqrt_spec M hMpos
  have h2 := tendsto_symmSqrtApprox_and_spec M_hi hMhi (symmMatToMatrix M) hH hMlo hMhi_le
  exact symm_pos_sqrt_unique (Matrix.of (spdSqrt M)) (symmPosDefSqrt M_hi (symmMatToMatrix M))
    h1.1 h2.2.1
    (fun v => by
      by_cases hv : v = 0
      · subst hv; simp
      · exact (h1.2.2 v hv).le)
    (fun v hv => by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      have hvv : 0 < ∑ i : Fin n, v i ^ 2 :=
        Finset.sum_pos' (fun i _ => sq_nonneg (v i))
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
      exact lt_of_lt_of_le hvv (h2.2.2.2 v))
    (by rw [h1.2.1, h2.2.2.1])

/-- Smoothness (`ContDiffAt ℝ (⊤ : ℕ∞)`) of `spdSqrt` on `symmMatSubspace n` at EVERY symmetric
positive-definite matrix `M₀` — proved via `ContDiffAt.to_localInverse` on `C ↦ C * C`! -/
public theorem contDiffAt_spdSqrt {n : ℕ} (M₀ : symmMatSubspace n)
    (hM0pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((symmMatToMatrix M₀).mulVec v)) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spdSqrt (n := n)) M₀ := by
  have hsq_mem : ∀ C : symmMatSubspace n,
      (fun i j => (symmMatToMatrix C * symmMatToMatrix C) i j) ∈ symmMatSubspace n := fun C i j => by
    have hT : (symmMatToMatrix C * symmMatToMatrix C)ᵀ = symmMatToMatrix C * symmMatToMatrix C := by
      rw [Matrix.transpose_mul, symmMatToMatrix_transpose C]
    exact congrFun (congrFun hT i) j
  let sqMap : symmMatSubspace n → symmMatSubspace n :=
    fun C => ⟨fun i j => (symmMatToMatrix C * symmMatToMatrix C) i j, hsq_mem C⟩
  have hspec0 := spdSqrt_spec M₀ hM0pos
  have hC0_mem : spdSqrt M₀ ∈ symmMatSubspace n := fun i j => by
    have h := congrFun (congrFun hspec0.1.eq i) j
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let C₀ : symmMatSubspace n := ⟨spdSqrt M₀, hC0_mem⟩
  have hsqC0 : sqMap C₀ = M₀ := by
    apply Subtype.ext; funext i j
    exact congrFun (congrFun hspec0.2.1 i) j
  let mulBilin : RealMatSpace n →L[ℝ] RealMatSpace n →L[ℝ] RealMatSpace n :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun A B i j => ∑ k : Fin n, A i k * B k j)
        (fun A₁ A₂ B => by funext i j; simp [add_mul, Finset.sum_add_distrib])
        (fun r A B => by funext i j; simp [mul_assoc, Finset.mul_sum])
        (fun A B₁ B₂ => by funext i j; simp [mul_add, Finset.sum_add_distrib])
        (fun r A B => by
          funext i j; change ∑ k, A i k * (r * B k j) = r * ∑ k, A i k * B k j
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring))
      (n : ℝ) (fun A B => by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
        rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
        change |∑ k : Fin n, A i k * B k j| ≤ (n : ℝ) * ‖A‖ * ‖B‖
        calc |∑ k : Fin n, A i k * B k j|
            ≤ ∑ k : Fin n, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun k _ => by
              rw [abs_mul]
              exact mul_le_mul ((norm_le_pi_norm (A i) k).trans (norm_le_pi_norm A i))
                ((norm_le_pi_norm (B k) j).trans (norm_le_pi_norm B k)) (abs_nonneg _) (norm_nonneg _)
          _ = (n : ℝ) * ‖A‖ * ‖B‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hsq_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) sqMap := by
    have hval : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun C : symmMatSubspace n => (sqMap C).1) :=
      (mulBilin.isBoundedBilinearMap.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (((symmMatSubspace n).subtypeL.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).prodMk
         ((symmMatSubspace n).subtypeL.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)))
    have hproj : sqMap = fun C => symmProj n (sqMap C).1 := funext fun C => (symmProj_eq_self _).symm
    rw [hproj]
    exact ((symmProj n).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp hval
  have hsym_sylv : ∀ E : symmMatSubspace n,
      (fun i j => (symmMatToMatrix C₀ * symmMatToMatrix E + symmMatToMatrix E * symmMatToMatrix C₀) i j) ∈
        symmMatSubspace n := fun E i j => by
    have hT : (symmMatToMatrix C₀ * symmMatToMatrix E + symmMatToMatrix E * symmMatToMatrix C₀)ᵀ =
        symmMatToMatrix C₀ * symmMatToMatrix E + symmMatToMatrix E * symmMatToMatrix C₀ := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        symmMatToMatrix_transpose C₀, symmMatToMatrix_transpose E, add_comm]
    exact congrFun (congrFun hT i) j
  let sylvLin : symmMatSubspace n →ₗ[ℝ] symmMatSubspace n :=
    { toFun := fun E => ⟨fun i j => (symmMatToMatrix C₀ * symmMatToMatrix E +
        symmMatToMatrix E * symmMatToMatrix C₀) i j, hsym_sylv E⟩
      map_add' := fun E₁ E₂ => by
        apply Subtype.ext; funext i j
        change (symmMatToMatrix C₀ * (symmMatToMatrix E₁ + symmMatToMatrix E₂) +
          (symmMatToMatrix E₁ + symmMatToMatrix E₂) * symmMatToMatrix C₀) i j =
          ((symmMatToMatrix C₀ * symmMatToMatrix E₁ + symmMatToMatrix E₁ * symmMatToMatrix C₀) i j) +
          ((symmMatToMatrix C₀ * symmMatToMatrix E₂ + symmMatToMatrix E₂ * symmMatToMatrix C₀) i j)
        rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.add_apply]; ring
      map_smul' := fun r E => by
        apply Subtype.ext; funext i j
        change (symmMatToMatrix C₀ * (r • symmMatToMatrix E) +
          (r • symmMatToMatrix E) * symmMatToMatrix C₀) i j =
          r * ((symmMatToMatrix C₀ * symmMatToMatrix E + symmMatToMatrix E * symmMatToMatrix C₀) i j)
        rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring }
  have hsylv_inj : Function.Injective sylvLin := by
    rw [injective_iff_map_eq_zero]
    intro E hE
    have hEq : symmMatToMatrix C₀ * symmMatToMatrix E + symmMatToMatrix E * symmMatToMatrix C₀ = 0 := by
      ext i j; exact congrFun (congrFun (congrArg Subtype.val hE) i) j
    have hC0_eq : symmMatToMatrix C₀ = Matrix.of (spdSqrt M₀) := rfl
    rw [hC0_eq] at hEq
    let U : Matrix (Fin n) (Fin n) ℝ := (hspec0.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU1 : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp hspec0.1.eigenvectorUnitary.2
    have hU2 : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hspec0.1.eigenvectorUnitary.2
    have hdiag : Uᵀ * Matrix.of (spdSqrt M₀) * U = Matrix.diagonal hspec0.1.eigenvalues := by
      have hCeq : Matrix.of (spdSqrt M₀) = U * Matrix.diagonal hspec0.1.eigenvalues * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp] using hspec0.1.spectral_theorem
      calc Uᵀ * Matrix.of (spdSqrt M₀) * U = Uᵀ * (U * Matrix.diagonal hspec0.1.eigenvalues * Uᵀ) * U :=
            congrArg (fun A => Uᵀ * A * U) hCeq
        _ = (Uᵀ * U) * Matrix.diagonal hspec0.1.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hspec0.1.eigenvalues := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    have heig : ∀ i : Fin n, 0 < hspec0.1.eigenvalues i := fun i => by
      let v : Fin n → ℝ := fun k => U k i
      have hv_ne : v ≠ 0 := by
        intro h0
        have h1 := congrFun (congrFun hU1 i) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
        have hv0 : ∀ k, U k i = 0 := fun k => congrFun h0 k
        simp [hv0] at h1
      have hq : ∑ k : Fin n, v k * ((Matrix.of (spdSqrt M₀)).mulVec v k) = hspec0.1.eigenvalues i := by
        have h1 := congrFun (congrFun hdiag i) i
        simp only [Matrix.diagonal_apply_eq] at h1
        rw [← h1]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by dsimp only [v]; ring
      rw [← hq]; exact hspec0.2.2 v hv_ne
    let Et : Matrix (Fin n) (Fin n) ℝ := Uᵀ * symmMatToMatrix E * U
    have hEt_eq : Matrix.diagonal hspec0.1.eigenvalues * Et + Et * Matrix.diagonal hspec0.1.eigenvalues = 0 := by
      calc Matrix.diagonal hspec0.1.eigenvalues * Et + Et * Matrix.diagonal hspec0.1.eigenvalues
          = (Uᵀ * Matrix.of (spdSqrt M₀) * U) * (Uᵀ * symmMatToMatrix E * U) +
            (Uᵀ * symmMatToMatrix E * U) * (Uᵀ * Matrix.of (spdSqrt M₀) * U) := by rw [hdiag]
        _ = Uᵀ * Matrix.of (spdSqrt M₀) * (U * Uᵀ) * symmMatToMatrix E * U +
            Uᵀ * symmMatToMatrix E * (U * Uᵀ) * Matrix.of (spdSqrt M₀) * U := by simp only [Matrix.mul_assoc]
        _ = Uᵀ * (Matrix.of (spdSqrt M₀) * symmMatToMatrix E + symmMatToMatrix E * Matrix.of (spdSqrt M₀)) * U := by
            rw [hU2, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hEq, Matrix.mul_zero, Matrix.zero_mul]
    have hEt0 : Et = 0 := by
      ext i j
      have h := congrFun (congrFun hEt_eq i) j
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at h
      have hpos : 0 < hspec0.1.eigenvalues i + hspec0.1.eigenvalues j := by linarith [heig i, heig j]
      have hmul : (hspec0.1.eigenvalues i + hspec0.1.eigenvalues j) * Et i j = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
    have hEmat0 : symmMatToMatrix E = 0 := by
      calc symmMatToMatrix E = (U * Uᵀ) * symmMatToMatrix E * (U * Uᵀ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = U * Et * Uᵀ := by dsimp only [Et]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hEt0, Matrix.mul_zero, Matrix.zero_mul]
    apply Subtype.ext; funext i j
    exact congrFun (congrFun hEmat0 i) j
  let sylvEquiv : symmMatSubspace n ≃L[ℝ] symmMatSubspace n :=
    (LinearEquiv.ofInjectiveEndo sylvLin hsylv_inj).toContinuousLinearEquiv
  have hsq_deriv : HasFDerivAt sqMap (sylvEquiv : symmMatSubspace n →L[ℝ] symmMatSubspace n) C₀ := by
    have hbil := mulBilin.isBoundedBilinearMap.hasFDerivAt (C₀.1, C₀.1)
    have hcomp := hbil.comp C₀
      ((symmMatSubspace n).subtypeL.hasFDerivAt.prodMk (symmMatSubspace n).subtypeL.hasFDerivAt)
    have hproj_comp := (symmProj n).hasFDerivAt.comp C₀ hcomp
    have hlin_eq : (symmProj n).comp
        (mulBilin.isBoundedBilinearMap.deriv (C₀.1, C₀.1) |>.comp
          ((symmMatSubspace n).subtypeL.prod (symmMatSubspace n).subtypeL)) =
        (sylvEquiv : symmMatSubspace n →L[ℝ] symmMatSubspace n) := by
      ext E i j
      have hL : ((symmProj n).comp
          (mulBilin.isBoundedBilinearMap.deriv (C₀.1, C₀.1) |>.comp
            ((symmMatSubspace n).subtypeL.prod (symmMatSubspace n).subtypeL)) E).1 i j =
          (1 / 2 : ℝ) * (((∑ k, C₀.1 i k * E.1 k j) + ∑ k, E.1 i k * C₀.1 k j) +
            ((∑ k, C₀.1 j k * E.1 k i) + ∑ k, E.1 j k * C₀.1 k i)) := rfl
      have hR : ((sylvEquiv : symmMatSubspace n →L[ℝ] symmMatSubspace n) E).1 i j =
          (∑ k, C₀.1 i k * E.1 k j) + ∑ k, E.1 i k * C₀.1 k j := rfl
      have hsym1 : (∑ k, C₀.1 j k * E.1 k i) = ∑ k, E.1 i k * C₀.1 k j :=
        Finset.sum_congr rfl fun k _ => by rw [C₀.2 k j, E.2 i k]; ring
      have hsym2 : (∑ k, E.1 j k * C₀.1 k i) = ∑ k, C₀.1 i k * E.1 k j :=
        Finset.sum_congr rfl fun k _ => by rw [E.2 k j, C₀.2 i k]; ring
      rw [hL, hR, hsym1, hsym2]; ring
    rw [hlin_eq] at hproj_comp
    exact hproj_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun C => (symmProj_eq_self (sqMap C)).symm)
  have hloc := (hsq_contDiff.contDiffAt (x := C₀)).to_localInverse hsq_deriv (by simp)
  rw [hsqC0] at hloc
  let invF := (hsq_contDiff.contDiffAt (x := C₀)).localInverse hsq_deriv (by simp)
  have hright_inv : ∀ᶠ M in nhds M₀, sqMap (invF M) = M := by
    have h := ((hsq_contDiff.contDiffAt (x := C₀)).hasStrictFDerivAt' hsq_deriv (by simp)).eventually_right_inverse
    rwa [hsqC0] at h
  have hpd_open : ∀ᶠ C : symmMatSubspace n in nhds C₀,
      ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, v i * ((symmMatToMatrix C).mulVec v i) := by
    by_cases hn : n = 0
    · subst hn
      exact Filter.Eventually.of_forall fun _ v hv => (hv (Subsingleton.elim v 0)).elim
    · have hS_comp : IsCompact {v : Fin n → ℝ | ‖v‖ = 1} := by
        simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : Fin n → ℝ) 1
      have hS_ne : ({v : Fin n → ℝ | ‖v‖ = 1}).Nonempty := by
        let e0 : Fin n → ℝ := fun i => if i = ⟨0, Nat.pos_of_ne_zero hn⟩ then 1 else 0
        refine ⟨e0, ?_⟩
        show ‖e0‖ = 1
        have hle : ‖e0‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
          dsimp only [e0]; split_ifs <;> simp
        have hge : 1 ≤ ‖e0‖ := by
          have := norm_le_pi_norm e0 ⟨0, Nat.pos_of_ne_zero hn⟩
          simpa [e0] using this
        linarith
      have hq_cont : Continuous (fun v : Fin n → ℝ => ∑ i : Fin n, v i * ((symmMatToMatrix C₀).mulVec v i)) := by
        simp_rw [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun i _ =>
          (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
            continuous_const.mul (continuous_apply j))
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
      have hv₀_ne : v₀ ≠ 0 := by intro h0; simp [h0] at hv₀_mem
      set δ := ∑ i : Fin n, v₀ i * ((symmMatToMatrix C₀).mulVec v₀ i)
      have hδ_pos : 0 < δ := hspec0.2.2 v₀ hv₀_ne
      have hball : Metric.ball C₀ (δ / (2 * (n : ℝ) ^ 2)) ∈ nhds C₀ :=
        Metric.ball_mem_nhds C₀ (by positivity)
      filter_upwards [hball] with C hC v hv
      have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Fin n → ℝ := ‖v‖⁻¹ • v
      have hu_mem : u ∈ {w : Fin n → ℝ | ‖w‖ = 1} := by
        show ‖‖v‖⁻¹ • v‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_norm_pos.ne']
      have hu_ge : δ ≤ ∑ i : Fin n, u i * ((symmMatToMatrix C₀).mulVec u i) := hv₀_min hu_mem
      have hdiff_le : |(∑ i : Fin n, u i * ((symmMatToMatrix C).mulVec u i)) -
          (∑ i : Fin n, u i * ((symmMatToMatrix C₀).mulVec u i))| ≤ (n : ℝ) ^ 2 * ‖C - C₀‖ := by
        have hrew : (∑ i : Fin n, u i * ((symmMatToMatrix C).mulVec u i)) -
            (∑ i : Fin n, u i * ((symmMatToMatrix C₀).mulVec u i)) =
            ∑ i : Fin n, ∑ j : Fin n, u i * (C.1 i j - C₀.1 i j) * u j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mulVec, dotProduct, symmMatToMatrix, Matrix.of_apply,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        calc |∑ i : Fin n, ∑ j : Fin n, u i * (C.1 i j - C₀.1 i j) * u j|
            ≤ ∑ i : Fin n, ∑ j : Fin n, |u i * (C.1 i j - C₀.1 i j) * u j| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖C - C₀‖ := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hui : |u i| ≤ 1 := by
                have := norm_le_pi_norm u i; rw [Real.norm_eq_abs, hu_mem] at this; exact this
              have huj : |u j| ≤ 1 := by
                have := norm_le_pi_norm u j; rw [Real.norm_eq_abs, hu_mem] at this; exact this
              have hCij : |C.1 i j - C₀.1 i j| ≤ ‖C - C₀‖ := by
                have h1 := (norm_le_pi_norm ((C - C₀).1 i) j).trans (norm_le_pi_norm (C - C₀).1 i)
                simpa [Real.norm_eq_abs] using h1
              rw [abs_mul, abs_mul]
              have h1 : |u i| * |C.1 i j - C₀.1 i j| ≤ 1 * ‖C - C₀‖ :=
                mul_le_mul hui hCij (abs_nonneg _) zero_le_one
              have h2 : |u i| * |C.1 i j - C₀.1 i j| * |u j| ≤ (1 * ‖C - C₀‖) * 1 :=
                mul_le_mul h1 huj (abs_nonneg _) (by positivity)
              linarith
          _ = (n : ℝ) ^ 2 * ‖C - C₀‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hCdist : ‖C - C₀‖ < δ / (2 * (n : ℝ) ^ 2) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hC
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hdiff_lt : (n : ℝ) ^ 2 * ‖C - C₀‖ < δ / 2 := by
        have h1 := mul_lt_mul_of_pos_left hCdist hn_pos
        have h2 : (n : ℝ) ^ 2 * (δ / (2 * (n : ℝ) ^ 2)) = δ / 2 := by field_simp [hn_pos.ne']
        linarith
      have hu_pos : 0 < ∑ i : Fin n, u i * ((symmMatToMatrix C).mulVec u i) := by
        have := (abs_le.mp hdiff_le).1
        linarith
      have hv_scale : ∑ i : Fin n, v i * ((symmMatToMatrix C).mulVec v i) =
          ‖v‖ ^ 2 * ∑ i : Fin n, u i * ((symmMatToMatrix C).mulVec u i) := by
        dsimp only [u]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        field_simp [hv_norm_pos.ne']
      rw [hv_scale]
      exact mul_pos (sq_pos_of_pos hv_norm_pos) hu_pos
  have hinv_cont : ContinuousAt invF M₀ := hloc.continuousAt
  have hinv_at : invF M₀ = C₀ := by
    dsimp only [invF]; rw [← hsqC0]
    exact (hsq_contDiff.contDiffAt (x := C₀)).localInverse_apply_image hsq_deriv (by simp)
  have hinv_pd : ∀ᶠ M in nhds M₀,
      ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, v i * ((symmMatToMatrix (invF M)).mulVec v i) :=
    hinv_cont.eventually (by rwa [hinv_at])
  have hloc_eq : spdSqrt =ᶠ[nhds M₀] fun M => (invF M).1 := by
    filter_upwards [hright_inv, hinv_pd] with M hsqM hpdM
    have hCsq : symmMatToMatrix (invF M) * symmMatToMatrix (invF M) = symmMatToMatrix M := by
      ext i j; exact congrFun (congrFun (congrArg Subtype.val hsqM) i) j
    have hM_pd : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((symmMatToMatrix M).mulVec v) := fun v hv => by
      rw [← hCsq, ← Matrix.mulVec_mulVec]
      have htr : dotProduct v ((symmMatToMatrix (invF M)).mulVec ((symmMatToMatrix (invF M)).mulVec v)) =
          dotProduct ((symmMatToMatrix (invF M)).mulVec v) ((symmMatToMatrix (invF M)).mulVec v) := by
        have h1 : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
            dotProduct a (A.mulVec b) = dotProduct (Aᵀ.mulVec a) b := by
          intro A a b
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [h1 (symmMatToMatrix (invF M)) v, symmMatToMatrix_transpose]
      rw [htr]
      have hne : (symmMatToMatrix (invF M)).mulVec v ≠ 0 := by
        intro h0; have := hpdM v hv; simp [h0] at this
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hsp := spdSqrt_spec M hM_pd
    have heq_mat := symm_pos_sqrt_unique (symmMatToMatrix (invF M)) (Matrix.of (spdSqrt M))
      (symmMatToMatrix_isHermitian (invF M)) hsp.1
      (fun v => by
        by_cases hv : v = 0
        · subst hv; simp
        · exact (hpdM v hv).le)
      hsp.2.2
      (by rw [hCsq, hsp.2.1])
    funext i j; exact (congrFun (congrFun heq_mat i) j).symm
  exact (((symmMatSubspace n).subtypeL.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp M₀ hloc).congr_of_eventuallyEq hloc_eq

/-! ### 3. `RingSmooth`, Canonical `ringDeriv`, & Smoothness of `ringFieldCurrent` and `subcellSqrtMat` -/

/-- Ambient finite-dimensional real Euclidean space of matrix entries on `ringSites R L`
(pure `Pi` type so `Pi.normedAddCommGroup` & `Pi.normedSpace` apply with zero norm diamonds!). -/
abbrev RingEuclid (M : PCMGroupRep) (R L : ℕ) :=
  {x // x ∈ ringSites R L} → Fin M.repDim → Fin M.repDim → ℂ

/-- Canonical embedding of group-valued ring configurations into `RingEuclid M R L`. -/
def ringRho (M : PCMGroupRep) (R L : ℕ) (ω : {x // x ∈ ringSites R L} → M.G) :
    RingEuclid M R L :=
  fun x i j => M.ρ (ω x) i j

lemma continuous_ringRho (M : PCMGroupRep) (R L : ℕ) :
    Continuous (ringRho M R L) :=
  continuous_pi fun x => continuous_pi fun i => continuous_pi fun j =>
    ((continuous_apply j).comp ((continuous_apply i).comp M.ρ_continuous)).comp (continuous_apply x)

/-- A ring observable `f : ({x // x ∈ ringSites R L} → M.G) → ℝ` is `RingSmooth` if it extends
to a function `g : RingEuclid M R L → ℝ` that is `ContDiffAt ℝ (⊤ : ℕ∞)` at every `ringRho ω`. -/
def RingSmooth (M : PCMGroupRep) (R L : ℕ)
    (f : ({x // x ∈ ringSites R L} → M.G) → ℝ) : Prop :=
  ∃ g : RingEuclid M R L → ℝ,
    (∀ ω, f ω = g (ringRho M R L ω)) ∧
    (∀ ω, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (ringRho M R L ω))

/-- Canonical directional derivative on ring observables along `ringRotFlow M u hu t`. -/
noncomputable def ringDeriv (M : PCMGroupRep) {R L : ℕ}
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (f : ({x // x ∈ ringSites R L} → M.G) → ℝ)
    (ω : {x // x ∈ ringSites R L} → M.G) : ℝ :=
  deriv (fun t : ℝ => f (ringRotFlow M u hu t ω)) 0

/-- Linear vector field `U ↦ (x ↦ u x * U x)` on `RingEuclid M R L`. -/
noncomputable def ringRotVecField (M : PCMGroupRep) (R L : ℕ)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    RingEuclid M R L →L[ℝ] RingEuclid M R L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U x i j => (u x.1 * Matrix.of (U x)) i j
      map_add' := fun U V => funext fun x => funext fun i => funext fun j => by
        simp only [Matrix.mul_apply, Matrix.of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r U => funext fun x => funext fun i => funext fun j => by
        simp only [Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, Complex.real_smul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring }

private lemma hasDerivAt_pi_fin {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ι → E} {f' : ι → E} {t₀ : ℝ}
    (h : ∀ i, HasDerivAt (fun t => f t i) (f' i) t₀) :
    HasDerivAt f f' t₀ := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi := hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  convert hpi using 1
  ext t
  simp

public lemma hasDerivAt_ringRho_ringRot (M : PCMGroupRep) {R L : ℕ}
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (ω : {x // x ∈ ringSites R L} → M.G) :
    HasDerivAt (fun t : ℝ => ringRho M R L (ringRotFlow M u hu t ω))
      (ringRotVecField M R L u (ringRho M R L ω)) 0 := by
  refine hasDerivAt_pi_fin fun x => hasDerivAt_pi_fin fun i => hasDerivAt_pi_fin fun j => ?_
  have hfun : (fun t : ℝ => ringRho M R L (ringRotFlow M u hu t ω) x i j) =
      fun t : ℝ => (NormedSpace.exp ((t : ℂ) • u x.1) * M.ρ (ω x)) i j := by
    funext t
    simp only [ringRho, ringRotFlow, M.ρ.map_mul, rho_expGroupElem]
  rw [hfun]
  exact hasDerivAt_exp_smul_mul_entry (u x.1) (M.ρ (ω x)) i j

public lemma ringSmooth_const (M : PCMGroupRep) (R L : ℕ) (c : ℝ) :
    RingSmooth M R L (fun _ => c) :=
  ⟨fun _ => c, fun _ => rfl, fun _ => contDiffAt_const⟩

public lemma ringSmooth_add (M : PCMGroupRep) (R L : ℕ)
    {f₁ f₂ : ({x // x ∈ ringSites R L} → M.G) → ℝ}
    (h₁ : RingSmooth M R L f₁) (h₂ : RingSmooth M R L f₂) :
    RingSmooth M R L (fun ω => f₁ ω + f₂ ω) := by
  rcases h₁ with ⟨g₁, heq₁, hd₁⟩; rcases h₂ with ⟨g₂, heq₂, hd₂⟩
  exact ⟨fun U => g₁ U + g₂ U, fun ω => by dsimp only; rw [heq₁, heq₂], fun ω => (hd₁ ω).add (hd₂ ω)⟩

public lemma ringSmooth_sub (M : PCMGroupRep) (R L : ℕ)
    {f₁ f₂ : ({x // x ∈ ringSites R L} → M.G) → ℝ}
    (h₁ : RingSmooth M R L f₁) (h₂ : RingSmooth M R L f₂) :
    RingSmooth M R L (fun ω => f₁ ω - f₂ ω) := by
  rcases h₁ with ⟨g₁, heq₁, hd₁⟩; rcases h₂ with ⟨g₂, heq₂, hd₂⟩
  exact ⟨fun U => g₁ U - g₂ U, fun ω => by dsimp only; rw [heq₁, heq₂], fun ω => (hd₁ ω).sub (hd₂ ω)⟩

public lemma ringSmooth_mul (M : PCMGroupRep) (R L : ℕ)
    {f₁ f₂ : ({x // x ∈ ringSites R L} → M.G) → ℝ}
    (h₁ : RingSmooth M R L f₁) (h₂ : RingSmooth M R L f₂) :
    RingSmooth M R L (fun ω => f₁ ω * f₂ ω) := by
  rcases h₁ with ⟨g₁, heq₁, hd₁⟩; rcases h₂ with ⟨g₂, heq₂, hd₂⟩
  exact ⟨fun U => g₁ U * g₂ U, fun ω => by dsimp only; rw [heq₁, heq₂], fun ω => (hd₁ ω).mul (hd₂ ω)⟩

public lemma ringSmooth_sum {ι : Type*} (M : PCMGroupRep) (R L : ℕ)
    (s : Finset ι) (f : ι → ({x // x ∈ ringSites R L} → M.G) → ℝ)
    (hf : ∀ i ∈ s, RingSmooth M R L (f i)) :
    RingSmooth M R L (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ringSmooth_const M R L 0
  | insert a s ha ih =>
    have h1 : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [h1]
    exact ringSmooth_add M R L (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

public lemma ringSmooth_continuous (M : PCMGroupRep) (R L : ℕ)
    {f : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f) :
    Continuous f := by
  rcases hf with ⟨g, heq, hd⟩
  rw [continuous_iff_continuousAt]
  intro ω
  have hfun : f = g ∘ ringRho M R L := funext heq
  rw [hfun]
  exact (hd ω).continuousAt.comp (continuous_ringRho M R L).continuousAt

public lemma ringSmooth_bounded (M : PCMGroupRep) (R L : ℕ)
    {f : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f) :
    ∃ C : ℝ, ∀ ω, |f ω| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (ringSmooth_continuous M R L hf).continuousOn
  exact ⟨C, fun ω => by simpa [Real.norm_eq_abs] using hC ω (Set.mem_univ ω)⟩

public lemma ringSmooth_hasDerivAt_ringRot (M : PCMGroupRep) {R L : ℕ}
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    {f : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f)
    (ω : {x // x ∈ ringSites R L} → M.G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (ringRotFlow M u hu s ω))
      (ringDeriv M u hu f (ringRotFlow M u hu t ω)) t := by
  rcases hf with ⟨g, heq, hd⟩
  have h0 : ∀ ω', HasDerivAt (fun δ : ℝ => f (ringRotFlow M u hu δ ω'))
      (fderiv ℝ g (ringRho M R L ω') (ringRotVecField M R L u (ringRho M R L ω'))) 0 := by
    intro ω'
    have hfun : (fun δ : ℝ => f (ringRotFlow M u hu δ ω')) =
        fun δ : ℝ => g (ringRho M R L (ringRotFlow M u hu δ ω')) := funext fun δ => heq _
    rw [hfun]
    have hg : HasFDerivAt g (fderiv ℝ g (ringRho M R L ω'))
        (ringRho M R L (ringRotFlow M u hu 0 ω')) := by
      simpa [ringRotFlow_zero] using ((hd ω').differentiableAt (by simp)).hasFDerivAt
    exact hg.comp_hasDerivAt (0 : ℝ) (hasDerivAt_ringRho_ringRot M u hu ω')
  have hderiv_val : ringDeriv M u hu f (ringRotFlow M u hu t ω) =
      fderiv ℝ g (ringRho M R L (ringRotFlow M u hu t ω))
        (ringRotVecField M R L u (ringRho M R L (ringRotFlow M u hu t ω))) :=
    (h0 (ringRotFlow M u hu t ω)).deriv
  rw [hderiv_val]
  have ht0 : HasDerivAt (fun δ : ℝ => f (ringRotFlow M u hu δ (ringRotFlow M u hu t ω)))
      (fderiv ℝ g (ringRho M R L (ringRotFlow M u hu t ω))
        (ringRotVecField M R L u (ringRho M R L (ringRotFlow M u hu t ω)))) (t - t) := by
    rw [sub_self]; exact h0 (ringRotFlow M u hu t ω)
  have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t ht0 ((hasDerivAt_id t).sub_const t)
  simp only [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [Function.comp_apply]
  have hs : s = t + (s - t) := by ring
  conv_lhs => rw [hs, ringRotFlow_add]

public lemma ringSmooth_ringDeriv (M : PCMGroupRep) {R L : ℕ}
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    {f : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f) :
    RingSmooth M R L (ringDeriv M u hu f) := by
  rcases hf with ⟨g, heq, hd⟩
  refine ⟨fun U => fderiv ℝ g U (ringRotVecField M R L u U), ?_, ?_⟩
  · intro ω
    have hfun : (fun δ : ℝ => f (ringRotFlow M u hu δ ω)) =
        fun δ : ℝ => g (ringRho M R L (ringRotFlow M u hu δ ω)) := funext fun δ => heq _
    have hg : HasFDerivAt g (fderiv ℝ g (ringRho M R L ω))
        (ringRho M R L (ringRotFlow M u hu 0 ω)) := by
      simpa [ringRotFlow_zero] using ((hd ω).differentiableAt (by simp)).hasFDerivAt
    have h0 : HasDerivAt (fun δ : ℝ => f (ringRotFlow M u hu δ ω))
        (fderiv ℝ g (ringRho M R L ω) (ringRotVecField M R L u (ringRho M R L ω))) 0 := by
      rw [hfun]; exact hg.comp_hasDerivAt (0 : ℝ) (hasDerivAt_ringRho_ringRot M u hu ω)
    exact h0.deriv
  · intro ω
    have hfd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) (ringRho M R L ω) :=
      (hd ω).fderiv_right (by simp)
    exact hfd.clm_apply
      ((ringRotVecField M R L u).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

/-! #### Smoothness of Subcell Expectations, `ringFieldCurrent`, `cellHessianMat`, and `subcellSqrtMat` -/

/-- Ambient Euclidean space of interior subcell matrix entries (pure `Pi` type). -/
abbrev SubcellIntEuclid (M : PCMGroupRep) (R : ℕ) :=
  {q // q ∈ cellInterior R} → Fin M.repDim → Fin M.repDim → ℂ

/-- Pure `Pi` type of complex `N × N` matrix entries. -/
abbrev CMatSpace (N : ℕ) := Fin N → Fin N → ℂ

private def subcellSiteEuclid (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L) (q : LatticeSite)
    (p : RingEuclid M R L × SubcellIntEuclid M R) : CMatSpace M.repDim :=
  if hqi : q ∈ cellInterior R then p.2 ⟨q, hqi⟩
  else if hring : subcellShiftSite R c q ∈ ringSites R L then p.1 ⟨subcellShiftSite R c q, hring⟩
  else fun i j => M.ρ (C.pinValues (subcellShiftSite R c q)) i j

private lemma subcellSiteEuclid_eq (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L) (q : LatticeSite)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (η : {q // q ∈ cellInterior R} → M.G) :
    Matrix.of (subcellSiteEuclid M C c q (ringRho M R L ω_ring, fun r i j => M.ρ (η r) i j)) =
      M.ρ ((restrictSubcell C ω_ring c).extendConfig η q) := by
  ext i j
  unfold subcellSiteEuclid PinnedCellData.extendConfig restrictSubcell ringExtendConfig ringRho
  split_ifs with hqi hring
  · rfl
  · simp only [hring, ↓reduceDIte, Matrix.of_apply]
  · simp only [hring, ↓reduceDIte, Matrix.of_apply]

private lemma contDiff_subcellSiteEuclid (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L) (q : LatticeSite) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (subcellSiteEuclid M C c q) := by
  unfold subcellSiteEuclid
  split_ifs with hqi hring
  · let projI : SubcellIntEuclid M R →L[ℝ] CMatSpace M.repDim :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {r // r ∈ cellInterior R} => CMatSpace M.repDim) ⟨q, hqi⟩
    exact (projI.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_snd.of_le (WithTop.coe_le_coe.mpr le_top))
  · let projR : RingEuclid M R L →L[ℝ] CMatSpace M.repDim :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {r // r ∈ ringSites R L} => CMatSpace M.repDim)
        ⟨subcellShiftSite R c q, hring⟩
    exact (projR.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_fst.of_le (WithTop.coe_le_coe.mpr le_top))
  · exact contDiff_const

/-- Named real-bilinear trace form `Re Tr(Aᴴ F B)` on `CMatSpace N × CMatSpace N` (prevents `whnf`
matrix unfolding during `ContDiff` composition). -/
def matReTraceBilin {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ)
    (p : CMatSpace N × CMatSpace N) : ℝ :=
  ((Matrix.of p.1)ᴴ * F * Matrix.of p.2).trace.re

private lemma contDiff_mat_re_trace_bilin {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (matReTraceBilin F) := by
  have hrew : matReTraceBilin F =
      fun p => ∑ i : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        ((star (p.1 l i) * F l k) * p.2 k i).re := by
    funext p
    unfold matReTraceBilin
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Finset.sum_mul, Complex.re_sum]
  rw [hrew]
  refine ContDiff.sum fun i _ => ContDiff.sum fun k _ => ContDiff.sum fun l _ => ?_
  let entryL : CMatSpace N →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Fin N → ℂ) l)
  let entryK : CMatSpace N →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Fin N → ℂ) k)
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : CMatSpace N × CMatSpace N => star (p.1 l i)) :=
    (Complex.conjCLE.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      ((entryL.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (contDiff_fst.of_le (WithTop.coe_le_coe.mpr le_top)))
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : CMatSpace N × CMatSpace N => p.2 k i) :=
    (entryK.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_snd.of_le (WithTop.coe_le_coe.mpr le_top))
  exact (Complex.reCLM.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp ((h1.mul contDiff_const).mul h2)

private lemma contDiff_subcellEdgeReTrace (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L) (q₁ q₂ : LatticeSite)
    (w : ℝ) (F : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : RingEuclid M R L × SubcellIntEuclid M R =>
      w * matReTraceBilin F (subcellSiteEuclid M C c q₁ p, subcellSiteEuclid M C c q₂ p)) :=
  contDiff_const.mul ((contDiff_mat_re_trace_bilin F).comp
    ((contDiff_subcellSiteEuclid M C c q₁).prodMk (contDiff_subcellSiteEuclid M C c q₂)))

private lemma contDiff_subcellBoltzmannEuclid (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : RingEuclid M R L × SubcellIntEuclid M R =>
      Real.exp (
        (∑ q ∈ cellHorizEdges R,
          horizEdgeWeight R q * C.horizCoupling (subcellShiftSite R c q) *
            matReTraceBilin (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
              (subcellSiteEuclid M C c q p, subcellSiteEuclid M C c (q.1 + 1, q.2) p)) +
        (∑ q ∈ cellVertEdges R,
          vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q) *
            matReTraceBilin (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
              (subcellSiteEuclid M C c q p, subcellSiteEuclid M C c (q.1, q.2 + 1) p)))) :=
  ContDiff.exp (ContDiff.add
    (ContDiff.sum fun q _ => contDiff_subcellEdgeReTrace M C c q (q.1 + 1, q.2) _ 1)
    (ContDiff.sum fun q _ => contDiff_subcellEdgeReTrace M C c q (q.1, q.2 + 1) _ 1))

private lemma contDiff_subcellCurrentEuclid (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : RingEuclid M R L × SubcellIntEuclid M R =>
      -((1 : ℝ) / (R : ℝ)) * (
        (∑ q ∈ cellHorizEdges R,
          horizEdgeWeight R q * C.horizCoupling (subcellShiftSite R c q) *
            matReTraceBilin (F₁ (subcellShiftSite R c q))
              (subcellSiteEuclid M C c q p, subcellSiteEuclid M C c (q.1 + 1, q.2) p)) +
        (∑ q ∈ cellVertEdges R,
          vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q) *
            matReTraceBilin (F₂ (subcellShiftSite R c q))
              (subcellSiteEuclid M C c q p, subcellSiteEuclid M C c (q.1, q.2 + 1) p)))) :=
  contDiff_const.mul (ContDiff.add
    (ContDiff.sum fun q _ => contDiff_subcellEdgeReTrace M C c q (q.1 + 1, q.2) _ _)
    (ContDiff.sum fun q _ => contDiff_subcellEdgeReTrace M C c q (q.1, q.2 + 1) _ _))

private lemma contDiff_subcellContactEuclid (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : RingEuclid M R L × SubcellIntEuclid M R =>
      -((1 : ℝ) / (R : ℝ) ^ 2) * (
        (∑ q ∈ cellHorizEdges R,
          horizEdgeWeight R q * C.horizCoupling (subcellShiftSite R c q) *
            matReTraceBilin (A₁ * A₁)
              (subcellSiteEuclid M C c q p, subcellSiteEuclid M C c (q.1 + 1, q.2) p)) +
        (∑ q ∈ cellVertEdges R,
          vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q) *
            matReTraceBilin (A₂ * A₂)
              (subcellSiteEuclid M C c q p, subcellSiteEuclid M C c (q.1, q.2 + 1) p)))) :=
  contDiff_const.mul (ContDiff.add
    (ContDiff.sum fun q _ => contDiff_subcellEdgeReTrace M C c q (q.1 + 1, q.2) _ _)
    (ContDiff.sum fun q _ => contDiff_subcellEdgeReTrace M C c q (q.1, q.2 + 1) _ _))

private lemma ringSmooth_subcellExpect_of_contDiff (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (f : ({x // x ∈ ringSites R L} → M.G) → LatticeConfig M.G → ℝ)
    (G : RingEuclid M R L × SubcellIntEuclid M R → ℝ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (heq : ∀ ω_ring η, f ω_ring ((restrictSubcell C ω_ring c).extendConfig η) =
      G (ringRho M R L ω_ring, fun q i j => M.ρ (η q) i j)) :
    RingSmooth M R L (fun ω_ring => pinnedCellExpect M (restrictSubcell C ω_ring c) (f ω_ring)) := by
  let μI := M.productHaar {q // q ∈ cellInterior R}
  let φ : ({q // q ∈ cellInterior R} → M.G) → SubcellIntEuclid M R := fun η q i j => M.ρ (η q) i j
  have hφ : Continuous φ :=
    continuous_pi fun q => continuous_pi fun i => continuous_pi fun j =>
      ((continuous_apply j).comp ((continuous_apply i).comp M.ρ_continuous)).comp (continuous_apply q)
  let B : RingEuclid M R L × SubcellIntEuclid M R → ℝ := fun p =>
    Real.exp (
      (∑ q ∈ cellHorizEdges R,
        horizEdgeWeight R q * C.horizCoupling (subcellShiftSite R c q) *
          matReTraceBilin (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
            (subcellSiteEuclid M C c q p, subcellSiteEuclid M C c (q.1 + 1, q.2) p)) +
      (∑ q ∈ cellVertEdges R,
        vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q) *
          matReTraceBilin (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
            (subcellSiteEuclid M C c q p, subcellSiteEuclid M C c (q.1, q.2 + 1) p)))
  have hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B := contDiff_subcellBoltzmannEuclid M C c
  have hB_eq : ∀ ω_ring η, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η =
      B (ringRho M R L ω_ring, φ η) := fun ω_ring η => by
    unfold pinnedCellBoltzmann PCMGroupRep.interaction frobInner
    dsimp only [B, φ, matReTraceBilin]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [subcellSiteEuclid_eq, subcellSiteEuclid_eq, Matrix.mul_one]; rfl
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [subcellSiteEuclid_eq, subcellSiteEuclid_eq, Matrix.mul_one]; rfl
  let Z_euc : RingEuclid M R L → ℝ := fun U => ∫ η, B (U, φ η) ∂μI
  let N_euc : RingEuclid M R L → ℝ := fun U => ∫ η, B (U, φ η) * G (U, φ η) ∂μI
  have hZ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z_euc := contDiff_integral_of_contDiff_prod μI φ hφ B hB
  have hN_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) N_euc :=
    contDiff_integral_of_contDiff_prod μI φ hφ (fun p => B p * G p) (hB.mul hG)
  refine ⟨fun U => (Z_euc U)⁻¹ * N_euc U, ?_, ?_⟩
  · intro ω_ring
    unfold pinnedCellExpect pinnedCellZ
    dsimp only [Z_euc, N_euc]
    simp_rw [hB_eq, heq]; rfl
  · intro ω_ring
    have hZ_pos : Z_euc (ringRho M R L ω_ring) ≠ 0 := by
      have h : Z_euc (ringRho M R L ω_ring) = pinnedCellZ M (restrictSubcell C ω_ring c) := by
        unfold pinnedCellZ; dsimp only [Z_euc]; simp_rw [hB_eq]; rfl
      rw [h]; exact (pinnedCellZ_pos M _).ne'
    exact ((hZ_cd.contDiffAt.inv hZ_pos).mul hN_cd.contDiffAt)

private lemma matReTraceBilin_subcell_eq (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L) (q₁ q₂ : LatticeSite)
    (F : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (η : {q // q ∈ cellInterior R} → M.G) :
    ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η q₁))ᴴ * F *
      M.ρ ((restrictSubcell C ω_ring c).extendConfig η q₂)).trace.re =
    matReTraceBilin F
      (subcellSiteEuclid M C c q₁ (ringRho M R L ω_ring, fun r i j => M.ρ (η r) i j),
       subcellSiteEuclid M C c q₂ (ringRho M R L ω_ring, fun r i j => M.ρ (η r) i j)) := by
  unfold matReTraceBilin
  rw [subcellSiteEuclid_eq, subcellSiteEuclid_eq]

/-- `ringFieldCurrent M C F₁ F₂` is `RingSmooth`! -/
public theorem ringSmooth_ringFieldCurrent (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    RingSmooth M R L (ringFieldCurrent M C F₁ F₂) := by
  unfold ringFieldCurrent
  refine ringSmooth_mul M R L (ringSmooth_const M R L _) (ringSmooth_sum M R L Finset.univ _ fun c _ => ?_)
  exact ringSmooth_subcellExpect_of_contDiff M C c
    (fun ω_ring => pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
      (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))
    _ (contDiff_subcellCurrentEuclid M C c F₁ F₂)
    (fun ω_ring η => by
      unfold pinnedCellCurrentOfField
      have hH : ∀ q, (restrictSubcell C ω_ring c).horizCoupling q = C.horizCoupling (subcellShiftSite R c q) := fun _ => rfl
      have hV : ∀ q, (restrictSubcell C ω_ring c).vertCoupling q = C.vertCoupling (subcellShiftSite R c q) := fun _ => rfl
      simp_rw [hH, hV, matReTraceBilin_subcell_eq M C c])

/-- Every subcell Hessian `ω_ring ↦ pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂` is `RingSmooth`! -/
public theorem ringSmooth_subcellHessian (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    RingSmooth M R L (fun ω_ring => pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) := by
  have hrew : (fun ω_ring => pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) =
      fun ω_ring =>
        pinnedCellExpect M (restrictSubcell C ω_ring c) (pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂) -
        (pinnedCellExpect M (restrictSubcell C ω_ring c)
            (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω) ^ 2) -
         pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂) *
         pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) := by
    funext ω_ring
    unfold pinnedCellHessian
    dsimp only
    congr 1
    have hB_c : Continuous (pinnedCellBoltzmann M (restrictSubcell C ω_ring c)) := by
      refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => restrictSubcell C ω_ring c) id
        (fun e => continuous_const (y := (restrictSubcell C ω_ring c).horizCoupling e))
        (fun e => continuous_const (y := (restrictSubcell C ω_ring c).vertCoupling e)) ?_
      intro p; unfold PinnedCellData.extendConfig
      by_cases hp : p ∈ cellInterior R
      · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {q // q ∈ cellInterior R})
      · simp only [hp, dite_false]; exact continuous_const
    have hX_c : Continuous (fun η =>
        pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ((restrictSubcell C ω_ring c).extendConfig η)) := by
      have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
        have ht : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
          unfold Matrix.trace Matrix.diag
          exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
        exact Complex.continuous_re.comp ht
      have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
        continuous_pi fun i => continuous_pi fun j =>
          continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
      have hext : ∀ p, Continuous (fun η : {q // q ∈ cellInterior R} → M.G =>
          (restrictSubcell C ω_ring c).extendConfig η p) := fun p => by
        unfold PinnedCellData.extendConfig
        by_cases hp : p ∈ cellInterior R
        · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {q // q ∈ cellInterior R})
        · simp only [hp, dite_false]; exact continuous_const
      unfold pinnedCellCurrent
      refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
      · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
        exact htr.comp (((hct.comp (M.ρ_continuous.comp (hext p))).matrix_mul
          continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1 + 1, p.2))))
      · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
        exact htr.comp (((hct.comp (M.ρ_continuous.comp (hext p))).matrix_mul
          continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1, p.2 + 1))))
    have hcov := pinnedCellExpect_cov_eq M (restrictSubcell C ω_ring c)
      (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
      (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂) hB_c hX_c hX_c
    have hsq1 : (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω -
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) ^ 2) =
        fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω -
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) *
        (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω -
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) := funext fun _ => sq _
    have hsq2 : (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω) ^ 2) =
        fun ω => pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω *
          pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω := funext fun _ => sq _
    rw [hsq1, hsq2]; exact hcov
  rw [hrew]
  have hK : RingSmooth M R L (fun ω_ring =>
      pinnedCellExpect M (restrictSubcell C ω_ring c) (pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂)) :=
    ringSmooth_subcellExpect_of_contDiff M C c
      (fun ω_ring => pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂)
      _ (contDiff_subcellContactEuclid M C c A₁ A₂)
      (fun ω_ring η => by
        unfold pinnedCellContact
        have hH : ∀ q, (restrictSubcell C ω_ring c).horizCoupling q = C.horizCoupling (subcellShiftSite R c q) := fun _ => rfl
        have hV : ∀ q, (restrictSubcell C ω_ring c).vertCoupling q = C.vertCoupling (subcellShiftSite R c q) := fun _ => rfl
        simp_rw [hH, hV, matReTraceBilin_subcell_eq M C c])
  have hX1 : RingSmooth M R L (fun ω_ring =>
      pinnedCellExpect M (restrictSubcell C ω_ring c) (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) :=
    ringSmooth_subcellExpect_of_contDiff M C c
      (fun ω_ring => pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
      _ (contDiff_subcellCurrentEuclid M C c (fun _ => A₁) (fun _ => A₂))
      (fun ω_ring η => by
        unfold pinnedCellCurrent
        have hH : ∀ q, (restrictSubcell C ω_ring c).horizCoupling q = C.horizCoupling (subcellShiftSite R c q) := fun _ => rfl
        have hV : ∀ q, (restrictSubcell C ω_ring c).vertCoupling q = C.vertCoupling (subcellShiftSite R c q) := fun _ => rfl
        simp_rw [hH, hV, matReTraceBilin_subcell_eq M C c])
  have hX2 : RingSmooth M R L (fun ω_ring =>
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω) ^ 2)) :=
    ringSmooth_subcellExpect_of_contDiff M C c
      (fun ω_ring ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω) ^ 2)
      _ ((contDiff_subcellCurrentEuclid M C c (fun _ => A₁) (fun _ => A₂)).pow 2)
      (fun ω_ring η => by
        unfold pinnedCellCurrent
        have hH : ∀ q, (restrictSubcell C ω_ring c).horizCoupling q = C.horizCoupling (subcellShiftSite R c q) := fun _ => rfl
        have hV : ∀ q, (restrictSubcell C ω_ring c).vertCoupling q = C.vertCoupling (subcellShiftSite R c q) := fun _ => rfl
        simp_rw [hH, hV, matReTraceBilin_subcell_eq M C c])
  exact ringSmooth_sub M R L hK (ringSmooth_sub M R L hX2 (ringSmooth_mul M R L hX1 hX1))

/-- Every entry `(i, j)` of `subcellSqrtMat M C h T _ c` is `RingSmooth`! -/
public theorem ringSmooth_subcellSqrtMat
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (c : Fin L × Fin L) (i j : Fin (2 * M.dim)) :
    RingSmooth M R L (fun ω_ring => subcellSqrtMat M C h T ω_ring c i j) := by
  have hentry : ∀ a b : Fin (2 * M.dim),
      RingSmooth M R L (fun ω_ring => subcellCovMat M C h T ω_ring c a b) := fun a b => by
    unfold subcellCovMat cellHessianMat pinnedCellHessianBilin
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
    exact ringSmooth_sub M R L (ringSmooth_const M R L _)
      (ringSmooth_mul M R L (ringSmooth_const M R L _)
        (ringSmooth_sub M R L (ringSmooth_subcellHessian M C c _ _) (ringSmooth_subcellHessian M C c _ _)))
  choose g_ent hg_eq hg_cd using hentry
  have hsym_mem : ∀ U : RingEuclid M R L,
      (fun a b : Fin (2 * M.dim) => (1 / 2 : ℝ) * (g_ent a b U + g_ent b a U)) ∈
        symmMatSubspace (2 * M.dim) := fun U a b => by
    change (1 / 2 : ℝ) * (g_ent b a U + g_ent a b U) = (1 / 2 : ℝ) * (g_ent a b U + g_ent b a U)
    ring
  let g_sym : RingEuclid M R L → symmMatSubspace (2 * M.dim) := fun U =>
    ⟨fun a b => (1 / 2 : ℝ) * (g_ent a b U + g_ent b a U), hsym_mem U⟩
  have hg_sym_eq : ∀ ω_ring, symmMatToMatrix (g_sym (ringRho M R L ω_ring)) = subcellCovMat M C h T ω_ring c := fun ω_ring => by
    ext a b
    dsimp only [symmMatToMatrix, g_sym]
    simp only [Matrix.of_apply, ← hg_eq a b ω_ring, ← hg_eq b a ω_ring]
    have hsym_cov : subcellCovMat M C h T ω_ring c b a = subcellCovMat M C h T ω_ring c a b := by
      unfold subcellCovMat
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hH := congrFun (congrFun (cellHessianMat_isHermitian M (restrictSubcell C ω_ring c) T).eq a) b
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hH
      rw [hH]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
    rw [hsym_cov]; ring
  have hg_sym_cd : ∀ ω_ring, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g_sym (ringRho M R L ω_ring) := fun ω_ring => by
    have hmat : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun U => (g_sym U).1) (ringRho M R L ω_ring) := by
      rw [contDiffAt_pi]
      intro a
      rw [contDiffAt_pi]
      intro b
      exact contDiffAt_const.mul ((hg_cd a b ω_ring).add (hg_cd b a ω_ring))
    have hproj : g_sym = fun U => symmProj (2 * M.dim) (g_sym U).1 := funext fun U => (symmProj_eq_self _).symm
    rw [hproj]
    exact ((symmProj (2 * M.dim)).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp
      (ringRho M R L ω_ring) hmat
  have hMhi_ge1 : 1 ≤ subcellCovUpper M β R h := by
    unfold subcellCovUpper
    have h1 : 0 ≤ β := hβ.le
    have h2 : 0 ≤ 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ) := by positivity
    linarith
  have hM_bounds : ∀ ω_ring,
      (∀ v : Fin (2 * M.dim) → ℝ, dotProduct v v ≤ dotProduct v ((subcellCovMat M C h T ω_ring c).mulVec v)) ∧
      (∀ v : Fin (2 * M.dim) → ℝ, dotProduct v ((subcellCovMat M C h T ω_ring c).mulVec v) ≤
        subcellCovUpper M β R h * dotProduct v v) := by
    intro ω_ring
    constructor
    · intro v
      unfold subcellCovMat
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hle := cellHessianMat_le_h M hM hβ hR (restrictSubcell C ω_ring c) T hskew horth hexp hsup v
      linarith
    · intro v
      unfold subcellCovMat subcellCovUpper
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, cellHessianMat_quad_eq]
      have hlie := linCombPair_isInLieAlg M T hskew horth hexp (v ∘ finProdFinEquiv)
      have hlo := pinnedCellHessian_lower_bound M hβ.le hR (restrictSubcell C ω_ring c) _ _ hlie.1.1 hlie.2.1
      have hfrob : frobNormSq (linCombPair T (v ∘ finProdFinEquiv)).1 +
          frobNormSq (linCombPair T (v ∘ finProdFinEquiv)).2 = dotProduct v v := by
        rw [linCombPair_frobNormSq T horth]
        change (∑ k : Fin 2 × Fin M.dim, (v (finProdFinEquiv k)) ^ 2) = dotProduct v v
        rw [Equiv.sum_comp finProdFinEquiv (fun l => (v l) ^ 2)]
        unfold dotProduct; exact Finset.sum_congr rfl fun l _ => sq _
      rw [hfrob] at hlo; linarith
  refine ⟨fun U => spdSqrt (g_sym U) i j, ?_, ?_⟩
  · intro ω_ring
    unfold subcellSqrtMat
    have hsp := spdSqrt_eq_symmPosDefSqrt (subcellCovUpper M β R h) hMhi_ge1 (g_sym (ringRho M R L ω_ring))
      (by rw [hg_sym_eq]; exact (hM_bounds ω_ring).1)
      (by rw [hg_sym_eq]; exact (hM_bounds ω_ring).2)
    rw [hg_sym_eq] at hsp
    exact congrFun (congrFun hsp.symm i) j
  · intro ω_ring
    have hpd : ∀ v : Fin (2 * M.dim) → ℝ, v ≠ 0 →
        0 < dotProduct v ((symmMatToMatrix (g_sym (ringRho M R L ω_ring))).mulVec v) := fun v hv => by
      rw [hg_sym_eq]
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv
      have hvv : 0 < dotProduct v v :=
        Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr hk₀⟩
      linarith [(hM_bounds ω_ring).1 v]
    have hcomp := (contDiffAt_spdSqrt (g_sym (ringRho M R L ω_ring)) hpd).comp (ringRho M R L ω_ring) (hg_sym_cd ω_ring)
    let evalIJ : RealMatSpace (2 * M.dim) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * M.dim) => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * M.dim) => Fin (2 * M.dim) → ℝ) i)
    exact (evalIJ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp
      (ringRho M R L ω_ring) hcomp

/-! ### 4. 1D Gaussian Monomial IBP, `JointSmoothPoly`, & FULL Concrete `ScoreDerivAlgebra` -/

/-- Every monomial `x ↦ x ^ d` is integrable under `gaussianReal 0 1`. -/
public lemma gaussianReal_pow_integrable (d : ℕ) :
    Integrable (fun x : ℝ => x ^ d) (gaussianReal 0 1) := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hmem : MemLp (id : ℝ → ℝ) (d : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal (d : ℝ≥0)
    have hp : ((d : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
    have htop : ((d : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hint := hmem.integrable_norm_rpow hp htop
    have hrew : (fun x : ℝ => ‖x‖ ^ ((d : ℝ≥0) : ℝ≥0∞).toReal) = fun x : ℝ => |x ^ d| := by
      funext x; rw [Real.norm_eq_abs]; simp [abs_pow]
    have habs : Integrable (fun x : ℝ => |x ^ d|) (gaussianReal 0 1) := by
      simpa [id, hrew] using hint
    exact habs.mono' (continuous_pow d).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs])

/-- Exact 1D standard Gaussian monomial IBP:
`∫ x, (d : ℝ) * x ^ (d - 1) ∂(gaussianReal 0 1) = ∫ x, x ^ (d + 1) ∂(gaussianReal 0 1)`. -/
public lemma gaussianReal_pow_ibp (d : ℕ) :
    (∫ x : ℝ, (d : ℝ) * x ^ (d - 1) ∂(gaussianReal 0 1)) =
      ∫ x : ℝ, x ^ (d + 1) ∂(gaussianReal 0 1) := by
  have htail_pos : Filter.Tendsto (fun R : ℝ => R ^ d * gaussianPDFReal 0 1 R) Filter.atTop (nhds 0) := by
    have hlo : (fun R : ℝ => R ^ d) =o[Filter.atTop] Real.exp := Real.isLittleO_pow_exp_atTop
    have ht0 : Filter.Tendsto (fun R : ℝ => R ^ d / Real.exp R) Filter.atTop (nhds 0) :=
      hlo.tendsto_div_nhds_zero
    have htmul : Filter.Tendsto (fun R : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1) * (R ^ d / Real.exp R))
        Filter.atTop (nhds 0) := by
      simpa using ht0.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1)
    refine squeeze_zero_norm' ?_ htmul
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) d),
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 R)]
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have hexp_le : Real.exp (-R ^ 2 / 2) ≤ Real.exp 1 * (Real.exp R)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (R - 1)]
    have hdiv : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1 * (R ^ d / Real.exp R) =
        R ^ d * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp 1 * (Real.exp R)⁻¹)) := by
      rw [div_eq_mul_inv]; ring
    rw [hdiv]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (pow_nonneg (by linarith) d)
  have htail_neg : Filter.Tendsto (fun R : ℝ => (-R) ^ d * gaussianPDFReal 0 1 (-R)) Filter.atTop (nhds 0) := by
    have hpdf_even : ∀ R : ℝ, gaussianPDFReal 0 1 (-R) = gaussianPDFReal 0 1 R := fun R => by
      unfold gaussianPDFReal; simp
    have hrew : (fun R : ℝ => (-R) ^ d * gaussianPDFReal 0 1 (-R)) =
        fun R : ℝ => (-1 : ℝ) ^ d * (R ^ d * gaussianPDFReal 0 1 R) := by
      funext R; rw [hpdf_even, neg_eq_neg_one_mul, mul_pow]; ring
    rw [hrew]
    simpa using htail_pos.const_mul ((-1 : ℝ) ^ d)
  have hibp := gaussianReal_std_ibp (fun x => x ^ d) (fun x => (d : ℝ) * x ^ (d - 1))
    (fun x => by simpa using hasDerivAt_pow d x)
    (continuous_const.mul (continuous_pow (d - 1)))
    ((gaussianReal_pow_integrable (d - 1)).const_mul (d : ℝ))
    (by
      have h : (fun x : ℝ => x * x ^ d) = fun x => x ^ (d + 1) := funext fun x => by ring
      rw [h]; exact gaussianReal_pow_integrable (d + 1))
    htail_pos htail_neg
  have hR : (fun x : ℝ => x * x ^ d) = fun x => x ^ (d + 1) := funext fun x => by ring
  rwa [hR] at hibp

/-- Joint polynomial observables on `({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)`
whose coefficients are `RingSmooth M R L`. -/
def JointSmoothPoly (M : PCMGroupRep) (R L : ℕ)
    (F : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ) : Prop :=
  ∃ (N : ℕ) (coeff : Fin N → ({x // x ∈ ringSites R L} → M.G) → ℝ)
    (deg : Fin N → CellNoiseIdx M L → ℕ),
    (∀ k, RingSmooth M R L (coeff k)) ∧
    (∀ p, F p = ∑ k : Fin N, coeff k p.1 * ∏ idx : CellNoiseIdx M L, (p.2 idx) ^ (deg k idx))

/-- Canonical joint directional derivative `D_u F` on `({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)`. -/
noncomputable def jointDeriv (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (dSu_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (F : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) : ℝ :=
  deriv (fun t : ℝ => F (ringRotFlow M u hu t p.1, p.2)) 0 +
  ∑ idx : CellNoiseIdx M L,
    ((∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T u_anc idx idx' * p.2 idx') +
      (L : ℝ)⁻¹ * (subcellSqrtMat M C h T p.1 idx.1).mulVec
        ((dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) *
      deriv (fun s : ℝ => F (p.1, Function.update p.2 idx s)) (p.2 idx)

public lemma jointSmoothPoly_const (M : PCMGroupRep) (R L : ℕ) (c : ℝ) :
    JointSmoothPoly M R L (fun _ => c) :=
  ⟨1, fun _ _ => c, fun _ _ => 0, fun _ => ringSmooth_const M R L c, fun _ => by simp⟩

public lemma jointSmoothPoly_of_ringSmooth (M : PCMGroupRep) (R L : ℕ)
    {f : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f) :
    JointSmoothPoly M R L (fun p => f p.1) :=
  ⟨1, fun _ => f, fun _ _ => 0, fun _ => hf, fun _ => by simp⟩

public lemma jointSmoothPoly_noiseCoord (M : PCMGroupRep) (R L : ℕ) (idx : CellNoiseIdx M L) :
    JointSmoothPoly M R L (fun p => p.2 idx) := by
  refine ⟨1, fun _ _ => 1, fun _ j => if j = idx then 1 else 0,
    fun _ => ringSmooth_const M R L 1, fun p => ?_⟩
  simp [Finset.prod_ite_eq']

public lemma jointSmoothPoly_add (M : PCMGroupRep) (R L : ℕ)
    {F G : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ}
    (hF : JointSmoothPoly M R L F) (hG : JointSmoothPoly M R L G) :
    JointSmoothPoly M R L (fun p => F p + G p) := by
  rcases hF with ⟨N₁, c₁, d₁, hc₁, hF_eq⟩
  rcases hG with ⟨N₂, c₂, d₂, hc₂, hG_eq⟩
  refine ⟨N₁ + N₂,
    Fin.addCases c₁ c₂,
    Fin.addCases d₁ d₂,
    fun k => Fin.addCases (motive := fun k => RingSmooth M R L (Fin.addCases c₁ c₂ k))
      (fun i => by simpa [Fin.addCases_left] using hc₁ i)
      (fun j => by simpa [Fin.addCases_right] using hc₂ j) k,
    fun p => ?_⟩
  dsimp only
  rw [hF_eq p, hG_eq p, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => by simp [Fin.addCases_left]
  · refine Finset.sum_congr rfl fun k _ => by simp [Fin.addCases_right]

public lemma jointSmoothPoly_mul (M : PCMGroupRep) (R L : ℕ)
    {F G : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ}
    (hF : JointSmoothPoly M R L F) (hG : JointSmoothPoly M R L G) :
    JointSmoothPoly M R L (fun p => F p * G p) := by
  rcases hF with ⟨N₁, c₁, d₁, hc₁, hF_eq⟩
  rcases hG with ⟨N₂, c₂, d₂, hc₂, hG_eq⟩
  let e : Fin N₁ × Fin N₂ ≃ Fin (N₁ * N₂) := finProdFinEquiv
  refine ⟨N₁ * N₂,
    fun k ω => c₁ (e.symm k).1 ω * c₂ (e.symm k).2 ω,
    fun k idx => d₁ (e.symm k).1 idx + d₂ (e.symm k).2 idx,
    fun k => ringSmooth_mul M R L (hc₁ _) (hc₂ _),
    fun p => ?_⟩
  dsimp only
  rw [hF_eq p, hG_eq p, Finset.sum_mul_sum, ← e.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [Equiv.symm_apply_apply]
  have hprod : (∏ idx : CellNoiseIdx M L, p.2 idx ^ (d₁ k₁ idx + d₂ k₂ idx)) =
      (∏ idx : CellNoiseIdx M L, p.2 idx ^ d₁ k₁ idx) *
      (∏ idx : CellNoiseIdx M L, p.2 idx ^ d₂ k₂ idx) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun idx _ => pow_add _ _ _
  rw [hprod]; ring

public lemma jointSmoothPoly_sub (M : PCMGroupRep) (R L : ℕ)
    {F G : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ}
    (hF : JointSmoothPoly M R L F) (hG : JointSmoothPoly M R L G) :
    JointSmoothPoly M R L (fun p => F p - G p) := by
  have h : (fun p => F p - G p) = fun p => F p + (-1 : ℝ) * G p := funext fun _ => by ring
  rw [h]
  exact jointSmoothPoly_add M R L hF (jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L (-1)) hG)

public lemma jointSmoothPoly_sum {ι : Type*} (M : PCMGroupRep) (R L : ℕ)
    (s : Finset ι) (F : ι → (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ)
    (hF : ∀ i ∈ s, JointSmoothPoly M R L (F i)) :
    JointSmoothPoly M R L (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jointSmoothPoly_const M R L 0
  | insert a s ha ih =>
    have h1 : (fun p => ∑ i ∈ insert a s, F i p) = fun p => F a p + ∑ i ∈ s, F i p := by
      funext p; exact Finset.sum_insert ha
    rw [h1]
    exact jointSmoothPoly_add M R L (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- `jointCurrentOfField M C h T F₁ F₂ F_anc` is a `JointSmoothPoly`! -/
public theorem jointSmoothPoly_jointCurrentOfField
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) :
    JointSmoothPoly M R L (jointCurrentOfField M C h T F₁ F₂ F_anc) := by
  unfold jointCurrentOfField
  refine jointSmoothPoly_add M R L
    (jointSmoothPoly_of_ringSmooth M R L (ringSmooth_ringFieldCurrent M C F₁ F₂))
    (jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _)
      (jointSmoothPoly_sum M R L Finset.univ _ fun idx _ => ?_))
  refine jointSmoothPoly_mul M R L ?_ (jointSmoothPoly_noiseCoord M R L idx)
  refine jointSmoothPoly_of_ringSmooth M R L
    (f := fun ω_ring => (subcellSqrtMat M C h T ω_ring idx.1).mulVec
      ((F_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) ?_
  unfold Matrix.mulVec dotProduct
  exact ringSmooth_sum M R L Finset.univ _ fun k _ =>
    ringSmooth_mul M R L (ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup idx.1 _ k)
      (ringSmooth_const M R L _)

/-- Exact ring-slice and noise-slice derivatives of any `JointSmoothPoly`. -/
private lemma jointSmoothPoly_ring_and_noise_derivs (M : PCMGroupRep) {R L : ℕ}
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    {F : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ}
    (hF : JointSmoothPoly M R L F) :
    (∀ (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) (t : ℝ),
      HasDerivAt (fun s => F (ringRotFlow M u hu s p.1, p.2))
        (deriv (fun s => F (ringRotFlow M u hu s (ringRotFlow M u hu t p.1), p.2)) 0) t) ∧
    (∀ (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) (idx : CellNoiseIdx M L),
      DifferentiableAt ℝ (fun s => F (p.1, Function.update p.2 idx s)) (p.2 idx)) ∧
    JointSmoothPoly M R L (fun p => deriv (fun t => F (ringRotFlow M u hu t p.1, p.2)) 0) ∧
    (∀ idx, JointSmoothPoly M R L (fun p => deriv (fun s => F (p.1, Function.update p.2 idx s)) (p.2 idx))) := by
  rcases hF with ⟨N, c, d, hc, hFeq⟩
  let dF_ring : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun p =>
    ∑ k : Fin N, ringDeriv M u hu (c k) p.1 * ∏ idx : CellNoiseIdx M L, (p.2 idx) ^ (d k idx)
  have hring_has : ∀ (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) (t : ℝ),
      HasDerivAt (fun s => F (ringRotFlow M u hu s p.1, p.2))
        (dF_ring (ringRotFlow M u hu t p.1, p.2)) t := fun p t => by
    have hfun : (fun s => F (ringRotFlow M u hu s p.1, p.2)) =
        fun s => ∑ k : Fin N, c k (ringRotFlow M u hu s p.1) *
          ∏ idx : CellNoiseIdx M L, (p.2 idx) ^ (d k idx) := funext fun s => hFeq _
    rw [hfun]
    exact HasDerivAt.fun_sum fun k _ =>
      (ringSmooth_hasDerivAt_ringRot M u hu (hc k) p.1 t).mul_const _
  have hring_eq : (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
      deriv (fun t => F (ringRotFlow M u hu t p.1, p.2)) 0) = dF_ring := by
    funext p
    have h0 := hring_has p 0
    rw [ringRotFlow_zero] at h0
    exact h0.deriv
  let dF_noise : CellNoiseIdx M L → (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ :=
    fun idx p =>
      ∑ k : Fin N, c k p.1 * ((d k idx : ℝ) * (p.2 idx) ^ (d k idx - 1) *
        ∏ j ∈ Finset.univ.erase idx, (p.2 j) ^ (d k j))
  have hnoise_has : ∀ (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ))
      (idx : CellNoiseIdx M L) (s₀ : ℝ),
      HasDerivAt (fun s => F (p.1, Function.update p.2 idx s))
        (dF_noise idx (p.1, Function.update p.2 idx s₀)) s₀ := fun p idx s₀ => by
    have hfun : (fun s => F (p.1, Function.update p.2 idx s)) =
        fun s => ∑ k : Fin N, c k p.1 * (s ^ (d k idx) * ∏ j ∈ Finset.univ.erase idx, (p.2 j) ^ (d k j)) := by
      funext s; rw [hFeq]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hval : dF_noise idx (p.1, Function.update p.2 idx s₀) =
        ∑ k : Fin N, c k p.1 * (((d k idx : ℝ) * s₀ ^ (d k idx - 1)) *
          ∏ j ∈ Finset.univ.erase idx, (p.2 j) ^ (d k j)) := by
      dsimp only [dF_noise]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.update_self]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfun, hval]
    refine HasDerivAt.fun_sum fun k _ => ?_
    exact ((hasDerivAt_pow (d k idx) s₀).mul_const _).const_mul _
  have hnoise_eq : ∀ idx,
      (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        deriv (fun s => F (p.1, Function.update p.2 idx s)) (p.2 idx)) = dF_noise idx := by
    intro idx; funext p
    have h0 := hnoise_has p idx (p.2 idx)
    rw [Function.update_eq_self] at h0
    exact h0.deriv
  refine ⟨fun p t => by
      have h1 := congrFun hring_eq (ringRotFlow M u hu t p.1, p.2)
      dsimp only at h1
      rw [h1]; exact hring_has p t,
    fun p idx => (hnoise_has p idx (p.2 idx)).differentiableAt, ?_, ?_⟩
  · rw [hring_eq]
    exact ⟨N, fun k => ringDeriv M u hu (c k), d, fun k => ringSmooth_ringDeriv M u hu (hc k), fun _ => rfl⟩
  · intro idx
    rw [hnoise_eq idx]
    refine ⟨N, fun k ω => (d k idx : ℝ) * c k ω,
      fun k j => if j = idx then d k idx - 1 else d k j,
      fun k => ringSmooth_mul M R L (ringSmooth_const M R L _) (hc k), fun p => ?_⟩
    dsimp only [dF_noise]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), ite_eq_left rfl]
    have hprod : (∏ j ∈ Finset.univ.erase idx, p.2 j ^ (if j = idx then d k idx - 1 else d k j)) =
        ∏ j ∈ Finset.univ.erase idx, p.2 j ^ d k j :=
      Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [hprod]; ring

/-- `JointSmoothPoly` is closed under `jointDeriv`! -/
public theorem jointSmoothPoly_jointDeriv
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
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (dSu_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    {F : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ}
    (hF : JointSmoothPoly M R L F) :
    JointSmoothPoly M R L (jointDeriv M C h T u hu u_anc dSu_anc F) := by
  have hd := jointSmoothPoly_ring_and_noise_derivs M u hu hF
  unfold jointDeriv
  refine jointSmoothPoly_add M R L hd.2.2.1 (jointSmoothPoly_sum M R L Finset.univ _ fun idx _ => ?_)
  refine jointSmoothPoly_mul M R L (jointSmoothPoly_add M R L ?_ ?_) (hd.2.2.2 idx)
  · exact jointSmoothPoly_sum M R L Finset.univ _ fun idx' _ =>
      jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _) (jointSmoothPoly_noiseCoord M R L idx')
  · refine jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _)
      (jointSmoothPoly_of_ringSmooth M R L
        (f := fun ω_ring => (subcellSqrtMat M C h T ω_ring idx.1).mulVec
          ((dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) ?_)
    unfold Matrix.mulVec dotProduct
    exact ringSmooth_sum M R L Finset.univ _ fun k _ =>
      ringSmooth_mul M R L (ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup idx.1 _ k)
        (ringSmooth_const M R L _)

/-- Every `JointSmoothPoly` is integrable on `jointCellMeasure M C`! -/
public theorem jointSmoothPoly_integrable
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    {F : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ}
    (hF : JointSmoothPoly M R L F) :
    Integrable F (jointCellMeasure M C) := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  rcases hF with ⟨N, c, d, hc, hFeq⟩
  have hfun : F = fun p => ∑ k : Fin N, c k p.1 * ∏ idx : CellNoiseIdx M L, (p.2 idx) ^ (d k idx) :=
    funext hFeq
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun k _ => ?_
  have hc_int : Integrable (c k) (ringProbMeasure M C) :=
    (ringSmooth_continuous M R L (hc k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn_int : Integrable (fun n : CellNoiseIdx M L → ℝ => ∏ idx : CellNoiseIdx M L, (n idx) ^ (d k idx))
      (cellGaussianMeasure M L) :=
    Integrable.fintype_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1)
      (fun idx => gaussianReal_pow_integrable (d k idx))
  exact hc_int.mul_prod hn_int

/-- Every `JointSmoothPoly` automatically belongs to `MemLp · 2 (jointCellMeasure M C)`! -/
public theorem jointSmoothPoly_memLp_two
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    {F : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ}
    (hF : JointSmoothPoly M R L F) :
    MemLp F 2 (jointCellMeasure M C) := by
  have hF_int := jointSmoothPoly_integrable M hR hL C hF
  have hF2_int := jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_mul M R L hF hF)
  rw [memLp_two_iff_integrable_sq hF_int.aestronglyMeasurable]
  simpa [sq] using hF2_int

private lemma cellGaussian_monomial_ibp_const (M : PCMGroupRep) (L : ℕ)
    (deg : CellNoiseIdx M L → ℕ) (i : CellNoiseIdx M L) :
    (∫ n, ((deg i : ℝ) * (n i) ^ (deg i - 1) * ∏ j ∈ Finset.univ.erase i, (n j) ^ (deg j))
        ∂(cellGaussianMeasure M L)) =
      ∫ n, n i * (∏ j : CellNoiseIdx M L, (n j) ^ (deg j)) ∂(cellGaussianMeasure M L) := by
  let gL : CellNoiseIdx M L → ℝ → ℝ := fun l x =>
    if l = i then (deg i : ℝ) * x ^ (deg i - 1) else x ^ (deg l)
  let gR : CellNoiseIdx M L → ℝ → ℝ := fun l x =>
    if l = i then x ^ (deg i + 1) else x ^ (deg l)
  have hL : (fun n : CellNoiseIdx M L → ℝ =>
      (deg i : ℝ) * (n i) ^ (deg i - 1) * ∏ j ∈ Finset.univ.erase i, (n j) ^ (deg j)) =
      fun n => ∏ l : CellNoiseIdx M L, gL l (n l) := by
    funext n
    rw [← Finset.mul_prod_erase Finset.univ (fun l => gL l (n l)) (Finset.mem_univ i)]
    dsimp only [gL]; rw [ite_eq_left rfl]
    congr 1; exact Finset.prod_congr rfl fun l hl => by rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
  have hR : (fun n : CellNoiseIdx M L → ℝ => n i * ∏ j : CellNoiseIdx M L, (n j) ^ (deg j)) =
      fun n => ∏ l : CellNoiseIdx M L, gR l (n l) := by
    funext n
    rw [← Finset.mul_prod_erase Finset.univ (fun l => n l ^ deg l) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun l => gR l (n l)) (Finset.mem_univ i)]
    dsimp only [gR]; rw [ite_eq_left rfl]
    have hp : (∏ l ∈ Finset.univ.erase i, if l = i then n l ^ (deg i + 1) else n l ^ deg l) =
        ∏ l ∈ Finset.univ.erase i, n l ^ deg l :=
      Finset.prod_congr rfl fun l hl => by rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
    rw [hp]; ring
  rw [hL, hR]
  unfold cellGaussianMeasure
  rw [integral_fintype_prod_eq_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1) (f := gL),
    integral_fintype_prod_eq_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1) (f := gR)]
  refine Finset.prod_congr rfl fun l _ => ?_
  dsimp only [gL, gR]
  by_cases hli : l = i
  · subst hli; simp only [↓reduceIte]; exact gaussianReal_pow_ibp (deg l)
  · simp only [hli, ↓reduceIte]

private lemma cellGaussian_monomial_ibp_other (M : PCMGroupRep) (L : ℕ)
    (deg : CellNoiseIdx M L → ℕ) (i j : CellNoiseIdx M L) (hij : i ≠ j) :
    (∫ n, n j * ((deg i : ℝ) * (n i) ^ (deg i - 1) * ∏ l ∈ Finset.univ.erase i, (n l) ^ (deg l))
        ∂(cellGaussianMeasure M L)) =
      ∫ n, n i * n j * (∏ l : CellNoiseIdx M L, (n l) ^ (deg l)) ∂(cellGaussianMeasure M L) := by
  have hji : j ≠ i := Ne.symm hij
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  let gL : CellNoiseIdx M L → ℝ → ℝ := fun l x =>
    if l = i then (deg i : ℝ) * x ^ (deg i - 1)
    else if l = j then x ^ (deg j + 1) else x ^ (deg l)
  let gR : CellNoiseIdx M L → ℝ → ℝ := fun l x =>
    if l = i then x ^ (deg i + 1)
    else if l = j then x ^ (deg j + 1) else x ^ (deg l)
  have hL : (fun n : CellNoiseIdx M L → ℝ =>
      n j * ((deg i : ℝ) * (n i) ^ (deg i - 1) * ∏ l ∈ Finset.univ.erase i, (n l) ^ (deg l))) =
      fun n => ∏ l : CellNoiseIdx M L, gL l (n l) := by
    funext n
    rw [← Finset.mul_prod_erase Finset.univ (fun l => gL l (n l)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => gL l (n l)) hj_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => n l ^ deg l) hj_mem]
    dsimp only [gL]; rw [ite_eq_left rfl, ite_eq_right hji, ite_eq_left rfl]
    have hp : (∏ l ∈ (Finset.univ.erase i).erase j,
          if l = i then (deg i : ℝ) * n l ^ (deg i - 1)
          else if l = j then n l ^ (deg j + 1) else n l ^ deg l) =
        ∏ l ∈ (Finset.univ.erase i).erase j, n l ^ deg l :=
      Finset.prod_congr rfl fun l hl => by
        rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)),
          ite_eq_right (Finset.ne_of_mem_erase hl)]
    rw [hp]; ring
  have hR : (fun n : CellNoiseIdx M L → ℝ =>
      n i * n j * ∏ l : CellNoiseIdx M L, (n l) ^ (deg l)) =
      fun n => ∏ l : CellNoiseIdx M L, gR l (n l) := by
    funext n
    rw [← Finset.mul_prod_erase Finset.univ (fun l => n l ^ deg l) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun l => gR l (n l)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => gR l (n l)) hj_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => n l ^ deg l) hj_mem]
    dsimp only [gR]; rw [ite_eq_left rfl, ite_eq_right hji, ite_eq_left rfl]
    have hp : (∏ l ∈ (Finset.univ.erase i).erase j,
          if l = i then n l ^ (deg i + 1)
          else if l = j then n l ^ (deg j + 1) else n l ^ deg l) =
        ∏ l ∈ (Finset.univ.erase i).erase j, n l ^ deg l :=
      Finset.prod_congr rfl fun l hl => by
        rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)),
          ite_eq_right (Finset.ne_of_mem_erase hl)]
    rw [hp]; ring
  rw [hL, hR]
  unfold cellGaussianMeasure
  rw [integral_fintype_prod_eq_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1) (f := gL),
    integral_fintype_prod_eq_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1) (f := gR)]
  refine Finset.prod_congr rfl fun l _ => ?_
  dsimp only [gL, gR]
  by_cases hli : l = i
  · subst hli; simp only [↓reduceIte]; exact gaussianReal_pow_ibp (deg l)
  · simp only [hli, ↓reduceIte]

/-- A concrete boundary-vanishing rotation direction `(u, u_anc, dSu_anc)` on `R * L`. -/
structure ConcreteRotDir (M : PCMGroupRep) (R L : ℕ) where
  u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ
  hu : ∀ x, IsInLieAlg M (u x)
  hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0
  u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ
  hu_anc_skew : ∀ c, (u_anc c)ᴴ = -u_anc c
  dSu_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ

/-- **FULL Concrete `ScoreDerivAlgebra` on `jointCellMeasure M C`** for ANY family of boundary-vanishing
rotation directions `dir : Dir → ConcreteRotDir M R L` — ALL 12 fields proved directly in Lean,
including `ibp` via `ConcreteScoreAlgebra29.joint_ibp_eq_score` and `gaussianReal_pow_ibp`! -/
public noncomputable def concreteScoreDerivAlgebra
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    {Dir : Type*} (dir : Dir → ConcreteRotDir M R L)
    [IsProbabilityMeasure (jointCellMeasure M C)] :
    ScoreDerivAlgebra
      (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ))
      (jointCellMeasure M C) Dir where
  Smooth := JointSmoothPoly M R L
  Z := fun d =>
    jointCurrentOfField M C h T
      (discreteGradField (R * L) (dir d).u).1
      (discreteGradField (R * L) (dir d).u).2
      (dir d).dSu_anc
  D := fun d => jointDeriv M C h T (dir d).u (dir d).hu (dir d).u_anc (dir d).dSu_anc
  smooth_const := jointSmoothPoly_const M R L
  smooth_Z := fun d =>
    jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup _ _ _
  smooth_add := fun hF hG => jointSmoothPoly_add M R L hF hG
  smooth_sub := fun hF hG => jointSmoothPoly_sub M R L hF hG
  smooth_mul := fun hF hG => jointSmoothPoly_mul M R L hF hG
  smooth_D := fun d {_} hF =>
    jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup
      (dir d).u (dir d).hu (dir d).u_anc (dir d).dSu_anc hF
  smooth_integrable := fun hF => jointSmoothPoly_integrable M hR hL C hF
  D_const := fun d c p => by
    unfold jointDeriv
    simp [deriv_const]
  D_add := fun d {F G} hF hG p => by
    have hdF := jointSmoothPoly_ring_and_noise_derivs M (dir d).u (dir d).hu hF
    have hdG := jointSmoothPoly_ring_and_noise_derivs M (dir d).u (dir d).hu hG
    unfold jointDeriv
    have hr : deriv (fun t => F (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2) +
        G (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0 =
        deriv (fun t => F (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0 +
        deriv (fun t => G (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0 :=
      deriv_add (hdF.1 p 0).differentiableAt (hdG.1 p 0).differentiableAt
    have hn : ∀ idx, deriv (fun s => F (p.1, Function.update p.2 idx s) +
        G (p.1, Function.update p.2 idx s)) (p.2 idx) =
        deriv (fun s => F (p.1, Function.update p.2 idx s)) (p.2 idx) +
        deriv (fun s => G (p.1, Function.update p.2 idx s)) (p.2 idx) := fun idx =>
      deriv_add (hdF.2.1 p idx) (hdG.2.1 p idx)
    rw [hr]
    simp_rw [hn, mul_add, Finset.sum_add_distrib]; ring
  D_sub := fun d {F G} hF hG p => by
    have hdF := jointSmoothPoly_ring_and_noise_derivs M (dir d).u (dir d).hu hF
    have hdG := jointSmoothPoly_ring_and_noise_derivs M (dir d).u (dir d).hu hG
    unfold jointDeriv
    have hr : deriv (fun t => F (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2) -
        G (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0 =
        deriv (fun t => F (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0 -
        deriv (fun t => G (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0 :=
      deriv_sub (hdF.1 p 0).differentiableAt (hdG.1 p 0).differentiableAt
    have hn : ∀ idx, deriv (fun s => F (p.1, Function.update p.2 idx s) -
        G (p.1, Function.update p.2 idx s)) (p.2 idx) =
        deriv (fun s => F (p.1, Function.update p.2 idx s)) (p.2 idx) -
        deriv (fun s => G (p.1, Function.update p.2 idx s)) (p.2 idx) := fun idx =>
      deriv_sub (hdF.2.1 p idx) (hdG.2.1 p idx)
    rw [hr]
    simp_rw [hn, mul_sub, Finset.sum_sub_distrib]; ring
  D_mul := fun d {F G} hF hG p => by
    have hdF := jointSmoothPoly_ring_and_noise_derivs M (dir d).u (dir d).hu hF
    have hdG := jointSmoothPoly_ring_and_noise_derivs M (dir d).u (dir d).hu hG
    unfold jointDeriv
    have hr : deriv (fun t => F (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2) *
        G (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0 =
        deriv (fun t => F (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0 * G p +
        F p * deriv (fun t => G (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0 := by
      have h := deriv_fun_mul (hdF.1 p 0).differentiableAt (hdG.1 p 0).differentiableAt
      simpa [ringRotFlow_zero] using h
    have hn : ∀ idx, deriv (fun s => F (p.1, Function.update p.2 idx s) *
        G (p.1, Function.update p.2 idx s)) (p.2 idx) =
        deriv (fun s => F (p.1, Function.update p.2 idx s)) (p.2 idx) * G p +
        F p * deriv (fun s => G (p.1, Function.update p.2 idx s)) (p.2 idx) := fun idx => by
      have h := deriv_fun_mul (hdF.2.1 p idx) (hdG.2.1 p idx)
      simpa [Function.update_eq_self] using h
    rw [hr]
    simp_rw [hn]
    have hsum : (∑ idx : CellNoiseIdx M L,
        ((∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T (dir d).u_anc idx idx' * p.2 idx') +
          (L : ℝ)⁻¹ * (subcellSqrtMat M C h T p.1 idx.1).mulVec
            (((dir d).dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) *
          (deriv (fun s => F (p.1, Function.update p.2 idx s)) (p.2 idx) * G p +
           F p * deriv (fun s => G (p.1, Function.update p.2 idx s)) (p.2 idx))) =
        (∑ idx : CellNoiseIdx M L,
          ((∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T (dir d).u_anc idx idx' * p.2 idx') +
            (L : ℝ)⁻¹ * (subcellSqrtMat M C h T p.1 idx.1).mulVec
              (((dir d).dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) *
            deriv (fun s => F (p.1, Function.update p.2 idx s)) (p.2 idx)) * G p +
        F p * (∑ idx : CellNoiseIdx M L,
          ((∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T (dir d).u_anc idx idx' * p.2 idx') +
            (L : ℝ)⁻¹ * (subcellSqrtMat M C h T p.1 idx.1).mulVec
              (((dir d).dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) *
            deriv (fun s => G (p.1, Function.update p.2 idx s)) (p.2 idx)) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun idx _ => by ring
    rw [hsum]; ring
  ibp := fun d {F} hF => by
    have hd := jointSmoothPoly_ring_and_noise_derivs M (dir d).u (dir d).hu hF
    let dF_ring : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ :=
      fun p => deriv (fun t => F (ringRotFlow M (dir d).u (dir d).hu t p.1, p.2)) 0
    let dF_noise : CellNoiseIdx M L → (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ :=
      fun idx p => deriv (fun s => F (p.1, Function.update p.2 idx s)) (p.2 idx)
    have hslice_smooth : ∀ {G : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ},
        JointSmoothPoly M R L G → ∀ n, RingSmooth M R L (fun ω => G (ω, n)) := by
      intro G hG n
      rcases hG with ⟨N, c, deg, hc, hGeq⟩
      have hfun : (fun ω => G (ω, n)) = fun ω => ∑ k : Fin N, c k ω * ∏ idx, (n idx) ^ (deg k idx) :=
        funext fun ω => hGeq (ω, n)
      rw [hfun]
      exact ringSmooth_sum M R L Finset.univ _ fun k _ =>
        ringSmooth_mul M R L (hc k) (ringSmooth_const M R L _)
    have hslice_int : ∀ {G : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ},
        JointSmoothPoly M R L G → ∀ ω, Integrable (fun n => G (ω, n)) (cellGaussianMeasure M L) := by
      intro G hG ω
      rcases hG with ⟨N, c, deg, _, hGeq⟩
      have hfun : (fun n => G (ω, n)) = fun n => ∑ k : Fin N, c k ω * ∏ idx, (n idx) ^ (deg k idx) :=
        funext fun n => hGeq (ω, n)
      rw [hfun]
      exact integrable_finsetSum Finset.univ fun k _ =>
        (Integrable.fintype_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1)
          (fun idx => gaussianReal_pow_integrable (deg k idx))).const_mul (c k ω)
    rcases hF with ⟨N, c, deg, hc, hFeq⟩
    have hdFn_eq : ∀ ω idx n,
        dF_noise idx (ω, n) =
          ∑ k : Fin N, c k ω * ((deg k idx : ℝ) * (n idx) ^ (deg k idx - 1) *
            ∏ j ∈ Finset.univ.erase idx, (n j) ^ (deg k j)) := by
      intro ω idx n
      have hfun : (fun s => F (ω, Function.update n idx s)) =
          fun s => ∑ k : Fin N, c k ω * (s ^ (deg k idx) * ∏ j ∈ Finset.univ.erase idx, (n j) ^ (deg k j)) := by
        funext s; rw [hFeq]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
        congr 1; exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hhas : HasDerivAt (fun s => F (ω, Function.update n idx s))
          (∑ k : Fin N, c k ω * (((deg k idx : ℝ) * (n idx) ^ (deg k idx - 1)) *
            ∏ j ∈ Finset.univ.erase idx, (n j) ^ (deg k j))) (n idx) := by
        rw [hfun]
        exact HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow (deg k idx) (n idx)).mul_const _).const_mul _
      exact hhas.deriv
    have hibp_const : ∀ ω i,
        ∫ n, dF_noise i (ω, n) ∂(cellGaussianMeasure M L) =
          ∫ n, n i * F (ω, n) ∂(cellGaussianMeasure M L) := by
      intro ω i
      have hL : (fun n => dF_noise i (ω, n)) = fun n =>
          ∑ k : Fin N, c k ω * ((deg k i : ℝ) * (n i) ^ (deg k i - 1) *
            ∏ l ∈ Finset.univ.erase i, (n l) ^ (deg k l)) := funext fun n => hdFn_eq ω i n
      have hR : (fun n => n i * F (ω, n)) = fun n =>
          ∑ k : Fin N, c k ω * (n i * ∏ l : CellNoiseIdx M L, (n l) ^ (deg k l)) := by
        funext n; rw [hFeq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by dsimp only; ring
      have hIntL : ∀ k : Fin N, Integrable (fun n => c k ω * ((deg k i : ℝ) * (n i) ^ (deg k i - 1) *
          ∏ l ∈ Finset.univ.erase i, (n l) ^ (deg k l))) (cellGaussianMeasure M L) := fun k => by
        let gL : CellNoiseIdx M L → ℝ → ℝ := fun l x =>
          if l = i then (deg k i : ℝ) * x ^ (deg k i - 1) else x ^ (deg k l)
        have hrew : ∀ n : CellNoiseIdx M L → ℝ, (deg k i : ℝ) * (n i) ^ (deg k i - 1) *
            ∏ l ∈ Finset.univ.erase i, (n l) ^ (deg k l) = ∏ l : CellNoiseIdx M L, gL l (n l) := fun n => by
          rw [← Finset.mul_prod_erase Finset.univ (fun l => gL l (n l)) (Finset.mem_univ i)]
          dsimp only [gL]; rw [ite_eq_left rfl]
          congr 1; exact Finset.prod_congr rfl fun l hl => by rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
        simp_rw [hrew]
        exact (Integrable.fintype_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1) (f := gL) fun l => by
          dsimp only [gL]; split_ifs
          · exact (gaussianReal_pow_integrable _).const_mul _
          · exact gaussianReal_pow_integrable _).const_mul _
      have hIntR : ∀ k : Fin N, Integrable (fun n => c k ω * (n i * ∏ l : CellNoiseIdx M L, (n l) ^ (deg k l)))
          (cellGaussianMeasure M L) := fun k => by
        let gR : CellNoiseIdx M L → ℝ → ℝ := fun l x =>
          if l = i then x ^ (deg k i + 1) else x ^ (deg k l)
        have hrew : ∀ n : CellNoiseIdx M L → ℝ, n i * ∏ l : CellNoiseIdx M L, (n l) ^ (deg k l) =
            ∏ l : CellNoiseIdx M L, gR l (n l) := fun n => by
          rw [← Finset.mul_prod_erase Finset.univ (fun l => n l ^ deg k l) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun l => gR l (n l)) (Finset.mem_univ i)]
          dsimp only [gR]; rw [ite_eq_left rfl]
          have hp : (∏ l ∈ Finset.univ.erase i, if l = i then n l ^ (deg k i + 1) else n l ^ deg k l) =
              ∏ l ∈ Finset.univ.erase i, n l ^ deg k l :=
            Finset.prod_congr rfl fun l hl => by rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
          rw [hp]; ring
        simp_rw [hrew]
        exact (Integrable.fintype_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1) (f := gR) fun l => by
          dsimp only [gR]; split_ifs
          · exact gaussianReal_pow_integrable _
          · exact gaussianReal_pow_integrable _).const_mul _
      rw [hL, hR, integral_finsetSum Finset.univ (fun k _ => hIntL k),
        integral_finsetSum Finset.univ (fun k _ => hIntR k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_const_mul, cellGaussian_monomial_ibp_const M L (deg k) i]
    have hibp_other : ∀ ω i j, i ≠ j →
        ∫ n, n j * dF_noise i (ω, n) ∂(cellGaussianMeasure M L) =
          ∫ n, n i * n j * F (ω, n) ∂(cellGaussianMeasure M L) := by
      intro ω i j hij
      have hji : j ≠ i := Ne.symm hij
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hL : (fun n => n j * dF_noise i (ω, n)) = fun n =>
          ∑ k : Fin N, c k ω * (n j * ((deg k i : ℝ) * (n i) ^ (deg k i - 1) *
            ∏ l ∈ Finset.univ.erase i, (n l) ^ (deg k l))) := by
        funext n; rw [hdFn_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hR : (fun n => n i * n j * F (ω, n)) = fun n =>
          ∑ k : Fin N, c k ω * (n i * n j * ∏ l : CellNoiseIdx M L, (n l) ^ (deg k l)) := by
        funext n; rw [hFeq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by dsimp only; ring
      have hIntL : ∀ k : Fin N, Integrable (fun n => c k ω * (n j * ((deg k i : ℝ) * (n i) ^ (deg k i - 1) *
          ∏ l ∈ Finset.univ.erase i, (n l) ^ (deg k l)))) (cellGaussianMeasure M L) := fun k => by
        let gL : CellNoiseIdx M L → ℝ → ℝ := fun l x =>
          if l = i then (deg k i : ℝ) * x ^ (deg k i - 1)
          else if l = j then x ^ (deg k j + 1) else x ^ (deg k l)
        have hrew : ∀ n : CellNoiseIdx M L → ℝ, n j * ((deg k i : ℝ) * (n i) ^ (deg k i - 1) *
            ∏ l ∈ Finset.univ.erase i, (n l) ^ (deg k l)) = ∏ l : CellNoiseIdx M L, gL l (n l) := fun n => by
          rw [← Finset.mul_prod_erase Finset.univ (fun l => gL l (n l)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => gL l (n l)) hj_mem,
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => n l ^ deg k l) hj_mem]
          dsimp only [gL]; rw [ite_eq_left rfl, ite_eq_right hji, ite_eq_left rfl]
          have hp : (∏ l ∈ (Finset.univ.erase i).erase j,
                if l = i then (deg k i : ℝ) * n l ^ (deg k i - 1)
                else if l = j then n l ^ (deg k j + 1) else n l ^ deg k l) =
              ∏ l ∈ (Finset.univ.erase i).erase j, n l ^ deg k l :=
            Finset.prod_congr rfl fun l hl => by
              rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)),
                ite_eq_right (Finset.ne_of_mem_erase hl)]
          rw [hp]; ring
        simp_rw [hrew]
        exact (Integrable.fintype_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1) (f := gL) fun l => by
          dsimp only [gL]; split_ifs
          · exact (gaussianReal_pow_integrable _).const_mul _
          · exact gaussianReal_pow_integrable _
          · exact gaussianReal_pow_integrable _).const_mul _
      have hIntR : ∀ k : Fin N, Integrable (fun n => c k ω * (n i * n j * ∏ l : CellNoiseIdx M L, (n l) ^ (deg k l)))
          (cellGaussianMeasure M L) := fun k => by
        let gR : CellNoiseIdx M L → ℝ → ℝ := fun l x =>
          if l = i then x ^ (deg k i + 1)
          else if l = j then x ^ (deg k j + 1) else x ^ (deg k l)
        have hrew : ∀ n : CellNoiseIdx M L → ℝ, n i * n j * ∏ l : CellNoiseIdx M L, (n l) ^ (deg k l) =
            ∏ l : CellNoiseIdx M L, gR l (n l) := fun n => by
          rw [← Finset.mul_prod_erase Finset.univ (fun l => n l ^ deg k l) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun l => gR l (n l)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => gR l (n l)) hj_mem,
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => n l ^ deg k l) hj_mem]
          dsimp only [gR]; rw [ite_eq_left rfl, ite_eq_right hji, ite_eq_left rfl]
          have hp : (∏ l ∈ (Finset.univ.erase i).erase j,
                if l = i then n l ^ (deg k i + 1)
                else if l = j then n l ^ (deg k j + 1) else n l ^ deg k l) =
              ∏ l ∈ (Finset.univ.erase i).erase j, n l ^ deg k l :=
            Finset.prod_congr rfl fun l hl => by
              rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)),
                ite_eq_right (Finset.ne_of_mem_erase hl)]
          rw [hp]; ring
        simp_rw [hrew]
        exact (Integrable.fintype_prod (μ := fun _ : CellNoiseIdx M L => gaussianReal 0 1) (f := gR) fun l => by
          dsimp only [gR]; split_ifs
          · exact gaussianReal_pow_integrable _
          · exact gaussianReal_pow_integrable _
          · exact gaussianReal_pow_integrable _).const_mul _
      rw [hL, hR, integral_finsetSum Finset.univ (fun k _ => hIntL k),
        integral_finsetSum Finset.univ (fun k _ => hIntR k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_const_mul, cellGaussian_monomial_ibp_other M L (deg k) i j hij]
    have hF_poly : JointSmoothPoly M R L F := ⟨N, c, deg, hc, hFeq⟩
    have hZ_ring : JointSmoothPoly M R L (fun p =>
        ringFieldCurrent M C (discreteGradField (R * L) (dir d).u).1
          (discreteGradField (R * L) (dir d).u).2 p.1 * F p) :=
      jointSmoothPoly_mul M R L
        (jointSmoothPoly_of_ringSmooth M R L (ringSmooth_ringFieldCurrent M C _ _)) hF_poly
    have hZ_noise : JointSmoothPoly M R L (fun p =>
        ((L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L,
          (subcellSqrtMat M C h T p.1 idx.1).mulVec
            (((dir d).dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2) * p.2 idx) * F p) := by
      refine jointSmoothPoly_mul M R L (jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _)
        (jointSmoothPoly_sum M R L Finset.univ _ fun idx _ =>
          jointSmoothPoly_mul M R L
            (jointSmoothPoly_of_ringSmooth M R L
              (f := fun ω_ring => (subcellSqrtMat M C h T ω_ring idx.1).mulVec
                (((dir d).dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) ?_)
            (jointSmoothPoly_noiseCoord M R L idx))) hF_poly
      unfold Matrix.mulVec dotProduct
      exact ringSmooth_sum M R L Finset.univ _ fun k _ =>
        ringSmooth_mul M R L (ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup idx.1 _ k)
          (ringSmooth_const M R L _)
    have hnoise_LHS : JointSmoothPoly M R L (fun p =>
        ∑ idx : CellNoiseIdx M L,
          ((∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T (dir d).u_anc idx idx' * p.2 idx') +
            (L : ℝ)⁻¹ * (subcellSqrtMat M C h T p.1 idx.1).mulVec
              (((dir d).dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) *
            dF_noise idx p) := by
      refine jointSmoothPoly_sum M R L Finset.univ _ fun idx _ =>
        jointSmoothPoly_mul M R L (jointSmoothPoly_add M R L
          (jointSmoothPoly_sum M R L Finset.univ _ fun idx' _ =>
            jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _) (jointSmoothPoly_noiseCoord M R L idx'))
          (jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _)
            (jointSmoothPoly_of_ringSmooth M R L
              (f := fun ω_ring => (subcellSqrtMat M C h T ω_ring idx.1).mulVec
                (((dir d).dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) ?_)))
          (hd.2.2.2 idx)
      unfold Matrix.mulVec dotProduct
      exact ringSmooth_sum M R L Finset.univ _ fun k _ =>
        ringSmooth_mul M R L (ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup idx.1 _ k)
          (ringSmooth_const M R L _)
    exact joint_ibp_eq_score M hR hL C T hskew (dir d).u (dir d).hu (dir d).hbdry
      (dir d).u_anc (dir d).hu_anc_skew (dir d).dSu_anc F dF_ring dF_noise
      (fun n => (ringSmooth_continuous M R L (hslice_smooth hF_poly n)).aestronglyMeasurable)
      (fun n => (ringSmooth_continuous M R L (hslice_smooth hd.2.2.1 n)).aestronglyMeasurable)
      (fun n => ringSmooth_bounded M R L (hslice_smooth hF_poly n))
      (fun n => ringSmooth_bounded M R L (hslice_smooth hd.2.2.1 n))
      (fun n ω t _ => hd.1 (ω, n) t)
      hibp_const hibp_other
      (fun ω i => hslice_int (hd.2.2.2 i) ω)
      (fun ω i j => hslice_int (jointSmoothPoly_mul M R L (jointSmoothPoly_noiseCoord M R L j) (hd.2.2.2 i)) ω)
      (fun ω i => hslice_int (jointSmoothPoly_mul M R L (jointSmoothPoly_noiseCoord M R L i) hF_poly) ω)
      (jointSmoothPoly_integrable M hR hL C hd.2.2.1)
      (jointSmoothPoly_integrable M hR hL C hnoise_LHS)
      (jointSmoothPoly_integrable M hR hL C hZ_ring)
      (jointSmoothPoly_integrable M hR hL C hZ_noise)

end PCMMassGap
