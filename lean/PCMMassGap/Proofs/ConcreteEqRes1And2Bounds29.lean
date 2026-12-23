-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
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
public import PCMMassGap.Proofs.ConcreteHessianOrder1AndRes29
public import PCMMassGap.Proofs.ScreeningAnalysisV8

/-!
# Section 2.1–2.2 Concrete `eq:res1` (`t = 0`) & `eq:res2` Deterministic + Noise Remainder Bounds

Proves directly in Lean (pure standard axioms) on `jointCellMeasure M C`:
1. **`jointDerivRDet` & `jointDerivRNoise`:** Exact deterministic and linear-noise remainders from
   `ConcreteCellResiduals29.jointDeriv_jointCurrentOfField_eq`.
2. **`abs_jointDerivRDet_le_of_liu_5_1`:** Pointwise-in-`ω_ring` bound on `|jointDerivRDet|` from
   `ConcreteCellDerivBounds29.abs_pinnedCellFieldHessianBilin_sub_le_of_liu_5_1`.
3. **`dotProduct_subcellSqrtMat_mulVec_sq_le`:** Upper bound `‖C_c w‖² ≤ (h + 1 + 2 d H_sc) ‖w‖²`
   using ONLY `C_c² = (h + 1) I - H_c` (NO `0 ≤ H_c` assumed!).
4. **`integral_jointDerivRNoise_sq_le_of_liu_5_1`:** Full `L²(jointCellMeasure M C)` bound on
   `jointDerivRNoise` gaining the exact `L⁻¹` conditional-independence factor across ALL `L²`
   subcells (both interior and boundary-touching) via `integral_linear_noise_sq_eq` +
   `subcellSqrtResidual_frob_le_of_liu_5_1`.
5. **`sum_sq_jointDerivRDet_le_of_riesz`:** Exact `eq:res2` deterministic sum-of-squares reduction
   via `ScreeningAnalysisV8.riesz_sum_sq_le` and linearity in `(u, dSu_anc)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact Named Remainders `jointDerivRDet` & `jointDerivRNoise` -/

/-- Exact deterministic remainder `R_det(u, F)(ω_ring)` from `jointDeriv_jointCurrentOfField_eq`. -/
noncomputable def jointDerivRDet (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
    (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
        (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
        (fun q => F₁ (subcellShiftSite R c q))
        (fun q => F₂ (subcellShiftSite R c q)) -
      dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
        ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec ((dSu_anc c) ∘ finProdFinEquiv.symm)))

/-- Exact linear-noise remainder `R_noise(u, F)(ω_ring, n)` from `jointDeriv_jointCurrentOfField_eq`. -/
noncomputable def jointDerivRNoise (M : PCMGroupRep) {β h : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) : ℝ :=
  (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
    let Cc := subcellSqrtMat M C h T p.1 c
    let Ac := adMatrix M T (u_anc c)
    let Ec := subcellSqrtDeriv M C h T u hu p.1 c - (Ac * Cc - Cc * Ac)
    let nc : Fin (2 * M.dim) → ℝ := fun i => p.2 (c, finProdFinEquiv.symm i)
    let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
    let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
    dotProduct fc (Ec.mulVec nc) + dotProduct (-(Ac.mulVec fc) - bfc) (Cc.mulVec nc)

/-- Exact pointwise match of `jointDeriv_jointCurrentOfField_eq` with `jointDerivRDet` and `jointDerivRNoise`. -/
public theorem jointDeriv_jointCurrentOfField_eq_named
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
    jointDeriv M C h T u hu u_anc dSu_anc (jointCurrentOfField M C h T F₁ F₂ F_anc) p =
      (h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct ((dSu_anc c) ∘ finProdFinEquiv.symm) ((F_anc c) ∘ finProdFinEquiv.symm)) +
      jointCurrentOfField M C h T
        (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2 BuF_anc p +
      jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ p.1 +
      jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc p :=
  jointDeriv_jointCurrentOfField_eq M hM hβ hh hR hL C T hskew horth hexp hsup
    u hu hbdry u_anc hu_anc_skew dSu_anc F_anc BuF_anc F₁ F₂ p

/-! ### 2. Exact Pointwise Bound on `jointDerivRDet` from `[Liu, Prop. 5.1]` -/

/-- Linearity of `pinnedCellFieldHessianBilin` in its first edge-field argument `(H₁, H₂)`. -/
public lemma pinnedCellFieldHessianBilin_sum_left {ι : Type*} [Fintype ι]
    (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (d : ι → ℝ)
    (H₁ H₂ : ι → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∑ i : ι, d i * pinnedCellFieldHessianBilin M C₀ (H₁ i) (H₂ i) G₁ G₂ =
      pinnedCellFieldHessianBilin M C₀
        (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)
        (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) G₁ G₂ := by
  have htrS : ∀ (r : ℝ) (U V A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (U * ((r : ℂ) • A) * V).trace.re = r * (U * A * V).trace.re := fun r U V A => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hK_lin : ∀ ω, pinnedCellFieldContactBilin M C₀
      (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)
      (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) G₁ G₂ ω =
      ∑ i : ι, d i * pinnedCellFieldContactBilin M C₀ (H₁ i) (H₂ i) G₁ G₂ ω := fun ω => by
    unfold pinnedCellFieldContactBilin
    have hH : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * ((∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p) * G₁ p +
            G₁ p * (∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)) * M.ρ (ω (p.1 + 1, p.2))).trace.re) =
        ∑ i : ι, d i * ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * (H₁ i p * G₁ p + G₁ p * H₁ i p) * M.ρ (ω (p.1 + 1, p.2))).trace.re := by
      have hpt : ∀ p, horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * ((∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p) * G₁ p +
              G₁ p * (∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)) * M.ρ (ω (p.1 + 1, p.2))).trace.re =
          ∑ i : ι, d i * (horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * (H₁ i p * G₁ p + G₁ p * H₁ i p) * M.ρ (ω (p.1 + 1, p.2))).trace.re) := fun p => by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, htrS]; ring
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hV : (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * ((∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) * G₂ p +
            G₂ p * (∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p)) * M.ρ (ω (p.1, p.2 + 1))).trace.re) =
        ∑ i : ι, d i * ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * (H₂ i p * G₂ p + G₂ p * H₂ i p) * M.ρ (ω (p.1, p.2 + 1))).trace.re := by
      have hpt : ∀ p, vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * ((∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) * G₂ p +
              G₂ p * (∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p)) * M.ρ (ω (p.1, p.2 + 1))).trace.re =
          ∑ i : ι, d i * (vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * (H₂ i p * G₂ p + G₂ p * H₂ i p) * M.ρ (ω (p.1, p.2 + 1))).trace.re) := fun p => by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, htrS]; ring
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hH, hV, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hX_lin : ∀ ω, pinnedCellCurrentOfField M C₀
      (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)
      (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) ω =
      ∑ i : ι, d i * pinnedCellCurrentOfField M C₀ (H₁ i) (H₂ i) ω := fun ω => by
    unfold pinnedCellCurrentOfField
    have hH : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * (∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p) * M.ρ (ω (p.1 + 1, p.2))).trace.re) =
        ∑ i : ι, d i * ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * H₁ i p * M.ρ (ω (p.1 + 1, p.2))).trace.re := by
      have hpt : ∀ p, horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * (∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p) * M.ρ (ω (p.1 + 1, p.2))).trace.re =
          ∑ i : ι, d i * (horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * H₁ i p * M.ρ (ω (p.1 + 1, p.2))).trace.re) := fun p => by
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [htrS (d i) _ _ _]; ring
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hV : (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * (∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) * M.ρ (ω (p.1, p.2 + 1))).trace.re) =
        ∑ i : ι, d i * ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * H₂ i p * M.ρ (ω (p.1, p.2 + 1))).trace.re := by
      have hpt : ∀ p, vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * (∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) * M.ρ (ω (p.1, p.2 + 1))).trace.re =
          ∑ i : ι, d i * (vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * H₂ i p * M.ρ (ω (p.1, p.2 + 1))).trace.re) := fun p => by
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [htrS (d i) _ _ _]; ring
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hH, hV, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hE_sum : ∀ (f : ι → LatticeConfig M.G → ℝ),
      (∀ i, Continuous (fun η => f i (C₀.extendConfig η))) →
      pinnedCellExpect M C₀ (fun ω => ∑ i : ι, d i * f i ω) =
        ∑ i : ι, d i * pinnedCellExpect M C₀ (f i) := by
    intro f hf
    have hB : Continuous (pinnedCellBoltzmann M C₀) := by
      refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => C₀) id
        (fun e => continuous_const (y := C₀.horizCoupling e))
        (fun e => continuous_const (y := C₀.vertCoupling e)) ?_
      intro p; unfold PinnedCellData.extendConfig
      by_cases hp : p ∈ cellInterior R
      · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
      · simp only [hp, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues p)
    unfold pinnedCellExpect
    have hrew : (fun η => pinnedCellBoltzmann M C₀ η * ∑ i : ι, d i * f i (C₀.extendConfig η)) =
        fun η => ∑ i : ι, d i * (pinnedCellBoltzmann M C₀ η * f i (C₀.extendConfig η)) := by
      funext η; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hI : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun η => d i * (pinnedCellBoltzmann M C₀ η * f i (C₀.extendConfig η)))
          (M.productHaar {x // x ∈ cellInterior R}) := fun i _ =>
      ((hB.mul (hf i)).const_mul (d i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hrew, integral_finsetSum Finset.univ hI, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]; ring
  simp_rw [pinnedCellFieldHessianBilin_eq_split]
  have h1 : pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀
        (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)
        (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) G₁ G₂) =
      ∑ i : ι, d i * pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ (H₁ i) (H₂ i) G₁ G₂) := by
    have hfun : pinnedCellFieldContactBilin M C₀
          (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)
          (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) G₁ G₂ =
        fun ω => ∑ i : ι, d i * pinnedCellFieldContactBilin M C₀ (H₁ i) (H₂ i) G₁ G₂ ω := funext hK_lin
    rw [hfun]
    exact hE_sum _ fun i => by
      have hEq : pinnedCellFieldContactBilin M C₀ (H₁ i) (H₂ i) G₁ G₂ =
          pinnedCellBondSum M C₀
            (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (H₁ i p * G₁ p + G₁ p * H₁ i p))
            (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (H₂ i p * G₂ p + G₂ p * H₂ i p)) :=
        funext fun ω => pinnedCellFieldContactBilin_eq_bondSum M C₀ (H₁ i) (H₂ i) G₁ G₂ ω
      rw [hEq]; exact continuous_pinnedCellBondSum_ext M C₀ _ _
  have h2 : pinnedCellExpect M C₀ (fun ω =>
        pinnedCellCurrentOfField M C₀
          (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)
          (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) ω *
        pinnedCellCurrentOfField M C₀ G₁ G₂ ω) =
      ∑ i : ι, d i * pinnedCellExpect M C₀ (fun ω =>
        pinnedCellCurrentOfField M C₀ (H₁ i) (H₂ i) ω * pinnedCellCurrentOfField M C₀ G₁ G₂ ω) := by
    have hfun : (fun ω => pinnedCellCurrentOfField M C₀
          (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)
          (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) ω *
          pinnedCellCurrentOfField M C₀ G₁ G₂ ω) =
        fun ω => ∑ i : ι, d i * (pinnedCellCurrentOfField M C₀ (H₁ i) (H₂ i) ω *
          pinnedCellCurrentOfField M C₀ G₁ G₂ ω) := by
      funext ω; rw [hX_lin ω, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfun]
    exact hE_sum _ fun i =>
      (continuous_pinnedCellCurrentOfField_ext M C₀ (H₁ i) (H₂ i)).mul
        (continuous_pinnedCellCurrentOfField_ext M C₀ G₁ G₂)
  have h3 : pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀
        (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)
        (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p)) =
      ∑ i : ι, d i * pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ (H₁ i) (H₂ i)) := by
    have hfun : pinnedCellCurrentOfField M C₀
          (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₁ i p)
          (fun p => ∑ i : ι, ((d i : ℝ) : ℂ) • H₂ i p) =
        fun ω => ∑ i : ι, d i * pinnedCellCurrentOfField M C₀ (H₁ i) (H₂ i) ω := funext hX_lin
    rw [hfun]
    exact hE_sum _ fun i => continuous_pinnedCellCurrentOfField_ext M C₀ (H₁ i) (H₂ i)
  rw [h1, h2, h3, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Exact bilinear identification: `dotProduct (a ∘ e.symm) (cellHessianMat.mulVec (b ∘ e.symm))`
equals `pinnedCellHessianBilin M C₀ (linCombPair T b) (linCombPair T a)`! -/
public lemma cellHessianMat_quad_eq_pinnedCellHessianBilin (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (a b : Fin 2 × Fin M.dim → ℝ) :
    dotProduct (a ∘ finProdFinEquiv.symm)
      ((cellHessianMat M C₀ T).mulVec (b ∘ finProdFinEquiv.symm)) =
    pinnedCellHessianBilin M C₀
      (linCombPair T b).1 (linCombPair T b).2
      (linCombPair T a).1 (linCombPair T a).2 := by
  have hlc : ∀ v : Fin 2 × Fin M.dim → ℝ,
      (linCombPair T v).1 = ∑ j : Fin (2 * M.dim), ((v (finProdFinEquiv.symm j) : ℝ) : ℂ) • (basisPair T (finProdFinEquiv.symm j)).1 ∧
      (linCombPair T v).2 = ∑ j : Fin (2 * M.dim), ((v (finProdFinEquiv.symm j) : ℝ) : ℂ) • (basisPair T (finProdFinEquiv.symm j)).2 := by
    intro v
    unfold linCombPair basisPair
    constructor
    · rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two]
    · rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two]
  rw [← pinnedCellFieldHessianBilin_const]
  have hR_sum : pinnedCellFieldHessianBilin M C₀
      (fun _ => (linCombPair T b).1) (fun _ => (linCombPair T b).2)
      (fun _ => (linCombPair T a).1) (fun _ => (linCombPair T a).2) =
      ∑ j : Fin (2 * M.dim), b (finProdFinEquiv.symm j) *
        pinnedCellHessianBilin M C₀
          (basisPair T (finProdFinEquiv.symm j)).1 (basisPair T (finProdFinEquiv.symm j)).2
          (linCombPair T a).1 (linCombPair T a).2 := by
    have h1 := pinnedCellFieldHessianBilin_sum_left M C₀ (b ∘ finProdFinEquiv.symm)
      (fun j _ => (basisPair T (finProdFinEquiv.symm j)).1)
      (fun j _ => (basisPair T (finProdFinEquiv.symm j)).2)
      (fun _ => (linCombPair T a).1) (fun _ => (linCombPair T a).2)
    have hfun1 : (fun _ : LatticeSite => ∑ j : Fin (2 * M.dim),
          (((b ∘ finProdFinEquiv.symm) j : ℝ) : ℂ) • (basisPair T (finProdFinEquiv.symm j)).1) =
        fun _ => (linCombPair T b).1 := funext fun _ => (hlc b).1.symm
    have hfun2 : (fun _ : LatticeSite => ∑ j : Fin (2 * M.dim),
          (((b ∘ finProdFinEquiv.symm) j : ℝ) : ℂ) • (basisPair T (finProdFinEquiv.symm j)).2) =
        fun _ => (linCombPair T b).2 := funext fun _ => (hlc b).2.symm
    rw [hfun1, hfun2] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => by rw [pinnedCellFieldHessianBilin_const]; rfl
  rw [hR_sum]
  have hinner : ∀ j : Fin (2 * M.dim),
      pinnedCellHessianBilin M C₀
        (basisPair T (finProdFinEquiv.symm j)).1 (basisPair T (finProdFinEquiv.symm j)).2
        (linCombPair T a).1 (linCombPair T a).2 =
      ∑ i : Fin (2 * M.dim), a (finProdFinEquiv.symm i) * cellHessianMat M C₀ T i j := fun j => by
    rw [pinnedCellHessianBilin_symm, ← pinnedCellFieldHessianBilin_const]
    have h2 := pinnedCellFieldHessianBilin_sum_left M C₀ (a ∘ finProdFinEquiv.symm)
      (fun i _ => (basisPair T (finProdFinEquiv.symm i)).1)
      (fun i _ => (basisPair T (finProdFinEquiv.symm i)).2)
      (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
      (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)
    have hfun1 : (fun _ : LatticeSite => ∑ i : Fin (2 * M.dim),
          (((a ∘ finProdFinEquiv.symm) i : ℝ) : ℂ) • (basisPair T (finProdFinEquiv.symm i)).1) =
        fun _ => (linCombPair T a).1 := funext fun _ => (hlc a).1.symm
    have hfun2 : (fun _ : LatticeSite => ∑ i : Fin (2 * M.dim),
          (((a ∘ finProdFinEquiv.symm) i : ℝ) : ℂ) • (basisPair T (finProdFinEquiv.symm i)).2) =
        fun _ => (linCombPair T a).2 := funext fun _ => (hlc a).2.symm
    rw [hfun1, hfun2] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => by
      simp only [cellHessianMat, Matrix.of_apply, Function.comp_apply, pinnedCellFieldHessianBilin_const]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Pointwise bound on `|jointDerivRDet|` from `abs_pinnedCellFieldHessianBilin_sub_le_of_liu_5_1`! -/
public theorem abs_jointDerivRDet_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ C_2 : ℝ, 0 < C_2 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hskew : ∀ a, (T a)ᴴ = -T a)
        (_horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (_hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
        (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hdSu₁ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e))
        (_hdSu₂ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e))
        (_hF₁ : ∀ e, IsInLieAlg M (F₁ e)) (_hF₂ : ∀ e, IsInLieAlg M (F₂ e))
        (_hdU₁ : ∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1))
        (_hdU₂ : ∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2))
        (_hdF₁ : ∀ c q, IsInLieAlg M (F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1))
        (_hdF₂ : ∀ c q, IsInLieAlg M (F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2))
        (ω_ring : {x // x ∈ ringSites R L} → M.G),
        |jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ ω_ring| ≤
          (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
          (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (staggeredCellC1Norm R
                (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
                (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
              staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
             staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
              staggeredCellC1Norm R
                (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
                (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2))) := by
  obtain ⟨C_2, hC2_pos, hbd2⟩ := abs_pinnedCellFieldHessianBilin_sub_le_of_liu_5_1 M hM hLiu
  refine ⟨C_2, hC2_pos, fun β hβ R L hR hL C T hskew horth hexp u dSu_anc F_anc F₁ F₂
      hdSu₁ hdSu₂ hF₁ hF₂ hdU₁ hdU₂ hdF₁ hdF₂ ω_ring => ?_⟩
  unfold jointDerivRDet
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)]
  have hsum : |∑ c : Fin L × Fin L,
      (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
          (fun q => F₁ (subcellShiftSite R c q))
          (fun q => F₂ (subcellShiftSite R c q)) -
        dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
          ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec ((dSu_anc c) ∘ finProdFinEquiv.symm)))| ≤
      (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
      ∑ c : Fin L × Fin L,
        (staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R
            (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
            (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
    rw [cellHessianMat_quad_eq_pinnedCellHessianBilin, ← pinnedCellFieldHessianBilin_const]
    have hL1 := linCombPair_isInLieAlg M T hskew horth hexp (dSu_anc c)
    have hL2 := linCombPair_isInLieAlg M T hskew horth hexp (F_anc c)
    exact hbd2 β hβ R hR (restrictSubcell C ω_ring c) _ _ _ _ _ _ _ _
      (fun q => hdSu₁ _) (fun q => hdSu₂ _) (fun q => hF₁ _) (fun q => hF₂ _)
      (fun _ => hL1.1) (fun _ => hL1.2) (fun _ => hL2.1) (fun _ => hL2.2)
      (hdU₁ c) (hdU₂ c) (hdF₁ c) (hdF₂ c)
  have hm := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)
  linarith only [hm]

/-! ### 3. Full `L²(jointCellMeasure M C)` Bound on `jointDerivRNoise` (`v1.tex:445–508`) -/

/-- Matrix-vector `ℓ²` bound `‖A.mulVec x‖² ≤ realFrobNormSq A * ‖x‖²` on `ℝ^n`. -/
public lemma dotProduct_mulVec_sq_le_frob {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dotProduct (A.mulVec x) (A.mulVec x) ≤ realFrobNormSq A * dotProduct x x := by
  unfold dotProduct Matrix.mulVec realFrobNormSq realFrobInner
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
  simp only [sq] at h1
  exact h1

/-- Upper bound `‖C_c w‖² ≤ (h + 1 + ‖H_c‖_HS) ‖w‖²` using ONLY `C_c² = (h + 1) I - H_c`
(NO false `0 ≤ H_c` assumption!). -/
public lemma dotProduct_subcellSqrtMat_mulVec_sq_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L)
    (w : Fin (2 * M.dim) → ℝ) :
    let Cc := subcellSqrtMat M C h T ω_ring c
    let Hc := cellHessianMat M (restrictSubcell C ω_ring c) T
    dotProduct (Cc.mulVec w) (Cc.mulVec w) ≤
      (h + 1 + Real.sqrt (realFrobNormSq Hc)) * dotProduct w w := by
  intro Cc Hc
  have hspec := subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  have hsym : ∀ i j, Cc i j = Cc j i := fun i j => by
    have h1 := congrFun (congrFun (hspec.1 ω_ring).eq j) i
    simpa [Cc, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hCsq : Cc * Cc = (h + 1) • (1 : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ) - Hc :=
    hspec.2.1 ω_ring
  have hquad : dotProduct (Cc.mulVec w) (Cc.mulVec w) =
      (h + 1) * dotProduct w w - dotProduct w (Hc.mulVec w) := by
    have h1 : dotProduct (Cc.mulVec w) (Cc.mulVec w) = dotProduct w ((Cc * Cc).mulVec w) := by
      rw [← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]; ring
    rw [h1, hCsq, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hHw : |dotProduct w (Hc.mulVec w)| ≤ Real.sqrt (realFrobNormSq Hc) * dotProduct w w := by
    have hcs1 : (dotProduct w (Hc.mulVec w)) ^ 2 ≤ dotProduct w w * dotProduct (Hc.mulVec w) (Hc.mulVec w) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (Hc.mulVec w)
    have hcs2 := dotProduct_mulVec_sq_le_frob Hc w
    have hwnn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    have hsq : (dotProduct w (Hc.mulVec w)) ^ 2 ≤ (Real.sqrt (realFrobNormSq Hc) * dotProduct w w) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hcs2 hwnn
      have hr : (Real.sqrt (realFrobNormSq Hc) * dotProduct w w) ^ 2 =
          realFrobNormSq Hc * (dotProduct w w * dotProduct w w) := by
        rw [mul_pow, Real.sq_sqrt (realFrobNormSq_nonneg Hc)]; ring
      linarith only [hcs1, hm, hr]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hwnn)] at hs
  have hneg : -dotProduct w (Hc.mulVec w) ≤ Real.sqrt (realFrobNormSq Hc) * dotProduct w w :=
    le_trans (neg_le_abs _) hHw
  linarith only [hquad, hneg]

/-- **FULL `L²(jointCellMeasure M C)` BOUND ON `jointDerivRNoise` (`v1.tex:445–508`)**
across ALL `L²` subcells (both interior AND boundary-touching), gaining the exact `L⁻¹`
conditional-independence factor! -/
public theorem integral_jointDerivRNoise_sq_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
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
        (F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
        let u_anc := fun c : Fin L × Fin L => u (subcellShiftSite R c (0, 0))
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        (∫ p, (jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc p) ^ 2 ∂(jointCellMeasure M C)) ≤
          2 * ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
            let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
            let Ac := adMatrix M T (u_anc c)
            let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
            let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
            ((E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R dSu₁c dSu₂c)) ^ 2 * dotProduct fc fc +
             (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
               dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc)) := by
  obtain ⟨C_8, C_2, hC8_pos, hC2_pos, hE_bd⟩ := subcellSqrtResidual_frob_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  obtain ⟨C_2', hC2'_pos, hH_bd⟩ := abs_pinnedCellFieldHessianBilin_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  refine ⟨C_8, max C_2 C_2', hC8_pos, lt_of_lt_of_le hC2_pos (le_max_left _ _),
    fun β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup u hu hbdry F_anc BuF_anc => ?_⟩
  set u_anc := fun c : Fin L × Fin L => u (subcellShiftSite R c (0, 0))
  set L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
  set H_sc : ℝ := β + (max C_2 C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
  set E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith)
  have hHsc_ge : β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 ≤ H_sc := by
    have h1 : C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) ≤
        max C_2 C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlog_nn
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    dsimp only [H_sc]; linarith only [hsq]
  have hHsc_ge' : β + (C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 ≤ H_sc := by
    have h1 : C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) ≤
        max C_2 C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hlog_nn
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    dsimp only [H_sc]; linarith only [hsq]
  -- Define the cell noise coefficient vector `v ω c := Ecᵀ fc + Cc (-(Ac fc) - bfc)`
  let v : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ := fun ω c =>
    let Cc := subcellSqrtMat M C h T ω c
    let Ac := adMatrix M T (u_anc c)
    let Ec := subcellSqrtDeriv M C h T u hu ω c - (Ac * Cc - Cc * Ac)
    let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
    let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
    Ec.transpose.mulVec fc + Cc.mulVec (-(Ac.mulVec fc) - bfc)
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  have hRNoise_eq : ∀ p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ),
      jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc p =
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (v p.1 c) (fun i => p.2 (c, finProdFinEquiv.symm i)) := fun p => by
    unfold jointDerivRNoise
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [v]
    rw [add_dotProduct]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · have hsym : ∀ i j, subcellSqrtMat M C h T p.1 c i j = subcellSqrtMat M C h T p.1 c j i := fun i j => by
        have h1 := congrFun (congrFun ((hspec c).1 p.1).eq j) i
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]; ring
  -- Continuity & uniform boundedness of `v ω c i` via `ringSmooth_subcellSqrtMat` & `ringSmooth_ringDeriv`
  have hv_cont : ∀ c i, Continuous (fun ω => v ω c i) := by
    intro c i
    have hC_sm : ∀ a b, RingSmooth M R L (fun ω => subcellSqrtMat M C h T ω c a b) :=
      fun a b => ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c a b
    have hC_cont : ∀ a b, Continuous (fun ω => subcellSqrtMat M C h T ω c a b) :=
      fun a b => ringSmooth_continuous M R L (hC_sm a b)
    have hdC_cont : ∀ a b, Continuous (fun ω => subcellSqrtDeriv M C h T u hu ω c a b) :=
      fun a b => ringSmooth_continuous M R L (ringSmooth_ringDeriv M u hu (hC_sm a b))
    have hEc_cont : ∀ a b, Continuous (fun ω =>
        (subcellSqrtDeriv M C h T u hu ω c -
          (adMatrix M T (u_anc c) * subcellSqrtMat M C h T ω c -
           subcellSqrtMat M C h T ω c * adMatrix M T (u_anc c))) a b) := by
      intro a b
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      refine (hdC_cont a b).sub ((continuous_finsetSum _ fun k _ => continuous_const.mul (hC_cont k b)).sub
        (continuous_finsetSum _ fun k _ => (hC_cont a k).mul continuous_const))
    dsimp only [v]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine (continuous_finsetSum _ fun k _ => (hEc_cont k i).mul continuous_const).add
      (continuous_finsetSum _ fun k _ => (hC_cont i k).mul continuous_const)
  have hv_bdd : ∃ K : ℝ, ∀ ω c i, ‖v ω c i‖ ≤ K := by
    have hci : ∀ (p : (Fin L × Fin L) × Fin (2 * M.dim)), ∃ K : ℝ, ∀ ω, ‖v ω p.1 p.2‖ ≤ K := fun p => by
      obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (hv_cont p.1 p.2).continuousOn
      exact ⟨K, fun ω => hK ω (Set.mem_univ _)⟩
    choose Kf hKf using hci
    refine ⟨∑ p : (Fin L × Fin L) × Fin (2 * M.dim), max 0 (Kf p), fun ω c i => ?_⟩
    have hle : max 0 (Kf (c, i)) ≤ ∑ p : (Fin L × Fin L) × Fin (2 * M.dim), max 0 (Kf p) :=
      Finset.single_le_sum (fun p _ => le_max_left 0 (Kf p)) (Finset.mem_univ _)
    exact le_trans (le_trans (hKf (c, i) ω) (le_max_right 0 _)) hle
  simp_rw [hRNoise_eq]
  rw [integral_linear_noise_sq_eq M hR hL C v (fun c i => (hv_cont c i).aestronglyMeasurable) hv_bdd]
  -- Pointwise bound on `dotProduct (v ω c) (v ω c)` for every `ω` and `c`!
  have hH_frob : ∀ ω c, Real.sqrt (realFrobNormSq (cellHessianMat M (restrictSubcell C ω c) T)) ≤
      2 * (M.dim : ℝ) * H_sc := by
    intro ω c
    have hbasis_norm : ∀ i : Fin (2 * M.dim),
        staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) ≤ 1 := by
      intro i
      unfold staggeredCellC1Norm basisPair
      have hTa : Real.sqrt (frobNormSq (T (finProdFinEquiv.symm i).2)) = 1 := by
        unfold frobNormSq; simp only [horth _ _, ↓reduceIte, Real.sqrt_one]
      have h0 : Real.sqrt (frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by
        simp [frobNormSq, frobInner]
      have hdiff0 : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (s : Finset LatticeSite),
          finsetSupNonneg s (fun _ => Real.sqrt (frobNormSq (A - A))) = 0 := fun A s => by
        simp_rw [sub_self, h0]; unfold finsetSupNonneg; split_ifs with h
        · exact max_eq_left (Finset.sup'_le h _ fun _ _ => le_rfl)
        · rfl
      rw [hdiff0, hdiff0, hdiff0, hdiff0]
      have hle_const : ∀ (s : Finset LatticeSite) (r : ℝ), 0 ≤ r → finsetSupNonneg s (fun _ => r) ≤ r := by
        intro s r hr; unfold finsetSupNonneg; split_ifs with h
        · exact max_le hr (Finset.sup'_le h _ fun _ _ => le_rfl)
        · exact hr
      split_ifs <;> simp only [hTa, h0]
      · have h1 := hle_const (cellHorizEdges R) 1 (by norm_num)
        have h2 := hle_const (cellVertEdges R) 0 le_rfl
        linarith only [h1, h2]
      · have h1 := hle_const (cellHorizEdges R) 0 le_rfl
        have h2 := hle_const (cellVertEdges R) 1 (by norm_num)
        linarith only [h1, h2]
    have hbasis_lie : ∀ i : Fin (2 * M.dim),
        IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).1 ∧
        IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).2 := fun i => by
      unfold basisPair
      have hT : IsInLieAlg M (T (finProdFinEquiv.symm i).2) := ⟨hskew _, hexp _⟩
      have h0 : IsInLieAlg M 0 := ⟨by simp, fun _ => ⟨1, by simp⟩⟩
      split_ifs <;> exact ⟨by assumption, by assumption⟩
    have hent : ∀ i j : Fin (2 * M.dim), |cellHessianMat M (restrictSubcell C ω c) T i j| ≤ H_sc := by
      intro i j
      simp only [cellHessianMat, Matrix.of_apply]
      rw [← pinnedCellFieldHessianBilin_const]
      have hb := hH_bd β hβ R hR (restrictSubcell C ω c)
        (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
        (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
        (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
        (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)
        (fun _ => (hbasis_lie i).1) (fun _ => (hbasis_lie i).2)
        (fun _ => (hbasis_lie j).1) (fun _ => (hbasis_lie j).2)
      have h1 : staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
          staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) ≤ 1 := by
        have hm := mul_le_mul (hbasis_norm i) (hbasis_norm j)
          (staggeredCellC1Norm_nonneg R _ _) (by norm_num)
        linarith only [hm]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ H_sc)
      have h3 := mul_le_mul_of_nonneg_right hHsc_ge'
        (mul_nonneg (staggeredCellC1Norm_nonneg R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2))
          (staggeredCellC1Norm_nonneg R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)))
      linarith only [hb, h2, h3]
    have hle : realFrobNormSq (cellHessianMat M (restrictSubcell C ω c) T) ≤ (2 * (M.dim : ℝ) * H_sc) ^ 2 := by
      unfold realFrobNormSq realFrobInner
      calc (∑ i : Fin (2 * M.dim), ∑ j : Fin (2 * M.dim),
              cellHessianMat M (restrictSubcell C ω c) T i j * cellHessianMat M (restrictSubcell C ω c) T i j)
          ≤ ∑ _i : Fin (2 * M.dim), ∑ _j : Fin (2 * M.dim), H_sc ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
            rw [sq_abs] at h1; linarith only [h1, show cellHessianMat M (restrictSubcell C ω c) T i j *
              cellHessianMat M (restrictSubcell C ω c) T i j =
              cellHessianMat M (restrictSubcell C ω c) T i j ^ 2 by ring]
        _ = (2 * (M.dim : ℝ) * H_sc) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by positivity)] at hs
  have hcell_pt : ∀ ω c,
      dotProduct (v ω c) (v ω c) ≤
        2 * ((E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)))) ^ 2 *
            dotProduct ((F_anc c) ∘ finProdFinEquiv.symm) ((F_anc c) ∘ finProdFinEquiv.symm) +
          (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
            dotProduct (-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
                ((BuF_anc c) ∘ finProdFinEquiv.symm))
              (-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
                ((BuF_anc c) ∘ finProdFinEquiv.symm))) := by
    intro ω c
    set fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
    set bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
    set Ac := adMatrix M T (u_anc c)
    set Cc := subcellSqrtMat M C h T ω c
    set Ec := subcellSqrtDeriv M C h T u hu ω c - (Ac * Cc - Cc * Ac)
    -- `‖a + b‖² ≤ 2 (‖a‖² + ‖b‖²)`
    have hsq_add : dotProduct (v ω c) (v ω c) ≤
        2 * dotProduct (Ec.transpose.mulVec fc) (Ec.transpose.mulVec fc) +
        2 * dotProduct (Cc.mulVec (-(Ac.mulVec fc) - bfc)) (Cc.mulVec (-(Ac.mulVec fc) - bfc)) := by
      dsimp only [v, dotProduct]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (Ec.transpose.mulVec fc i - Cc.mulVec (-(Ac.mulVec fc) - bfc) i)]
    have hE_tr : realFrobNormSq Ec.transpose = realFrobNormSq Ec := by
      unfold realFrobNormSq realFrobInner
      simp only [Matrix.transpose_apply]
      exact Finset.sum_comm
    have hE_bd_c := hE_bd β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup u hu hbdry ω c
    have hE_le : Real.sqrt (realFrobNormSq Ec) ≤
        E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))) := by
      have hmono : (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) +
          8 * (2 * (M.dim : ℝ)) * (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2)) ≤ E_sc := by
        dsimp only [E_sc]
        have hstep := mul_le_mul_of_nonneg_left hHsc_ge (by positivity : 0 ≤ 8 * (2 * (M.dim : ℝ)))
        exact mul_le_mul_of_nonneg_left (by linarith only [hstep]) (by positivity : 0 ≤ 2 * (M.dim : ℝ))
      have hG_nn : 0 ≤ (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)) :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _)
      exact le_trans hE_bd_c (mul_le_mul_of_nonneg_right hmono hG_nn)
    have hE_sq : realFrobNormSq Ec ≤ (E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)))) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE_le 2
      rwa [Real.sq_sqrt (realFrobNormSq_nonneg Ec)] at h1
    have h1_bd : dotProduct (Ec.transpose.mulVec fc) (Ec.transpose.mulVec fc) ≤
        (E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)))) ^ 2 *
        dotProduct fc fc := by
      have h0 := dotProduct_mulVec_sq_le_frob Ec.transpose fc
      rw [hE_tr] at h0
      exact le_trans h0 (mul_le_mul_of_nonneg_right hE_sq (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
    have h2_bd : dotProduct (Cc.mulVec (-(Ac.mulVec fc) - bfc)) (Cc.mulVec (-(Ac.mulVec fc) - bfc)) ≤
        (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
          dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc) := by
      have h0 := dotProduct_subcellSqrtMat_mulVec_sq_le M hM hβ hh hR C T hskew horth hexp hsup ω c
        (-(Ac.mulVec fc) - bfc)
      have hH := hH_frob ω c
      have hwnn : 0 ≤ dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc) :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      exact le_trans h0 (mul_le_mul_of_nonneg_right (by linarith only [hH]) hwnn)
    linarith only [hsq_add, h1_bd, h2_bd]
  -- Average over `ringExpect M C` (using `ringExpect M C (fun _ => B) = B`)!
  have hring_le : ∀ c : Fin L × Fin L,
      ringExpect M C (fun ω => dotProduct (v ω c) (v ω c)) ≤
        2 * ((E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)))) ^ 2 *
            dotProduct ((F_anc c) ∘ finProdFinEquiv.symm) ((F_anc c) ∘ finProdFinEquiv.symm) +
          (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
            dotProduct (-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
                ((BuF_anc c) ∘ finProdFinEquiv.symm))
              (-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
                ((BuF_anc c) ∘ finProdFinEquiv.symm))) := by
    intro c
    set Bc := 2 * ((E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)))) ^ 2 *
        dotProduct ((F_anc c) ∘ finProdFinEquiv.symm) ((F_anc c) ∘ finProdFinEquiv.symm) +
      (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
        dotProduct (-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
            ((BuF_anc c) ∘ finProdFinEquiv.symm))
          (-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
            ((BuF_anc c) ∘ finProdFinEquiv.symm)))
    have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
    have hac : ringProbMeasure M C ≪ M.productHaar {x // x ∈ ringSites R L} :=
      withDensity_absolutelyContinuous _ _
    rw [← integral_ringProbMeasure_eq_ringExpect M C]
    have hI_v : Integrable (fun ω => dotProduct (v ω c) (v ω c)) (ringProbMeasure M C) := by
      obtain ⟨K, hK⟩ := hv_bdd
      refine integrable_finsetSum Finset.univ fun i _ => ?_
      exact Integrable.of_bound (((hv_cont c i).aestronglyMeasurable.mono_ac hac).mul
        ((hv_cont c i).aestronglyMeasurable.mono_ac hac)) (max 0 K * max 0 K)
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul]
          exact mul_le_mul (le_trans (hK ω c i) (le_max_right _ _))
            (le_trans (hK ω c i) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
    calc (∫ ω, dotProduct (v ω c) (v ω c) ∂(ringProbMeasure M C))
        ≤ ∫ _ω, Bc ∂(ringProbMeasure M C) := integral_mono hI_v (integrable_const Bc) (fun ω => hcell_pt ω c)
      _ = Bc := by rw [integral_const, probReal_univ, one_smul]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hring_le c
  rw [← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)
  linarith only [hmul]

/-! ### 4. Concrete `eq:res2` Deterministic Riesz Reduction (`v1.tex:515–537`) -/

/-- Exact linearity of `jointDerivRDet` in `(u, dSu_anc)` (for fixed `F₁, F₂, F_anc`). -/
public lemma jointDerivRDet_linear_sum {ι : Type*} [Fintype ι]
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (d : ι → ℝ)
    (u : ι → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (dSu_anc : ι → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    let u_sum : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun x => ∑ i : ι, ((d i : ℝ) : ℂ) • u i x
    let dSu_sum : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun c j => ∑ i : ι, d i * dSu_anc i c j
    ∑ i : ι, d i * jointDerivRDet M C T (u i) (dSu_anc i) F_anc F₁ F₂ ω_ring =
      jointDerivRDet M C T u_sum dSu_sum F_anc F₁ F₂ ω_ring := by
  intro u_sum dSu_sum
  have hdSu_lin : ∀ p,
      (discreteGradField (R * L) u_sum).1 p = ∑ i : ι, ((d i : ℝ) : ℂ) • (discreteGradField (R * L) (u i)).1 p ∧
      (discreteGradField (R * L) u_sum).2 p = ∑ i : ι, ((d i : ℝ) : ℂ) • (discreteGradField (R * L) (u i)).2 p := fun p => by
    unfold discreteGradField; dsimp only [u_sum]
    constructor
    · rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← smul_sub, smul_comm]
    · rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← smul_sub, smul_comm]
  unfold jointDerivRDet
  have hL : (∑ i : ι, d i * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) (u i)).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) (u i)).2 (subcellShiftSite R c q))
            (fun q => F₁ (subcellShiftSite R c q))
            (fun q => F₂ (subcellShiftSite R c q)) -
          dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
            ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec ((dSu_anc i c) ∘ finProdFinEquiv.symm))))) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ i : ι, d i *
        (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) (u i)).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) (u i)).2 (subcellShiftSite R c q))
            (fun q => F₁ (subcellShiftSite R c q))
            (fun q => F₂ (subcellShiftSite R c q)) -
          dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
            ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec ((dSu_anc i c) ∘ finProdFinEquiv.symm))) := by
    have hpt : ∀ i : ι, d i * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
              (fun q => (discreteGradField (R * L) (u i)).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) (u i)).2 (subcellShiftSite R c q))
              (fun q => F₁ (subcellShiftSite R c q))
              (fun q => F₂ (subcellShiftSite R c q)) -
            dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
              ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec ((dSu_anc i c) ∘ finProdFinEquiv.symm)))) =
        ∑ c : Fin L × Fin L, ((L : ℝ) ^ 2)⁻¹ * (d i *
          (pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
              (fun q => (discreteGradField (R * L) (u i)).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) (u i)).2 (subcellShiftSite R c q))
              (fun q => F₁ (subcellShiftSite R c q))
              (fun q => F₂ (subcellShiftSite R c q)) -
            dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
              ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec ((dSu_anc i c) ∘ finProdFinEquiv.symm)))) := fun i => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hpt]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
  rw [hL]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [pinnedCellFieldHessianBilin_sum_left M (restrictSubcell C ω_ring c) d]
    congr 1 <;> funext q
    · exact ((hdSu_lin _).1).symm
    · exact ((hdSu_lin _).2).symm
  · simp only [dotProduct, Matrix.mulVec, Function.comp_apply, dSu_sum]
    have hpt1 : ∀ i : ι, d i * ∑ a : Fin (2 * M.dim), F_anc c (finProdFinEquiv.symm a) *
          ∑ b : Fin (2 * M.dim), cellHessianMat M (restrictSubcell C ω_ring c) T a b *
            dSu_anc i c (finProdFinEquiv.symm b) =
        ∑ a : Fin (2 * M.dim), ∑ b : Fin (2 * M.dim),
          d i * (F_anc c (finProdFinEquiv.symm a) *
            (cellHessianMat M (restrictSubcell C ω_ring c) T a b *
              dSu_anc i c (finProdFinEquiv.symm b))) := fun i => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    have hpt2 : ∀ a : Fin (2 * M.dim), F_anc c (finProdFinEquiv.symm a) *
          ∑ b : Fin (2 * M.dim), cellHessianMat M (restrictSubcell C ω_ring c) T a b *
            ∑ i : ι, d i * dSu_anc i c (finProdFinEquiv.symm b) =
        ∑ b : Fin (2 * M.dim), ∑ i : ι,
          d i * (F_anc c (finProdFinEquiv.symm a) *
            (cellHessianMat M (restrictSubcell C ω_ring c) T a b *
              dSu_anc i c (finProdFinEquiv.symm b))) := fun a => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hpt1, hpt2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **CONCRETE `eq:res2` DETERMINISTIC RIESZ REDUCTION (`v1.tex:515–537`):**
for ANY finite family `(u i, dSu_anc i)` (`i : ι`) and FIXED `(F₁, F₂, F_anc)`, if every unit
combination `U_d = ∑ d_i u_i` (`∑ d_i² = 1`) obeys the subcell-oscillation bound `M_det`, then
`∑ i, (jointDerivRDet ... (u i) (dSu_anc i) ... ω_ring)² ≤ (H_sc * M_det)²` FOR EVERY `ω_ring`! -/
public theorem sum_sq_jointDerivRDet_le_of_riesz {ι : Type*} [Fintype ι]
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_2 : ℝ, 0 < C_2 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hskew : ∀ a, (T a)ᴴ = -T a)
        (_horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (_hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (u : ι → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (dSu_anc : ι → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
        (F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
        (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hF₁ : ∀ e, IsInLieAlg M (F₁ e)) (_hF₂ : ∀ e, IsInLieAlg M (F₂ e))
        (_hdF₁ : ∀ c q, IsInLieAlg M (F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1))
        (_hdF₂ : ∀ c q, IsInLieAlg M (F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2))
        (M_det : ℝ) (_hM_det : 0 ≤ M_det)
        (_hunit_test : ∀ d : ι → ℝ, ∑ i : ι, d i ^ 2 ≤ 1 →
          let u_d := fun x => ∑ i : ι, ((d i : ℝ) : ℂ) • u i x
          let dSu_d := fun c j => ∑ i : ι, d i * dSu_anc i c j
          (∀ e, IsInLieAlg M ((discreteGradField (R * L) u_d).1 e)) ∧
          (∀ e, IsInLieAlg M ((discreteGradField (R * L) u_d).2 e)) ∧
          (∀ c q, IsInLieAlg M ((discreteGradField (R * L) u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)) ∧
          (∀ c q, IsInLieAlg M ((discreteGradField (R * L) u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2)) ∧
          ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (staggeredCellC1Norm R
                (fun q => (discreteGradField (R * L) u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)
                (fun q => (discreteGradField (R * L) u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2) *
              staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
             staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_d c)).1) (fun _ => (linCombPair T (dSu_d c)).2) *
              staggeredCellC1Norm R
                (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
                (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) ≤ M_det)
        (ω_ring : {x // x ∈ ringSites R L} → M.G),
        ∑ i : ι, (jointDerivRDet M C T (u i) (dSu_anc i) F_anc F₁ F₂ ω_ring) ^ 2 ≤
          ((β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) * M_det) ^ 2 := by
  obtain ⟨C_2, hC2_pos, hRdet⟩ := abs_jointDerivRDet_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  refine ⟨C_2, hC2_pos, fun β hβ R L hR hL C T hskew horth hexp u dSu_anc F_anc F₁ F₂
      hF₁ hF₂ hdF₁ hdF₂ M_det _hM_det hunit_test ω_ring => ?_⟩
  set H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
  have hHsc_nn : 0 ≤ H_sc := by positivity
  refine riesz_sum_sq_le (fun i => jointDerivRDet M C T (u i) (dSu_anc i) F_anc F₁ F₂ ω_ring)
    (H_sc * M_det) fun d hd => ?_
  rw [jointDerivRDet_linear_sum M C T d u dSu_anc F_anc F₁ F₂ ω_ring]
  rcases hunit_test d hd with ⟨h1, h2, h3, h4, hM⟩
  have hbd := hRdet β hβ R L hR hL C T hskew horth hexp
    (fun x => ∑ i : ι, ((d i : ℝ) : ℂ) • u i x)
    (fun c j => ∑ i : ι, d i * dSu_anc i c j)
    F_anc F₁ F₂ h1 h2 hF₁ hF₂ h3 h4 hdF₁ hdF₂ ω_ring
  exact le_trans hbd (mul_le_mul_of_nonneg_left hM hHsc_nn)

end PCMMassGap
