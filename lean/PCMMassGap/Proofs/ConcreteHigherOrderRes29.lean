-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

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
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29

/-!
# Section 2.1–2.2 Concrete Higher-Order `jointDeriv` Calculus & `eq:res1` (`t = 1, 2`) Reductions

Proves directly in Lean (pure standard axioms) on `jointCellMeasure M C`:
1. **`jointDeriv_of_ringOnly`:** For any ring-only observable `fun p => f p.1`, `jointDeriv` reduces
   identically to `ringDeriv`.
2. **`linearNoiseObs`, `integral_linearNoiseObs_eq_zero`, `jointDeriv_linearNoiseObs_eq`:**
   For any `RingSmooth` cell-noise coefficient field `v`, the linear-in-noise observable
   `L⁻¹ ∑_c ⟨v_c(ω_ring), n_c⟩` has mean `0`, and its `jointDeriv` splits cleanly into another
   `RingSmooth` linear-in-noise observable (mean `0`) plus the ring-only shift
   `L⁻² ∑_c ⟨v_c(ω_ring), C_c(ω_ring) (d_S v)_c⟩`.
3. **`integral_jointDeriv_linearNoiseObs_eq` & `integral_jointDeriv_jointDeriv_linearNoiseObs_eq`:**
   Exact expectations of 1st (`t = 1`, `eq:covclaim`) and 2nd (`t = 2`, Terms 3–5) `jointDeriv`s of
   any `RingSmooth` linear-in-noise observable — demonstrating that **at most `r = 2` derivatives**
   of `C_c` (never `r = 3`) enter `E[D_w D_v R_noise]`!
4. **`abs_jointDeriv_jointDerivRDet_le_of_liu_5_1` (`eq:res1`, `t = 1`, deterministic part):**
   Pointwise-in-`ω_ring` `[Liu, Prop. 5.1]` bound on `|jointDeriv v (fun p => jointDerivRDet u F p.1) p|`.
5. **`abs_integral_jointDeriv_jointDerivRNoise_le_of_liu_5_1` (`eq:res1`, `t = 1`, noise part):**
   Exact `[Liu, Prop. 5.1]` bound on `|∫ p, jointDeriv v (jointDerivRNoise u F) p ∂(jointCellMeasure M C)|`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. `jointDeriv` on Ring-Only & Linear-in-Noise Observables -/

/-- For any ring-only observable `fun p => f p.1`, `jointDeriv` reduces identically to `ringDeriv`. -/
public lemma jointDeriv_of_ringOnly (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv : ∀ x, IsInLieAlg M (v x))
    (v_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (dSv_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (f : ({x // x ∈ ringSites R L} → M.G) → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    jointDeriv M C h T v hv v_anc dSv_anc (fun q => f q.1) p =
      ringDeriv M v hv f p.1 := by
  unfold jointDeriv ringDeriv
  have hzero : ∀ idx : CellNoiseIdx M L,
      deriv (fun _ : ℝ => f p.1) (p.2 idx) = 0 := fun _ => deriv_const _ _
  simp_rw [hzero, mul_zero, Finset.sum_const_zero, add_zero]

/-- Linear-in-noise observable `L⁻¹ ∑_c ⟨v_c(p.1), n_c⟩` on `ring × noise`. -/
noncomputable def linearNoiseObs (M : PCMGroupRep) (R L : ℕ)
    (v : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) : ℝ :=
  (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
    dotProduct (v p.1 c) (fun i => p.2 (c, finProdFinEquiv.symm i))

/-- Every `linearNoiseObs` with `RingSmooth` coefficients has mean ZERO on `jointCellMeasure M C`! -/
public theorem integral_linearNoiseObs_eq_zero (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (v : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ)
    (hv_sm : ∀ c i, RingSmooth M R L (fun ω => v ω c i)) :
    ∫ p, linearNoiseObs M R L v p ∂(jointCellMeasure M C) = 0 := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  let coeff : ({x // x ∈ ringSites R L} → M.G) → CellNoiseIdx M L → ℝ :=
    fun ω idx => v ω idx.1 (finProdFinEquiv idx.2)
  have hrew : ∀ p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ),
      linearNoiseObs M R L v p = (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx := fun p => by
    unfold linearNoiseObs
    congr 1; symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [dotProduct, coeff]
    exact (Equiv.sum_comp finProdFinEquiv.symm (fun j : Fin 2 × Fin M.dim =>
      v p.1 c (finProdFinEquiv j) * p.2 (c, j))).symm.trans (by
      refine Finset.sum_congr rfl fun i _ => ?_; simp only [Equiv.apply_symm_apply])
  have hInt : Integrable (linearNoiseObs M R L v) ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) := by
    have hfun : linearNoiseObs M R L v =
        fun p => (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx := funext hrew
    rw [hfun]
    refine (integrable_finsetSum Finset.univ fun idx _ => ?_).const_mul _
    have hc : Integrable (fun ω => coeff ω idx) (ringProbMeasure M C) :=
      (ringSmooth_continuous M R L (hv_sm idx.1 (finProdFinEquiv idx.2))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact hc.mul_prod (cellGaussian_integrable_coord M L idx)
  unfold jointCellMeasure
  rw [integral_prod _ hInt]
  have hinner : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
      ∫ n : CellNoiseIdx M L → ℝ, linearNoiseObs M R L v (ω_ring, n) ∂(cellGaussianMeasure M L) = 0 := fun ω_ring => by
    have hfun : (fun n => linearNoiseObs M R L v (ω_ring, n)) =
        fun n => (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff ω_ring idx * n idx := funext fun n => hrew (ω_ring, n)
    rw [hfun, integral_const_mul, integral_cellGaussian_linear M L (coeff ω_ring), mul_zero]
  simp_rw [hinner, integral_zero]

/-- Exact `jointDeriv` of any `RingSmooth` `linearNoiseObs`: splits into a new `RingSmooth`
`linearNoiseObs` (`∂_v w_c + A_{v,c}ᵀ w_c`) plus a ring-only shift `L⁻² ∑_c ⟨w_c, C_c (d_S v)_c⟩`! -/
public theorem jointDeriv_linearNoiseObs_eq (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv : ∀ x, IsInLieAlg M (v x))
    (v_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (dSv_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (w : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ)
    (hw_sm : ∀ c i, RingSmooth M R L (fun ω => w ω c i))
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    let w' : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun ω c i =>
        ringDeriv M v hv (fun ω' => w ω' c i) ω +
          ((adMatrix M T (v_anc c)).transpose.mulVec (w ω c)) i
    jointDeriv M C h T v hv v_anc dSv_anc (linearNoiseObs M R L w) p =
      linearNoiseObs M R L w' p +
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (w p.1 c)
          ((subcellSqrtMat M C h T p.1 c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm)) := by
  intro w'
  -- Step 1: Ring derivative of `linearNoiseObs` at `t = 0`
  have hring : HasDerivAt (fun t : ℝ => linearNoiseObs M R L w (ringRotFlow M v hv t p.1, p.2))
      ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (fun i => ringDeriv M v hv (fun ω' => w ω' c i) p.1)
          (fun i => p.2 (c, finProdFinEquiv.symm i))) 0 := by
    unfold linearNoiseObs
    refine (HasDerivAt.fun_sum fun c _ => ?_).const_mul (L : ℝ)⁻¹
    unfold dotProduct
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hd := ringSmooth_hasDerivAt_ringRot M v hv (hw_sm c i) p.1 0
    simp only [ringRotFlow_zero] at hd
    exact hd.mul_const _
  -- Step 2: Noise partial derivative `∂_{n idx} (linearNoiseObs)`
  have hnoise : ∀ idx : CellNoiseIdx M L,
      deriv (fun s : ℝ => linearNoiseObs M R L w (p.1, Function.update p.2 idx s)) (p.2 idx) =
        (L : ℝ)⁻¹ * w p.1 idx.1 (finProdFinEquiv idx.2) := by
    intro idx
    have hfun : (fun s : ℝ => linearNoiseObs M R L w (p.1, Function.update p.2 idx s)) =
        fun s => (L : ℝ)⁻¹ * (w p.1 idx.1 (finProdFinEquiv idx.2) * s +
          ∑ idx' ∈ Finset.univ.erase idx, w p.1 idx'.1 (finProdFinEquiv idx'.2) * p.2 idx') := by
      funext s
      unfold linearNoiseObs
      congr 1
      have hrew : (∑ c : Fin L × Fin L,
            dotProduct (w p.1 c) (fun i => Function.update p.2 idx s (c, finProdFinEquiv.symm i))) =
          ∑ idx' : CellNoiseIdx M L,
            w p.1 idx'.1 (finProdFinEquiv idx'.2) * Function.update p.2 idx s idx' := by
        symm; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [dotProduct]
        exact (Equiv.sum_comp finProdFinEquiv.symm (fun j : Fin 2 × Fin M.dim =>
          w p.1 c (finProdFinEquiv j) * Function.update p.2 idx s (c, j))).symm.trans (by
          refine Finset.sum_congr rfl fun i _ => ?_; simp only [Equiv.apply_symm_apply])
      rw [hrew, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun idx' hidx' => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hidx')]
    rw [hfun]
    have hd : HasDerivAt
        (fun s : ℝ => (L : ℝ)⁻¹ * (w p.1 idx.1 (finProdFinEquiv idx.2) * s +
          ∑ idx' ∈ Finset.univ.erase idx, w p.1 idx'.1 (finProdFinEquiv idx'.2) * p.2 idx'))
        ((L : ℝ)⁻¹ * (w p.1 idx.1 (finProdFinEquiv idx.2) * 1 + 0)) (p.2 idx) :=
      (((hasDerivAt_id (p.2 idx)).const_mul _).add (hasDerivAt_const _ _)).const_mul _
    simpa only [mul_one, add_zero] using hd.deriv
  unfold jointDeriv
  rw [hring.deriv]
  simp_rw [hnoise, add_mul, Finset.sum_add_distrib]
  -- Simplify the skew sum `∑ idx, (∑ idx', jointBlockSkewMat idx idx' * n idx') * (L⁻¹ * w idx)`
  have hskew_sum :
      (∑ idx : CellNoiseIdx M L,
        (∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T v_anc idx idx' * p.2 idx') *
          ((L : ℝ)⁻¹ * w p.1 idx.1 (finProdFinEquiv idx.2))) =
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct ((adMatrix M T (v_anc c)).transpose.mulVec (w p.1 c))
          (fun i => p.2 (c, finProdFinEquiv.symm i)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hinner : ∀ a : Fin 2 × Fin M.dim,
        (∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T v_anc (c, a) idx' * p.2 idx') =
        ∑ j : Fin (2 * M.dim),
          adMatrix M T (v_anc c) (finProdFinEquiv a) j * p.2 (c, finProdFinEquiv.symm j) := fun a => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
      · rw [← Equiv.sum_comp finProdFinEquiv.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [jointBlockSkewMat, Matrix.of_apply, ↓reduceIte, Equiv.apply_symm_apply]
      · intro c' _ hc'
        refine Finset.sum_eq_zero fun b _ => ?_
        simp only [jointBlockSkewMat, Matrix.of_apply, Ne.symm hc', ↓reduceIte, zero_mul]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    simp_rw [hinner]
    rw [← Equiv.sum_comp finProdFinEquiv.symm]
    simp only [Equiv.apply_symm_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  -- Simplify the shift sum `∑ idx, (L⁻¹ * (C_c dSv_anc) idx) * (L⁻¹ * w idx)`
  have hshift_sum :
      (∑ idx : CellNoiseIdx M L,
        (L : ℝ)⁻¹ * (subcellSqrtMat M C h T p.1 idx.1).mulVec ((dSv_anc idx.1) ∘ finProdFinEquiv.symm)
            (finProdFinEquiv idx.2) *
          ((L : ℝ)⁻¹ * w p.1 idx.1 (finProdFinEquiv idx.2))) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (w p.1 c)
          ((subcellSqrtMat M C h T p.1 c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv.symm]
    simp only [Equiv.apply_symm_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hskew_sum, hshift_sum]
  -- Combine the two linear-in-noise terms into `linearNoiseObs M R L w' p`
  have hlin_combine :
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (fun i => ringDeriv M v hv (fun ω' => w ω' c i) p.1)
          (fun i => p.2 (c, finProdFinEquiv.symm i)) +
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct ((adMatrix M T (v_anc c)).transpose.mulVec (w p.1 c))
          (fun i => p.2 (c, finProdFinEquiv.symm i)) =
      linearNoiseObs M R L w' p := by
    unfold linearNoiseObs
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    simp only [dotProduct, w', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith only [hlin_combine]

/-- Exact expectation of 1st `jointDeriv` of any `RingSmooth` `linearNoiseObs` (`eq:covclaim`, `t = 1`):
`∫ p, jointDeriv v (linearNoiseObs w) p = L⁻² ∑_c ringExpect M C (fun ω => ⟨w_c(ω), C_c(ω) (d_S v)_c⟩)`! -/
public theorem integral_jointDeriv_linearNoiseObs_eq
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv : ∀ x, IsInLieAlg M (v x))
    (v_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (dSv_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (w : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ)
    (hw_sm : ∀ c i, RingSmooth M R L (fun ω => w ω c i)) :
    (∫ p, jointDeriv M C h T v hv v_anc dSv_anc (linearNoiseObs M R L w) p ∂(jointCellMeasure M C)) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        ringExpect M C (fun ω =>
          dotProduct (w ω c)
            ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))) := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  let w' : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
    fun ω c i =>
      ringDeriv M v hv (fun ω' => w ω' c i) ω +
        ((adMatrix M T (v_anc c)).transpose.mulVec (w ω c)) i
  have hw'_sm : ∀ c i, RingSmooth M R L (fun ω => w' ω c i) := fun c i => by
    refine ringSmooth_add M R L (ringSmooth_ringDeriv M v hv (hw_sm c i)) ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact ringSmooth_sum M R L Finset.univ _ fun j _ =>
      ringSmooth_mul M R L (ringSmooth_const M R L _) (hw_sm c j)
  let shift : ({x // x ∈ ringSites R L} → M.G) → ℝ := fun ω =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      dotProduct (w ω c) ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))
  have hshift_sm : RingSmooth M R L shift := by
    refine ringSmooth_mul M R L (ringSmooth_const M R L _) (ringSmooth_sum M R L Finset.univ _ fun c _ => ?_)
    simp only [dotProduct, Matrix.mulVec]
    refine ringSmooth_sum M R L Finset.univ _ fun i _ =>
      ringSmooth_mul M R L (hw_sm c i) (ringSmooth_sum M R L Finset.univ _ fun j _ =>
        ringSmooth_mul M R L (ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c i j)
          (ringSmooth_const M R L _))
  have hfun : (fun p => jointDeriv M C h T v hv v_anc dSv_anc (linearNoiseObs M R L w) p) =
      fun p => linearNoiseObs M R L w' p + shift p.1 :=
    funext fun p => jointDeriv_linearNoiseObs_eq M C h T v hv v_anc dSv_anc w hw_sm p
  have hlin_poly : JointSmoothPoly M R L (linearNoiseObs M R L w') := by
    unfold linearNoiseObs
    refine jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _)
      (jointSmoothPoly_sum M R L Finset.univ _ fun c _ =>
        jointSmoothPoly_sum M R L Finset.univ _ fun i _ =>
          jointSmoothPoly_mul M R L (jointSmoothPoly_of_ringSmooth M R L (hw'_sm c i))
            (jointSmoothPoly_noiseCoord M R L (c, finProdFinEquiv.symm i)))
  have hI1 : Integrable (linearNoiseObs M R L w') (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C hlin_poly
  have hI2 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) => shift p.1)
      (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_of_ringSmooth M R L hshift_sm)
  rw [hfun, integral_add hI1 hI2, integral_linearNoiseObs_eq_zero M hR hL C w' hw'_sm, zero_add]
  unfold jointCellMeasure
  rw [integral_prod _ hI2]
  simp_rw [integral_const, probReal_univ, one_smul]
  rw [integral_ringProbMeasure_eq_ringExpect M C shift]
  -- Pull `L⁻² * ∑_c` outside `ringExpect M C`
  dsimp only [shift]
  have hcell_cont : ∀ c : Fin L × Fin L, Continuous (fun ω =>
      dotProduct (w ω c) ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))) := fun c => by
    refine ringSmooth_continuous M R L ?_
    simp only [dotProduct, Matrix.mulVec]
    exact ringSmooth_sum M R L Finset.univ _ fun i _ =>
      ringSmooth_mul M R L (hw_sm c i) (ringSmooth_sum M R L Finset.univ _ fun j _ =>
        ringSmooth_mul M R L (ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c i j)
          (ringSmooth_const M R L _))
  rw [← integral_ringProbMeasure_eq_ringExpect M C, integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun c _ => integral_ringProbMeasure_eq_ringExpect M C _
  · intro c _
    exact (hcell_cont c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Exact expectation of 2nd `jointDeriv` of any `RingSmooth` `linearNoiseObs` (Terms 3–5, `t = 2`):
involves ONLY 1st ring derivatives of `w` and `C_c` (i.e. AT MOST `r = 2` derivatives of `C_c` for
`R_noise` — NEVER `r = 3`!)! -/
public theorem integral_jointDeriv_jointDeriv_linearNoiseObs_eq
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (v₁ v₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv₁ : ∀ x, IsInLieAlg M (v₁ x)) (hv₂ : ∀ x, IsInLieAlg M (v₂ x))
    (v₁_anc v₂_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (dSv₁_anc dSv₂_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (w : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ)
    (hw_sm : ∀ c i, RingSmooth M R L (fun ω => w ω c i)) :
    let w' : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun ω c i =>
        ringDeriv M v₁ hv₁ (fun ω' => w ω' c i) ω +
          ((adMatrix M T (v₁_anc c)).transpose.mulVec (w ω c)) i
    (∫ p, jointDeriv M C h T v₂ hv₂ v₂_anc dSv₂_anc
        (jointDeriv M C h T v₁ hv₁ v₁_anc dSv₁_anc (linearNoiseObs M R L w)) p ∂(jointCellMeasure M C)) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        ringExpect M C (fun ω =>
          dotProduct (w' ω c)
            ((subcellSqrtMat M C h T ω c).mulVec ((dSv₂_anc c) ∘ finProdFinEquiv.symm)) +
          ringDeriv M v₂ hv₂ (fun ω' =>
            dotProduct (w ω' c)
              ((subcellSqrtMat M C h T ω' c).mulVec ((dSv₁_anc c) ∘ finProdFinEquiv.symm))) ω) := by
  intro w'
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hw'_sm : ∀ c i, RingSmooth M R L (fun ω => w' ω c i) := fun c i => by
    refine ringSmooth_add M R L (ringSmooth_ringDeriv M v₁ hv₁ (hw_sm c i)) ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact ringSmooth_sum M R L Finset.univ _ fun j _ =>
      ringSmooth_mul M R L (ringSmooth_const M R L _) (hw_sm c j)
  let shift_c : Fin L × Fin L → ({x // x ∈ ringSites R L} → M.G) → ℝ := fun c ω =>
    dotProduct (w ω c) ((subcellSqrtMat M C h T ω c).mulVec ((dSv₁_anc c) ∘ finProdFinEquiv.symm))
  have hshift_c_sm : ∀ c, RingSmooth M R L (shift_c c) := fun c => by
    simp only [shift_c, dotProduct, Matrix.mulVec]
    exact ringSmooth_sum M R L Finset.univ _ fun i _ =>
      ringSmooth_mul M R L (hw_sm c i) (ringSmooth_sum M R L Finset.univ _ fun j _ =>
        ringSmooth_mul M R L (ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c i j)
          (ringSmooth_const M R L _))
  let shift : ({x // x ∈ ringSites R L} → M.G) → ℝ := fun ω =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, shift_c c ω
  have hshift_sm : RingSmooth M R L shift :=
    ringSmooth_mul M R L (ringSmooth_const M R L _) (ringSmooth_sum M R L Finset.univ _ fun c _ => hshift_c_sm c)
  have hD1_eq : jointDeriv M C h T v₁ hv₁ v₁_anc dSv₁_anc (linearNoiseObs M R L w) =
      fun p => linearNoiseObs M R L w' p + shift p.1 :=
    funext fun p => jointDeriv_linearNoiseObs_eq M C h T v₁ hv₁ v₁_anc dSv₁_anc w hw_sm p
  have hlin_poly : JointSmoothPoly M R L (linearNoiseObs M R L w') := by
    unfold linearNoiseObs
    refine jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _)
      (jointSmoothPoly_sum M R L Finset.univ _ fun c _ =>
        jointSmoothPoly_sum M R L Finset.univ _ fun i _ =>
          jointSmoothPoly_mul M R L (jointSmoothPoly_of_ringSmooth M R L (hw'_sm c i))
            (jointSmoothPoly_noiseCoord M R L (c, finProdFinEquiv.symm i)))
  have hsh_poly : JointSmoothPoly M R L (fun p => shift p.1) :=
    jointSmoothPoly_of_ringSmooth M R L hshift_sm
  have hD2_eq : ∀ p,
      jointDeriv M C h T v₂ hv₂ v₂_anc dSv₂_anc
        (jointDeriv M C h T v₁ hv₁ v₁_anc dSv₁_anc (linearNoiseObs M R L w)) p =
      jointDeriv M C h T v₂ hv₂ v₂_anc dSv₂_anc (linearNoiseObs M R L w') p +
        ringDeriv M v₂ hv₂ shift p.1 := fun p => by
    rw [hD1_eq]
    unfold jointDeriv
    have hring_w' : HasDerivAt (fun t : ℝ => linearNoiseObs M R L w' (ringRotFlow M v₂ hv₂ t p.1, p.2))
        (deriv (fun t : ℝ => linearNoiseObs M R L w' (ringRotFlow M v₂ hv₂ t p.1, p.2)) 0) 0 := by
      have hd : HasDerivAt (fun t : ℝ => linearNoiseObs M R L w' (ringRotFlow M v₂ hv₂ t p.1, p.2))
          ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
            dotProduct (fun i => ringDeriv M v₂ hv₂ (fun ω' => w' ω' c i) p.1)
              (fun i => p.2 (c, finProdFinEquiv.symm i))) 0 := by
        unfold linearNoiseObs
        refine (HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun i _ => ?_).const_mul (L : ℝ)⁻¹
        have h1 := ringSmooth_hasDerivAt_ringRot M v₂ hv₂ (hw'_sm c i) p.1 0
        simp only [ringRotFlow_zero] at h1
        exact h1.mul_const _
      rw [hd.deriv]; exact hd
    have hring_sh : HasDerivAt (fun t : ℝ => shift (ringRotFlow M v₂ hv₂ t p.1))
        (ringDeriv M v₂ hv₂ shift p.1) 0 := by
      have h1 := ringSmooth_hasDerivAt_ringRot M v₂ hv₂ hshift_sm p.1 0
      simpa [ringRotFlow_zero] using h1
    have hring_add : deriv (fun t : ℝ => linearNoiseObs M R L w' (ringRotFlow M v₂ hv₂ t p.1, p.2) +
          shift (ringRotFlow M v₂ hv₂ t p.1)) 0 =
        deriv (fun t : ℝ => linearNoiseObs M R L w' (ringRotFlow M v₂ hv₂ t p.1, p.2)) 0 +
        ringDeriv M v₂ hv₂ shift p.1 := (hring_w'.add hring_sh).deriv
    have hnoise_add : ∀ idx : CellNoiseIdx M L,
        deriv (fun s : ℝ => linearNoiseObs M R L w' (p.1, Function.update p.2 idx s) + shift p.1) (p.2 idx) =
        deriv (fun s : ℝ => linearNoiseObs M R L w' (p.1, Function.update p.2 idx s)) (p.2 idx) := fun idx =>
      deriv_add_const (shift p.1)
    rw [hring_add]
    simp_rw [hnoise_add]
    ring
  have hI1 : Integrable (jointDeriv M C h T v₂ hv₂ v₂_anc dSv₂_anc (linearNoiseObs M R L w'))
      (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C
      (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup v₂ hv₂ v₂_anc dSv₂_anc hlin_poly)
  have hI2 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
      ringDeriv M v₂ hv₂ shift p.1) (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C
      (jointSmoothPoly_of_ringSmooth M R L (ringSmooth_ringDeriv M v₂ hv₂ hshift_sm))
  simp_rw [hD2_eq]
  rw [integral_add hI1 hI2,
    integral_jointDeriv_linearNoiseObs_eq M hM hβ hh hR hL C T hskew horth hexp hsup v₂ hv₂ v₂_anc dSv₂_anc w' hw'_sm]
  have hshift_deriv : ∀ ω, ringDeriv M v₂ hv₂ shift ω =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ringDeriv M v₂ hv₂ (shift_c c) ω := fun ω => by
    have hd : HasDerivAt (fun t : ℝ => shift (ringRotFlow M v₂ hv₂ t ω))
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ringDeriv M v₂ hv₂ (shift_c c) ω) 0 := by
      refine (HasDerivAt.fun_sum fun c _ => ?_).const_mul ((L : ℝ) ^ 2)⁻¹
      have h1 := ringSmooth_hasDerivAt_ringRot M v₂ hv₂ (hshift_c_sm c) ω 0
      simpa [ringRotFlow_zero] using h1
    exact hd.deriv
  have h2_eq : (∫ p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ),
        ringDeriv M v₂ hv₂ shift p.1 ∂(jointCellMeasure M C)) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ringExpect M C (ringDeriv M v₂ hv₂ (shift_c c)) := by
    unfold jointCellMeasure
    rw [integral_prod _ hI2]
    simp_rw [integral_const, probReal_univ, one_smul, hshift_deriv]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun c _ => integral_ringProbMeasure_eq_ringExpect M C _
    · intro c _
      exact (ringSmooth_continuous M R L (ringSmooth_ringDeriv M v₂ hv₂ (hshift_c_sm c))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [h2_eq, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun c _ => ?_
  rw [← integral_ringProbMeasure_eq_ringExpect M C, ← integral_ringProbMeasure_eq_ringExpect M C,
    ← integral_ringProbMeasure_eq_ringExpect M C, ← integral_add]
  · refine (ringSmooth_continuous M R L ?_).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [dotProduct, Matrix.mulVec]
    exact ringSmooth_sum M R L Finset.univ _ fun i _ =>
      ringSmooth_mul M R L (hw'_sm c i) (ringSmooth_sum M R L Finset.univ _ fun j _ =>
        ringSmooth_mul M R L (ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c i j)
          (ringSmooth_const M R L _))
  · exact (ringSmooth_continuous M R L (ringSmooth_ringDeriv M v₂ hv₂ (hshift_c_sm c))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-! ### 2. Concrete `eq:res1` (`t = 1`) Deterministic Bound: `|D_v R_det(u, F)|` -/

/-- Exact `t = 1` deterministic bound (`eq:res1`, `v1.tex:492–505`):
`|jointDeriv v (fun p => jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ p.1) p|`
bounded pointwise in `ω_ring` directly from `[Liu, Prop. 5.1]` (`abs_subcellFieldHessianBilin_deriv_le_of_liu_5_1`)! -/
public theorem abs_jointDeriv_jointDerivRDet_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_8 : ℝ, 0 < C_8 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L)) (h : ℝ)
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hskew : ∀ a, (T a)ᴴ = -T a)
        (_horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (_hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (_hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (u v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hv : ∀ x, IsInLieAlg M (v x))
        (_hv_bdry : ∀ x ∈ cellBoundary (R * L), v x = 0)
        (v_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (dSv_anc dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
        (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hdSu₁ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e))
        (_hdSu₂ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e))
        (_hF₁ : ∀ e, IsInLieAlg M (F₁ e)) (_hF₂ : ∀ e, IsInLieAlg M (F₂ e))
        (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)),
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        |jointDeriv M C h T v hv v_anc dSv_anc
          (fun q => jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ q.1) p| ≤
          32 * M_sc * (1 + M_sc ^ 2) *
            (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (staggeredCellC1Norm R
                  (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
                  (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
               staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R
                  (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
                  (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
              (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
                (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
                (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))) := by
  obtain ⟨C_8, hC8_pos, hH1⟩ := abs_subcellFieldHessianBilin_deriv_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  refine ⟨C_8, hC8_pos, fun β hβ R L hR hL C h T hskew horth hexp hspan hclosed
      u v hv hv_bdry v_anc dSv_anc dSu_anc F_anc F₁ F₂ hdSu₁ hdSu₂ hF₁ hF₂ p => ?_⟩
  rw [jointDeriv_of_ringOnly]
  have hmem_span : ∀ X, IsInLieAlg M X → X ∈ Submodule.span ℝ (Set.range T) := fun X hX => hspan X hX.1 hX.2
  have hsub_lie : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (X - Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.sub_mem _ (hmem_span X hX) (hmem_span Y hY))
  have hlc_lie : ∀ a : Fin 2 × Fin M.dim → ℝ,
      IsInLieAlg M (linCombPair T a).1 ∧ IsInLieAlg M (linCombPair T a).2 := fun a => by
    unfold linCombPair
    constructor <;> dsimp only <;> refine mem_span_isInLieAlg M T hskew horth hexp
      (Submodule.sum_mem _ fun b _ => ?_)
    · change (a (0, b) : ℝ) • T b ∈ Submodule.span ℝ (Set.range T)
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))
    · change (a (1, b) : ℝ) • T b ∈ Submodule.span ℝ (Set.range T)
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))
  have hBu_lie : ∀ (A₁ A₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ e, IsInLieAlg M (A₁ e)) → (∀ e, IsInLieAlg M (A₂ e)) →
      (∀ e, IsInLieAlg M ((endpointAvgBracketField v A₁ A₂).1 e)) ∧
      (∀ e, IsInLieAlg M ((endpointAvgBracketField v A₁ A₂).2 e)) := fun A₁ A₂ hA₁ hA₂ => by
    unfold endpointAvgBracketField
    constructor <;> intro e <;> dsimp only <;> refine mem_span_isInLieAlg M T hskew horth hexp ?_
    · refine matAd_mem_span_of_closed T hclosed (hmem_span _ (hA₁ e)) ?_
      change (1 / 2 : ℝ) • (v e + v (e.1 + 1, e.2)) ∈ Submodule.span ℝ (Set.range T)
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem_span _ (hv _)) (hmem_span _ (hv _)))
    · refine matAd_mem_span_of_closed T hclosed (hmem_span _ (hA₂ e)) ?_
      change (1 / 2 : ℝ) • (v e + v (e.1, e.2 + 1)) ∈ Submodule.span ℝ (Set.range T)
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem_span _ (hv _)) (hmem_span _ (hv _)))
  have hdSv_lie : (∀ e, IsInLieAlg M ((discreteGradField (R * L) v).1 e)) ∧
      (∀ e, IsInLieAlg M ((discreteGradField (R * L) v).2 e)) := by
    unfold discreteGradField
    constructor <;> intro e <;> refine mem_span_isInLieAlg M T hskew horth hexp ?_
    · change ((R * L : ℕ) : ℝ) • (v (e.1 + 1, e.2) - v e) ∈ Submodule.span ℝ (Set.range T)
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem_span _ (hv _)) (hmem_span _ (hv _)))
    · change ((R * L : ℕ) : ℝ) • (v (e.1, e.2 + 1) - v e) ∈ Submodule.span ℝ (Set.range T)
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem_span _ (hv _)) (hmem_span _ (hv _)))
  -- Rewrite each subcell term of `jointDerivRDet` as sum of two bilinear forms
  have hcell_split : ∀ (c : Fin L × Fin L) (ω : {x // x ∈ ringSites R L} → M.G),
      (pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
          (fun q => F₁ (subcellShiftSite R c q))
          (fun q => F₂ (subcellShiftSite R c q)) -
        dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
          ((cellHessianMat M (restrictSubcell C ω c) T).mulVec ((dSu_anc c) ∘ finProdFinEquiv.symm))) =
      pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q))
          (fun q => F₂ (subcellShiftSite R c q)) +
      pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun _ => (linCombPair T (dSu_anc c)).1)
          (fun _ => (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
          (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2) := fun c ω => by
    rw [cellHessianMat_quad_eq_pinnedCellHessianBilin, ← pinnedCellFieldHessianBilin_const]
    have hL1 := pinnedCellFieldHessianBilin_sum_left M (restrictSubcell C ω c) (ι := Fin 2)
      (fun i => if i = 0 then (1 : ℝ) else -1)
      (fun i q => if i = 0 then (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
                  else (linCombPair T (dSu_anc c)).1)
      (fun i q => if i = 0 then (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
                  else (linCombPair T (dSu_anc c)).2)
      (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
    simp_rw [Fin.sum_univ_two] at hL1
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      one_mul, neg_mul, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at hL1
    have hR1 := pinnedCellFieldHessianBilin_sum_left M (restrictSubcell C ω c) (ι := Fin 2)
      (fun i => if i = 0 then (1 : ℝ) else -1)
      (fun i q => if i = 0 then F₁ (subcellShiftSite R c q) else (linCombPair T (F_anc c)).1)
      (fun i q => if i = 0 then F₂ (subcellShiftSite R c q) else (linCombPair T (F_anc c)).2)
      (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
    simp_rw [Fin.sum_univ_two] at hR1
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      one_mul, neg_mul, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at hR1
    have hsym : ∀ A₁ A₂ B₁ B₂,
        pinnedCellFieldHessianBilin M (restrictSubcell C ω c) A₁ A₂ B₁ B₂ =
        pinnedCellFieldHessianBilin M (restrictSubcell C ω c) B₁ B₂ A₁ A₂ := fun A₁ A₂ B₁ B₂ => by
      simp_rw [pinnedCellFieldHessianBilin_eq_split]
      have hK : pinnedCellFieldContactBilin M (restrictSubcell C ω c) A₁ A₂ B₁ B₂ =
          pinnedCellFieldContactBilin M (restrictSubcell C ω c) B₁ B₂ A₁ A₂ := by
        funext ω'; unfold pinnedCellFieldContactBilin
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun e _ => by rw [add_comm (A₁ e * B₁ e)]
        · refine Finset.sum_congr rfl fun e _ => by rw [add_comm (A₂ e * B₂ e)]
      have hmul : (fun ω' => pinnedCellCurrentOfField M (restrictSubcell C ω c) A₁ A₂ ω' *
            pinnedCellCurrentOfField M (restrictSubcell C ω c) B₁ B₂ ω') =
          fun ω' => pinnedCellCurrentOfField M (restrictSubcell C ω c) B₁ B₂ ω' *
            pinnedCellCurrentOfField M (restrictSubcell C ω c) A₁ A₂ ω' := funext fun _ => mul_comm _ _
      rw [hK, hmul]; ring
    have hsym_F : pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
        (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
        (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
        (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2) =
      pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
        (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
        (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)
        (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) := hsym _ _ _ _
    have hsym_F2 : pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
        (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
        (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) =
      pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
        (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
        (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) := hsym _ _ _ _
    have hsym_F3 : pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
        (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
        (fun _ => (linCombPair T (F_anc c)).1) (fun _ => (linCombPair T (F_anc c)).2) =
      pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
        (fun _ => (linCombPair T (F_anc c)).1) (fun _ => (linCombPair T (F_anc c)).2)
        (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) := hsym _ _ _ _
    linarith only [hL1, hR1, hsym_F, hsym_F2, hsym_F3]
  -- Differentiate each subcell's two bilinear terms via `hasDerivAt_subcellFieldHessianBilin_ringRot_gen`
  have hcell_hd : ∀ c : Fin L × Fin L,
      ∃ d1 d2 : ℝ,
        HasDerivAt (fun t : ℝ =>
          pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M v hv t p.1) c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
              (fun q => F₁ (subcellShiftSite R c q))
              (fun q => F₂ (subcellShiftSite R c q)) -
            dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
              ((cellHessianMat M (restrictSubcell C (ringRotFlow M v hv t p.1) c) T).mulVec
                ((dSu_anc c) ∘ finProdFinEquiv.symm))) (d1 + d2) 0 ∧
        d1 = ringDeriv M v hv (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q))
          (fun q => F₂ (subcellShiftSite R c q))) p.1 ∧
        d2 = ringDeriv M v hv (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun _ => (linCombPair T (dSu_anc c)).1)
          (fun _ => (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
          (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) p.1 := by
    intro c
    have hmatch := subcell_hmatch_of_bdry (R := R) (L := L) hR hL c v hv_bdry
    have hd1 := hasDerivAt_subcellFieldHessianBilin_ringRot_gen M hR hL C c v
      (fun x => (discreteGradField (R * L) u).1 x - (linCombPair T (dSu_anc c)).1)
      (fun x => (discreteGradField (R * L) u).2 x - (linCombPair T (dSu_anc c)).2)
      F₁ F₂ hv hmatch p.1
    have hd2 := hasDerivAt_subcellFieldHessianBilin_ringRot_gen M hR hL C c v
      (fun _ => (linCombPair T (dSu_anc c)).1)
      (fun _ => (linCombPair T (dSu_anc c)).2)
      (fun x => F₁ x - (linCombPair T (F_anc c)).1)
      (fun x => F₂ x - (linCombPair T (F_anc c)).2)
      hv hmatch p.1
    refine ⟨_, _, ?_, hd1.deriv.symm, hd2.deriv.symm⟩
    have hfun : (fun t : ℝ =>
        pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M v hv t p.1) c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (fun q => F₁ (subcellShiftSite R c q))
            (fun q => F₂ (subcellShiftSite R c q)) -
          dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
            ((cellHessianMat M (restrictSubcell C (ringRotFlow M v hv t p.1) c) T).mulVec
              ((dSu_anc c) ∘ finProdFinEquiv.symm))) =
        fun t =>
          pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M v hv t p.1) c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
            (fun q => F₁ (subcellShiftSite R c q))
            (fun q => F₂ (subcellShiftSite R c q)) +
          pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M v hv t p.1) c)
            (fun _ => (linCombPair T (dSu_anc c)).1)
            (fun _ => (linCombPair T (dSu_anc c)).2)
            (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
            (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2) :=
      funext fun t => hcell_split c (ringRotFlow M v hv t p.1)
    rw [hfun]; exact hd1.add hd2
  choose d1 d2 hcd hd1_eq hd2_eq using hcell_hd
  have htot_deriv : ringDeriv M v hv (jointDerivRDet M C T u dSu_anc F_anc F₁ F₂) p.1 =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (d1 c + d2 c) := by
    unfold ringDeriv jointDerivRDet
    exact ((HasDerivAt.fun_sum fun c _ => hcd c).const_mul ((L : ℝ) ^ 2)⁻¹).deriv
  rw [htot_deriv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)]
  set L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
  have hcell_bd : ∀ c : Fin L × Fin L,
      |d1 c + d2 c| ≤
        32 * M_sc * (1 + M_sc ^ 2) *
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) := by
    intro c
    have hmatch := subcell_hmatch_of_bdry (R := R) (L := L) hR hL c v hv_bdry
    have hb1 := hH1 β hβ R L hR hL C c v
      (fun x => (discreteGradField (R * L) u).1 x - (linCombPair T (dSu_anc c)).1)
      (fun x => (discreteGradField (R * L) u).2 x - (linCombPair T (dSu_anc c)).2)
      F₁ F₂ hv hmatch
      (fun e => hsub_lie _ _ (hdSu₁ e) (hlc_lie (dSu_anc c)).1)
      (fun e => hsub_lie _ _ (hdSu₂ e) (hlc_lie (dSu_anc c)).2)
      hF₁ hF₂
      (hBu_lie _ _ (fun e => hsub_lie _ _ (hdSu₁ e) (hlc_lie (dSu_anc c)).1)
        (fun e => hsub_lie _ _ (hdSu₂ e) (hlc_lie (dSu_anc c)).2)).1
      (hBu_lie _ _ (fun e => hsub_lie _ _ (hdSu₁ e) (hlc_lie (dSu_anc c)).1)
        (fun e => hsub_lie _ _ (hdSu₂ e) (hlc_lie (dSu_anc c)).2)).2
      (hBu_lie _ _ hF₁ hF₂).1 (hBu_lie _ _ hF₁ hF₂).2
      hdSv_lie.1 hdSv_lie.2 p.1
    have hb2 := hH1 β hβ R L hR hL C c v
      (fun _ => (linCombPair T (dSu_anc c)).1)
      (fun _ => (linCombPair T (dSu_anc c)).2)
      (fun x => F₁ x - (linCombPair T (F_anc c)).1)
      (fun x => F₂ x - (linCombPair T (F_anc c)).2)
      hv hmatch
      (fun _ => (hlc_lie (dSu_anc c)).1)
      (fun _ => (hlc_lie (dSu_anc c)).2)
      (fun e => hsub_lie _ _ (hF₁ e) (hlc_lie (F_anc c)).1)
      (fun e => hsub_lie _ _ (hF₂ e) (hlc_lie (F_anc c)).2)
      (hBu_lie _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).1
      (hBu_lie _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).2
      (hBu_lie _ _ (fun e => hsub_lie _ _ (hF₁ e) (hlc_lie (F_anc c)).1)
        (fun e => hsub_lie _ _ (hF₂ e) (hlc_lie (F_anc c)).2)).1
      (hBu_lie _ _ (fun e => hsub_lie _ _ (hF₁ e) (hlc_lie (F_anc c)).1)
        (fun e => hsub_lie _ _ (hF₂ e) (hlc_lie (F_anc c)).2)).2
      hdSv_lie.1 hdSv_lie.2 p.1
    dsimp only at hb1 hb2
    rw [← hd1_eq c] at hb1
    rw [← hd2_eq c] at hb2
    have htri := le_trans (abs_add_le (d1 c) (d2 c)) (add_le_add hb1 hb2)
    have hring :
        32 * M_sc * (1 + M_sc ^ 2) *
          staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) +
        32 * M_sc * (1 + M_sc ^ 2) *
          staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R
            (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
            (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) =
        32 * M_sc * (1 + M_sc ^ 2) *
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) := by ring
    linarith only [htri, hring]
  have hsum := le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcell_bd c)
  have hfactor :
      (∑ c : Fin L × Fin L,
        32 * M_sc * (1 + M_sc ^ 2) *
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q)))) =
      32 * M_sc * (1 + M_sc ^ 2) * ∑ c : Fin L × Fin L,
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
  rw [hfactor] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)
  linarith only [hmul]

/-! ### 3. Concrete `eq:res1` (`t = 1`) Noise Expectation Bound: `|E[D_v R_noise(u, F)]|` -/

/-- Exact `t = 1` noise expectation bound (`eq:res1`, `v1.tex:492–506`, needed directly for `eq:covclaim`):
`|∫ p, jointDeriv v (jointDerivRNoise u F) p ∂(jointCellMeasure M C)|`
bounded directly from `[Liu, Prop. 5.1]` (`subcellSqrtResidual_frob_le_of_liu_5_1` +
`dotProduct_subcellSqrtMat_mulVec_sq_le`), with NO `0 ≤ H_c` assumed! -/
public theorem abs_integral_jointDeriv_jointDerivRNoise_le_of_liu_5_1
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
        (u v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hu : ∀ x, IsInLieAlg M (u x))
        (_hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
        (hv : ∀ x, IsInLieAlg M (v x))
        (v_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (dSv_anc F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
        let u_anc := fun c : Fin L × Fin L => u (subcellShiftSite R c (0, 0))
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        |∫ p, jointDeriv M C h T v hv v_anc dSv_anc
          (jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc) p ∂(jointCellMeasure M C)| ≤
          ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
            let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
            let dsvc : Fin (2 * M.dim) → ℝ := (dSv_anc c) ∘ finProdFinEquiv.symm
            let Ac := adMatrix M T (u_anc c)
            let dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (E_sc * dSuc * Real.sqrt (dotProduct fc fc) +
              Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
                Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc))) *
            (Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) * Real.sqrt (dotProduct dsvc dsvc)) := by
  obtain ⟨C_8, C_2, hC8_pos, hC2_pos, hE_bd⟩ := subcellSqrtResidual_frob_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  obtain ⟨C_2', hC2'_pos, hH_bd⟩ := abs_pinnedCellFieldHessianBilin_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  refine ⟨C_8, max C_2 C_2', hC8_pos, lt_of_lt_of_le hC2_pos (le_max_left _ _),
    fun β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup u v hu hbdry hv v_anc dSv_anc F_anc BuF_anc => ?_⟩
  set u_anc := fun c : Fin L × Fin L => u (subcellShiftSite R c (0, 0))
  set L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
  set H_sc : ℝ := β + (max C_2 C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
  set E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith)
  have hHsc_ge : β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 ≤ H_sc := by
    have h1 : C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) ≤
        max C_2 C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlog_nn
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    dsimp only [H_sc]; linarith only [hsq]
  have hHsc_ge' : β + (C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 ≤ H_sc := by
    have h1 : C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) ≤
        max C_2 C_2' * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hlog_nn
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    dsimp only [H_sc]; linarith only [hsq]
  let w : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ := fun ω c =>
    let Cc := subcellSqrtMat M C h T ω c
    let Ac := adMatrix M T (u_anc c)
    let Ec := subcellSqrtDeriv M C h T u hu ω c - (Ac * Cc - Cc * Ac)
    let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
    let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
    Ec.transpose.mulVec fc + Cc.mulVec (-(Ac.mulVec fc) - bfc)
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  have hRNoise_eq : jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc = linearNoiseObs M R L w := by
    funext p; unfold jointDerivRNoise linearNoiseObs
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [w]
    rw [add_dotProduct]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · have hsym : ∀ i j, subcellSqrtMat M C h T p.1 c i j = subcellSqrtMat M C h T p.1 c j i := fun i j => by
        have h1 := congrFun (congrFun ((hspec c).1 p.1).eq j) i
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]; ring
  have hw_sm : ∀ c i, RingSmooth M R L (fun ω => w ω c i) := fun c i => by
    have hC_sm : ∀ a b, RingSmooth M R L (fun ω => subcellSqrtMat M C h T ω c a b) :=
      fun a b => ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c a b
    have hEc_sm : ∀ a b, RingSmooth M R L (fun ω =>
        (subcellSqrtDeriv M C h T u hu ω c -
          (adMatrix M T (u_anc c) * subcellSqrtMat M C h T ω c -
           subcellSqrtMat M C h T ω c * adMatrix M T (u_anc c))) a b) := fun a b => by
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      exact ringSmooth_sub M R L (ringSmooth_ringDeriv M u hu (hC_sm a b))
        (ringSmooth_sub M R L
          (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (ringSmooth_const M R L _) (hC_sm k b))
          (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hC_sm a k) (ringSmooth_const M R L _)))
    dsimp only [w]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact ringSmooth_add M R L
      (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hEc_sm k i) (ringSmooth_const M R L _))
      (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hC_sm i k) (ringSmooth_const M R L _))
  dsimp only
  rw [hRNoise_eq,
    integral_jointDeriv_linearNoiseObs_eq M hM hβ hh hR hL C T hskew horth hexp hsup v hv v_anc dSv_anc w hw_sm]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)]
  -- Bound `‖H_c‖_HS ≤ 2 d H_sc`
  have hH_frob : ∀ ω c, Real.sqrt (realFrobNormSq (cellHessianMat M (restrictSubcell C ω c) T)) ≤
      2 * (M.dim : ℝ) * H_sc := by
    intro ω c
    have hbasis_norm : ∀ i : Fin (2 * M.dim),
        staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) ≤ 1 := by
      intro i; unfold staggeredCellC1Norm basisPair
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
      · linarith only [hle_const (cellHorizEdges R) 1 (by norm_num), hle_const (cellVertEdges R) 0 (by norm_num)]
      · linarith only [hle_const (cellHorizEdges R) 0 (by norm_num), hle_const (cellVertEdges R) 1 (by norm_num)]
    have hbasis_lie : ∀ i : Fin (2 * M.dim),
        IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).1 ∧
        IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).2 := fun i => by
      unfold basisPair
      have hT : IsInLieAlg M (T (finProdFinEquiv.symm i).2) := ⟨hskew _, hexp _⟩
      have h0 : IsInLieAlg M 0 := mem_span_isInLieAlg M T hskew horth hexp (Submodule.zero_mem _)
      split_ifs <;> exact ⟨by assumption, by assumption⟩
    have hent : ∀ i j : Fin (2 * M.dim), |cellHessianMat M (restrictSubcell C ω c) T i j| ≤ H_sc := fun i j => by
      have hEq : cellHessianMat M (restrictSubcell C ω c) T i j =
          pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) := by
        simp only [cellHessianMat, Matrix.of_apply, pinnedCellFieldHessianBilin_const]
      rw [hEq]
      have hb := hH_bd β hβ R hR (restrictSubcell C ω c) _ _ _ _
        (fun _ => (hbasis_lie i).1) (fun _ => (hbasis_lie i).2)
        (fun _ => (hbasis_lie j).1) (fun _ => (hbasis_lie j).2)
      have h1 : staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
          staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) ≤ 1 := by
        have hm := mul_le_mul (hbasis_norm i) (hbasis_norm j) (staggeredCellC1Norm_nonneg R _ _) (by norm_num)
        linarith only [hm]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ H_sc)
      have h3 := mul_le_mul_of_nonneg_right hHsc_ge'
        (mul_nonneg
          (staggeredCellC1Norm_nonneg R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2))
          (staggeredCellC1Norm_nonneg R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)))
      rw [mul_assoc] at hb
      linarith only [hb, h2, h3]
    have hle : realFrobNormSq (cellHessianMat M (restrictSubcell C ω c) T) ≤ (2 * (M.dim : ℝ) * H_sc) ^ 2 := by
      unfold realFrobNormSq realFrobInner
      calc (∑ i : Fin (2 * M.dim), ∑ j : Fin (2 * M.dim),
              cellHessianMat M (restrictSubcell C ω c) T i j * cellHessianMat M (restrictSubcell C ω c) T i j)
          ≤ ∑ _i : Fin (2 * M.dim), ∑ _j : Fin (2 * M.dim), H_sc ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
            rw [sq_abs] at h1
            linarith only [h1, show cellHessianMat M (restrictSubcell C ω c) T i j *
              cellHessianMat M (restrictSubcell C ω c) T i j =
              cellHessianMat M (restrictSubcell C ω c) T i j ^ 2 by ring]
        _ = (2 * (M.dim : ℝ) * H_sc) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by positivity)] at hs
  -- Cauchy–Schwarz on `|dotProduct a b| ≤ √(dotProduct a a) * √(dotProduct b b)`
  have hdot_cs : ∀ (a b : Fin (2 * M.dim) → ℝ),
      |dotProduct a b| ≤ Real.sqrt (dotProduct a a) * Real.sqrt (dotProduct b b) := fun a b => by
    have h1 : |∑ i : Fin (2 * M.dim), a i * b i| ≤ ∑ i : Fin (2 * M.dim), |a i| * |b i| :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => by rw [abs_mul])
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin (2 * M.dim) => |a i|) (fun i => |b i|)
    simp_rw [sq_abs] at h3
    have hsq : (∑ i : Fin (2 * M.dim), a i * b i) ^ 2 ≤
        (∑ i : Fin (2 * M.dim), a i ^ 2) * (∑ i : Fin (2 * M.dim), b i ^ 2) := by
      rw [← sq_abs]; exact le_trans h2 h3
    have hda : (∑ i : Fin (2 * M.dim), a i ^ 2) = dotProduct a a :=
      Finset.sum_congr rfl fun i _ => by ring
    have hdb : (∑ i : Fin (2 * M.dim), b i ^ 2) = dotProduct b b :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hda, hdb] at hsq
    have hs := Real.sqrt_le_sqrt hsq
    have hda_nn : 0 ≤ dotProduct a a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hdb_nn : 0 ≤ dotProduct b b := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hda_nn] at hs
    exact hs
  -- Triangle inequality on `√(dotProduct (a + b) (a + b)) ≤ √(dotProduct a a) + √(dotProduct b b)`
  have hdot_tri : ∀ (a b : Fin (2 * M.dim) → ℝ),
      Real.sqrt (dotProduct (a + b) (a + b)) ≤
        Real.sqrt (dotProduct a a) + Real.sqrt (dotProduct b b) := fun a b => by
    have hda_nn : 0 ≤ dotProduct a a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hdb_nn : 0 ≤ dotProduct b b := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hexp : dotProduct (a + b) (a + b) = dotProduct a a + 2 * dotProduct a b + dotProduct b b := by
      unfold dotProduct; simp only [Pi.add_apply]
      have h1 : ∀ i, (a i + b i) * (a i + b i) = a i * a i + 2 * (a i * b i) + b i * b i := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs := le_trans (le_abs_self _) (hdot_cs a b)
    have hle : dotProduct (a + b) (a + b) ≤ (Real.sqrt (dotProduct a a) + Real.sqrt (dotProduct b b)) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt hda_nn, Real.sq_sqrt hdb_nn]
      linarith only [hcs]
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by positivity)] at hs
  -- Pointwise subcell bound
  have hcell_pt : ∀ c ω,
      |dotProduct (w ω c) ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))| ≤
        let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
        let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
        let dsvc : Fin (2 * M.dim) → ℝ := (dSv_anc c) ∘ finProdFinEquiv.symm
        let Ac := adMatrix M T (u_anc c)
        let dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
        (E_sc * dSuc * Real.sqrt (dotProduct fc fc) +
          Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
            Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc))) *
        (Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) * Real.sqrt (dotProduct dsvc dsvc)) := by
    intro c ω
    set fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
    set bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
    set dsvc : Fin (2 * M.dim) → ℝ := (dSv_anc c) ∘ finProdFinEquiv.symm
    set Ac := adMatrix M T (u_anc c)
    set Cc := subcellSqrtMat M C h T ω c
    set Ec := subcellSqrtDeriv M C h T u hu ω c - (Ac * Cc - Cc * Ac)
    set dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
    have hdSuc_nn : 0 ≤ dSuc := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _)
    have hE_bd_c := hE_bd β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup u hu hbdry ω c
    have hE_le : Real.sqrt (realFrobNormSq Ec) ≤ E_sc * dSuc := by
      have hmono : (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) +
          8 * (2 * (M.dim : ℝ)) * (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2)) ≤ E_sc := by
        dsimp only [E_sc]
        have hstep := mul_le_mul_of_nonneg_left hHsc_ge (by positivity : 0 ≤ 8 * (2 * (M.dim : ℝ)))
        exact mul_le_mul_of_nonneg_left (by linarith only [hstep]) (by positivity : 0 ≤ 2 * (M.dim : ℝ))
      exact le_trans hE_bd_c (mul_le_mul_of_nonneg_right hmono hdSuc_nn)
    have h1_bd : Real.sqrt (dotProduct (Ec.transpose.mulVec fc) (Ec.transpose.mulVec fc)) ≤
        E_sc * dSuc * Real.sqrt (dotProduct fc fc) := by
      have h0 := dotProduct_mulVec_sq_le_frob Ec.transpose fc
      have htr : realFrobNormSq Ec.transpose = realFrobNormSq Ec := by
        unfold realFrobNormSq realFrobInner; simp only [Matrix.transpose_apply]; exact Finset.sum_comm
      rw [htr] at h0
      have hs := Real.sqrt_le_sqrt h0
      rw [Real.sqrt_mul (realFrobNormSq_nonneg Ec)] at hs
      exact le_trans hs (mul_le_mul_of_nonneg_right hE_le (Real.sqrt_nonneg _))
    have hC_vec : ∀ x : Fin (2 * M.dim) → ℝ,
        Real.sqrt (dotProduct (Cc.mulVec x) (Cc.mulVec x)) ≤
          Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) * Real.sqrt (dotProduct x x) := fun x => by
      have h0 := dotProduct_subcellSqrtMat_mulVec_sq_le M hM hβ hh hR C T hskew horth hexp hsup ω c x
      dsimp only at h0
      have hH := hH_frob ω c
      have hwnn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have h1 : dotProduct (Cc.mulVec x) (Cc.mulVec x) ≤ (h + 1 + 2 * (M.dim : ℝ) * H_sc) * dotProduct x x :=
        le_trans h0 (mul_le_mul_of_nonneg_right (by linarith only [hH]) hwnn)
      have hs := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_mul (by positivity)] at hs
    have hw_norm : Real.sqrt (dotProduct (w ω c) (w ω c)) ≤
        E_sc * dSuc * Real.sqrt (dotProduct fc fc) +
        Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
          Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc)) :=
      le_trans (hdot_tri _ _) (add_le_add h1_bd (hC_vec (-(Ac.mulVec fc) - bfc)))
    exact le_trans (hdot_cs (w ω c) (Cc.mulVec dsvc))
      (mul_le_mul hw_norm (hC_vec dsvc) (Real.sqrt_nonneg _) (by positivity))
  -- Average over `ringExpect M C`
  have hring_bd : ∀ c : Fin L × Fin L,
      |ringExpect M C (fun ω => dotProduct (w ω c) ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm)))| ≤
        let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
        let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
        let dsvc : Fin (2 * M.dim) → ℝ := (dSv_anc c) ∘ finProdFinEquiv.symm
        let Ac := adMatrix M T (u_anc c)
        let dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
        (E_sc * dSuc * Real.sqrt (dotProduct fc fc) +
          Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
            Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc))) *
        (Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) * Real.sqrt (dotProduct dsvc dsvc)) := by
    intro c
    have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
    rw [← integral_ringProbMeasure_eq_ringExpect M C]
    have hcont : Continuous (fun ω => dotProduct (w ω c)
        ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))) := by
      refine ringSmooth_continuous M R L ?_
      simp only [dotProduct, Matrix.mulVec]
      exact ringSmooth_sum M R L Finset.univ _ fun i _ =>
        ringSmooth_mul M R L (hw_sm c i) (ringSmooth_sum M R L Finset.univ _ fun j _ =>
          ringSmooth_mul M R L (ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c i j)
            (ringSmooth_const M R L _))
    have hI : Integrable (fun ω => |dotProduct (w ω c)
        ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))|)
        (ringProbMeasure M C) :=
      hcont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ ω, dotProduct (w ω c) ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm)) ∂(ringProbMeasure M C)|
        ≤ ∫ ω, |dotProduct (w ω c) ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))| ∂(ringProbMeasure M C) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω, _ ∂(ringProbMeasure M C) := integral_mono hI (integrable_const _) (fun ω => hcell_pt c ω)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  have hsum := le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hring_bd c)
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end PCMMassGap
