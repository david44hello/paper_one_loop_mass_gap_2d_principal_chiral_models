-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore

/-!
# Section 2.1–2.2 Concrete `eq:score` (`ring_ibp_eq_score`, `joint_ibp_eq_score`) & Exact `eq:deriv` Ring Variation

Proves directly in Lean, with ZERO external assumptions, the exact differential calculus on the
concrete joint ring-plus-Gaussian measure `jointCellMeasure M C` (`v1.tex:330–415`):
1. **Concrete left-rotation flow `ringRotFlow`** for any boundary-vanishing Lie-algebra potential
   `u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ` (`∀ x, IsInLieAlg M (u x)`,
   `∀ x ∈ cellBoundary (R * L), u x = 0`), proved `MeasurePreserving` on `M.productHaar`.
2. **Exact subcell partition-function and ring-weight derivatives (`hasDerivAt_subcellZ_ringRot`,
   `hasDerivAt_ringWeight_ringRot`):**
   `∂_u (ringWeight M C) = -(ringWeight M C) * ringFieldCurrent M C (d_S u).1 (d_S u).2`.
3. **Exact ring integration by parts (`ring_ibp_eq_score`):**
   `∫ ω_ring, ∂_u F ∂(ringProbMeasure M C) = ∫ ω_ring, ringFieldCurrent M C (d_S u) * F ∂(ringProbMeasure M C)`.
4. **Skew-symmetric adjoint noise-rotation matrix (`adMatrix`, `jointBlockSkewMat`) & FULL joint
   `eq:score` (`joint_ibp_eq_score`):**
   combining `ring_ibp_eq_score` with `ConcreteScoreDeriv.cellGaussian_skew_trans_ibp` proves
   `∫ p, D_u F p ∂(jointCellMeasure M C) = ∫ p, jointCurrentOfField M C h T (d_S u).1 (d_S u).2 dSu_anc p * F p ∂(jointCellMeasure M C)`.
5. **Exact algebraic bond-variation splitting (`bond_leftRot_comm_contact_split`)**:
   `F * V - U * F = matAd F ((U + V) / 2) + (1 / 2) * (F * (V - U) + (V - U) * F)` yielding the
   exact `B_u F` endpoint-averaged commutator + `pinnedCellContactBilin` term of `eq:deriv`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Discrete Gradient, Endpoint-Averaged Bracket & Left-Rotation Group Flow -/

/-- Exact scaled discrete edge gradient `d_S u` of a site-valued Lie-algebra potential `u`:
horizontal edge `p ↦ S (u(p + e₁) - u(p))`, vertical edge `p ↦ S (u(p + e₂) - u(p))`. -/
noncomputable def discreteGradField {N : ℕ} (S : ℕ)
    (u : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    (LatticeSite → Matrix (Fin N) (Fin N) ℂ) × (LatticeSite → Matrix (Fin N) (Fin N) ℂ) :=
  (fun p => ((S : ℝ) : ℂ) • (u (p.1 + 1, p.2) - u p),
   fun p => ((S : ℝ) : ℂ) • (u (p.1, p.2 + 1) - u p))

/-- Exact endpoint-averaged commutator field `B_u F = [F, ū]` (`v1.tex:359, 389`). -/
noncomputable def endpointAvgBracketField {N : ℕ}
    (u F₁ F₂ : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    (LatticeSite → Matrix (Fin N) (Fin N) ℂ) × (LatticeSite → Matrix (Fin N) (Fin N) ℂ) :=
  (fun p => matAd (F₁ p) (((1 / 2 : ℝ) : ℂ) • (u p + u (p.1 + 1, p.2))),
   fun p => matAd (F₂ p) (((1 / 2 : ℝ) : ℂ) • (u p + u (p.1, p.2 + 1))))

/-- Exact algebraic bond-variation identity (`v1.tex:389`):
`F * V - U * F = [F, (U + V) / 2] + (1 / 2) * (F * (V - U) + (V - U) * F)`. -/
public lemma bond_leftRot_comm_contact_split {N : ℕ}
    (F U V : Matrix (Fin N) (Fin N) ℂ) :
    F * V - U * F =
      matAd F (((1 / 2 : ℝ) : ℂ) • (U + V)) +
      ((1 / 2 : ℝ) : ℂ) • (F * (V - U) + (V - U) * F) := by
  unfold matAd
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hL : (∑ k : Fin N, F i k * (((1 / 2 : ℂ) * (U k j + V k j))) -
        ∑ k : Fin N, (((1 / 2 : ℂ) * (U i k + V i k))) * F k j) +
      (1 / 2 : ℂ) * (∑ k : Fin N, (F i k * (V k j - U k j) +
        (V i k - U i k) * F k j)) =
      ∑ k : Fin N, (F i k * V k j - U i k * F k j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    using hL.symm

/-- Canonical group element `g(t) ∈ M.G` realizing `M.ρ (g(t)) = exp(t • X)` with `g(0) = 1`. -/
noncomputable def expGroupElem (M : PCMGroupRep)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hX : IsInLieAlg M X) (t : ℝ) : M.G :=
  if t = 0 then 1 else (hX.2 t).choose

public lemma rho_expGroupElem (M : PCMGroupRep)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hX : IsInLieAlg M X) (t : ℝ) :
    M.ρ (expGroupElem M X hX t) = NormedSpace.exp ((t : ℂ) • X) := by
  unfold expGroupElem
  by_cases ht : t = 0
  · subst ht; simp [M.ρ.map_one]
  · simp only [ht, ↓reduceIte]
    exact (hX.2 t).choose_spec

public lemma expGroupElem_zero (M : PCMGroupRep)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hX : IsInLieAlg M X) :
    expGroupElem M X hX 0 = 1 := by
  simp [expGroupElem]

/-- Left-rotation flow on coarse-ring spins `ω_ring ↦ (x ↦ exp(t u(x)) * ω_ring(x))`. -/
noncomputable def ringRotFlow (M : PCMGroupRep) {R L : ℕ}
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x)) (t : ℝ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    {x // x ∈ ringSites R L} → M.G :=
  fun x => expGroupElem M (u x.1) (hu x.1) t * ω_ring x

public lemma ringRotFlow_zero (M : PCMGroupRep) {R L : ℕ}
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    ringRotFlow M u hu 0 ω_ring = ω_ring := by
  funext x; simp [ringRotFlow, expGroupElem_zero]

/-- `ringRotFlow M u hu t` preserves the product Haar probability measure on `ringSites R L`! -/
public lemma measurePreserving_ringRotFlow (M : PCMGroupRep) {R L : ℕ}
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x)) (t : ℝ) :
    MeasurePreserving (ringRotFlow M u hu t)
      (M.productHaar {x // x ∈ ringSites R L})
      (M.productHaar {x // x ∈ ringSites R L}) := by
  unfold ringRotFlow PCMGroupRep.productHaar
  exact MeasureTheory.measurePreserving_pi _ _ fun x =>
    MeasureTheory.measurePreserving_mul_left M.haarProb (expGroupElem M (u x.1) (hu x.1) t)

/-- Left-rotation flow on subcell interior spins `η_c ↦ (q ↦ exp(t u(shift c q)) * η_c(q))`. -/
noncomputable def subcellRotFlow (M : PCMGroupRep) {R L : ℕ} (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x)) (t : ℝ)
    (η : {q // q ∈ cellInterior R} → M.G) :
    {q // q ∈ cellInterior R} → M.G :=
  fun q => expGroupElem M (u (subcellShiftSite R c q.1)) (hu (subcellShiftSite R c q.1)) t * η q

public lemma measurePreserving_subcellRotFlow (M : PCMGroupRep) {R L : ℕ} (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x)) (t : ℝ) :
    MeasurePreserving (subcellRotFlow M c u hu t)
      (M.productHaar {q // q ∈ cellInterior R})
      (M.productHaar {q // q ∈ cellInterior R}) := by
  unfold subcellRotFlow PCMGroupRep.productHaar
  exact MeasureTheory.measurePreserving_pi _ _ fun q =>
    MeasureTheory.measurePreserving_mul_left M.haarProb
      (expGroupElem M (u (subcellShiftSite R c q.1)) (hu (subcellShiftSite R c q.1)) t)

/-! ### 2. Unitary Matrix Exponential & Exact `t`-Derivatives at Arbitrary `t₀ : ℝ` -/

public lemma exp_skew_unitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ = -U) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • U))ᴴ * NormedSpace.exp ((t : ℂ) • U) = 1 := by
  have hconj : (NormedSpace.exp ((t : ℂ) • U))ᴴ = NormedSpace.exp (-((t : ℂ) • U)) := by
    have harg : ((t : ℂ) • U)ᴴ = -((t : ℂ) • U) := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hU, smul_neg]
    rw [← harg]
    exact (Matrix.exp_conjTranspose ((t : ℂ) • U)).symm
  rw [hconj, ← Matrix.exp_add_of_commute (-((t : ℂ) • U)) ((t : ℂ) • U) (Commute.neg_left rfl),
    neg_add_cancel, NormedSpace.exp_zero]

/-- Exact derivative of `t ↦ Re Tr((exp(t U) ρ(g))ᴴ (exp(t V) ρ(h)))` at EVERY `t₀ : ℝ`! -/
public theorem hasDerivAt_interaction_leftRot_at (M : PCMGroupRep)
    (U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hU : Uᴴ = -U) (g h : M.G) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        ((NormedSpace.exp ((t : ℂ) • U) * M.ρ g)ᴴ *
         (NormedSpace.exp ((t : ℂ) • V) * M.ρ h)).trace.re)
      (((NormedSpace.exp ((t₀ : ℂ) • U) * M.ρ g)ᴴ * (V - U) *
        (NormedSpace.exp ((t₀ : ℂ) • V) * M.ρ h)).trace.re) t₀ := by
  have hexp_shift : ∀ (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (t : ℝ),
      NormedSpace.exp ((t : ℂ) • X) =
        NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • X) * NormedSpace.exp ((t₀ : ℂ) • X) := by
    intro X t
    have hcomm : Commute (((t - t₀ : ℝ) : ℂ) • X) ((t₀ : ℂ) • X) :=
      (Commute.refl X).smul_left _ |>.smul_right _
    have hadd : (t - t₀ : ℝ) + t₀ = t := by ring
    rw [← Matrix.exp_add_of_commute (((t - t₀ : ℝ) : ℂ) • X) ((t₀ : ℂ) • X) hcomm,
      ← add_smul, ← Complex.ofReal_add, hadd]
  have hexp_deriv : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • X)) X 0 := by
    intro X
    have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
    have hfun : (fun s : ℝ => NormedSpace.exp (s • X)) =
        (fun s : ℝ => NormedSpace.exp ((s : ℂ) • X)) := funext fun s => by congr 1
    rwa [← hfun]
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • (-U))) (-U) 0 := hexp_deriv (-U)
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • V)) V 0 := hexp_deriv V
  have hprod : HasDerivAt
      (fun s : ℝ => NormedSpace.exp ((s : ℂ) • (-U)) * NormedSpace.exp ((s : ℂ) • V))
      (V - U) 0 := by
    have hp := h1.mul h2
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at hp
    have hsum : -U + V = V - U := by rw [sub_eq_add_neg, add_comm]
    rwa [hsum] at hp
  set A₀ := NormedSpace.exp ((t₀ : ℂ) • U) * M.ρ g
  set B₀ := NormedSpace.exp ((t₀ : ℂ) • V) * M.ρ h
  have hmat0 : HasDerivAt
      (fun s : ℝ => A₀ᴴ * (NormedSpace.exp ((s : ℂ) • (-U)) * NormedSpace.exp ((s : ℂ) • V)) * B₀)
      (A₀ᴴ * (V - U) * B₀) 0 :=
    (hprod.const_mul A₀ᴴ).mul_const B₀
  let L : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((Matrix.traceLinearMap (Fin M.repDim) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  have htr0 : HasDerivAt
      (fun s : ℝ => (A₀ᴴ * (NormedSpace.exp ((s : ℂ) • (-U)) * NormedSpace.exp ((s : ℂ) • V)) * B₀).trace.re)
      ((A₀ᴴ * (V - U) * B₀).trace.re) 0 :=
    L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmat0
  have htr0' : HasDerivAt
      (fun s : ℝ => (A₀ᴴ * (NormedSpace.exp ((s : ℂ) • (-U)) * NormedSpace.exp ((s : ℂ) • V)) * B₀).trace.re)
      ((A₀ᴴ * (V - U) * B₀).trace.re) (t₀ - t₀) := by rwa [sub_self]
  have hshift_deriv : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - t₀) t₀ htr0' hshift_deriv
  simp only [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_apply]
  have hconj : (NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • U))ᴴ =
      NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • (-U)) := by
    have harg : (((t - t₀ : ℝ) : ℂ) • U)ᴴ = (((t - t₀ : ℝ) : ℂ) • (-U)) := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hU]
    rw [← harg]
    exact (Matrix.exp_conjTranspose _).symm
  have hmat_eq : (NormedSpace.exp ((t : ℂ) • U) * M.ρ g)ᴴ * (NormedSpace.exp ((t : ℂ) • V) * M.ρ h) =
      A₀ᴴ * (NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • (-U)) * NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • V)) * B₀ := by
    rw [hexp_shift U t, hexp_shift V t]
    dsimp only [A₀, B₀]
    rw [Matrix.mul_assoc, Matrix.conjTranspose_mul, hconj]
    simp only [Matrix.mul_assoc]
  rw [hmat_eq]

public lemma abs_re_trace_unitary_bound {N : ℕ}
    (X A B : Matrix (Fin N) (Fin N) ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    |(Aᴴ * X * B).trace.re| ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq X) := by
  have h1 : (Aᴴ * X * B).trace.re = frobInner A (X * B) := by
    unfold frobInner; rw [Matrix.mul_assoc]
  rw [h1]
  have hAnorm : frobNormSq A = (N : ℝ) := by
    unfold frobNormSq frobInner; rw [hA, Matrix.trace_one]; simp
  have hXBnorm : frobNormSq (X * B) = frobNormSq X := by
    have hBmem : B ∈ Matrix.unitaryGroup (Fin N) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hB
    have hBB : B * Bᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hBmem
    unfold frobNormSq frobInner
    have htr : ((X * B)ᴴ * (X * B)).trace = (Xᴴ * X).trace := by
      calc ((X * B)ᴴ * (X * B)).trace
          = (Bᴴ * (Xᴴ * X * B)).trace := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = ((Xᴴ * X * B) * Bᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (Xᴴ * X * (B * Bᴴ)).trace := by rw [Matrix.mul_assoc]
        _ = (Xᴴ * X).trace := by rw [hBB, Matrix.mul_one]
    rw [htr]
  have hcs : (frobInner A (X * B)) ^ 2 ≤ frobNormSq A * frobNormSq (X * B) := by
    have hnn : ∀ t : ℝ, 0 ≤ frobNormSq ((t : ℂ) • A + X * B) := fun t => by
      unfold frobNormSq frobInner; rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (((t : ℂ) • A + X * B) k i).re,
        sq_nonneg (((t : ℂ) • A + X * B) k i).im]
    have hcomm : frobInner (X * B) A = frobInner A (X * B) := by
      unfold frobInner
      have h : ((X * B)ᴴ * A).trace = star (Aᴴ * (X * B)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul Aᴴ (X * B),
          Matrix.conjTranspose_conjTranspose]
      rw [h, Complex.star_def, Complex.conj_re]
    have hexp : ∀ t : ℝ, frobNormSq ((t : ℂ) • A + X * B) =
        frobNormSq A * t ^ 2 + 2 * frobInner A (X * B) * t + frobNormSq (X * B) := fun t => by
      unfold frobNormSq
      have hL : ∀ P Q R : Matrix (Fin N) (Fin N) ℂ, frobInner (P + Q) R = frobInner P R + frobInner Q R := by
        intro P Q R; unfold frobInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have hR : ∀ P Q R : Matrix (Fin N) (Fin N) ℂ, frobInner P (Q + R) = frobInner P Q + frobInner P R := by
        intro P Q R; unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      have hSL : ∀ (r : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ), frobInner ((r : ℂ) • P) Q = r * frobInner P Q := by
        intro r P Q; unfold frobInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
          Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hSR : ∀ (r : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ), frobInner P ((r : ℂ) • Q) = r * frobInner P Q := by
        intro r P Q; unfold frobInner
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hL, hR, hR, hSL, hSL, hSR, hSR, hcomm]; ring
    by_cases hN : N = 0
    · subst hN
      have h0 : frobInner A (X * B) = 0 := by unfold frobInner; simp [Matrix.trace]
      rw [h0, hAnorm]; norm_num
    · have hApos : 0 < frobNormSq A := by rw [hAnorm]; exact_mod_cast Nat.pos_of_ne_zero hN
      have hmin := hnn (-frobInner A (X * B) / frobNormSq A)
      rw [hexp] at hmin
      have hrew : frobNormSq A * (-frobInner A (X * B) / frobNormSq A) ^ 2 +
          2 * frobInner A (X * B) * (-frobInner A (X * B) / frobNormSq A) + frobNormSq (X * B) =
          (frobNormSq A * frobNormSq (X * B) - frobInner A (X * B) ^ 2) / frobNormSq A := by
        field_simp [hApos.ne']; ring
      rw [hrew] at hmin
      have := mul_nonneg hmin hApos.le
      rw [div_mul_cancel₀ _ hApos.ne'] at this
      linarith
  rw [hAnorm, hXBnorm] at hcs
  have hsq : |frobInner A (X * B)| ≤ Real.sqrt ((N : ℝ) * frobNormSq X) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_mul (Nat.cast_nonneg N)] at hsq

/-! ### 3. Exact `hasDerivAt_subcellZ_ringRot` & `hasDerivAt_ringWeight_ringRot` -/

/-- On every site `q ∈ cellSites R`, shifting subcell `c` by `ringRotFlow u t` on the ring AND
`subcellRotFlow c u t` in the interior multiplies `M.ρ (ω q)` on the left by `exp(t • u(shift c q))`
(provided `u = 0` on the outer boundary `cellBoundary (R * L)`)! -/
public lemma rho_restrictSubcell_rot (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (t : ℝ) (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (η : {q // q ∈ cellInterior R} → M.G)
    (q : LatticeSite) (hq : q ∈ cellSites R) :
    M.ρ ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig
      (subcellRotFlow M c u hu t η) q) =
    NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c q)) *
      M.ρ ((restrictSubcell C ω_ring c).extendConfig η q) := by
  unfold PinnedCellData.extendConfig
  by_cases hqi : q ∈ cellInterior R
  · simp only [hqi, ↓reduceDIte, subcellRotFlow]
    rw [M.ρ.map_mul, rho_expGroupElem]
  · simp only [hqi, ↓reduceDIte, restrictSubcell, ringExtendConfig]
    by_cases hring : subcellShiftSite R c q ∈ ringSites R L
    · simp only [hring, ↓reduceDIte, ringRotFlow]
      rw [M.ρ.map_mul, rho_expGroupElem]
    · simp only [hring, ↓reduceDIte]
      -- `subcellShiftSite R c q` lies in `cellSites (R * L)` and NOT in `cellInterior (R * L)`
      -- (because `q ∉ cellInterior R` implies `shift c q ∉ subcellInterior R L d` for all `d`!),
      -- hence `subcellShiftSite R c q ∈ cellBoundary (R * L)`, so `u (shift c q) = 0`!
      have hshift_mem : subcellShiftSite R c q ∈ cellSites (R * L) := by
        unfold cellSites at hq ⊢
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        rcases Finset.mem_Icc.mp hq1 with ⟨hq1l, hq1u⟩
        rcases Finset.mem_Icc.mp hq2 with ⟨hq2l, hq2u⟩
        unfold subcellShiftSite
        have hc1 : c.1.1 + 1 ≤ L := c.1.isLt
        have hc2 : c.2.1 + 1 ≤ L := c.2.isLt
        have hm1 : ((c.1.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((R * L : ℕ) : ℤ) := by
          have : c.1.1 * R + R ≤ R * L := by
            calc c.1.1 * R + R = (c.1.1 + 1) * R := by ring
              _ ≤ L * R := Nat.mul_le_mul_right R hc1
              _ = R * L := Nat.mul_comm L R
          exact_mod_cast this
        have hm2 : ((c.2.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((R * L : ℕ) : ℤ) := by
          have : c.2.1 * R + R ≤ R * L := by
            calc c.2.1 * R + R = (c.2.1 + 1) * R := by ring
              _ ≤ L * R := Nat.mul_le_mul_right R hc2
              _ = R * L := Nat.mul_comm L R
          exact_mod_cast this
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hnot_sub : subcellShiftSite R c q ∉ Finset.univ.biUnion (subcellInterior R L) := by
        intro hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨d, _, hd⟩
        rcases Finset.mem_map.mp hd with ⟨q', hq', heq⟩
        dsimp only [Function.Embedding.coeFn_mk] at heq
        rw [mem_cellInterior_iff] at hq'
        unfold subcellShiftSite at heq
        have hx := congrArg Prod.fst heq
        have hy := congrArg Prod.snd heq
        dsimp only at hx hy
        unfold cellSites at hq
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        rcases Finset.mem_Icc.mp hq1 with ⟨hq1l, hq1u⟩
        rcases Finset.mem_Icc.mp hq2 with ⟨hq2l, hq2u⟩
        have hcd1 : d.1.1 = c.1.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm : ((d.1.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((c.1.1 * R : ℕ) : ℤ) := by
              have : d.1.1 * R + R ≤ c.1.1 * R := by
                calc d.1.1 * R + R = (d.1.1 + 1) * R := by ring
                  _ ≤ c.1.1 * R := Nat.mul_le_mul_right R hlt
              exact_mod_cast this
            omega
          · have hm : ((c.1.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((d.1.1 * R : ℕ) : ℤ) := by
              have : c.1.1 * R + R ≤ d.1.1 * R := by
                calc c.1.1 * R + R = (c.1.1 + 1) * R := by ring
                  _ ≤ d.1.1 * R := Nat.mul_le_mul_right R hgt
              exact_mod_cast this
            omega
        have hcd2 : d.2.1 = c.2.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm : ((d.2.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((c.2.1 * R : ℕ) : ℤ) := by
              have : d.2.1 * R + R ≤ c.2.1 * R := by
                calc d.2.1 * R + R = (d.2.1 + 1) * R := by ring
                  _ ≤ c.2.1 * R := Nat.mul_le_mul_right R hlt
              exact_mod_cast this
            omega
          · have hm : ((c.2.1 * R : ℕ) : ℤ) + (R : ℤ) ≤ ((d.2.1 * R : ℕ) : ℤ) := by
              have : c.2.1 * R + R ≤ d.2.1 * R := by
                calc c.2.1 * R + R = (c.2.1 + 1) * R := by ring
                  _ ≤ d.2.1 * R := Nat.mul_le_mul_right R hgt
              exact_mod_cast this
            omega
        rw [hcd1] at hx; rw [hcd2] at hy
        have hqq' : q = q' := Prod.ext (by omega) (by omega)
        subst hqq'
        exact hqi ((mem_cellInterior_iff R q).mpr hq')
      have hnot_int : subcellShiftSite R c q ∉ cellInterior (R * L) := by
        intro hint
        apply hring
        unfold ringSites
        exact Finset.mem_sdiff.mpr ⟨hint, hnot_sub⟩
      have hmem_bdry : subcellShiftSite R c q ∈ cellBoundary (R * L) := by
        unfold cellInterior at hnot_int
        by_contra hnb
        exact hnot_int (Finset.mem_sdiff.mpr ⟨hshift_mem, hnb⟩)
      rw [hbdry _ hmem_bdry, smul_zero, NormedSpace.exp_zero, Matrix.one_mul]

/-- Exact derivative of a subcell partition function `Z_c(ringRotFlow u t ω_ring)` at `t = 0`! -/
public theorem hasDerivAt_subcellZ_ringRot (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    HasDerivAt
      (fun t : ℝ => pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c))
      (-(L : ℝ)⁻¹ * pinnedCellZ M (restrictSubcell C ω_ring c) *
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))))
      0 := by
  let μI := M.productHaar {q // q ∈ cellInterior R}
  let g : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := (restrictSubcell C ω_ring c).extendConfig η
    Real.exp (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let g' : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := (restrictSubcell C ω_ring c).extendConfig η
    g t η * (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  -- Step 1: By left Haar invariance of `subcellRotFlow`, `Z_c(ringRotFlow t ω_ring) = ∫ η, g t η ∂μI`
  have hZ_eq : ∀ t : ℝ,
      pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) = ∫ η, g t η ∂μI := by
    intro t
    unfold pinnedCellZ
    let e : ({q // q ∈ cellInterior R} → M.G) ≃ᵐ ({q // q ∈ cellInterior R} → M.G) :=
      MeasurableEquiv.piCongrRight fun q =>
        MeasurableEquiv.mulLeft (expGroupElem M (u (subcellShiftSite R c q.1)) (hu (subcellShiftSite R c q.1)) t)
    have hmp : MeasurePreserving e μI μI := measurePreserving_subcellRotFlow M (R := R) (L := L) c u hu t
    rw [← hmp.integral_comp' (g := pinnedCellBoltzmann M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only
    have he_eq : e η = subcellRotFlow M c u hu t η := rfl
    rw [he_eq]
    unfold pinnedCellBoltzmann PCMGroupRep.interaction frobInner
    dsimp only [g]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : p ∈ cellSites R := by
        unfold cellHorizEdges at hp; unfold cellSites
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a, by omega⟩, h2⟩
      have hp2 : (p.1 + 1, p.2) ∈ cellSites R := by
        unfold cellHorizEdges at hp; unfold cellSites
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩
      have hs1 := rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η p hp1
      have hs2 := rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η (p.1 + 1, p.2) hp2
      have hsh : subcellShiftSite R c (p.1 + 1, p.2) =
          ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) := by
        unfold subcellShiftSite; exact Prod.ext (by dsimp only; omega) rfl
      rw [hs1, hs2]; rfl
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : p ∈ cellSites R := by
        unfold cellVertEdges at hp; unfold cellSites
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
        exact Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩
      have hp2 : (p.1, p.2 + 1) ∈ cellSites R := by
        unfold cellVertEdges at hp; unfold cellSites
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
        exact Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hs1 := rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η p hp1
      have hs2 := rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η (p.1, p.2 + 1) hp2
      rw [hs1, hs2]; rfl
  -- Step 2: Pointwise derivative `HasDerivAt (fun s => g s η) (g' t η) t` for EVERY `t, η`
  have hg_deriv : ∀ (η : {q // q ∈ cellInterior R} → M.G) (t : ℝ),
      HasDerivAt (fun s => g s η) (g' t η) t := by
    intro η t
    set ω := (restrictSubcell C ω_ring c).extendConfig η
    let fH : LatticeSite → ℝ → ℝ := fun p s =>
      horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
        ((NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
         (NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re
    let fH' : LatticeSite → ℝ := fun p =>
      horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
         (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re
    have hH : HasDerivAt (fun s => ∑ p ∈ cellHorizEdges R, fH p s)
        (∑ p ∈ cellHorizEdges R, fH' p) t :=
      HasDerivAt.fun_sum fun p _ =>
        (hasDerivAt_interaction_leftRot_at M (u (subcellShiftSite R c p))
          (u (subcellShiftSite R c (p.1 + 1, p.2))) (hu _).1 (ω p) (ω (p.1 + 1, p.2)) t).const_mul _
    let fV : LatticeSite → ℝ → ℝ := fun p s =>
      vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
        ((NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
         (NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re
    let fV' : LatticeSite → ℝ := fun p =>
      vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
         (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re
    have hV : HasDerivAt (fun s => ∑ p ∈ cellVertEdges R, fV p s)
        (∑ p ∈ cellVertEdges R, fV' p) t :=
      HasDerivAt.fun_sum fun p _ =>
        (hasDerivAt_interaction_leftRot_at M (u (subcellShiftSite R c p))
          (u (subcellShiftSite R c (p.1, p.2 + 1))) (hu _).1 (ω p) (ω (p.1, p.2 + 1)) t).const_mul _
    exact (hH.add hV).exp
  -- Step 3: Uniform constant bound on `|g' t η|` across ALL `t, η` (unitarity of `exp(t u)`!)
  have huniv_unitary : ∀ (x : LatticeSite) (t : ℝ) (g0 : M.G),
      (NormedSpace.exp ((t : ℂ) • u x) * M.ρ g0)ᴴ * (NormedSpace.exp ((t : ℂ) • u x) * M.ρ g0) = 1 := by
    intro x t g0
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp _ )ᴴ,
      exp_skew_unitary (u x) (hu x).1 t, Matrix.one_mul, M.ρ_unitary g0]
  have h1_unit : (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)ᴴ * 1 = 1 := by simp
  set B_exp : ℝ :=
    (∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)))) +
    (∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ))))
  set B_der : ℝ :=
    (∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p| *
      (Real.sqrt (M.repDim : ℝ) *
        Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))))) +
    (∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p| *
      (Real.sqrt (M.repDim : ℝ) *
        Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)))))
  have hg_le : ∀ t η, |g t η| ≤ Real.exp B_exp := by
    intro t η
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    dsimp only [B_exp]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun p _ => ?_
      have htr := abs_re_trace_unitary_bound (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        _ _ (huniv_unitary (subcellShiftSite R c p) t ((restrictSubcell C ω_ring c).extendConfig η p))
        (huniv_unitary (subcellShiftSite R c (p.1 + 1, p.2)) t ((restrictSubcell C ω_ring c).extendConfig η (p.1 + 1, p.2)))
      rw [Matrix.mul_one] at htr
      calc _ ≤ |horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p * _| := le_abs_self _
        _ = |horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p| * |_| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left htr (abs_nonneg _)
    · refine Finset.sum_le_sum fun p _ => ?_
      have htr := abs_re_trace_unitary_bound (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        _ _ (huniv_unitary (subcellShiftSite R c p) t ((restrictSubcell C ω_ring c).extendConfig η p))
        (huniv_unitary (subcellShiftSite R c (p.1, p.2 + 1)) t ((restrictSubcell C ω_ring c).extendConfig η (p.1, p.2 + 1)))
      rw [Matrix.mul_one] at htr
      calc _ ≤ |vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p * _| := le_abs_self _
        _ = |vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p| * |_| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left htr (abs_nonneg _)
  have hg'_le : ∀ t η, ‖g' t η‖ ≤ Real.exp B_exp * B_der := by
    intro t η
    rw [Real.norm_eq_abs]
    dsimp only [g']
    rw [abs_mul]
    refine mul_le_mul (hg_le t η) ?_ (abs_nonneg _) (Real.exp_nonneg _)
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_re_trace_unitary_bound _ _ _ (huniv_unitary _ t _) (huniv_unitary _ t _)) (abs_nonneg _)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_re_trace_unitary_bound _ _ _ (huniv_unitary _ t _) (huniv_unitary _ t _)) (abs_nonneg _)
  have hcont_ext : ∀ p : LatticeSite,
      Continuous (fun η : {q // q ∈ cellInterior R} → M.G =>
        (restrictSubcell C ω_ring c).extendConfig η p) := fun p => by
    unfold PinnedCellData.extendConfig
    by_cases hp : p ∈ cellInterior R
    · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {q // q ∈ cellInterior R})
    · simp only [hp, dite_false]; exact continuous_const
  have htr_cont : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp htr
  have hct_cont : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hg_cont : ∀ t : ℝ, Continuous (g t) := fun t => by
    dsimp only [g]
    refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp ((hct_cont.comp (continuous_const.matrix_mul
        (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1 + 1, p.2)))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp ((hct_cont.comp (continuous_const.matrix_mul
        (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1, p.2 + 1)))))
  have hg'_cont : Continuous (g' 0) := by
    dsimp only [g']
    refine (hg_cont 0).mul (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (continuous_const.matrix_mul
        (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul continuous_const).matrix_mul
        (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1 + 1, p.2)))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (continuous_const.matrix_mul
        (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul continuous_const).matrix_mul
        (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1, p.2 + 1)))))
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μI)
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (F := g) (F' := g') (bound := fun _ => Real.exp B_exp * B_der)
    (Filter.Eventually.of_forall fun t => (hg_cont t).aestronglyMeasurable)
    ((hg_cont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hg'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun η t _ => hg'_le t η)
    (integrable_const (μ := μI) _)
    (Filter.Eventually.of_forall fun η t _ => hg_deriv η t)).2
  have hval : (∫ η, g' 0 η ∂μI) =
      -(L : ℝ)⁻¹ * pinnedCellZ M (restrictSubcell C ω_ring c) *
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))) := by
    have hZc_ne : pinnedCellZ M (restrictSubcell C ω_ring c) ≠ 0 := (pinnedCellZ_pos M _).ne'
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold pinnedCellExpect
    have hcancel : -(L : ℝ)⁻¹ * pinnedCellZ M (restrictSubcell C ω_ring c) *
        ((pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ *
          ∫ η, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
            pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
              ((restrictSubcell C ω_ring c).extendConfig η) ∂μI) =
        ∫ η, -(L : ℝ)⁻¹ * (pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
          pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            ((restrictSubcell C ω_ring c).extendConfig η)) ∂μI := by
      rw [integral_const_mul]
      field_simp [hZc_ne]
    rw [hcancel]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only [g', g, pinnedCellBoltzmann, pinnedCellCurrentOfField, discreteGradField,
      PCMGroupRep.interaction, frobInner]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    have hshH : ∀ p : LatticeSite,
        subcellShiftSite R c (p.1 + 1, p.2) =
          ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) := fun p => by
      unfold subcellShiftSite; exact Prod.ext (by dsimp only; omega) rfl
    have hshV : ∀ p : LatticeSite,
        subcellShiftSite R c (p.1, p.2 + 1) =
          ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) := fun p => by
      unfold subcellShiftSite; exact Prod.ext rfl (by dsimp only; omega)
    have htrS : ∀ (S : ℕ) (A B X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (A * (((S : ℝ) : ℂ) • X) * B).trace.re = (S : ℝ) * (A * X * B).trace.re := fun S A B X => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hsH : (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ *
           ((((R * L : ℕ) : ℝ) : ℂ) •
             (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) - u (subcellShiftSite R c p))) *
           M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1 + 1, p.2))).trace.re) =
        ((R : ℝ) * (L : ℝ)) * ∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ *
           (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
           M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1 + 1, p.2))).trace.re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hshH p, htrS (R * L)]
      push_cast; ring
    have hsV : (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ *
           ((((R * L : ℕ) : ℝ) : ℂ) •
             (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) - u (subcellShiftSite R c p))) *
           M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1, p.2 + 1))).trace.re) =
        ((R : ℝ) * (L : ℝ)) * ∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ *
           (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
           M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1, p.2 + 1))).trace.re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hshV p, htrS (R * L)]
      push_cast; ring
    rw [hsH, hsV]
    field_simp [hR_ne, hL_ne]
  rw [hval] at hdiff
  exact hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall hZ_eq)

/-- Exact derivative of `ringWeight M C (ringRotFlow u t ω_ring)` at `t = 0`:
`∂_u (ringWeight M C) = -ringWeight M C * ringFieldCurrent M C (d_S u).1 (d_S u).2`! -/
public theorem hasDerivAt_ringWeight_ringRot (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    HasDerivAt
      (fun t : ℝ => ringWeight M C (ringRotFlow M u hu t ω_ring))
      (-ringWeight M C ω_ring *
        ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 ω_ring)
      0 := by
  have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin L × Fin L)))
    (f := fun c t => pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c))
    (fun c _ => hasDerivAt_subcellZ_ringRot M hR hL C c u hu hbdry ω_ring)
  simp only [smul_eq_mul] at hprod
  have hrew : (∑ c : Fin L × Fin L,
      (∏ d ∈ Finset.univ.erase c, pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu 0 ω_ring) d)) *
        (-(L : ℝ)⁻¹ * pinnedCellZ M (restrictSubcell C ω_ring c) *
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))))) =
      -ringWeight M C ω_ring *
        ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 ω_ring := by
    unfold ringWeight ringFieldCurrent
    rw [ringRotFlow_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun d => pinnedCellZ M (restrictSubcell C ω_ring d)) (Finset.mem_univ c)
    rw [← hsplit]
    ring
  rw [hrew] at hprod
  refine hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [ringWeight, Finset.prod_apply]

/-! ### 4. Skew-Symmetric Adjoint Matrix on `CellNoiseIdx M L` & Full Joint `eq:score` -/

/-- Block-diagonal `(2 * M.dim) × (2 * M.dim)` real matrix representing `ad_U` on both spatial
columns `μ ∈ Fin 2` in an orthonormal real Lie basis `T`. -/
noncomputable def adMatrix (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
  Matrix.of fun i j =>
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    if pi.1 = pj.1 then frobInner (T pi.2) (matAd U (T pj.2)) else 0

/-- `adMatrix M T U` is skew-symmetric whenever `Uᴴ = -U` and `(T a)ᴴ = -T a`! -/
public lemma adMatrix_skew (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (_hU : Uᴴ = -U)
    (i j : Fin (2 * M.dim)) :
    adMatrix M T U i j = -adMatrix M T U j i := by
  unfold adMatrix
  simp only [Matrix.of_apply]
  by_cases hμ : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
  · rw [ite_eq_left hμ, ite_eq_left hμ.symm]
    set A := T (finProdFinEquiv.symm i).2
    set B := T (finProdFinEquiv.symm j).2
    have hA : Aᴴ = -A := hskew _
    have hB : Bᴴ = -B := hskew _
    unfold frobInner matAd
    have htr : (Aᴴ * (U * B - B * U)).trace = -(Bᴴ * (U * A - A * U)).trace := by
      have h1 : (Aᴴ * (U * B - B * U)).trace = -(A * U * B).trace + (A * B * U).trace := by
        rw [hA, Matrix.neg_mul, Matrix.mul_sub, Matrix.trace_neg, Matrix.trace_sub,
          Matrix.mul_assoc, Matrix.mul_assoc]
        ring
      have h2 : (Bᴴ * (U * A - A * U)).trace = -(B * U * A).trace + (B * A * U).trace := by
        rw [hB, Matrix.neg_mul, Matrix.mul_sub, Matrix.trace_neg, Matrix.trace_sub,
          Matrix.mul_assoc, Matrix.mul_assoc]
        ring
      have hc1 : (A * U * B).trace = (B * A * U).trace := by
        rw [Matrix.trace_mul_comm (A * U) B, Matrix.mul_assoc]
      have hc2 : (A * B * U).trace = (B * U * A).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm A (B * U)]
      rw [h1, h2, hc1, hc2]; ring
    rw [htr, Complex.neg_re]
  · have hμ' : (finProdFinEquiv.symm j).1 ≠ (finProdFinEquiv.symm i).1 := Ne.symm hμ
    rw [ite_eq_right hμ, ite_eq_right hμ', neg_zero]

/-- Full block-diagonal skew-symmetric rotation matrix on `CellNoiseIdx M L` acting by
`ad_{u_anc c}` on each subcell `c : Fin L × Fin L` (`v1.tex:341`). -/
noncomputable def jointBlockSkewMat (M : PCMGroupRep) (L : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Matrix (CellNoiseIdx M L) (CellNoiseIdx M L) ℝ :=
  Matrix.of fun idx₁ idx₂ =>
    if idx₁.1 = idx₂.1 then
      adMatrix M T (u_anc idx₁.1) (finProdFinEquiv idx₁.2) (finProdFinEquiv idx₂.2)
    else 0

public lemma jointBlockSkewMat_skew (M : PCMGroupRep) (L : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu_skew : ∀ c, (u_anc c)ᴴ = -u_anc c)
    (i j : CellNoiseIdx M L) :
    jointBlockSkewMat M L T u_anc i j = -jointBlockSkewMat M L T u_anc j i := by
  unfold jointBlockSkewMat
  simp only [Matrix.of_apply]
  by_cases hc : i.1 = j.1
  · simp only [hc, ↓reduceIte]
    exact adMatrix_skew M T hskew (u_anc j.1) (hu_skew j.1) _ _
  · have hc' : j.1 ≠ i.1 := Ne.symm hc
    simp [hc, hc']

private lemma ringFieldCurrent_bm_local (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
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

/-- Exact concrete ring IBP (`eq:score` ring half) on `ringProbMeasure M C`:
if `t ↦ F(ringRotFlow u t ω_ring)` is differentiable on `(-1, 1)` with uniformly bounded
measurable `F` and `dF` (and `dF` is evaluated at `t = 0`), then
`∫ ω_ring, dF ω_ring ∂(ringProbMeasure M C) = ∫ ω_ring, ringFieldCurrent M C (d_S u) ω_ring * F ω_ring ∂(ringProbMeasure M C)`! -/
public theorem ring_ibp_eq_score (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (F dF : ({x // x ∈ ringSites R L} → M.G) → ℝ)
    (hF_meas : AEStronglyMeasurable F (M.productHaar {x // x ∈ ringSites R L}))
    (hdF_meas : AEStronglyMeasurable dF (M.productHaar {x // x ∈ ringSites R L}))
    (hF_bdd : ∃ CF : ℝ, ∀ ω, |F ω| ≤ CF)
    (hdF_bdd : ∃ CdF : ℝ, ∀ ω, |dF ω| ≤ CdF)
    (hderiv : ∀ ω t, t ∈ Metric.ball (0 : ℝ) 1 →
      HasDerivAt (fun s => F (ringRotFlow M u hu s ω)) (dF (ringRotFlow M u hu t ω)) t) :
    (∫ ω_ring, dF ω_ring ∂(ringProbMeasure M C)) =
      ∫ ω_ring, ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 ω_ring *
        F ω_ring ∂(ringProbMeasure M C) := by
  let μR := M.productHaar {x // x ∈ ringSites R L}
  have hbm_W := ringWeight_bm M C
  obtain ⟨CW, hCW⟩ := hbm_W.2
  have hbm_j := ringFieldCurrent_bm_local M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2
  obtain ⟨Cj, hCj⟩ := hbm_j.2
  obtain ⟨CF, hCF⟩ := hF_bdd
  obtain ⟨CdF, hCdF⟩ := hdF_bdd
  -- `g(t) := ∫ ω, ringWeight (ringRotFlow t ω) * F (ringRotFlow t ω) ∂μR` is CONSTANT by Haar invariance!
  let Φ : ℝ → ({x // x ∈ ringSites R L} → M.G) → ℝ := fun t ω =>
    ringWeight M C (ringRotFlow M u hu t ω) * F (ringRotFlow M u hu t ω)
  let Φ' : ℝ → ({x // x ∈ ringSites R L} → M.G) → ℝ := fun t ω =>
    (-ringWeight M C (ringRotFlow M u hu t ω) *
      ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2
        (ringRotFlow M u hu t ω)) * F (ringRotFlow M u hu t ω) +
    ringWeight M C (ringRotFlow M u hu t ω) * dF (ringRotFlow M u hu t ω)
  have hconst : ∀ t : ℝ, (∫ ω, Φ t ω ∂μR) = ∫ ω, Φ 0 ω ∂μR := fun t => by
    let e : ({x // x ∈ ringSites R L} → M.G) ≃ᵐ ({x // x ∈ ringSites R L} → M.G) :=
      MeasurableEquiv.piCongrRight fun x =>
        MeasurableEquiv.mulLeft (expGroupElem M (u x.1) (hu x.1) t)
    have hmp : MeasurePreserving e μR μR := measurePreserving_ringRotFlow M (R := R) (L := L) u hu t
    dsimp only [Φ]
    have hrew : (fun ω => ringWeight M C (ringRotFlow M u hu t ω) * F (ringRotFlow M u hu t ω)) =
        fun ω => (fun ω' => ringWeight M C ω' * F ω') (e ω) := rfl
    rw [hrew, hmp.integral_comp' (g := fun ω => ringWeight M C ω * F ω)]
    simp_rw [ringRotFlow_zero]
  have hderiv_const : HasDerivAt (fun t => ∫ ω, Φ t ω ∂μR) 0 0 := by
    have h := hasDerivAt_const (0 : ℝ) (∫ ω, Φ 0 ω ∂μR)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hconst)
  -- Group property of `ringRotFlow`: `ringRotFlow s ω = ringRotFlow (s - t) (ringRotFlow t ω)` on `M.ρ`
  -- Wait: `hasDerivAt_ringWeight_ringRot` at `t` follows by shifting `s = t + δ` since `ringWeight` depends only on `M.ρ`!
  have hW_deriv_at : ∀ ω (t : ℝ),
      HasDerivAt (fun s => ringWeight M C (ringRotFlow M u hu s ω))
        (-ringWeight M C (ringRotFlow M u hu t ω) *
          ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2
            (ringRotFlow M u hu t ω)) t := by
    intro ω t
    -- Wait: `ringRotFlow (t + δ) ω` and `ringRotFlow δ (ringRotFlow t ω)` have identical `M.ρ` values
    -- because `M.ρ` is injective (`M.ρ_injective`) and `exp((t + δ) X) = exp(δ X) * exp(t X)`!
    have hflow_add : ∀ δ : ℝ,
        ringRotFlow M u hu (t + δ) ω = ringRotFlow M u hu δ (ringRotFlow M u hu t ω) := by
      intro δ
      funext x
      apply M.ρ_faithful
      simp only [ringRotFlow, M.ρ.map_mul, rho_expGroupElem, ← Matrix.mul_assoc]
      congr 1
      have hcomm : Commute ((δ : ℂ) • u x.1) ((t : ℂ) • u x.1) :=
        (Commute.refl (u x.1)).smul_left _ |>.smul_right _
      rw [← Matrix.exp_add_of_commute ((δ : ℂ) • u x.1) ((t : ℂ) • u x.1) hcomm,
        ← add_smul, ← Complex.ofReal_add, add_comm]
    have h0 : HasDerivAt (fun δ => ringWeight M C (ringRotFlow M u hu δ (ringRotFlow M u hu t ω)))
        (-ringWeight M C (ringRotFlow M u hu t ω) *
          ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2
            (ringRotFlow M u hu t ω)) (t - t) := by
      rw [sub_self]
      exact hasDerivAt_ringWeight_ringRot M hR hL C u hu hbdry (ringRotFlow M u hu t ω)
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t h0 hshift
    simp only [mul_one] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_apply]
    have hs : s = t + (s - t) := by ring
    conv_lhs => rw [hs, hflow_add (s - t)]
  have hΦ_deriv : ∀ ω t, t ∈ Metric.ball (0 : ℝ) 1 →
      HasDerivAt (fun s => Φ s ω) (Φ' t ω) t := fun ω t ht =>
    (hW_deriv_at ω t).mul (hderiv ω t ht)
  have hΦ_meas : ∀ t : ℝ, AEStronglyMeasurable (Φ t) μR := fun t => by
    have hmp := measurePreserving_ringRotFlow M (R := R) (L := L) u hu t
    exact (hbm_W.1.mul hF_meas).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hΦ'_meas : AEStronglyMeasurable (Φ' 0) μR := by
    have h0 : Φ' 0 = fun ω => (-ringWeight M C ω *
        ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 ω) * F ω +
        ringWeight M C ω * dF ω := by
      funext ω; dsimp only [Φ']; simp only [ringRotFlow_zero]
    rw [h0]
    exact ((hbm_W.1.neg.mul hbm_j.1).mul hF_meas).add (hbm_W.1.mul hdF_meas)
  have hΦ0_int : Integrable (Φ 0) μR := by
    refine Integrable.of_bound (hΦ_meas 0) (max 0 CW * max 0 CF)
      (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Φ]
    rw [norm_mul, Real.norm_eq_abs (F _)]
    exact mul_le_mul (le_trans (hCW _) (le_max_right _ _))
      (le_trans (hCF _) (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  have hΦ'_bdd : ∀ ω t, t ∈ Metric.ball (0 : ℝ) 1 →
      ‖Φ' t ω‖ ≤ (max 0 CW * max 0 Cj) * max 0 CF + max 0 CW * max 0 CdF := by
    intro ω t _
    dsimp only [Φ']
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs (F _)]
      exact mul_le_mul
        (mul_le_mul (le_trans (hCW _) (le_max_right _ _))
          (le_trans (hCj _) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
        (le_trans (hCF _) (le_max_right _ _)) (abs_nonneg _) (mul_nonneg (le_max_left _ _) (le_max_left _ _))
    · rw [norm_mul, Real.norm_eq_abs (dF _)]
      exact mul_le_mul (le_trans (hCW _) (le_max_right _ _))
        (le_trans (hCdF _) (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μR)
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (F := Φ) (F' := Φ')
    (bound := fun _ => (max 0 CW * max 0 Cj) * max 0 CF + max 0 CW * max 0 CdF)
    (Filter.Eventually.of_forall hΦ_meas)
    hΦ0_int hΦ'_meas
    (Filter.Eventually.of_forall hΦ'_bdd)
    (integrable_const (μ := μR) _)
    (Filter.Eventually.of_forall hΦ_deriv)).2
  have hzero : ∫ ω, Φ' 0 ω ∂μR = 0 := hdiff.unique hderiv_const
  have hInt1 : Integrable (fun ω => -(ringWeight M C ω *
      (ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 ω * F ω))) μR := by
    refine Integrable.of_bound ((hbm_W.1.mul (hbm_j.1.mul hF_meas)).neg)
      (max 0 CW * (max 0 Cj * max 0 CF)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_neg, norm_mul, norm_mul, Real.norm_eq_abs (F _)]
    exact mul_le_mul (le_trans (hCW ω) (le_max_right _ _))
      (mul_le_mul (le_trans (hCj ω) (le_max_right _ _))
        (le_trans (hCF ω) (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _))
      (by positivity) (le_max_left _ _)
  have hInt2 : Integrable (fun ω => ringWeight M C ω * dF ω) μR := by
    refine Integrable.of_bound (hbm_W.1.mul hdF_meas) (max 0 CW * max 0 CdF)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs (dF _)]
    exact mul_le_mul (le_trans (hCW ω) (le_max_right _ _))
      (le_trans (hCdF ω) (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  have hΦ'0_rew : Φ' 0 = fun ω =>
      -(ringWeight M C ω * (ringFieldCurrent M C (discreteGradField (R * L) u).1
          (discreteGradField (R * L) u).2 ω * F ω)) +
      ringWeight M C ω * dF ω := by
    funext ω; dsimp only [Φ']; simp only [ringRotFlow_zero]; ring
  rw [hΦ'0_rew, integral_add hInt1 hInt2, integral_neg] at hzero
  rw [integral_ringProbMeasure_eq_ringExpect, integral_ringProbMeasure_eq_ringExpect]
  unfold ringExpect
  congr 1
  linarith

/-- FULL concrete `eq:score` on `jointCellMeasure M C`:
combining `ring_ibp_eq_score` (ring half) and `ConcreteScoreDeriv.cellGaussian_skew_trans_ibp`
(skew-rotation + translation Gaussian half), for EVERY smooth polynomial-growth joint observable
`F(ω_ring, n)` with ring derivative `dF_ring` and noise partial derivatives `dF_noise`:
`∫ p, D_u F p ∂(jointCellMeasure M C) = ∫ p, jointCurrentOfField M C h T (d_S u).1 (d_S u).2 dSu_anc p * F p ∂(jointCellMeasure M C)`! -/
public theorem joint_ibp_eq_score
    (M : PCMGroupRep) {β h : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu_anc_skew : ∀ c, (u_anc c)ᴴ = -u_anc c)
    (dSu_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (F dF_ring : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) → ℝ)
    (dF_noise : CellNoiseIdx M L → ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) → ℝ)
    -- Ring slice regularity at every `n`
    (hF_ring_meas : ∀ n, AEStronglyMeasurable (fun ω => F (ω, n)) (M.productHaar {x // x ∈ ringSites R L}))
    (hdF_ring_meas : ∀ n, AEStronglyMeasurable (fun ω => dF_ring (ω, n)) (M.productHaar {x // x ∈ ringSites R L}))
    (hF_ring_bdd : ∀ n, ∃ CF : ℝ, ∀ ω, |F (ω, n)| ≤ CF)
    (hdF_ring_bdd : ∀ n, ∃ CdF : ℝ, ∀ ω, |dF_ring (ω, n)| ≤ CdF)
    (hF_ring_deriv : ∀ n ω t, t ∈ Metric.ball (0 : ℝ) 1 →
      HasDerivAt (fun s => F (ringRotFlow M u hu s ω, n)) (dF_ring (ringRotFlow M u hu t ω, n)) t)
    -- Noise slice 1D Gaussian IBP at every `ω_ring`
    (hibp_const : ∀ ω i,
      ∫ n, dF_noise i (ω, n) ∂(cellGaussianMeasure M L) =
        ∫ n, n i * F (ω, n) ∂(cellGaussianMeasure M L))
    (hibp_other : ∀ ω i j, i ≠ j →
      ∫ n, n j * dF_noise i (ω, n) ∂(cellGaussianMeasure M L) =
        ∫ n, n i * n j * F (ω, n) ∂(cellGaussianMeasure M L))
    (hInt_dFn : ∀ ω i, Integrable (fun n => dF_noise i (ω, n)) (cellGaussianMeasure M L))
    (hInt_ndFn : ∀ ω i j, Integrable (fun n => n j * dF_noise i (ω, n)) (cellGaussianMeasure M L))
    (hInt_nF : ∀ ω i, Integrable (fun n => n i * F (ω, n)) (cellGaussianMeasure M L))
    -- Joint integrability for Fubini on `jointCellMeasure M C`
    (hInt_ring_LHS : Integrable dF_ring (jointCellMeasure M C))
    (hInt_noise_LHS : Integrable (fun p =>
      ∑ idx : CellNoiseIdx M L,
        ((∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T u_anc idx idx' * p.2 idx') +
          (L : ℝ)⁻¹ * (subcellSqrtMat M C h T p.1 idx.1).mulVec
            ((dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) *
          dF_noise idx p) (jointCellMeasure M C))
    (hInt_ring_RHS : Integrable (fun p =>
      ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 p.1 * F p)
      (jointCellMeasure M C))
    (hInt_noise_RHS : Integrable (fun p =>
      ((L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L,
        (subcellSqrtMat M C h T p.1 idx.1).mulVec
          ((dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2) * p.2 idx) * F p)
      (jointCellMeasure M C)) :
    (∫ p, (dF_ring p + ∑ idx : CellNoiseIdx M L,
        ((∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T u_anc idx idx' * p.2 idx') +
          (L : ℝ)⁻¹ * (subcellSqrtMat M C h T p.1 idx.1).mulVec
            ((dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) *
          dF_noise idx p) ∂(jointCellMeasure M C)) =
    ∫ p, jointCurrentOfField M C h T (discreteGradField (R * L) u).1
      (discreteGradField (R * L) u).2 dSu_anc p * F p ∂(jointCellMeasure M C) := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  rw [integral_add hInt_ring_LHS hInt_noise_LHS]
  have hRHS_split : (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        jointCurrentOfField M C h T (discreteGradField (R * L) u).1
          (discreteGradField (R * L) u).2 dSu_anc p * F p) =
      fun p =>
        ringFieldCurrent M C (discreteGradField (R * L) u).1 (discreteGradField (R * L) u).2 p.1 * F p +
        ((L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L,
          (subcellSqrtMat M C h T p.1 idx.1).mulVec
            ((dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2) * p.2 idx) * F p := by
    funext p; unfold jointCurrentOfField; ring
  rw [hRHS_split, integral_add hInt_ring_RHS hInt_noise_RHS]
  congr 1
  · -- Ring half via `integral_prod_symm` + `ring_ibp_eq_score`
    unfold jointCellMeasure at hInt_ring_LHS hInt_ring_RHS ⊢
    rw [integral_prod_symm _ hInt_ring_LHS, integral_prod_symm _ hInt_ring_RHS]
    refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
    exact ring_ibp_eq_score M hR hL C u hu hbdry (fun ω => F (ω, n)) (fun ω => dF_ring (ω, n))
      (hF_ring_meas n) (hdF_ring_meas n) (hF_ring_bdd n) (hdF_ring_bdd n) (hF_ring_deriv n)
  · -- Noise half via `integral_prod` + `cellGaussian_skew_trans_ibp`
    unfold jointCellMeasure at hInt_noise_LHS hInt_noise_RHS ⊢
    rw [integral_prod _ hInt_noise_LHS, integral_prod _ hInt_noise_RHS]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    let b : CellNoiseIdx M L → ℝ := fun idx =>
      (L : ℝ)⁻¹ * (subcellSqrtMat M C h T ω idx.1).mulVec
        ((dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)
    have hgauss := cellGaussian_skew_trans_ibp M L (jointBlockSkewMat M L T u_anc)
      (jointBlockSkewMat_skew M L T hskew u_anc hu_anc_skew) b
      (fun n => F (ω, n)) (fun i n => dF_noise i (ω, n))
      (hibp_const ω) (hibp_other ω) (hInt_dFn ω) (hInt_ndFn ω) (hInt_nF ω)
    have hb_rew : (fun n : CellNoiseIdx M L → ℝ => (∑ i : CellNoiseIdx M L, b i * n i) * F (ω, n)) =
        fun n => ((L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L,
          (subcellSqrtMat M C h T ω idx.1).mulVec
            ((dSu_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2) * n idx) * F (ω, n) := by
      funext n; dsimp only [b]; rw [Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hb_rew] at hgauss
    exact hgauss

end PCMMassGap
