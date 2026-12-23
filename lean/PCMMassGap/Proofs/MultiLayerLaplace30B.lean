-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.ExpChordAsymptotic
public import PCMMassGap.Proofs.LieHaarDensity
public import PCMMassGap.Proofs.CalibrationDrift30B
public import PCMMassGap.Proofs.WindowResolvent30B
public import PCMMassGap.Proofs.InitialLayerAndLaplace30B
public import PCMMassGap.Proofs.LocalCumulantAndPhysicalBridge30B
public import PCMMassGap.Proofs.PhysicalProjTaylorAndKernel30B
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Multi-Layer Pinned Gaussian, Conditional-Variance Tower Identity, Shifted-Coupling Action & Local Laplace Bridge

Pure Lean proofs for Sections 3 and 4 (`v1.tex §4, 1436–1534`) with ZERO extra axioms:

1. **Pinned Multi-Layer Gaussian Form, Coordinate Shear Equivalence & Exact Layer-Residual Expectation:**
   - `MultiLayerUnpinnedSite m L s`, `multiLayerScalarQuadForm`, `multiLayerScalarMatrix`.
   - `multiLayerShearEquiv`: explicit `ℝ`-linear equivalence
     `(MultiLayerUnpinnedSite m L s → ℝ) ≃ₗ[ℝ] (MultiLayerMicroUnpinned m L s → ℝ) × (MultiLayerObsIdx m L s → ℝ)`
     diagonalizing `multiLayerScalarQuadForm` into microscopic pinned Laplacian energy plus
     unit-precision independent observation residuals.
   - `multiLayerScalarMatrix_isHermitian`, `multiLayerScalarMatrix_quad_eq`, and
     `multiLayerScalarMatrix_posDef` (explicit strict positivity `c_min > 0`).
   - `multiLayerFullMatrix M spec m s` (`Q_scalar ⊗ I_d`) and
     `multiLayerGauss_obsLayerQuad_expect`: exact expectation
     `E_{γ_Q}[Q_r(Z)] = M.dim * (torusDim m L r)^2` for every layer `r : Fin s`.
2. **Exact Conditional-Variance / Tower Identity for Sequential Gaussian Layer Elimination:**
   - `tower_cumulant_second_order_exact`: for any probability measure `μ_Y`, Markov kernel `κ`,
     `a(y) = E[V₁ | y]`, and `b(y) = E[V₂ | y] - (1/2) Var(V₁ | y)`, proves exact cancellation
     `E[b] - (1/2) Var(a) = E[V₂] - (1/2) Var(V₁)` under `μ_Y ⊗ₘ κ`.
   - `iterated_tower_cumulant_second_order_exact`: `s`-step sequential preservation.
3. **Gaussian `ℓ²`-Annulus `O(β^{-2})` Polynomial-Tail Bound & Shifted-Coupling Multi-Layer Taylor-4:**
   - `gaussian_l2_annulus_poly_tail`: splitting `exp(-c ‖z‖₂²)` into two equal factors yields
     `O(β^{-2})` tails for every fixed polynomial prefactor on `{∑ z_i² > (log β)²}`.
   - `shiftedMultiLayerExp` (with exact chronological indexing `h(r) = s - 1 - r` on layer `r : Fin s`)
     with `inObsTube`, lower quadratic bound
     `(1/2) multiLayerQuadForm ≤ multiLayerTrueObsAction` on a shrunk `ℓ²`-ball, and uniform
     4th-order expansion with exact `+(B_{s-1-r}/2) Q_r` shift at order `β⁻¹`.
4. **Actual Multi-Layer True-Projected Local Laplace `β⁻¹` Expansion & Shifted-Coupling Cancellation:**
   - `multilayer_true_projected_laplace_inv_beta`: applies `local_cumulant_growing_cutoff_inv_beta`
     directly to the actual pinned `(s + 1)`-layer shifted-coupling Haar integral using the product
     Cartan chart (`exists_local_exp_haar_chart`), Haar Jacobian expansion
     (`haar_jacobian_fourth_order_uniform_ball`), compact exterior gap
     (`exists_multilayer_true_projected_exterior_gap`), and `gaussian_l2_annulus_poly_tail`
     (pure standard axioms, no outside Laplace input!).
   - `multilayer_normalized_shifted_cancellation`: dividing by
     `∏_{r < s} (obsZ M (β + B_{s-1-r}))^{n_r²}` via `obsZ_shifted_large_beta_asymp` yields
     exact `log β` coefficient `-M.dim * (n_s² - 1) / 2` and exact cancellation of all `B_{s-1-r}`
     shifts at order `β⁻¹`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal
open MeasureTheory ProbabilityTheory Filter

/-! ### 1. Pinned Multi-Layer Gaussian Form, Coordinate Shear & Exact Layer-Residual Expectation -/

/-- All sites across the `(s + 1)`-layer torus stack. -/
abbrev MultiLayerSite (m L s : ℕ) [NeZero m] [NeZero L] : Type :=
  Σ r : Fin (s + 1), TorusSite (torusDim m L r.val)

/-- Unpinned sites of the `(s + 1)`-layer torus stack (omitting only the top origin `(0, 0)`). -/
abbrev MultiLayerUnpinnedSite (m L s : ℕ) [NeZero m] [NeZero L] : Type :=
  { p : MultiLayerSite m L s // ¬ (p.1 = 0 ∧ p.2 = 0) }

/-- Unpinned microscopic sites at layer `Fin.last s` (omitting `0`). -/
abbrev MultiLayerMicroUnpinned (m L s : ℕ) [NeZero m] [NeZero L] : Type :=
  { x : TorusSite (torusDim m L (Fin.last s).val) // x ≠ 0 }

/-- Coarse-layer observation site index across all `s` coarse-graining steps `r : Fin s`. -/
abbrev MultiLayerObsIdx (m L s : ℕ) [NeZero m] [NeZero L] : Type :=
  Σ r : Fin s, TorusSite (torusDim m L r.castSucc.val)

/-- Sub-block fine site at layer `b` corresponding to coarse site `Y` at layer `a` and offset `p`. -/
def obsSubSiteNat (m L a b : ℕ) [NeZero m] [NeZero L]
    (Y : TorusSite (torusDim m L a)) (p : Fin L × Fin L) :
    TorusSite (torusDim m L b) :=
  (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L b)),
   ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L b)))

/-- Extend an unpinned scalar field to all `(s + 1)` layers by pinning `(0, 0)` to `0`. -/
def extendPinnedScalar {m L s : ℕ} [NeZero m] [NeZero L]
    (v : MultiLayerUnpinnedSite m L s → ℝ) :
    ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ :=
  fun r x => if h : r = 0 ∧ x = 0 then 0 else v ⟨⟨r, x⟩, h⟩

/-- Extend an unpinned group configuration to `MultiLayerTorusConfig M m L s` by pinning `(0, 0)` to `1`. -/
def extendPinnedGroup {M : PCMGroupRep} {m L s : ℕ} [NeZero m] [NeZero L]
    (u : MultiLayerUnpinnedSite m L s → M.G) : MultiLayerTorusConfig M m L s :=
  fun r x => if h : r = 0 ∧ x = 0 then 1 else u ⟨⟨r, x⟩, h⟩

private lemma frobNormSq_nonneg_ml {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]

public lemma extendPinnedGroup_top_zero {M : PCMGroupRep} {m L s : ℕ} [NeZero m] [NeZero L]
    (u : MultiLayerUnpinnedSite m L s → M.G) :
    multiLayerTop (extendPinnedGroup u) 0 = 1 := by
  unfold multiLayerTop extendPinnedGroup
  split_ifs with h
  · rfl
  · exact (h ⟨rfl, rfl⟩).elim

/-- Single-layer observation scalar residual at `(r, Y)`. -/
noncomputable def obsScalarResid {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] {s : ℕ}
    (f : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ)
    (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)) : ℝ :=
  f r.castSucc Y -
    ∑ p : Fin L × Fin L, spec.b_wt p * f r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)

/-- Scalar `(s + 1)`-layer Gaussian quadratic form matching `multiLayerQuadForm` per tangent coordinate. -/
noncomputable def multiLayerScalarQuadForm {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (f : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ) : ℝ :=
  (∑ x : TorusSite (torusDim m L (Fin.last s).val),
      ((f (Fin.last s) (x + stepX _) - f (Fin.last s) x) ^ 2 +
       (f (Fin.last s) (x + stepY _) - f (Fin.last s) x) ^ 2)) +
    ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
      (obsScalarResid spec m f r Y) ^ 2

/-- Symmetric bilinear polarization of `multiLayerScalarQuadForm`. -/
noncomputable def multiLayerScalarBilin {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (f g : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ) : ℝ :=
  (∑ x : TorusSite (torusDim m L (Fin.last s).val),
      ((f (Fin.last s) (x + stepX _) - f (Fin.last s) x) *
       (g (Fin.last s) (x + stepX _) - g (Fin.last s) x) +
       (f (Fin.last s) (x + stepY _) - f (Fin.last s) x) *
       (g (Fin.last s) (x + stepY _) - g (Fin.last s) x))) +
    ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
      obsScalarResid spec m f r Y * obsScalarResid spec m g r Y

/-- Single-layer observation quadratic form `Q_r(X) = ∑_Y ‖X_{r, Y} - (Q X_{r+1})_Y‖_HS²` (`r : Fin s`). -/
noncomputable def multiLayerObsLayerQuad (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) (r : Fin s)
    (X : ∀ r' : Fin (s + 1), TorusSite (torusDim m L r'.val) →
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  ∑ Y : TorusSite (torusDim m L r.castSucc.val),
    frobNormSq (X r.castSucc Y -
      ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
        X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))

/-- Exact symmetric precision matrix of the scalar `(s + 1)`-layer pinned Gaussian. -/
noncomputable def multiLayerScalarMatrix {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) :
    Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerUnpinnedSite m L s) ℝ :=
  fun p q =>
    multiLayerScalarBilin spec m s
      (extendPinnedScalar (Pi.single p 1))
      (extendPinnedScalar (Pi.single q 1))

private lemma extendPinnedScalar_linear {m L s : ℕ} [NeZero m] [NeZero L]
    (v : MultiLayerUnpinnedSite m L s → ℝ) (r : Fin (s + 1)) (x : TorusSite (torusDim m L r.val)) :
    extendPinnedScalar v r x =
      ∑ p : MultiLayerUnpinnedSite m L s, v p * extendPinnedScalar (Pi.single p 1) r x := by
  unfold extendPinnedScalar
  split_ifs with h
  · simp
  · rw [Finset.sum_eq_single ⟨⟨r, x⟩, h⟩]
    · simp
    · intro p _ hp
      have hne : (⟨⟨r, x⟩, h⟩ : MultiLayerUnpinnedSite m L s) ≠ p := hp.symm
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma obsScalarResid_linear {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] {s : ℕ}
    (v : MultiLayerUnpinnedSite m L s → ℝ)
    (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)) :
    obsScalarResid spec m (extendPinnedScalar v) r Y =
      ∑ p : MultiLayerUnpinnedSite m L s,
        v p * obsScalarResid spec m (extendPinnedScalar (Pi.single p 1)) r Y := by
  unfold obsScalarResid
  rw [extendPinnedScalar_linear v r.castSucc Y]
  have h2 : ∑ q : Fin L × Fin L, spec.b_wt q *
        extendPinnedScalar v r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y q) =
      ∑ p : MultiLayerUnpinnedSite m L s, v p *
        (∑ q : Fin L × Fin L, spec.b_wt q *
          extendPinnedScalar (Pi.single p 1) r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y q)) := by
    simp_rw [extendPinnedScalar_linear v r.succ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

public lemma multiLayerScalarMatrix_isHermitian {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) :
    (multiLayerScalarMatrix spec m s).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, multiLayerScalarMatrix,
    multiLayerScalarBilin]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => by ring
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Y _ => by ring

public lemma multiLayerScalarMatrix_quad_eq {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (v : MultiLayerUnpinnedSite m L s → ℝ) :
    dotProduct v ((multiLayerScalarMatrix spec m s) *ᵥ v) =
      multiLayerScalarQuadForm spec m s (extendPinnedScalar v) := by
  have hB_add_left : ∀ f₁ f₂ g,
      multiLayerScalarBilin spec m s (fun r x => f₁ r x + f₂ r x) g =
        multiLayerScalarBilin spec m s f₁ g + multiLayerScalarBilin spec m s f₂ g := by
    intro f₁ f₂ g
    unfold multiLayerScalarBilin obsScalarResid
    have h1 : ∑ x : TorusSite (torusDim m L (Fin.last s).val),
        (((f₁ (Fin.last s) (x + stepX _) + f₂ (Fin.last s) (x + stepX _)) - (f₁ (Fin.last s) x + f₂ (Fin.last s) x)) *
          (g (Fin.last s) (x + stepX _) - g (Fin.last s) x) +
         ((f₁ (Fin.last s) (x + stepY _) + f₂ (Fin.last s) (x + stepY _)) - (f₁ (Fin.last s) x + f₂ (Fin.last s) x)) *
          (g (Fin.last s) (x + stepY _) - g (Fin.last s) x)) =
        (∑ x : TorusSite (torusDim m L (Fin.last s).val),
          ((f₁ (Fin.last s) (x + stepX _) - f₁ (Fin.last s) x) * (g (Fin.last s) (x + stepX _) - g (Fin.last s) x) +
           (f₁ (Fin.last s) (x + stepY _) - f₁ (Fin.last s) x) * (g (Fin.last s) (x + stepY _) - g (Fin.last s) x))) +
        (∑ x : TorusSite (torusDim m L (Fin.last s).val),
          ((f₂ (Fin.last s) (x + stepX _) - f₂ (Fin.last s) x) * (g (Fin.last s) (x + stepX _) - g (Fin.last s) x) +
           (f₂ (Fin.last s) (x + stepY _) - f₂ (Fin.last s) x) * (g (Fin.last s) (x + stepY _) - g (Fin.last s) x))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
        ((f₁ r.castSucc Y + f₂ r.castSucc Y) - ∑ p, spec.b_wt p * (f₁ r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p) +
            f₂ r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) *
          (g r.castSucc Y - ∑ p, spec.b_wt p * g r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) =
        (∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          (f₁ r.castSucc Y - ∑ p, spec.b_wt p * f₁ r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) *
          (g r.castSucc Y - ∑ p, spec.b_wt p * g r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) +
        (∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          (f₂ r.castSucc Y - ∑ p, spec.b_wt p * f₂ r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) *
          (g r.castSucc Y - ∑ p, spec.b_wt p * g r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Y _ => ?_
      simp_rw [mul_add, Finset.sum_add_distrib]; ring
    rw [h1, h2]; ring
  have hB_smul_left : ∀ (c : ℝ) f g,
      multiLayerScalarBilin spec m s (fun r x => c * f r x) g =
        c * multiLayerScalarBilin spec m s f g := by
    intro c f g
    unfold multiLayerScalarBilin obsScalarResid
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => by ring
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have h : ∑ p, spec.b_wt p * (c * f r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) =
          c * ∑ p, spec.b_wt p * f r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [h]; ring
  have hB_symm : ∀ f g, multiLayerScalarBilin spec m s f g = multiLayerScalarBilin spec m s g f := by
    intro f g; unfold multiLayerScalarBilin
    congr 1
    · refine Finset.sum_congr rfl fun x _ => by ring
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Y _ => by ring
  have hB_sum_left : ∀ (S : Finset (MultiLayerUnpinnedSite m L s))
      (F : MultiLayerUnpinnedSite m L s → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ) g,
      multiLayerScalarBilin spec m s (fun r x => ∑ p ∈ S, F p r x) g =
        ∑ p ∈ S, multiLayerScalarBilin spec m s (F p) g := by
    intro S F g; classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : multiLayerScalarBilin spec m s (fun _ _ => (0 : ℝ)) g = 0 := by
        have := hB_smul_left 0 (fun _ _ => (0 : ℝ)) g; simpa using this
      exact h0
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [hB_add_left (F a) (fun r x => ∑ p ∈ S, F p r x) g, ih]
  have hB_v : ∀ g,
      ∑ p : MultiLayerUnpinnedSite m L s, v p * multiLayerScalarBilin spec m s (extendPinnedScalar (Pi.single p 1)) g =
        multiLayerScalarBilin spec m s (extendPinnedScalar v) g := by
    intro g
    have heq : extendPinnedScalar v = fun r x => ∑ p : MultiLayerUnpinnedSite m L s,
        v p * extendPinnedScalar (Pi.single p 1) r x := funext fun r => funext fun x => extendPinnedScalar_linear v r x
    rw [heq, hB_sum_left]
    refine Finset.sum_congr rfl fun p _ => (hB_smul_left (v p) _ g).symm
  have hdiag : multiLayerScalarBilin spec m s (extendPinnedScalar v) (extendPinnedScalar v) =
      multiLayerScalarQuadForm spec m s (extendPinnedScalar v) := by
    unfold multiLayerScalarBilin multiLayerScalarQuadForm
    congr 1
    · refine Finset.sum_congr rfl fun x _ => by ring
    · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Y _ => by ring
  unfold dotProduct Matrix.mulVec dotProduct multiLayerScalarMatrix
  have hinner : ∀ p : MultiLayerUnpinnedSite m L s,
      (∑ q : MultiLayerUnpinnedSite m L s,
        multiLayerScalarBilin spec m s (extendPinnedScalar (Pi.single p 1))
          (extendPinnedScalar (Pi.single q 1)) * v q) =
      multiLayerScalarBilin spec m s (extendPinnedScalar (Pi.single p 1)) (extendPinnedScalar v) := by
    intro p
    have hcomm : (∑ q : MultiLayerUnpinnedSite m L s,
        multiLayerScalarBilin spec m s (extendPinnedScalar (Pi.single p 1))
          (extendPinnedScalar (Pi.single q 1)) * v q) =
        ∑ q : MultiLayerUnpinnedSite m L s,
          v q * multiLayerScalarBilin spec m s (extendPinnedScalar (Pi.single q 1))
            (extendPinnedScalar (Pi.single p 1)) :=
      Finset.sum_congr rfl fun q _ => by rw [hB_symm]; ring
    rw [hcomm, hB_v, hB_symm]
  simp_rw [hinner]
  rw [hB_v, hdiag]

/-! #### Explicit Coordinate Shear Equivalence `Φ` Diagonalizing `multiLayerScalarQuadForm` -/

/-- Backward recursion reconstructing unshifted layers `s - k` from pinned microscopic
coordinates `u` and observation residuals `w`. -/
noncomputable def shearBackLayer {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (u : MultiLayerMicroUnpinned m L s → ℝ)
    (w : MultiLayerObsIdx m L s → ℝ) :
    ∀ (k : ℕ), k ≤ s → TorusSite (torusDim m L (s - k)) → ℝ
  | 0, _, x => if hx : x = 0 then 0 else u ⟨x, hx⟩
  | k + 1, hk, Y =>
      w ⟨⟨s - (k + 1), by omega⟩, Y⟩ +
        ∑ p : Fin L × Fin L, spec.b_wt p *
          shearBackLayer spec m s u w k (by omega)
            (obsSubSiteNat m L (s - (k + 1)) (s - k) Y p)

private lemma shearBackLayer_add {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (u₁ u₂ : MultiLayerMicroUnpinned m L s → ℝ)
    (w₁ w₂ : MultiLayerObsIdx m L s → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ s) (x : TorusSite (torusDim m L (s - k))),
      shearBackLayer spec m s (u₁ + u₂) (w₁ + w₂) k hk x =
        shearBackLayer spec m s u₁ w₁ k hk x + shearBackLayer spec m s u₂ w₂ k hk x := by
  intro k
  induction k with
  | zero =>
    intro hk x
    simp only [shearBackLayer, Pi.add_apply]
    split_ifs <;> ring
  | succ k ih =>
    intro hk Y
    simp only [shearBackLayer, Pi.add_apply, ih (by omega), mul_add, Finset.sum_add_distrib]
    ring

private lemma shearBackLayer_smul {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (c : ℝ) (u : MultiLayerMicroUnpinned m L s → ℝ) (w : MultiLayerObsIdx m L s → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ s) (x : TorusSite (torusDim m L (s - k))),
      shearBackLayer spec m s (c • u) (c • w) k hk x =
        c * shearBackLayer spec m s u w k hk x := by
  intro k
  induction k with
  | zero =>
    intro hk x
    simp only [shearBackLayer, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  | succ k ih =>
    intro hk Y
    simp only [shearBackLayer, Pi.smul_apply, smul_eq_mul, ih (by omega)]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by ring

private lemma obsSubSiteNat_cast_apply {m L s : ℕ} [NeZero m] [NeZero L]
    (f : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ)
    (a : ℕ) (r₁ r₂ : Fin (s + 1)) (h : r₁.val = r₂.val)
    (Y : TorusSite (torusDim m L a)) (p : Fin L × Fin L) :
    f r₁ (obsSubSiteNat m L a r₁.val Y p) = f r₂ (obsSubSiteNat m L a r₂.val Y p) := by
  have heq : r₁ = r₂ := Fin.ext h
  subst heq; rfl

private lemma shearBackLayer_reconstruct {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (f : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ) :
    let u : MultiLayerMicroUnpinned m L s → ℝ :=
      fun x => f (Fin.last s) x.1 - f (Fin.last s) 0
    let w : MultiLayerObsIdx m L s → ℝ :=
      fun q => obsScalarResid spec m f q.1 q.2
    ∀ (k : ℕ) (hk : k ≤ s) (x : TorusSite (torusDim m L (s - k))),
      shearBackLayer spec m s u w k hk x =
        f ⟨s - k, by omega⟩ x - f (Fin.last s) 0 := by
  intro u w k
  induction k with
  | zero =>
    intro hk x
    change (if hx : x = 0 then 0 else u ⟨x, hx⟩) = f (Fin.last s) x - f (Fin.last s) 0
    split_ifs with hx
    · rw [hx, sub_self]
    · rfl
  | succ k ih =>
    intro hk Y
    simp only [shearBackLayer]
    have hih : ∀ p : Fin L × Fin L,
        shearBackLayer spec m s u w k (by omega) (obsSubSiteNat m L (s - (k + 1)) (s - k) Y p) =
          f ⟨s - k, by omega⟩ (obsSubSiteNat m L (s - (k + 1)) (s - k) Y p) -
            f (Fin.last s) 0 :=
      fun p => ih (by omega) _
    simp_rw [hih, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, spec.hb_sum, one_mul]
    let r : Fin s := ⟨s - (k + 1), by omega⟩
    have hsucc_eq : ∀ p : Fin L × Fin L,
        f ⟨s - k, by omega⟩ (obsSubSiteNat m L (s - (k + 1)) (s - k) Y p) =
          f r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p) := fun p =>
      obsSubSiteNat_cast_apply f (s - (k + 1)) ⟨s - k, by omega⟩ r.succ
        (by dsimp only [r, Fin.succ]; omega) Y p
    simp_rw [hsucc_eq]
    dsimp only [w, obsScalarResid]
    change (f ⟨s - (k + 1), by omega⟩ Y -
        ∑ p : Fin L × Fin L, spec.b_wt p * f r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) +
      ((∑ p : Fin L × Fin L, spec.b_wt p * f r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) -
        f (Fin.last s) 0) = _
    ring

/-- Microscopic pinned quadratic energy on `u : MultiLayerMicroUnpinned m L s → ℝ`. -/
noncomputable def microPinnedQuadForm {m L s : ℕ} [NeZero m] [NeZero L]
    (u : MultiLayerMicroUnpinned m L s → ℝ) : ℝ :=
  let f : TorusSite (torusDim m L (Fin.last s).val) → ℝ :=
    fun x => if hx : x = 0 then 0 else u ⟨x, hx⟩
  ∑ x : TorusSite (torusDim m L (Fin.last s).val),
    ((f (x + stepX _) - f x) ^ 2 + (f (x + stepY _) - f x) ^ 2)

/-- Cast a torus site across a provably equal modulus. -/
def castTorusSite {a b : ℕ} (h : a = b) (x : TorusSite a) : TorusSite b := h ▸ x

private lemma castTorusSite_zero {a b : ℕ} (h : a = b) :
    castTorusSite h (0 : TorusSite a) = (0 : TorusSite b) := by
  subst h; rfl

private lemma castTorusSite_rfl {a : ℕ} (x : TorusSite a) :
    castTorusSite rfl x = x := rfl

private lemma castTorusSite_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : TorusSite a) :
    castTorusSite h2 (castTorusSite h1 x) = castTorusSite (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma extendPinnedScalar_cast {m L s : ℕ} [NeZero m] [NeZero L]
    (v : MultiLayerUnpinnedSite m L s → ℝ) (r₁ r₂ : Fin (s + 1)) (h : r₁.val = r₂.val)
    (x : TorusSite (torusDim m L r₁.val)) :
    extendPinnedScalar v r₂ (castTorusSite (congrArg (torusDim m L) h) x) =
      extendPinnedScalar v r₁ x := by
  cases r₁ with | mk a ha => cases r₂ with | mk b hb =>
    dsimp only at h; subst h; rfl

private lemma shearBackLayer_zero_eval {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (u : MultiLayerMicroUnpinned m L s → ℝ) (w : MultiLayerObsIdx m L s → ℝ)
    (k : ℕ) (hk0 : k = 0) (hk : k ≤ s) (x : TorusSite (torusDim m L (s - k))) :
    shearBackLayer spec m s u w k hk x =
      let x' : TorusSite (torusDim m L (Fin.last s).val) :=
        castTorusSite (congrArg (torusDim m L) (by rw [Fin.val_last]; omega)) x
      if hx : x' = 0 then 0 else u ⟨x', hx⟩ := by
  subst hk0; rfl

private lemma shearBackLayer_step_eval {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (u : MultiLayerMicroUnpinned m L s → ℝ) (w : MultiLayerObsIdx m L s → ℝ)
    (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)) :
    shearBackLayer spec m s u w (s - r.castSucc.val) (Nat.sub_le s r.castSucc.val)
      (castTorusSite (congrArg (torusDim m L) (by rw [Fin.val_castSucc]; omega)) Y) =
    w ⟨r, Y⟩ + ∑ p : Fin L × Fin L, spec.b_wt p *
      shearBackLayer spec m s u w (s - r.succ.val) (Nat.sub_le s r.succ.val)
        (castTorusSite (congrArg (torusDim m L) (by rw [Fin.val_succ]; omega))
          (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) := by
  let k : ℕ := s - r.succ.val
  have hk_succ : s - r.castSucc.val = k + 1 := by
    dsimp only [k]; rw [Fin.val_castSucc, Fin.val_succ]; omega
  have hgen : ∀ (n : ℕ) (hn : n ≤ s) (heq : n = k + 1)
      (hdim : torusDim m L r.castSucc.val = torusDim m L (s - n)),
      shearBackLayer spec m s u w n hn (castTorusSite hdim Y) =
      w ⟨r, Y⟩ + ∑ p : Fin L × Fin L, spec.b_wt p *
        shearBackLayer spec m s u w k (Nat.sub_le s r.succ.val)
          (castTorusSite (congrArg (torusDim m L) (by dsimp only [k]; rw [Fin.val_succ]; omega))
            (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) := by
    intro n hn heq hdim
    subst heq
    dsimp only [shearBackLayer]
    have ha : s - (k + 1) = r.castSucc.val := by
      dsimp only [k]; rw [Fin.val_castSucc, Fin.val_succ]; omega
    have hb : s - k = r.succ.val := by
      dsimp only [k]; rw [Fin.val_succ]; omega
    have haux : ∀ (a : ℕ) (ha' : a = r.castSucc.val) (hlt : a < s)
        (b : ℕ) (hb' : b = r.succ.val) (hdim' : torusDim m L r.castSucc.val = torusDim m L a),
        w ⟨⟨a, hlt⟩, castTorusSite hdim' Y⟩ +
          ∑ p : Fin L × Fin L, spec.b_wt p *
            shearBackLayer spec m s u w k (Nat.sub_le s r.succ.val)
              (castTorusSite (congrArg (torusDim m L) (by omega))
                (obsSubSiteNat m L a b (castTorusSite hdim' Y) p)) =
        w ⟨r, Y⟩ + ∑ p : Fin L × Fin L, spec.b_wt p *
          shearBackLayer spec m s u w k (Nat.sub_le s r.succ.val)
            (castTorusSite (congrArg (torusDim m L) (by dsimp only [k]; rw [Fin.val_succ]; omega))
              (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) := by
      intro a ha' hlt b hb' hdim'
      cases r with | mk rv hrv =>
        rw [Fin.val_castSucc] at ha'
        rw [Fin.val_succ] at hb'
        subst ha'; subst hb'
        rfl
    have h1 := haux (s - (k + 1)) ha (by rw [Fin.val_castSucc] at ha; omega) (s - k) hb hdim
    simpa only [castTorusSite_rfl] using h1
  exact hgen (s - r.castSucc.val) (Nat.sub_le s r.castSucc.val) hk_succ _

/-- Explicit `ℝ`-linear coordinate shear equivalence `Φ` mapping unpinned multi-layer fields
to `(microscopic pinned coordinates, all s layers of observation residuals)` and diagonalizing
`multiLayerScalarQuadForm`! -/
public noncomputable def multiLayerShearEquiv {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) :
    (MultiLayerUnpinnedSite m L s → ℝ) ≃ₗ[ℝ]
      ((MultiLayerMicroUnpinned m L s → ℝ) × (MultiLayerObsIdx m L s → ℝ)) where
  toFun v :=
    (fun x => extendPinnedScalar v (Fin.last s) x.1 - extendPinnedScalar v (Fin.last s) 0,
     fun q => obsScalarResid spec m (extendPinnedScalar v) q.1 q.2)
  invFun uw := fun p =>
    let r := p.1.1
    let x := p.1.2
    shearBackLayer spec m s uw.1 uw.2 (s - r.val) (Nat.sub_le s r.val)
      (castTorusSite (congrArg (torusDim m L) (by omega)) x) -
      shearBackLayer spec m s uw.1 uw.2 s le_rfl (0 : TorusSite (torusDim m L (s - s)))
  map_add' v₁ v₂ := by
    ext x
    · simp only [Prod.fst_add, Pi.add_apply, extendPinnedScalar]
      split_ifs <;> ring
    · simp only [Prod.snd_add, Pi.add_apply, obsScalarResid, extendPinnedScalar]
      have h1 : ∀ a b : Fin (s + 1), ∀ z : TorusSite (torusDim m L a.val),
          (if h : a = 0 ∧ z = 0 then (0 : ℝ) else v₁ ⟨⟨a, z⟩, h⟩ + v₂ ⟨⟨a, z⟩, h⟩) =
          (if h : a = 0 ∧ z = 0 then (0 : ℝ) else v₁ ⟨⟨a, z⟩, h⟩) +
          (if h : a = 0 ∧ z = 0 then (0 : ℝ) else v₂ ⟨⟨a, z⟩, h⟩) := by
        intro a _ z; split_ifs <;> ring
      simp_rw [h1 _ 0, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c v := by
    ext x
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendPinnedScalar]
      split_ifs <;> ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        obsScalarResid, extendPinnedScalar]
      have h1 : ∀ a : Fin (s + 1), ∀ z : TorusSite (torusDim m L a.val),
          (if h : a = 0 ∧ z = 0 then (0 : ℝ) else c * v ⟨⟨a, z⟩, h⟩) =
          c * (if h : a = 0 ∧ z = 0 then (0 : ℝ) else v ⟨⟨a, z⟩, h⟩) := by
        intro a z; split_ifs <;> ring
      simp_rw [h1]; rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun p _ => by ring
  left_inv v := by
    funext ⟨⟨r, x⟩, hp⟩
    dsimp only
    have hrec := shearBackLayer_reconstruct spec m s (extendPinnedScalar v)
    have h1 := hrec (s - r.val) (Nat.sub_le s r.val)
      (castTorusSite (congrArg (torusDim m L) (by omega)) x)
    have h2 := hrec s le_rfl (0 : TorusSite (torusDim m L (s - s)))
    have hr_le : r.val ≤ s := Nat.le_of_lt_succ r.isLt
    have hr_sub : r.val = s - (s - r.val) := by omega
    have hcast1 : extendPinnedScalar v ⟨s - (s - r.val), by omega⟩
        (castTorusSite (congrArg (torusDim m L) hr_sub) x) =
        extendPinnedScalar v r x :=
      extendPinnedScalar_cast v r ⟨s - (s - r.val), by omega⟩ hr_sub x
    have hcast2 : extendPinnedScalar v ⟨s - s, by omega⟩ (0 : TorusSite (torusDim m L (s - s))) = 0 := by
      have h0 : (0 : TorusSite (torusDim m L (s - s))) =
          castTorusSite (congrArg (torusDim m L) (show (0 : Fin (s + 1)).val = s - s by simp))
            (0 : TorusSite (torusDim m L (0 : Fin (s + 1)).val)) :=
        (castTorusSite_zero _).symm
      rw [h0, extendPinnedScalar_cast v 0 ⟨s - s, by omega⟩ (by simp)
        (0 : TorusSite (torusDim m L (0 : Fin (s + 1)).val))]
      unfold extendPinnedScalar
      split_ifs with h
      · rfl
      · exact (h ⟨rfl, rfl⟩).elim
    rw [h1, h2, hcast1, hcast2]
    have hval : extendPinnedScalar v r x = v ⟨⟨r, x⟩, hp⟩ := by
      simp [extendPinnedScalar, hp]
    rw [hval]; ring
  right_inv uw := by
    rcases uw with ⟨u, w⟩
    let c₀ : ℝ := shearBackLayer spec m s u w s le_rfl (0 : TorusSite (torusDim m L (s - s)))
    let f : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ := fun r x =>
      shearBackLayer spec m s u w (s - r.val) (Nat.sub_le s r.val)
        (castTorusSite (congrArg (torusDim m L) (by omega)) x) - c₀
    have hf_eq : extendPinnedScalar (fun p : MultiLayerUnpinnedSite m L s => f p.1.1 p.1.2) = f := by
      funext r x
      unfold extendPinnedScalar
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        dsimp only [f, c₀]
        change (0 : ℝ) = shearBackLayer spec m s u w s le_rfl
            (castTorusSite (congrArg (torusDim m L) (by simp)) (0 : TorusSite (torusDim m L 0))) -
          shearBackLayer spec m s u w s le_rfl (0 : TorusSite (torusDim m L (s - s)))
        rw [castTorusSite_zero]; ring
      · rfl
    have htop_eval : ∀ x : TorusSite (torusDim m L (Fin.last s).val),
        f (Fin.last s) x = (if hx : x = 0 then 0 else u ⟨x, hx⟩) - c₀ := by
      intro x
      dsimp only [f]
      rw [shearBackLayer_zero_eval spec m s u w (s - (Fin.last s).val) (Nat.sub_self s)
        (Nat.sub_le s (Fin.last s).val)
        (castTorusSite (congrArg (torusDim m L) (by omega)) x)]
      rw [castTorusSite_trans, castTorusSite_rfl]
    ext x
    · change extendPinnedScalar (fun p : MultiLayerUnpinnedSite m L s => f p.1.1 p.1.2) (Fin.last s) x.1 -
        extendPinnedScalar (fun p : MultiLayerUnpinnedSite m L s => f p.1.1 p.1.2) (Fin.last s) 0 = u x
      rw [hf_eq, htop_eval x.1, htop_eval 0]
      simp [x.2]
    · change obsScalarResid spec m
        (extendPinnedScalar (fun p : MultiLayerUnpinnedSite m L s => f p.1.1 p.1.2)) x.1 x.2 = w x
      rw [hf_eq]
      rcases x with ⟨r, Y⟩
      unfold obsScalarResid
      dsimp only [f]
      rw [shearBackLayer_step_eval spec m s u w r Y]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, spec.hb_sum, one_mul]
      ring

/-- Exact diagonalization of `multiLayerScalarQuadForm` under `multiLayerShearEquiv`:
`multiLayerScalarQuadForm (extendPinnedScalar v) = microPinnedQuadForm u + ∑ q, (w q)^2`! -/
public theorem multiLayerScalarQuadForm_shear_eq {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (v : MultiLayerUnpinnedSite m L s → ℝ) :
    multiLayerScalarQuadForm spec m s (extendPinnedScalar v) =
      microPinnedQuadForm (multiLayerShearEquiv spec m s v).1 +
        ∑ q : MultiLayerObsIdx m L s, ((multiLayerShearEquiv spec m s v).2 q) ^ 2 := by
  unfold multiLayerScalarQuadForm microPinnedQuadForm multiLayerShearEquiv
  dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    have heval : ∀ z : TorusSite (torusDim m L (Fin.last s).val),
        (if hz : z = 0 then (0 : ℝ)
         else extendPinnedScalar v (Fin.last s) z - extendPinnedScalar v (Fin.last s) 0) =
        extendPinnedScalar v (Fin.last s) z - extendPinnedScalar v (Fin.last s) 0 := by
      intro z; split_ifs with hz
      · rw [hz, sub_self]
      · rfl
    simp_rw [heval]; ring
  · rw [Fintype.sum_sigma]

/-- Strict positive-definiteness of `multiLayerScalarMatrix`: `∃ c_min > 0` such that
`c_min * ∑ p, v p ^ 2 ≤ dotProduct v (Q *ᵥ v)` for every `v : MultiLayerUnpinnedSite m L s → ℝ`! -/
public theorem multiLayerScalarMatrix_posDef {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) :
    ∃ c_min : ℝ, 0 < c_min ∧
      ∀ v : MultiLayerUnpinnedSite m L s → ℝ,
        c_min * (∑ p : MultiLayerUnpinnedSite m L s, v p ^ 2) ≤
          dotProduct v ((multiLayerScalarMatrix spec m s) *ᵥ v) := by
  -- Step 1: Show `dotProduct v (Q *ᵥ v) = 0 ↔ v = 0` via `multiLayerShearEquiv`
  have hpos_nonzero : ∀ v : MultiLayerUnpinnedSite m L s → ℝ, v ≠ 0 →
      0 < dotProduct v ((multiLayerScalarMatrix spec m s) *ᵥ v) := by
    intro v hv_ne
    rw [multiLayerScalarMatrix_quad_eq, multiLayerScalarQuadForm_shear_eq]
    set u := (multiLayerShearEquiv spec m s v).1
    set w := (multiLayerShearEquiv spec m s v).2
    have hnn1 : 0 ≤ microPinnedQuadForm u :=
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ ∑ q : MultiLayerObsIdx m L s, (w q) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne (add_nonneg hnn1 hnn2) ?_
    intro h0
    have h1 : microPinnedQuadForm u = 0 := by linarith
    have h2 : ∑ q : MultiLayerObsIdx m L s, (w q) ^ 2 = 0 := by linarith
    have hw0 : w = 0 := funext fun q => sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2 q (Finset.mem_univ q))
    have hu0 : u = 0 := by
      let f : TorusSite (torusDim m L (Fin.last s).val) → ℝ :=
        fun x => if hx : x = 0 then 0 else u ⟨x, hx⟩
      have hf_step : ∀ x : TorusSite (torusDim m L (Fin.last s).val),
          f (x + stepX (torusDim m L (Fin.last s).val)) = f x ∧
          f (x + stepY (torusDim m L (Fin.last s).val)) = f x := by
        intro x
        have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          add_nonneg (sq_nonneg _) (sq_nonneg _))).mp h1 x (Finset.mem_univ x)
        have hx : f (x + stepX (torusDim m L (Fin.last s).val)) - f x = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (f (x + stepX (torusDim m L (Fin.last s).val)) - f x),
            sq_nonneg (f (x + stepY (torusDim m L (Fin.last s).val)) - f x)])
        have hy : f (x + stepY (torusDim m L (Fin.last s).val)) - f x = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (f (x + stepX (torusDim m L (Fin.last s).val)) - f x),
            sq_nonneg (f (x + stepY (torusDim m L (Fin.last s).val)) - f x)])
        exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩
      have hrow : ∀ a : ℕ, f ((a : ZMod (torusDim m L (Fin.last s).val)), 0) = 0 := by
        intro a; induction a with
        | zero =>
          have hz : (((0 : ℕ) : ZMod (torusDim m L (Fin.last s).val)),
              (0 : ZMod (torusDim m L (Fin.last s).val))) =
              (0 : TorusSite (torusDim m L (Fin.last s).val)) := by ext <;> simp
          rw [hz]; simp [f]
        | succ a ih =>
          have hstep := (hf_step ((a : ZMod (torusDim m L (Fin.last s).val)), 0)).1
          have hc : ((a : ZMod (torusDim m L (Fin.last s).val)),
              (0 : ZMod (torusDim m L (Fin.last s).val))) + stepX (torusDim m L (Fin.last s).val) =
              (((a + 1 : ℕ) : ZMod (torusDim m L (Fin.last s).val)), 0) := by
            ext <;> simp [stepX]
          rw [hc] at hstep; linarith
      have hcol : ∀ (a : ZMod (torusDim m L (Fin.last s).val)) (b : ℕ),
          f (a, (b : ZMod (torusDim m L (Fin.last s).val))) = f (a, 0) := by
        intro a b; induction b with
        | zero => simp
        | succ b ih =>
          have hstep := (hf_step (a, (b : ZMod (torusDim m L (Fin.last s).val)))).2
          have hc : (a, (b : ZMod (torusDim m L (Fin.last s).val))) +
              stepY (torusDim m L (Fin.last s).val) =
              (a, ((b + 1 : ℕ) : ZMod (torusDim m L (Fin.last s).val))) := by
            ext <;> simp [stepY]
          rw [hc] at hstep; linarith
      funext ⟨⟨x1, x2⟩, hx⟩
      have hx1 : (x1.val : ZMod _) = x1 := ZMod.natCast_zmod_val x1
      have hx2 : (x2.val : ZMod _) = x2 := ZMod.natCast_zmod_val x2
      have hf0 : f (x1, x2) = 0 := by rw [← hx2, hcol x1 x2.val, ← hx1, hrow x1.val]
      simpa [f, hx] using hf0
    have hΦ0 : multiLayerShearEquiv spec m s v = 0 := Prod.ext hu0 hw0
    exact hv_ne ((multiLayerShearEquiv spec m s).injective (by simpa using hΦ0))
  -- Step 2: Compactness of the Euclidean unit sphere in `MultiLayerUnpinnedSite m L s → ℝ`
  let S : Set (MultiLayerUnpinnedSite m L s → ℝ) :=
    { v | ∑ p : MultiLayerUnpinnedSite m L s, v p ^ 2 = 1 }
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum _ fun p _ => (continuous_apply p).pow 2) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : MultiLayerUnpinnedSite m L s → ℝ)]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro p
    rw [Real.norm_eq_abs]
    have hp : v p ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun q => v q ^ 2) (fun q _ => sq_nonneg _) (Finset.mem_univ p)
      have hv1 : ∑ q, v q ^ 2 = 1 := hv
      linarith
    nlinarith [sq_abs (v p), abs_nonneg (v p)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hQ_cont : Continuous (fun v : MultiLayerUnpinnedSite m L s → ℝ =>
      dotProduct v ((multiLayerScalarMatrix spec m s) *ᵥ v)) := by
    unfold dotProduct Matrix.mulVec
    exact continuous_finsetSum _ fun p _ =>
      (continuous_apply p).mul (continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_apply q))
  by_cases hSne : S.Nonempty
  · obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hS_compact.exists_isMinOn hSne hQ_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro hz; have hv1 : ∑ p, v₀ p ^ 2 = 1 := hv₀_mem; rw [hz] at hv1; simp at hv1
    have hc_pos : 0 < dotProduct v₀ ((multiLayerScalarMatrix spec m s) *ᵥ v₀) :=
      hpos_nonzero v₀ hv₀_ne
    refine ⟨dotProduct v₀ ((multiLayerScalarMatrix spec m s) *ᵥ v₀), hc_pos, fun v => ?_⟩
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hnorm_pos : 0 < ∑ p : MultiLayerUnpinnedSite m L s, v p ^ 2 := by
        obtain ⟨p₀, hp₀⟩ : ∃ p₀, v p₀ ≠ 0 := by
          by_contra h; push Not at h; exact hv0 (funext h)
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hp₀)
          (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ p₀))
      let r : ℝ := Real.sqrt (∑ p, v p ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
      let u : MultiLayerUnpinnedSite m L s → ℝ := r⁻¹ • v
      have hu_mem : u ∈ S := by
        change ∑ p, (r⁻¹ * v p) ^ 2 = 1
        simp_rw [mul_pow, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ p, v p ^ 2 := Real.sq_sqrt hnorm_pos.le
        rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
      have hmin : dotProduct v₀ ((multiLayerScalarMatrix spec m s) *ᵥ v₀) ≤
          dotProduct u ((multiLayerScalarMatrix spec m s) *ᵥ u) := hv₀_min hu_mem
      have hhom : dotProduct u ((multiLayerScalarMatrix spec m s) *ᵥ u) =
          (r ^ 2)⁻¹ * dotProduct v ((multiLayerScalarMatrix spec m s) *ᵥ v) := by
        dsimp only [u]
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        field_simp [hr_pos.ne']
      rw [hhom, Real.sq_sqrt hnorm_pos.le] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hnorm_pos.le
      rw [mul_comm ((∑ p, v p ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one] at hmul
      exact hmul
  · refine ⟨1, zero_lt_one, fun v => ?_⟩
    by_cases hv0 : v = 0
    · subst hv0; simp
    · exfalso
      have hnorm_pos : 0 < ∑ p : MultiLayerUnpinnedSite m L s, v p ^ 2 := by
        obtain ⟨p₀, hp₀⟩ : ∃ p₀, v p₀ ≠ 0 := by
          by_contra h; push Not at h; exact hv0 (funext h)
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hp₀)
          (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ p₀))
      let r : ℝ := Real.sqrt (∑ p, v p ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
      refine hSne ⟨r⁻¹ • v, ?_⟩
      change ∑ p, (r⁻¹ * v p) ^ 2 = 1
      simp_rw [mul_pow, ← Finset.mul_sum]
      rw [← Real.sq_sqrt hnorm_pos.le, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]

/-- Exact `Fin D`-indexed full tangent-space precision matrix `Q_full = Q_scalar ⊗ I_d`
given an index equivalence `eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D`. -/
noncomputable def multiLayerFullMatrix {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.reindex eIdx eIdx (tensorIdMat (multiLayerScalarMatrix spec m s) M.dim)

public lemma multiLayerFullMatrix_isHermitian {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    (multiLayerFullMatrix spec m s eIdx).IsHermitian := by
  have hS := multiLayerScalarMatrix_isHermitian spec m s
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, multiLayerFullMatrix,
    Matrix.reindex_apply, Matrix.submatrix_apply, tensorIdMat]
  by_cases h1 : (eIdx.symm j).2 = (eIdx.symm i).2
  · rw [h1]; simp only [↓reduceIte]
    have := congrFun (congrFun hS (eIdx.symm i).1) (eIdx.symm j).1
    simpa [Matrix.conjTranspose_apply, star_trivial] using this
  · have h2 : (eIdx.symm i).2 ≠ (eIdx.symm j).2 := fun h => h1 h.symm
    simp only [h1, h2, ↓reduceIte]

private lemma multiLayerFullMatrix_dotProduct_eq {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (z : Fin D → ℝ) :
    dotProduct z ((multiLayerFullMatrix spec m s eIdx) *ᵥ z) =
      ∑ a : Fin M.dim,
        dotProduct (fun p => z (eIdx (p, a)))
          ((multiLayerScalarMatrix spec m s) *ᵥ (fun p => z (eIdx (p, a)))) := by
  unfold dotProduct Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp eIdx]
  have hpt : ∀ x : MultiLayerUnpinnedSite m L s × Fin M.dim,
      (∑ j : Fin D, multiLayerFullMatrix spec m s eIdx (eIdx x) j * z j) =
        ∑ y : MultiLayerUnpinnedSite m L s × Fin M.dim,
          (if x.2 = y.2 then multiLayerScalarMatrix spec m s x.1 y.1 else 0) * z (eIdx y) := by
    intro x; rw [← Equiv.sum_comp eIdx]
    refine Finset.sum_congr rfl fun y _ => ?_
    change tensorIdMat (multiLayerScalarMatrix spec m s) M.dim (eIdx.symm (eIdx x)) (eIdx.symm (eIdx y)) * z (eIdx y) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  have hrew : (∑ x : MultiLayerUnpinnedSite m L s × Fin M.dim,
        z (eIdx x) * ∑ j : Fin D, multiLayerFullMatrix spec m s eIdx (eIdx x) j * z j) =
      ∑ x : MultiLayerUnpinnedSite m L s × Fin M.dim,
        z (eIdx x) * ∑ y : MultiLayerUnpinnedSite m L s × Fin M.dim,
          (if x.2 = y.2 then multiLayerScalarMatrix spec m s x.1 y.1 else 0) * z (eIdx y) :=
    Finset.sum_congr rfl fun x _ => congrArg (z (eIdx x) * ·) (hpt x)
  rw [hrew, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun q _ => by simp
  · intro b _ hba
    refine Finset.sum_eq_zero fun q _ => ?_
    have hne : a ≠ b := hba.symm
    simp only [hne, ↓reduceIte, zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Exact quadratic-form identification: on Lie-algebra coordinates `z : Fin D → ℝ`,
`dotProduct z (multiLayerFullMatrix *ᵥ z) = multiLayerQuadForm M spec m s (X_of_z z)`. -/
public theorem multiLayerFullMatrix_quad_eq (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (z : Fin D → ℝ) :
    let X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x : ℂ) • T a
    dotProduct z ((multiLayerFullMatrix spec m s eIdx) *ᵥ z) =
      multiLayerQuadForm M spec m s X := by
  intro X
  have hfrob_lin : ∀ u : Fin M.dim → ℝ,
      frobNormSq (∑ a : Fin M.dim, (u a : ℂ) • T a) = ∑ a : Fin M.dim, (u a) ^ 2 := by
    intro u
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hinner : (((T a)ᴴ * ∑ b : Fin M.dim, (u b : ℂ) • T b).trace).re = u a := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_eq_single a]
      · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        have h1 := horth a a; unfold frobInner at h1; simp only [ite_true] at h1
        rw [h1]; ring
      · intro b _ hba
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        have h0 := horth a b; unfold frobInner at h0
        rw [ite_eq_right_iff.mpr fun h => (hba h.symm).elim] at h0
        rw [h0]; ring
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hinner]; ring
  -- Expand LHS by reindexing `Fin D ≃ MultiLayerUnpinnedSite × Fin M.dim`
  have hlhs := multiLayerFullMatrix_dotProduct_eq spec m s eIdx z
  -- Expand RHS coordinate-by-coordinate via `hfrob_lin`
  have hrhs : multiLayerQuadForm M spec m s X =
      ∑ a : Fin M.dim, multiLayerScalarQuadForm spec m s
        (extendPinnedScalar (fun p => z (eIdx (p, a)))) := by
    unfold multiLayerQuadForm multiLayerScalarQuadForm
    conv_rhs => rw [Finset.sum_add_distrib]
    congr 1
    · have hpt : ∀ (x st : TorusSite (torusDim m L (Fin.last s).val)),
          frobNormSq (X (Fin.last s) (x + st) - X (Fin.last s) x) =
            ∑ a : Fin M.dim,
              (extendPinnedScalar (fun p => z (eIdx (p, a))) (Fin.last s) (x + st) -
               extendPinnedScalar (fun p => z (eIdx (p, a))) (Fin.last s) x) ^ 2 := by
        intro x st
        have hsub : X (Fin.last s) (x + st) - X (Fin.last s) x =
            ∑ a : Fin M.dim,
              (((extendPinnedScalar (fun p => z (eIdx (p, a))) (Fin.last s) (x + st) -
                 extendPinnedScalar (fun p => z (eIdx (p, a))) (Fin.last s) x : ℝ) : ℂ)) • T a := by
          dsimp only [X]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
        rw [hsub, hfrob_lin]
      simp_rw [hpt, ← Finset.sum_add_distrib]
      exact Finset.sum_comm
    · have hobs : ∀ (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)),
          frobNormSq (X r.castSucc Y -
            ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
              X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y q)) =
            ∑ a : Fin M.dim,
              (obsScalarResid spec m (extendPinnedScalar (fun p => z (eIdx (p, a)))) r Y) ^ 2 := by
        intro r Y
        have hrew : X r.castSucc Y -
            ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
              X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y q) =
            ∑ a : Fin M.dim,
              ((obsScalarResid spec m (extendPinnedScalar (fun p => z (eIdx (p, a)))) r Y : ℝ) : ℂ) •
                T a := by
          dsimp only [X, obsScalarResid]
          have h2 : ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
              (∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ
                (obsSubSiteNat m L r.castSucc.val r.succ.val Y q) : ℂ) • T a) =
              ∑ a : Fin M.dim,
                ((∑ q : Fin L × Fin L, spec.b_wt q * extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ
                  (obsSubSiteNat m L r.castSucc.val r.succ.val Y q) : ℝ) : ℂ) • T a := by
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Complex.ofReal_sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun q _ => by rw [Complex.ofReal_mul]
          rw [h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
        rw [hrew, hfrob_lin]
      have hobs_sum : (∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
            frobNormSq (X r.castSucc Y - ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
              X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                        ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val))))) =
          ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
            ∑ a : Fin M.dim, obsScalarResid spec m (extendPinnedScalar fun p => z (eIdx (p, a))) r Y ^ 2 :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Y _ => hobs r Y
      rw [hobs_sum]
      have hcomm1 : (∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
            ∑ a : Fin M.dim, obsScalarResid spec m (extendPinnedScalar fun p => z (eIdx (p, a))) r Y ^ 2) =
          ∑ r : Fin s, ∑ a : Fin M.dim, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
            obsScalarResid spec m (extendPinnedScalar fun p => z (eIdx (p, a))) r Y ^ 2 :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
      rw [hcomm1, Finset.sum_comm]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun a _ => multiLayerScalarMatrix_quad_eq spec m s _

/-- Exact positive-definiteness of `multiLayerFullMatrix` inheriting `c_min > 0` from
`multiLayerScalarMatrix_posDef`. -/
public theorem multiLayerFullMatrix_posDef {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    ∃ c_min : ℝ, 0 < c_min ∧
      ∀ z : Fin D → ℝ, c_min * (∑ i : Fin D, z i ^ 2) ≤
        dotProduct z ((multiLayerFullMatrix spec m s eIdx) *ᵥ z) := by
  obtain ⟨c_min, hc_pos, hlo⟩ := multiLayerScalarMatrix_posDef spec m s
  refine ⟨c_min, hc_pos, fun z => ?_⟩
  have hlhs := multiLayerFullMatrix_dotProduct_eq spec m s eIdx z
  have hsum_z : ∑ i : Fin D, z i ^ 2 =
      ∑ a : Fin M.dim, ∑ p : MultiLayerUnpinnedSite m L s, z (eIdx (p, a)) ^ 2 := by
    rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type_right]
  rw [hlhs, hsum_z, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hlo (fun p => z (eIdx (p, a)))

private lemma integrable_fin_prod {N : ℕ} (f : Fin N → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : Fin N → ℝ => ∏ i : Fin N, f i (x i)) := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨by rw [hvol]; exact ENNReal.one_lt_top⟩
    exact integrable_const 1
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (hf 0).mul_prod (ih (fun j => f j.succ) (fun j => hf j.succ))
    have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod
    exact hcomp.congr (Filter.Eventually.of_forall fun x => by
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl)

/-- Centered normalized Gaussian probability measure `γ_Q` on `Fin D → ℝ`. -/
noncomputable def centeredGaussProb {D : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ) :
    Measure (Fin D → ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (gaussDensity Q z / gaussZ Q))

public lemma centeredGaussProb_isProb {D : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin D → ℝ, c_min * (∑ i : Fin D, v i ^ 2) ≤ dotProduct v (Q *ᵥ v)) :
    IsProbabilityMeasure (centeredGaussProb Q) := by
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ c_min hc_pos hlo).2.1
  have hgd_int : Integrable (gaussDensity Q) := by
    have hcont : Continuous (gaussDensity Q) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    have hdom : Integrable (fun z : Fin D → ℝ => ∏ i : Fin D, Real.exp (-(c_min / 2) * z i ^ 2)) :=
      integrable_fin_prod (fun _ => fun t => Real.exp (-(c_min / 2) * t ^ 2))
        (fun _ => integrable_exp_neg_mul_sq (half_pos hc_pos))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    unfold gaussDensity
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have h1 := hlo z
    have h2 : ∑ i : Fin D, -(c_min / 2) * z i ^ 2 = -(c_min / 2) * ∑ i : Fin D, z i ^ 2 := by
      rw [← Finset.mul_sum]
    rw [h2]; linarith
  constructor
  unfold centeredGaussProb
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (hgd_int.div_const _)
    (Filter.Eventually.of_forall fun z => div_nonneg (Real.exp_pos _).le hZ_pos.le)]
  rw [integral_div, show (∫ z, gaussDensity Q z) = gaussZ Q from rfl,
    div_self hZ_pos.ne', ENNReal.ofReal_one]

/-- Exact Gaussian expectation of every coarse-graining layer's quadratic observation form `Q_r`:
under the joint pinned `(s + 1)`-layer Gaussian `centeredGaussProb (multiLayerFullMatrix ...)`,
`∫ z, multiLayerObsLayerQuad M spec m s r (X_of_z z) ∂γ_Q = M.dim * (torusDim m L r)^2`! -/
public theorem multiLayerGauss_obsLayerQuad_expect (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin s) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let X_of : (Fin D → ℝ) → ∀ r' : Fin (s + 1), TorusSite (torusDim m L r'.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r' x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r' x : ℂ) • T a
    ∫ z, multiLayerObsLayerQuad M spec m s r (X_of z) ∂(centeredGaussProb Q) =
      (M.dim : ℝ) * ((torusDim m L r.castSucc.val : ℝ) ^ 2) := by
  intro Q X_of
  obtain ⟨c_min, hc_pos, hlo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ_herm c_min hc_pos hlo).2.1
  -- Reduce `centeredGaussProb Q` integral to `(∫ Q_r * gaussDensity Q) / gaussZ Q`
  have hgd_cont : Continuous (gaussDensity Q) := by
    unfold gaussDensity dotProduct Matrix.mulVec
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j))))
  have hmeas_d : Measurable (fun z : Fin D → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) :=
    ENNReal.continuous_ofReal.measurable.comp (hgd_cont.div_const _).measurable
  rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeas_d
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hnn_gd : ∀ z : Fin D → ℝ, 0 ≤ gaussDensity Q z / gaussZ Q := fun z =>
    div_nonneg (Real.exp_pos _).le hZ_pos.le
  simp_rw [ENNReal.toReal_ofReal (hnn_gd _), smul_eq_mul,
    show ∀ z, gaussDensity Q z / gaussZ Q * multiLayerObsLayerQuad M spec m s r (X_of z) =
      (multiLayerObsLayerQuad M spec m s r (X_of z) * gaussDensity Q z) / gaussZ Q from
      fun z => by ring]
  rw [integral_div]
  -- Change coordinates via `Φ_full : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D_micro → ℝ) × (Fin D_obs → ℝ)`!
  let D_m : ℕ := Fintype.card (MultiLayerMicroUnpinned m L s) * M.dim
  let D_o : ℕ := Fintype.card (MultiLayerObsIdx m L s) * M.dim
  let eM : MultiLayerMicroUnpinned m L s × Fin M.dim ≃ Fin D_m :=
    Fintype.equivFinOfCardEq (by simp [D_m, Fintype.card_prod, Fintype.card_fin])
  let eO : MultiLayerObsIdx m L s × Fin M.dim ≃ Fin D_o :=
    Fintype.equivFinOfCardEq (by simp [D_o, Fintype.card_prod, Fintype.card_fin])
  let Φs := multiLayerShearEquiv spec m s
  let Φ_full : (Fin D → ℝ) ≃ₗ[ℝ] ((Fin D_m → ℝ) × (Fin D_o → ℝ)) :=
    { toFun := fun z =>
        (fun i => (Φs (fun p => z (eIdx (p, (eM.symm i).2)))).1 (eM.symm i).1,
         fun j => (Φs (fun p => z (eIdx (p, (eO.symm j).2)))).2 (eO.symm j).1)
      invFun := fun uw i =>
        Φs.symm
          (fun x => uw.1 (eM (x, (eIdx.symm i).2)),
           fun q => uw.2 (eO (q, (eIdx.symm i).2))) (eIdx.symm i).1
      map_add' := fun z₁ z₂ => by
        ext i
        · simp only [Prod.fst_add, Pi.add_apply]
          have h := congrFun (congrArg Prod.fst (Φs.map_add
            (fun p => z₁ (eIdx (p, (eM.symm i).2))) (fun p => z₂ (eIdx (p, (eM.symm i).2))))) (eM.symm i).1
          exact h
        · simp only [Prod.snd_add, Pi.add_apply]
          have h := congrFun (congrArg Prod.snd (Φs.map_add
            (fun p => z₁ (eIdx (p, (eO.symm i).2))) (fun p => z₂ (eIdx (p, (eO.symm i).2))))) (eO.symm i).1
          exact h
      map_smul' := fun c z => by
        ext i
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have h := congrFun (congrArg Prod.fst (Φs.map_smul c
            (fun p => z (eIdx (p, (eM.symm i).2))))) (eM.symm i).1
          exact h
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have h := congrFun (congrArg Prod.snd (Φs.map_smul c
            (fun p => z (eIdx (p, (eO.symm i).2))))) (eO.symm i).1
          exact h
      left_inv := fun z => by
        funext i
        have h1 : (fun x => (Φs (fun p => z (eIdx (p, (eM.symm (eM (x, (eIdx.symm i).2))).2)))).1
              (eM.symm (eM (x, (eIdx.symm i).2))).1) =
            (Φs (fun p => z (eIdx (p, (eIdx.symm i).2)))).1 := by
          funext x; simp
        have h2 : (fun q => (Φs (fun p => z (eIdx (p, (eO.symm (eO (q, (eIdx.symm i).2))).2)))).2
              (eO.symm (eO (q, (eIdx.symm i).2))).1) =
            (Φs (fun p => z (eIdx (p, (eIdx.symm i).2)))).2 := by
          funext q; simp
        dsimp only
        rw [h1, h2, Prod.mk.eta, Φs.symm_apply_apply, Equiv.apply_symm_apply]
      right_inv := fun uw => by
        ext i
        · dsimp only
          have h : (fun p => Φs.symm
              (fun x => uw.1 (eM (x, (eIdx.symm (eIdx (p, (eM.symm i).2))).2)),
               fun q => uw.2 (eO (q, (eIdx.symm (eIdx (p, (eM.symm i).2))).2)))
              (eIdx.symm (eIdx (p, (eM.symm i).2))).1) =
            Φs.symm (fun x => uw.1 (eM (x, (eM.symm i).2)), fun q => uw.2 (eO (q, (eM.symm i).2))) := by
            funext p; simp
          rw [h, Φs.apply_symm_apply]; simp
        · dsimp only
          have h : (fun p => Φs.symm
              (fun x => uw.1 (eM (x, (eIdx.symm (eIdx (p, (eO.symm i).2))).2)),
               fun q => uw.2 (eO (q, (eIdx.symm (eIdx (p, (eO.symm i).2))).2)))
              (eIdx.symm (eIdx (p, (eO.symm i).2))).1) =
            Φs.symm (fun x => uw.1 (eM (x, (eO.symm i).2)), fun q => uw.2 (eO (q, (eO.symm i).2))) := by
            funext p; simp
          rw [h, Φs.apply_symm_apply]; simp }
  -- Express `gaussDensity Q z` and `multiLayerObsLayerQuad` as functions of `Φ_full z`!
  let g_m : (Fin D_m → ℝ) → ℝ := fun u =>
    Real.exp (-(1 / 2 : ℝ) * ∑ a : Fin M.dim, microPinnedQuadForm (fun x => u (eM (x, a))))
  let g_o : (Fin D_o → ℝ) → ℝ := fun w => ∏ j : Fin D_o, Real.exp (-(1 / 2 : ℝ) * w j ^ 2)
  let h_r : (Fin D_o → ℝ) → ℝ := fun w =>
    ∑ a : Fin M.dim, ∑ Y : TorusSite (torusDim m L r.castSucc.val), w (eO (⟨r, Y⟩, a)) ^ 2
  have hgd_eq : ∀ z : Fin D → ℝ, gaussDensity Q z = g_m (Φ_full z).1 * g_o (Φ_full z).2 := by
    intro z
    unfold gaussDensity
    rw [multiLayerFullMatrix_quad_eq M spec T horth m s eIdx z]
    -- Rewrite via coordinate sum of `multiLayerScalarQuadForm` + `multiLayerScalarQuadForm_shear_eq`
    have hq_eq : multiLayerQuadForm M spec m s (X_of z) =
        (∑ a : Fin M.dim, microPinnedQuadForm (fun x => (Φ_full z).1 (eM (x, a)))) +
          ∑ j : Fin D_o, ((Φ_full z).2 j) ^ 2 := by
      rw [← multiLayerFullMatrix_quad_eq M spec T horth m s eIdx z]
      have hlhs : dotProduct z (Q *ᵥ z) =
          ∑ a : Fin M.dim, multiLayerScalarQuadForm spec m s
            (extendPinnedScalar (fun p => z (eIdx (p, a)))) := by
        rw [multiLayerFullMatrix_dotProduct_eq spec m s eIdx z]
        refine Finset.sum_congr rfl fun a _ => multiLayerScalarMatrix_quad_eq spec m s _
      rw [hlhs]
      simp_rw [multiLayerScalarQuadForm_shear_eq spec m s]
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        congr 1; funext x; simp [Φ_full, Φs]
      · rw [← Equiv.sum_comp eO, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => by
          simp [Φ_full, Φs]
    rw [hq_eq, mul_add, Real.exp_add]
    dsimp only [g_m, g_o]
    congr 1
    rw [Finset.mul_sum, Real.exp_sum]
  have hQr_eq : ∀ z : Fin D → ℝ,
      multiLayerObsLayerQuad M spec m s r (X_of z) = h_r (Φ_full z).2 := by
    intro z
    have hfrob_lin : ∀ u : Fin M.dim → ℝ,
        frobNormSq (∑ a : Fin M.dim, (u a : ℂ) • T a) = ∑ a : Fin M.dim, (u a) ^ 2 := by
      intro u; unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      have hinner : (((T a)ᴴ * ∑ b : Fin M.dim, (u b : ℂ) • T b).trace).re = u a := by
        rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_eq_single a]
        · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im]
          have h1 := horth a a; unfold frobInner at h1; simp only [ite_true] at h1
          rw [h1]; ring
        · intro b _ hba
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im]
          have h0 := horth a b; unfold frobInner at h0
          rw [ite_eq_right_iff.mpr fun h => (hba h.symm).elim] at h0; rw [h0]; ring
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hinner]; ring
    unfold multiLayerObsLayerQuad
    have hpt : ∀ Y : TorusSite (torusDim m L r.castSucc.val),
        frobNormSq (X_of z r.castSucc Y -
          ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
            X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y q)) =
          ∑ a : Fin M.dim, ((Φ_full z).2 (eO (⟨r, Y⟩, a))) ^ 2 := by
      intro Y
      have hrew : X_of z r.castSucc Y -
          ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
            X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y q) =
          ∑ a : Fin M.dim, (((Φ_full z).2 (eO (⟨r, Y⟩, a)) : ℝ) : ℂ) • T a := by
        dsimp only [X_of]
        have h2 : ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
            (∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ
              (obsSubSiteNat m L r.castSucc.val r.succ.val Y q) : ℂ) • T a) =
            ∑ a : Fin M.dim,
              ((∑ q : Fin L × Fin L, spec.b_wt q * extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ
                (obsSubSiteNat m L r.castSucc.val r.succ.val Y q) : ℝ) : ℂ) • T a := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.ofReal_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun q _ => by rw [Complex.ofReal_mul]
        rw [h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← sub_smul, ← Complex.ofReal_sub]
        congr 2
        have hpair : eO.symm (eO (⟨r, Y⟩, a)) = (⟨r, Y⟩, a) := Equiv.symm_apply_apply eO (⟨r, Y⟩, a)
        change obsScalarResid spec m (extendPinnedScalar (fun p => z (eIdx (p, a)))) r Y =
          obsScalarResid spec m (extendPinnedScalar (fun p => z (eIdx (p, (eO.symm (eO (⟨r, Y⟩, a))).2))))
            (eO.symm (eO (⟨r, Y⟩, a))).1.1 (eO.symm (eO (⟨r, Y⟩, a))).1.2
        rw [hpair]
      rw [hrew, hfrob_lin]
    simp_rw [hpt]
    exact Finset.sum_comm
  -- Change of variables via `L_eq : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ)` using `Measure.addHaar_preimage_linearEquiv`!
  have hDmDo_eq : D_m + D_o = D := by
    have hfin := LinearEquiv.finrank_eq Φs
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfin
    have hD_card : D = Fintype.card (MultiLayerUnpinnedSite m L s) * M.dim := by
      have h := Fintype.card_congr eIdx
      simpa [Fintype.card_prod, Fintype.card_fin] using h.symm
    dsimp only [D_m, D_o]; rw [hD_card, hfin, add_mul]
  let eFinSum : Fin D_m ⊕ Fin D_o ≃ Fin D := finSumFinEquiv.trans (finCongr hDmDo_eq)
  let eSum : ((Fin D_m → ℝ) × (Fin D_o → ℝ)) ≃ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun p i => match eFinSum.symm i with | Sum.inl j => p.1 j | Sum.inr k => p.2 k
      invFun := fun y => (fun j => y (eFinSum (Sum.inl j)), fun k => y (eFinSum (Sum.inr k)))
      map_add' := fun p₁ p₂ => by
        funext i
        cases h : eFinSum.symm i <;> simp [h]
      map_smul' := fun c p => by
        funext i
        cases h : eFinSum.symm i <;> simp [h]
      left_inv := fun p => by
        rcases p with ⟨u, w⟩
        ext j
        · simp [Equiv.symm_apply_apply]
        · simp [Equiv.symm_apply_apply]
      right_inv := fun y => by
        funext i
        cases h : eFinSum.symm i with
        | inl j =>
          have hi : eFinSum (Sum.inl j) = i := by rw [← h, Equiv.apply_symm_apply]
          dsimp only; rw [h]; exact congrArg y hi
        | inr k =>
          have hi : eFinSum (Sum.inr k) = i := by rw [← h, Equiv.apply_symm_apply]
          dsimp only; rw [h]; exact congrArg y hi }
  let eSumM : ((Fin D_m → ℝ) × (Fin D_o → ℝ)) ≃ᵐ (Fin D → ℝ) :=
    eSum.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp_sum : MeasurePreserving eSumM
      ((volume : Measure (Fin D_m → ℝ)).prod (volume : Measure (Fin D_o → ℝ)))
      (volume : Measure (Fin D → ℝ)) := by
    refine ⟨eSumM.measurable, ?_⟩
    change Measure.map eSumM (volume.prod volume) = Measure.pi fun _ : Fin D => (volume : Measure ℝ)
    refine (Measure.pi_eq (μ := fun _ : Fin D => (volume : Measure ℝ)) fun s' hs' => ?_).symm
    rw [Measure.map_apply eSumM.measurable (MeasurableSet.univ_pi hs')]
    have hpre : eSumM ⁻¹' Set.univ.pi s' =
        (Set.univ.pi (fun j : Fin D_m => s' (eFinSum (Sum.inl j)))) ×ˢ
        (Set.univ.pi (fun k : Fin D_o => s' (eFinSum (Sum.inr k)))) := by
      ext ⟨u, w⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h; constructor
        · intro j
          have hj := h (eFinSum (Sum.inl j))
          have hsym : eFinSum.symm (eFinSum (Sum.inl j)) = Sum.inl j := Equiv.symm_apply_apply _ _
          change (match eFinSum.symm (eFinSum (Sum.inl j)) with | Sum.inl a => u a | Sum.inr b => w b) ∈ _ at hj
          rw [hsym] at hj; exact hj
        · intro k
          have hk := h (eFinSum (Sum.inr k))
          have hsym : eFinSum.symm (eFinSum (Sum.inr k)) = Sum.inr k := Equiv.symm_apply_apply _ _
          change (match eFinSum.symm (eFinSum (Sum.inr k)) with | Sum.inl a => u a | Sum.inr b => w b) ∈ _ at hk
          rw [hsym] at hk; exact hk
      · rintro ⟨h1, h2⟩ i
        change (match eFinSum.symm i with | Sum.inl a => u a | Sum.inr b => w b) ∈ s' i
        cases h : eFinSum.symm i with
        | inl j =>
          have hi : eFinSum (Sum.inl j) = i := by rw [← h, Equiv.apply_symm_apply]
          rw [← hi]; exact h1 j
        | inr k =>
          have hi : eFinSum (Sum.inr k) = i := by rw [← h, Equiv.apply_symm_apply]
          rw [← hi]; exact h2 k
    rw [hpre, Measure.prod_prod]
    change (Measure.pi fun _ : Fin D_m => (volume : Measure ℝ)) _ *
      (Measure.pi fun _ : Fin D_o => (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi, Measure.pi_pi]
    change (∏ j : Fin D_m, (fun i : Fin D_m ⊕ Fin D_o => volume (s' (eFinSum i))) (Sum.inl j)) *
        (∏ k : Fin D_o, (fun i : Fin D_m ⊕ Fin D_o => volume (s' (eFinSum i))) (Sum.inr k)) = _
    rw [← Fintype.prod_sum_type (fun i : Fin D_m ⊕ Fin D_o => volume (s' (eFinSum i)))]
    exact Equiv.prod_comp eFinSum (fun i => volume (s' i))
  let L_eq : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ) := Φ_full.trans eSum
  let eL : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
    L_eq.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet_ne : LinearMap.det L_eq.symm.toLinearMap ≠ 0 := by
    intro h0
    have h1 : LinearMap.det (L_eq.toLinearMap.comp L_eq.symm.toLinearMap) = 1 := by
      have : L_eq.toLinearMap.comp L_eq.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, mul_zero] at h1
    exact zero_ne_one h1
  let c_jac : ℝ := |LinearMap.det L_eq.symm.toLinearMap|
  have hcjac_pos : 0 < c_jac := abs_pos.mpr hdet_ne
  have hmap_L : Measure.map eL (volume : Measure (Fin D → ℝ)) =
      ENNReal.ofReal c_jac • (volume : Measure (Fin D → ℝ)) := by
    refine Measure.ext fun s' hs' => ?_
    rw [Measure.map_apply eL.measurable hs', Measure.smul_apply, smul_eq_mul]
    exact Measure.addHaar_preimage_linearEquiv volume L_eq s'
  have hjac : ∀ F : ((Fin D_m → ℝ) × (Fin D_o → ℝ)) → ℝ,
      AEStronglyMeasurable F (volume.prod volume) →
      ∫ z : Fin D → ℝ, F (Φ_full z) = c_jac * ∫ p : (Fin D_m → ℝ) × (Fin D_o → ℝ), F p ∂(volume.prod volume) := by
    intro F hFm
    let G : (Fin D → ℝ) → ℝ := fun y => F (eSumM.symm y)
    have hGm : AEStronglyMeasurable G volume := hFm.comp_measurePreserving hmp_sum.symm
    have hGm' : AEStronglyMeasurable G (Measure.map eL volume) := by
      rw [hmap_L]; exact hGm.smul_measure _
    have h1 := MeasureTheory.integral_map eL.measurable.aemeasurable hGm'
    rw [hmap_L, integral_smul_measure, ENNReal.toReal_ofReal hcjac_pos.le, smul_eq_mul] at h1
    have h2 : ∫ y : Fin D → ℝ, G y = ∫ p : (Fin D_m → ℝ) × (Fin D_o → ℝ), F p ∂(volume.prod volume) := by
      rw [← hmp_sum.integral_comp' (g := G)]
      congr 1; funext p; simp [G]
    have h3 : (fun z : Fin D → ℝ => G (eL z)) = fun z => F (Φ_full z) := by
      funext z; simp [G, eL, eSumM, L_eq]
    rw [h3, h2] at h1
    exact h1.symm
  have hgm_cont : Continuous g_m := by
    dsimp only [g_m]; unfold microPinnedQuadForm
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun x _ => ?_))
    have hf : ∀ y : TorusSite (torusDim m L (Fin.last s).val),
        Continuous (fun u : Fin D_m → ℝ => if hy : y = 0 then (0 : ℝ) else u (eM (⟨y, hy⟩, a))) := by
      intro y
      by_cases hy : y = 0
      · simp only [hy, ↓reduceDIte]; exact continuous_const
      · simp only [hy, ↓reduceDIte]; exact continuous_apply _
    exact (((hf (x + stepX _)).sub (hf x)).pow 2).add (((hf (x + stepY _)).sub (hf x)).pow 2)
  have hgo_cont : Continuous g_o :=
    continuous_finsetProd _ fun j _ =>
      Real.continuous_exp.comp (continuous_const.mul ((continuous_apply j).pow 2))
  have hhr_cont : Continuous h_r :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun Y _ => (continuous_apply _).pow 2
  -- Apply `hjac` to both numerator and denominator (`gaussZ Q`)!
  have hnum : ∫ z, multiLayerObsLayerQuad M spec m s r (X_of z) * gaussDensity Q z =
      c_jac * ((∫ u : Fin D_m → ℝ, g_m u) * (∫ w : Fin D_o → ℝ, h_r w * g_o w)) := by
    have hrew : ∀ z : Fin D → ℝ,
        multiLayerObsLayerQuad M spec m s r (X_of z) * gaussDensity Q z =
          (fun p : (Fin D_m → ℝ) × (Fin D_o → ℝ) => g_m p.1 * (h_r p.2 * g_o p.2)) (Φ_full z) := by
      intro z; rw [hQr_eq z, hgd_eq z]; ring
    simp_rw [hrew]
    have hm : AEStronglyMeasurable (fun p : (Fin D_m → ℝ) × (Fin D_o → ℝ) => g_m p.1 * (h_r p.2 * g_o p.2))
        (volume.prod volume) :=
      ((hgm_cont.comp continuous_fst).mul ((hhr_cont.comp continuous_snd).mul (hgo_cont.comp continuous_snd))).aestronglyMeasurable
    rw [hjac _ hm, MeasureTheory.integral_prod_mul (f := g_m) (g := fun w => h_r w * g_o w)]
  have hden : gaussZ Q = c_jac * ((∫ u : Fin D_m → ℝ, g_m u) * (∫ w : Fin D_o → ℝ, g_o w)) := by
    unfold gaussZ
    simp_rw [hgd_eq]
    have hm : AEStronglyMeasurable (fun p : (Fin D_m → ℝ) × (Fin D_o → ℝ) => g_m p.1 * g_o p.2)
        (volume.prod volume) :=
      ((hgm_cont.comp continuous_fst).mul (hgo_cont.comp continuous_snd)).aestronglyMeasurable
    rw [hjac _ hm, MeasureTheory.integral_prod_mul (f := g_m) (g := g_o)]
  have hIm_ne : (∫ u : Fin D_m → ℝ, g_m u) ≠ 0 := by
    intro h0; rw [h0, zero_mul, mul_zero] at hden; linarith
  have hIo_ne : (∫ w : Fin D_o → ℝ, g_o w) ≠ 0 := by
    intro h0; rw [h0, mul_zero, mul_zero] at hden; linarith
  rw [hnum, hden]
  have hcancel :
      c_jac * ((∫ u : Fin D_m → ℝ, g_m u) * (∫ w : Fin D_o → ℝ, h_r w * g_o w)) /
        (c_jac * ((∫ u : Fin D_m → ℝ, g_m u) * (∫ w : Fin D_o → ℝ, g_o w))) =
      (∫ w : Fin D_o → ℝ, h_r w * g_o w) / (∫ w : Fin D_o → ℝ, g_o w) := by
    field_simp [hcjac_pos.ne', hIm_ne, hIo_ne]
  rw [hcancel]
  -- Compute `(∫ w, h_r w * g_o w) / (∫ w, g_o w)` directly via `gaussian_quad_expect_eq_trace` on `Q = 1`!
  have hgo_eq : g_o = gaussDensity (1 : Matrix (Fin D_o) (Fin D_o) ℝ) := by
    funext w; unfold g_o gaussDensity dotProduct
    rw [Matrix.one_mulVec, ← Real.exp_sum, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  let H_r : Matrix (Fin D_o) (Fin D_o) ℝ :=
    Matrix.diagonal (fun j : Fin D_o => if (eO.symm j).1.1 = r then (1 : ℝ) else 0)
  have hHr_eq : ∀ w : Fin D_o → ℝ, h_r w = dotProduct w (H_r *ᵥ w) := by
    intro w
    dsimp only [h_r, H_r]
    unfold dotProduct
    simp_rw [Matrix.mulVec_diagonal]
    rw [← Equiv.sum_comp eO, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun Y _ => by simp [sq]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun Y _ => by simp [hr']
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have htr_Hr : ((1 : Matrix (Fin D_o) (Fin D_o) ℝ)⁻¹ * H_r).trace =
      (M.dim : ℝ) * ((torusDim m L r.castSucc.val : ℝ) ^ 2) := by
    have hinv1 : (1 : Matrix (Fin D_o) (Fin D_o) ℝ)⁻¹ = 1 := by
      have h := Matrix.nonsing_inv_mul (1 : Matrix (Fin D_o) (Fin D_o) ℝ) (by simp)
      rwa [Matrix.mul_one] at h
    rw [hinv1, Matrix.one_mul, Matrix.trace_diagonal]
    rw [← Equiv.sum_comp eO, Fintype.sum_prod_type_right]
    have hinner : ∀ a : Fin M.dim,
        (∑ q : MultiLayerObsIdx m L s, if (eO.symm (eO (q, a))).1.1 = r then (1 : ℝ) else 0) =
          (torusDim m L r.castSucc.val : ℝ) ^ 2 := by
      intro a
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_sigma, Finset.sum_eq_single r]
      · simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
      · intro r' _ hr'; refine Finset.sum_eq_zero fun _ _ => by simp [hr']
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1_herm : (1 : Matrix (Fin D_o) (Fin D_o) ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_one]
  have h1_lo : ∀ w : Fin D_o → ℝ, (1 : ℝ) * (∑ j : Fin D_o, w j ^ 2) ≤
      dotProduct w ((1 : Matrix (Fin D_o) (Fin D_o) ℝ) *ᵥ w) := fun w => by
    rw [one_mul, Matrix.one_mulVec]; unfold dotProduct
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)
  have hint_g1 : Integrable (gaussDensity (1 : Matrix (Fin D_o) (Fin D_o) ℝ)) := by
    rw [← hgo_eq]
    exact integrable_fin_prod (fun _ t => Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      (fun _ => integrable_exp_neg_mul_sq (by norm_num))
  have hint_q1 : ∀ i : Fin D_o, Integrable (fun w : Fin D_o → ℝ =>
      ((1 : Matrix (Fin D_o) (Fin D_o) ℝ) *ᵥ w) i *
        (((1 : Matrix (Fin D_o) (Fin D_o) ℝ)⁻¹ * H_r) *ᵥ w) i *
        gaussDensity (1 : Matrix (Fin D_o) (Fin D_o) ℝ) w) := by
    intro i
    have hinv1 : (1 : Matrix (Fin D_o) (Fin D_o) ℝ)⁻¹ = 1 := by
      have h := Matrix.nonsing_inv_mul (1 : Matrix (Fin D_o) (Fin D_o) ℝ) (by simp)
      rwa [Matrix.mul_one] at h
    rw [hinv1, Matrix.one_mul, ← hgo_eq]
    have hrew : (fun w : Fin D_o → ℝ => ((1 : Matrix (Fin D_o) (Fin D_o) ℝ) *ᵥ w) i * (H_r *ᵥ w) i * g_o w) =
        fun w => (if (eO.symm i).1.1 = r then (1 : ℝ) else 0) *
          ∏ j : Fin D_o, (if j = i then w j ^ 2 else 1) * Real.exp (-(1 / 2 : ℝ) * w j ^ 2) := by
      funext w
      rw [Matrix.one_mulVec, show (H_r *ᵥ w) i = (if (eO.symm i).1.1 = r then (1 : ℝ) else 0) * w i from
        Matrix.mulVec_diagonal _ w i, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      dsimp only [g_o]; simp only [Finset.mem_univ, ↓reduceIte]; ring
    rw [hrew]
    refine (integrable_fin_prod
      (fun j t => (if j = i then t ^ 2 else 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) fun j => ?_).const_mul _
    split_ifs
    · have h2 : Integrable (fun t : ℝ => |t| ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
        have hcont : Continuous (fun t : ℝ => |t| ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
          (continuous_abs.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
        have hdom := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4
        refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        have h1 : (1 / 4 : ℝ) * t ^ 2 ≤ Real.exp ((1 / 4 : ℝ) * t ^ 2) := by
          have := Real.add_one_le_exp ((1 / 4 : ℝ) * t ^ 2); linarith
        have h2' : t ^ 2 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) ≤ 4 := by
          rw [show -(1 / 4 : ℝ) * t ^ 2 = -((1 / 4 : ℝ) * t ^ 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          linarith
        have hsp : Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
            Real.exp (-(1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [sq_abs, hsp, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2' (Real.exp_pos _).le
      simpa only [sq_abs] using h2
    · simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have htr_int := gaussian_quad_expect_eq_trace (1 : Matrix (Fin D_o) (Fin D_o) ℝ) H_r h1_herm
    1 zero_lt_one h1_lo hint_g1 hint_q1
  have hZ1_pos : 0 < gaussZ (1 : Matrix (Fin D_o) (Fin D_o) ℝ) :=
    (gaussZ_exact_formula 1 h1_herm 1 zero_lt_one h1_lo).2.1
  rw [hgo_eq]
  simp_rw [hHr_eq]
  rw [htr_int, htr_Hr]
  change ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2 * gaussZ 1) / gaussZ 1 = _
  exact mul_div_cancel_right₀ _ hZ1_pos.ne'

/-! ### 2. Exact Conditional-Variance / Tower Identity for Sequential Gaussian Elimination -/

/-- **Exact conditional-variance / tower identity (`v1.tex:1460–1488`):**
for ANY probability measure `μ_Y` on `Ω_Y`, ANY Markov kernel `κ : Kernel Ω_Y Ω_X`, and
`V₁, V₂ : Ω_Y × Ω_X → ℝ` with `V₁, V₁², V₂` integrable under `μ_Y ⊗ₘ κ`, defining
`a y := ∫ x, V₁ (y, x) ∂(κ y)` and
`b y := ∫ x, V₂ (y, x) ∂(κ y) - (1 / 2) * ((∫ x, (V₁ (y, x))^2 ∂(κ y)) - (a y)^2)`
yields EXACT cancellation of `∫ (a y)^2 ∂μ_Y`:
`(∫ y, b y ∂μ_Y) - (1 / 2) * Var_{μ_Y}(a) = E_{μ_Y ⊗ₘ κ}[V₂] - (1 / 2) * Var_{μ_Y ⊗ₘ κ}(V₁)`! -/
public theorem tower_cumulant_second_order_exact
    {Ω_Y Ω_X : Type*} [MeasurableSpace Ω_Y] [MeasurableSpace Ω_X]
    (μ_Y : Measure Ω_Y) [IsProbabilityMeasure μ_Y]
    (κ : Kernel Ω_Y Ω_X) [IsMarkovKernel κ]
    (V₁ V₂ : Ω_Y × Ω_X → ℝ)
    (hV₁_int : Integrable V₁ (μ_Y ⊗ₘ κ))
    (hV₁sq_int : Integrable (fun p => (V₁ p) ^ 2) (μ_Y ⊗ₘ κ))
    (hV₂_int : Integrable V₂ (μ_Y ⊗ₘ κ))
    (ha_sq_int : Integrable (fun y => (∫ x, V₁ (y, x) ∂(κ y)) ^ 2) μ_Y) :
    let a : Ω_Y → ℝ := fun y => ∫ x, V₁ (y, x) ∂(κ y)
    let b : Ω_Y → ℝ := fun y =>
      (∫ x, V₂ (y, x) ∂(κ y)) - (1 / 2 : ℝ) * ((∫ x, (V₁ (y, x)) ^ 2 ∂(κ y)) - (a y) ^ 2)
    (∫ y, b y ∂μ_Y) - (1 / 2 : ℝ) * ((∫ y, (a y) ^ 2 ∂μ_Y) - (∫ y, a y ∂μ_Y) ^ 2) =
      (∫ p, V₂ p ∂(μ_Y ⊗ₘ κ)) -
        (1 / 2 : ℝ) * ((∫ p, (V₁ p) ^ 2 ∂(μ_Y ⊗ₘ κ)) - (∫ p, V₁ p ∂(μ_Y ⊗ₘ κ)) ^ 2) := by
  intro a b
  have h1 : ∫ p, V₁ p ∂(μ_Y ⊗ₘ κ) = ∫ y, a y ∂μ_Y :=
    Measure.integral_compProd hV₁_int
  have h1sq : ∫ p, (V₁ p) ^ 2 ∂(μ_Y ⊗ₘ κ) = ∫ y, (∫ x, (V₁ (y, x)) ^ 2 ∂(κ y)) ∂μ_Y :=
    Measure.integral_compProd hV₁sq_int
  have h2 : ∫ p, V₂ p ∂(μ_Y ⊗ₘ κ) = ∫ y, (∫ x, V₂ (y, x) ∂(κ y)) ∂μ_Y :=
    Measure.integral_compProd hV₂_int
  have hint_V2y : Integrable (fun y => ∫ x, V₂ (y, x) ∂(κ y)) μ_Y := by
    have h := MeasureTheory.Integrable.integral_compProd
      (κ := Kernel.const Unit μ_Y) (η := κ.prodMkLeft Unit) (a := ())
      (by simpa [Measure.compProd] using hV₂_int)
    simpa [Kernel.prodMkLeft_apply, Kernel.const_apply] using h
  have hint_V1sqy : Integrable (fun y => ∫ x, (V₁ (y, x)) ^ 2 ∂(κ y)) μ_Y := by
    have h := MeasureTheory.Integrable.integral_compProd
      (κ := Kernel.const Unit μ_Y) (η := κ.prodMkLeft Unit) (a := ())
      (by simpa [Measure.compProd] using hV₁sq_int)
    simpa [Kernel.prodMkLeft_apply, Kernel.const_apply] using h
  have hb_int : ∫ y, b y ∂μ_Y =
      (∫ y, (∫ x, V₂ (y, x) ∂(κ y)) ∂μ_Y) -
        (1 / 2 : ℝ) * ((∫ y, (∫ x, (V₁ (y, x)) ^ 2 ∂(κ y)) ∂μ_Y) - (∫ y, (a y) ^ 2 ∂μ_Y)) := by
    dsimp only [b]
    have hsub1 : Integrable (fun y => (1 / 2 : ℝ) * ((∫ x, (V₁ (y, x)) ^ 2 ∂(κ y)) - (a y) ^ 2)) μ_Y :=
      (hint_V1sqy.sub ha_sq_int).const_mul (1 / 2 : ℝ)
    rw [integral_sub hint_V2y hsub1, integral_const_mul, integral_sub hint_V1sqy ha_sq_int]
  rw [hb_int, h1, h1sq, h2]
  ring

/-- `s`-step iterated conditional-variance tower identity: if a sequence of reduced
second-order cumulant pairs `(a_k, b_k)` on probability spaces `(Ω_k, P_k)` preserves
`E[b_k] - (1/2) Var(a_k)` at every elimination step `k < s`, then the terminal cumulant
equals the initial joint cumulant identically! -/
public theorem iterated_tower_cumulant_second_order_exact
    (s : ℕ) (E_b E_a E_asq : Fin (s + 1) → ℝ)
    (hstep : ∀ k : Fin s,
      E_b k.castSucc - (1 / 2 : ℝ) * (E_asq k.castSucc - (E_a k.castSucc) ^ 2) =
      E_b k.succ - (1 / 2 : ℝ) * (E_asq k.succ - (E_a k.succ) ^ 2)) :
    E_b 0 - (1 / 2 : ℝ) * (E_asq 0 - (E_a 0) ^ 2) =
      E_b (Fin.last s) - (1 / 2 : ℝ) * (E_asq (Fin.last s) - (E_a (Fin.last s)) ^ 2) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h0 := hstep 0
    have hrest := ih
      (fun j => E_b j.succ) (fun j => E_a j.succ) (fun j => E_asq j.succ)
      (fun k => hstep k.succ)
    exact h0.trans hrest

/-! ### 3. Gaussian `ℓ²`-Annulus `O(β^{-2})` Polynomial-Tail Bound & Shifted-Coupling Taylor-4 -/

private lemma integrable_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-c * t ^ 2)) := by
  have hcont : Continuous (fun t : ℝ => |t| ^ k * Real.exp (-c * t ^ 2)) :=
    (continuous_abs.pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  -- Bound `|t|^k * exp(-(c/2) * t^2) ≤ C_k` globally on `ℝ` via `(k)! / (c/2)^k`
  have hbound : ∀ t : ℝ, |t| ^ k * Real.exp (-(c / 2) * t ^ 2) ≤
      (k.factorial : ℝ) / (c / 2) ^ k + 1 := by
    intro t
    by_cases ht : |t| ≤ 1
    · have h1 : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have h2 : Real.exp (-(c / 2) * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hnn : 0 ≤ (k.factorial : ℝ) / (c / 2) ^ k := by positivity
      nlinarith [Real.exp_pos (-(c / 2) * t ^ 2)]
    · push Not at ht
      have hsq : |t| ^ k ≤ (t ^ 2) ^ k := by
        rw [← sq_abs]
        have h1 : |t| ≤ |t| ^ 2 := by nlinarith
        exact pow_le_pow_left₀ (abs_nonneg t) h1 k
      have hexp_ge : ((c / 2) * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((c / 2) * t ^ 2) :=
        Real.pow_div_factorial_le_exp ((c / 2) * t ^ 2) (by positivity) k
      have hdiv : (t ^ 2) ^ k * Real.exp (-(c / 2) * t ^ 2) ≤ (k.factorial : ℝ) / (c / 2) ^ k := by
        rw [show -(c / 2) * t ^ 2 = -((c / 2) * t ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        have hmul := mul_le_mul_of_nonneg_left hexp_ge
          (show 0 ≤ (k.factorial : ℝ) / (c / 2) ^ k by positivity)
        have hrew : (k.factorial : ℝ) / (c / 2) ^ k * (((c / 2) * t ^ 2) ^ k / (k.factorial : ℝ)) =
            (t ^ 2) ^ k := by
          rw [mul_pow]; field_simp [(half_pos hc).ne', (Nat.factorial_pos k).ne']
        linarith
      have hnn : 0 ≤ Real.exp (-(c / 2) * t ^ 2) := (Real.exp_pos _).le
      have hstep : |t| ^ k * Real.exp (-(c / 2) * t ^ 2) ≤ (t ^ 2) ^ k * Real.exp (-(c / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_right hsq hnn
      linarith
  let Ck : ℝ := (k.factorial : ℝ) / (c / 2) ^ k + 1
  have hdom : Integrable (fun t : ℝ => Ck * Real.exp (-(c / 2) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hc)).const_mul Ck
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) k) (Real.exp_pos _).le)]
  have hsplit : Real.exp (-c * t ^ 2) = Real.exp (-(c / 2) * t ^ 2) * Real.exp (-(c / 2) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound t) (Real.exp_pos _).le

/-- Integrability of `(1 + (∑ i, z i ^ 2) ^ k) * exp(-c * ∑ i, z i ^ 2)` on `Fin D → ℝ` for any
`c > 0`, `D : ℕ`, `k : ℕ`. -/
public lemma gaussian_l2_poly_integrable {D : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun z : Fin D → ℝ =>
      (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-c * ∑ i : Fin D, z i ^ 2)) := by
  have hcont : Continuous (fun z : Fin D → ℝ =>
      (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-c * ∑ i : Fin D, z i ^ 2)) :=
    (continuous_const.add ((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).pow k)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)))
  -- Bound `(1 + (∑ i, z i ^ 2) ^ k) ≤ 2 + (D : ℝ) ^ k * ∑ i, |z i| ^ (2 * k)` (handles `D = 0, k = 0` cleanly too!)
  have hdom_pt : ∀ z : Fin D → ℝ,
      (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-c * ∑ i : Fin D, z i ^ 2) ≤
        2 * (∏ j : Fin D, Real.exp (-c * z j ^ 2)) +
        ((D : ℝ) ^ k) * ∑ i : Fin D,
          ∏ j : Fin D, (if j = i then |z j| ^ (2 * k) else 1) * Real.exp (-c * z j ^ 2) := by
    intro z
    have hexp_prod : Real.exp (-c * ∑ i : Fin D, z i ^ 2) =
        ∏ j : Fin D, Real.exp (-c * z j ^ 2) := by
      rw [Finset.mul_sum, Real.exp_sum]
    have hpow_le : 1 + (∑ i : Fin D, z i ^ 2) ^ k ≤ 2 + (D : ℝ) ^ k * ∑ i : Fin D, |z i| ^ (2 * k) := by
      cases D with
      | zero =>
        cases k with
        | zero => simp; norm_num
        | succ k' => simp
      | succ d' =>
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d' + 1)))
          (fun i => z i ^ 2) Finset.univ_nonempty
        have hsum_le : ∑ i : Fin (d' + 1), z i ^ 2 ≤ ((d' + 1 : ℕ) : ℝ) * z i₀ ^ 2 := by
          calc ∑ i : Fin (d' + 1), z i ^ 2
              ≤ ∑ _i : Fin (d' + 1), z i₀ ^ 2 := Finset.sum_le_sum fun i _ => hi₀ i (Finset.mem_univ i)
            _ = ((d' + 1 : ℕ) : ℝ) * z i₀ ^ 2 := by simp
        have h1 : (∑ i : Fin (d' + 1), z i ^ 2) ^ k ≤ ((d' + 1 : ℕ) : ℝ) ^ k * (z i₀ ^ 2) ^ k := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_le k
        have h2 : (z i₀ ^ 2) ^ k = |z i₀| ^ (2 * k) := by rw [← sq_abs (z i₀), pow_mul]
        have h3 : |z i₀| ^ (2 * k) ≤ ∑ i : Fin (d' + 1), |z i| ^ (2 * k) :=
          Finset.single_le_sum (f := fun i : Fin (d' + 1) => |z i| ^ (2 * k))
            (fun i _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀)
        rw [h2] at h1
        have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        linarith
    have hprod_i : ∀ i : Fin D,
        |z i| ^ (2 * k) * (∏ j : Fin D, Real.exp (-c * z j ^ 2)) =
          ∏ j : Fin D, (if j = i then |z j| ^ (2 * k) else 1) * Real.exp (-c * z j ^ 2) := by
      intro i
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    rw [hexp_prod]
    calc (1 + (∑ i : Fin D, z i ^ 2) ^ k) * ∏ j : Fin D, Real.exp (-c * z j ^ 2)
        ≤ (2 + (D : ℝ) ^ k * ∑ i : Fin D, |z i| ^ (2 * k)) * ∏ j : Fin D, Real.exp (-c * z j ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = 2 * (∏ j : Fin D, Real.exp (-c * z j ^ 2)) +
            (D : ℝ) ^ k * ∑ i : Fin D, (|z i| ^ (2 * k) * ∏ j : Fin D, Real.exp (-c * z j ^ 2)) := by
          rw [add_mul, mul_assoc, Finset.sum_mul]
      _ = 2 * (∏ j : Fin D, Real.exp (-c * z j ^ 2)) +
            (D : ℝ) ^ k * ∑ i : Fin D,
              ∏ j : Fin D, (if j = i then |z j| ^ (2 * k) else 1) * Real.exp (-c * z j ^ 2) := by
          congr 2; exact Finset.sum_congr rfl fun i _ => hprod_i i
  have hdom_int : Integrable (fun z : Fin D → ℝ =>
      2 * (∏ j : Fin D, Real.exp (-c * z j ^ 2)) +
        ((D : ℝ) ^ k) * ∑ i : Fin D,
          ∏ j : Fin D, (if j = i then |z j| ^ (2 * k) else 1) * Real.exp (-c * z j ^ 2)) := by
    refine ((integrable_fin_prod (fun _ => fun t => Real.exp (-c * t ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hc)).const_mul 2).add ?_
    refine (integrable_finsetSum _ fun i _ => ?_).const_mul ((D : ℝ) ^ k)
    refine integrable_fin_prod (fun j t => (if j = i then |t| ^ (2 * k) else 1) * Real.exp (-c * t ^ 2)) fun j => ?_
    split_ifs
    · exact integrable_pow_mul_exp_neg_sq hc (2 * k)
    · simpa using integrable_exp_neg_mul_sq hc
  refine hdom_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (add_nonneg zero_le_one (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) k))
    (Real.exp_pos _).le)]
  exact hdom_pt z

/-- **Gaussian `ℓ²`-annulus `O(β^{-2})` polynomial-tail bound (`v1.tex:1445–1478`):**
for ANY dimension `D : ℕ`, `c > 0`, and polynomial degree `k : ℕ`, splitting
`exp(-c ∑ z_i²) = exp(-(c/2) ∑ z_i²) * exp(-(c/2) ∑ z_i²)` gives:
for ALL `β ≥ max 8 (Real.exp (4 / c))`,
`∫ z in {z | (Real.log β)^2 < ∑ i, z i^2}, (1 + (∑ i, z i^2)^k) * exp(-c * ∑ i, z i^2) ≤ C_int * β^(-2)`
where `C_int := ∫ z, (1 + (∑ i, z i^2)^k) * exp(-(c/2) * ∑ i, z i^2) ≥ 0`! -/
public theorem gaussian_l2_annulus_poly_tail {D : ℕ} {c : ℝ} (hc : 0 < c) (k : ℕ) :
    let C_int : ℝ := ∫ z : Fin D → ℝ,
      (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2)
    0 ≤ C_int ∧
      ∀ β : ℝ, max 8 (Real.exp (4 / c)) ≤ β →
        (∫ z in {z : Fin D → ℝ | (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2},
          (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-c * ∑ i : Fin D, z i ^ 2)) ≤
          C_int * β ^ (-(2 : ℝ)) := by
  intro C_int
  have hC_nn : 0 ≤ C_int := integral_nonneg fun z =>
    mul_nonneg (add_nonneg zero_le_one (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) k))
      (Real.exp_pos _).le
  refine ⟨hC_nn, fun β hβ => ?_⟩
  have hβ8 : 8 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_pos : 0 < β := by linarith
  have hlog_ge : 4 / c ≤ Real.log β := by
    have h := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hβ)
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log β := lt_of_lt_of_le (by positivity) hlog_ge
  have hβ_m2 : Real.exp (-(c / 2) * (Real.log β) ^ 2) ≤ β ^ (-(2 : ℝ)) := by
    have hrhs : β ^ (-(2 : ℝ)) = Real.exp (-2 * Real.log β) := by
      conv_lhs => rw [← Real.exp_log hβ_pos]
      rw [← Real.exp_mul]; congr 1; ring
    rw [hrhs]
    refine Real.exp_le_exp.mpr ?_
    have hmul : 4 ≤ Real.log β * c := (div_le_iff₀ hc).mp hlog_ge
    nlinarith
  let E : Set (Fin D → ℝ) := {z | (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2}
  have hint_full : Integrable (fun z : Fin D → ℝ =>
      (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2)) :=
    gaussian_l2_poly_integrable (half_pos hc) k
  have hint_c : Integrable (fun z : Fin D → ℝ =>
      (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-c * ∑ i : Fin D, z i ^ 2)) :=
    gaussian_l2_poly_integrable hc k
  calc ∫ z in E, (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-c * ∑ i : Fin D, z i ^ 2)
      ≤ ∫ z in E, (Real.exp (-(c / 2) * (Real.log β) ^ 2)) *
          ((1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2)) := by
        refine setIntegral_mono_on hint_c.integrableOn
          (hint_full.const_mul _).integrableOn
          (isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet
          fun z hz => ?_
        have hsplit : Real.exp (-c * ∑ i : Fin D, z i ^ 2) =
            Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2) * Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hfac : Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2) ≤
            Real.exp (-(c / 2) * (Real.log β) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hz' : (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2 := hz
          nlinarith
        rw [hsplit]
        have hnn : 0 ≤ (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2) :=
          mul_nonneg (add_nonneg zero_le_one (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) k))
            (Real.exp_pos _).le
        calc (1 + (∑ i : Fin D, z i ^ 2) ^ k) *
              (Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2) * Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2))
            = Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2) *
              ((1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2)) := by ring
          _ ≤ Real.exp (-(c / 2) * (Real.log β) ^ 2) *
              ((1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2)) :=
            mul_le_mul_of_nonneg_right hfac hnn
    _ = Real.exp (-(c / 2) * (Real.log β) ^ 2) *
          ∫ z in E, (1 + (∑ i : Fin D, z i ^ 2) ^ k) * Real.exp (-(c / 2) * ∑ i : Fin D, z i ^ 2) :=
        integral_const_mul _ _
    _ ≤ Real.exp (-(c / 2) * (Real.log β) ^ 2) * C_int := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact setIntegral_le_integral hint_full (Filter.Eventually.of_forall fun z =>
          mul_nonneg (add_nonneg zero_le_one (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) k))
            (Real.exp_pos _).le)
    _ ≤ β ^ (-(2 : ℝ)) * C_int := mul_le_mul_of_nonneg_right hβ_m2 hC_nn
    _ = C_int * β ^ (-(2 : ℝ)) := mul_comm _ _

/-! #### Shifted-Coupling Multi-Layer Action (Chronological Indexing `h = s - 1 - r`) -/

/-- Exact shifted-coupling `(s + 1)`-layer exponent (`v1.tex:1436–1460`):
microscopic bare action at `β`, plus `s` coarse-graining observation layers where row `r : Fin s`
(reading coarse output `r` from fine input `r + 1`, with `r = 0` being the terminal coarse layer)
carries chronological running coupling `β + B_seq (s - 1 - r.val)`! -/
noncomputable def shiftedMultiLayerExp (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (B_seq : ℕ → ℝ) (β : ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (cfg : MultiLayerTorusConfig M m L s) : ℝ :=
  -(β / 2) * torusSqChordEnergy M (cfg (Fin.last s)) -
    ∑ r : Fin s, ((β + B_seq (s - 1 - r.val)) / 2) *
      oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (tags r) (cfg r.succ) (cfg r.castSucc)

public lemma shiftedMultiLayerExp_decomp (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (B_seq : ℕ → ℝ) (β : ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (cfg : MultiLayerTorusConfig M m L s) :
    shiftedMultiLayerExp M spec m s B_seq β tags cfg =
      -(β / 2) * multiLayerTrueObsAction M spec m s tags cfg -
        (1 / 2 : ℝ) * ∑ r : Fin s, B_seq (s - 1 - r.val) *
          oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
            (tags r) (cfg r.succ) (cfg r.castSucc) := by
  unfold shiftedMultiLayerExp multiLayerTrueObsAction
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsub :
      ∑ r : Fin s, ((β + B_seq (s - 1 - r.val)) / 2) *
        oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
          (tags r) (cfg r.succ) (cfg r.castSucc) =
      (∑ r : Fin s, (β / 2) * oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
          (torusDim m L r.succ.val) (tags r) (cfg r.succ) (cfg r.castSucc)) +
      (∑ r : Fin s, (1 / 2 : ℝ) * (B_seq (s - 1 - r.val) *
          oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
            (tags r) (cfg r.succ) (cfg r.castSucc))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsub]
  have hneg : ∑ r : Fin s, -(β / 2) * oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
        (torusDim m L r.succ.val) (tags r) (cfg r.succ) (cfg r.castSucc) =
      -(∑ r : Fin s, (β / 2) * oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
        (torusDim m L r.succ.val) (tags r) (cfg r.succ) (cfg r.castSucc)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hneg]; ring

/-- Uniform upper bound on `shiftedMultiLayerExp` whenever `β / 2 ≤ β + B_seq (s - 1 - r)` for all `r`:
`shiftedMultiLayerExp ≤ -(β / 4) * multiLayerTrueObsAction` (for both exterior gap and annulus!). -/
public lemma shiftedMultiLayerExp_le_quarter (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (B_seq : ℕ → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hshift : ∀ r : Fin s, β / 2 ≤ β + B_seq (s - 1 - r.val))
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (cfg : MultiLayerTorusConfig M m L s) :
    shiftedMultiLayerExp M spec m s B_seq β tags cfg ≤
      -(β / 4) * multiLayerTrueObsAction M spec m s tags cfg := by
  unfold shiftedMultiLayerExp multiLayerTrueObsAction
  have h1 : -(β / 2) * torusSqChordEnergy M (cfg (Fin.last s)) ≤
      -(β / 4) * torusSqChordEnergy M (cfg (Fin.last s)) := by
    have hnn : 0 ≤ torusSqChordEnergy M (cfg (Fin.last s)) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  have h2 : ∑ r : Fin s, (β / 4) * oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
        (torusDim m L r.succ.val) (tags r) (cfg r.succ) (cfg r.castSucc) ≤
      ∑ r : Fin s, ((β + B_seq (s - 1 - r.val)) / 2) *
        oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
          (tags r) (cfg r.succ) (cfg r.castSucc) := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hnn : 0 ≤ oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
        (torusDim m L r.succ.val) (tags r) (cfg r.succ) (cfg r.castSucc) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr := hshift r
    nlinarith
  rw [mul_add, Finset.mul_sum]
  have hneg : ∑ r : Fin s, -(β / 4) * oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
        (torusDim m L r.succ.val) (tags r) (cfg r.succ) (cfg r.castSucc) =
      -(∑ r : Fin s, (β / 4) * oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
        (torusDim m L r.succ.val) (tags r) (cfg r.succ) (cfg r.castSucc)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hneg]; linarith

/-- Elementary quartic homogeneity bound for `multiLayerQuarticPoly` and `obsChordQuarticPoly`:
if `frobNormSq (X r x) ≤ R^2` for all `(r, x)`, then `|multiLayerQuarticPoly X| ≤ C_q4 * R^4`. -/
private lemma multiLayerQuarticPoly_bound (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) :
    ∃ C_q4 : ℝ, 0 ≤ C_q4 ∧
      ∀ (R : ℝ), 0 ≤ R →
      ∀ (X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
          Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ r x, (X r x)ᴴ = -(X r x)) →
        (∀ r x, frobNormSq (X r x) ≤ R ^ 2) →
        |multiLayerQuarticPoly M spec m s X| ≤ C_q4 * R ^ 4 ∧
        ∀ r : Fin s,
          |∑ Y : TorusSite (torusDim m L r.castSucc.val),
            obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
              (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))| ≤
            C_q4 * R ^ 4 := by
  -- Helper Frobenius norm bounds (elementary, self-contained)
  have hfrob_nn : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, 0 ≤ frobNormSq A := fun A => by
    unfold frobNormSq frobInner Matrix.trace Matrix.diag
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
  have hfrob_cs : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
    intro A B
    have hq : ∀ t : ℝ, 0 ≤ frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := fun t => by
      have h1 := hfrob_nn ((t : ℂ) • A + B)
      have hexp : frobNormSq ((t : ℂ) • A + B) =
          frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
        unfold frobNormSq frobInner
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          Complex.add_re, Complex.add_re, Complex.add_re,
          Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        have hsym : ((Bᴴ * A).trace).re = ((Aᴴ * B).trace).re := by
          have hct := Matrix.trace_conjTranspose (Aᴴ * B)
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
          simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re hct
        rw [hsym]; ring
      linarith
    have hsq : frobInner A B ^ 2 ≤ frobNormSq A * frobNormSq B := by
      by_cases hA : frobNormSq A = 0
      · have h0 : frobInner A B = 0 := by
          by_contra hne
          have ht := hq (-(frobNormSq B + 1) / (2 * frobInner A B))
          rw [hA, zero_mul, zero_add] at ht
          have hc : 2 * frobInner A B * (-(frobNormSq B + 1) / (2 * frobInner A B)) =
              -(frobNormSq B + 1) := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
          linarith
        rw [h0, hA]; norm_num
      · have hAp : 0 < frobNormSq A := lt_of_le_of_ne (hfrob_nn A) (Ne.symm hA)
        have ht := hq (-frobInner A B / frobNormSq A)
        have hrew : frobNormSq A * (-frobInner A B / frobNormSq A) ^ 2 +
            2 * frobInner A B * (-frobInner A B / frobNormSq A) + frobNormSq B =
            (frobNormSq A * frobNormSq B - frobInner A B ^ 2) / frobNormSq A := by
          field_simp [hAp.ne']; ring
        rw [hrew, div_nonneg_iff] at ht
        rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    calc |frobInner A B| = Real.sqrt (frobInner A B ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (frobNormSq A * frobNormSq B) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := Real.sqrt_mul (hfrob_nn A) _
  have hfrob_sub : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Real.sqrt (frobNormSq (A - B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
    intro A B
    have hexp : frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Complex.sub_re, Complex.sub_re, Complex.sub_re]
      have hsym : ((Bᴴ * A).trace).re = ((Aᴴ * B).trace).re := by
        have hct := Matrix.trace_conjTranspose (Aᴴ * B)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
        simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re hct
      rw [hsym]; ring
    have hcs := (abs_le.mp (hfrob_cs A B)).1
    have hsq : frobNormSq (A - B) ≤ (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt (hfrob_nn A), Real.sq_sqrt (hfrob_nn B)]; linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hfrob_add : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Real.sqrt (frobNormSq (A + B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
    intro A B
    have h1 := hfrob_sub A (-B)
    have hneg : frobNormSq (-B) = frobNormSq B := by
      unfold frobNormSq frobInner; rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simpa [sub_neg_eq_add, hneg] using h1
  have hfrob_mul : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Real.sqrt (frobNormSq (A * B)) ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
    intro A B
    have hsq_eq : ∀ C : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        frobNormSq C = ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ‖C i j‖ ^ 2 := by
      intro C; unfold frobNormSq frobInner Matrix.trace Matrix.diag
      rw [Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]
    have hle : frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
      rw [hsq_eq, hsq_eq, hsq_eq]
      calc ∑ i, ∑ j, ‖(A * B) i j‖ ^ 2
          ≤ ∑ i, ∑ j, (∑ k, ‖A i k‖ ^ 2) * (∑ k, ‖B k j‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1 : ‖(A * B) i j‖ ≤ ∑ k, ‖A i k‖ * ‖B k j‖ := by
              rw [Matrix.mul_apply]
              exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
            calc ‖(A * B) i j‖ ^ 2 ≤ (∑ k, ‖A i k‖ * ‖B k j‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ ≤ (∑ k, ‖A i k‖ ^ 2) * (∑ k, ‖B k j‖ ^ 2) :=
                  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖)
        _ = (∑ i, ∑ k, ‖A i k‖ ^ 2) * (∑ k, ∑ j, ‖B k j‖ ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            congr 1; exact Finset.sum_comm
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul (hfrob_nn A) _)
  have htr4_le : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, Aᴴ = -A →
      |((A ^ 4).trace).re| ≤ frobNormSq A ^ 2 := by
    intro A hskew
    have hA2_herm : (A ^ 2)ᴴ = A ^ 2 := by
      rw [sq, Matrix.conjTranspose_mul, hskew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have htr : ((A ^ 4).trace).re = frobNormSq (A ^ 2) := by
      unfold frobNormSq frobInner; rw [hA2_herm, show A ^ 2 * A ^ 2 = A ^ 4 by rw [← pow_add]]
    rw [htr, abs_of_nonneg (hfrob_nn _)]
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hfrob_mul A A) 2
    rw [Real.sq_sqrt (hfrob_nn _), ← sq, mul_pow, Real.sq_sqrt (hfrob_nn A), ← sq] at h1
    exact h1
  let n_top : ℕ := (torusDim m L (Fin.last s).val) ^ 2
  let n_obs : ℕ := ∑ r : Fin s, (torusDim m L r.castSucc.val) ^ 2
  let C_q4 : ℝ := 4 * (n_top : ℝ) + 10 * (n_obs : ℝ) + 10 * ((torusDim m L (Fin.last s).val : ℝ) ^ 2) + 1
  refine ⟨C_q4, by positivity, fun R hR X hX_skew hX_norm => ?_⟩
  have hsqrt : ∀ r x, Real.sqrt (frobNormSq (X r x)) ≤ R := fun r x =>
    (Real.sqrt_le_sqrt (hX_norm r x)).trans_eq (Real.sqrt_sq hR)
  have hpair : ∀ (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Aᴴ = -A → Bᴴ = -B → Real.sqrt (frobNormSq A) ≤ R → Real.sqrt (frobNormSq B) ≤ R →
      |frobNormSq (matAd A B) + (((B - A) ^ 4).trace).re| ≤ 20 * R ^ 4 := by
    intro A B hAs hBs hAn hBn
    have hcomm : frobNormSq (matAd A B) ≤ 4 * R ^ 4 := by
      have h1 : Real.sqrt (frobNormSq (matAd A B)) ≤ 2 * R ^ 2 := by
        unfold matAd
        have ha := hfrob_sub (A * B) (B * A)
        have hb := (hfrob_mul A B).trans (mul_le_mul hAn hBn (Real.sqrt_nonneg _) hR)
        have hc := (hfrob_mul B A).trans (mul_le_mul hBn hAn (Real.sqrt_nonneg _) hR)
        linarith only [ha, hb, hc, sq R]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (hfrob_nn _)] at hsq; linarith
    have hBA_skew : (B - A)ᴴ = -(B - A) := by rw [Matrix.conjTranspose_sub, hBs, hAs]; abel
    have htr : |(((B - A) ^ 4).trace).re| ≤ 16 * R ^ 4 := by
      have h1 := htr4_le (B - A) hBA_skew
      have h2 : Real.sqrt (frobNormSq (B - A)) ≤ 2 * R := by
        have := hfrob_sub B A; linarith only [this, hAn, hBn]
      have h3 : frobNormSq (B - A) ≤ 4 * R ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
        rw [Real.sq_sqrt (hfrob_nn _)] at this; linarith
      have h4 := pow_le_pow_left₀ (hfrob_nn _) h3 2
      linarith
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (hfrob_nn _)]; linarith)
  have hobs_pt : ∀ (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)),
      |obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
        (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))| ≤ 10 * R ^ 4 := by
    intro r Y
    let V := X r.castSucc Y
    let Xb : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)
    let Xbar := ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • Xb p
    have hXbar_skew : Xbarᴴ = -Xbar := by
      dsimp only [Xbar]
      rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX_skew, smul_neg]
    have hsum_tri : ∀ (s' : Finset (Fin L × Fin L))
        (F : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        Real.sqrt (frobNormSq (∑ p ∈ s', F p)) ≤ ∑ p ∈ s', Real.sqrt (frobNormSq (F p)) := by
      intro s' F; classical
      induction s' using Finset.induction_on with
      | empty => simp [frobNormSq, frobInner]
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        linarith [hfrob_add (F a) (∑ p ∈ s', F p), ih]
    have hsmul_frob : ∀ (c : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        Real.sqrt (frobNormSq ((c : ℂ) • A)) = |c| * Real.sqrt (frobNormSq A) := by
      intro c A
      have h1 : frobNormSq ((c : ℂ) • A) = c ^ 2 * frobNormSq A := by
        unfold frobNormSq frobInner
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    have hXbar_norm : Real.sqrt (frobNormSq Xbar) ≤ R := by
      calc Real.sqrt (frobNormSq Xbar)
          ≤ ∑ p : Fin L × Fin L, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • Xb p)) := hsum_tri _ _
        _ ≤ ∑ p : Fin L × Fin L, spec.b_wt p * R := Finset.sum_le_sum fun p _ => by
            rw [hsmul_frob, abs_of_nonneg (spec.hb_nonneg p)]
            exact mul_le_mul_of_nonneg_left (hsqrt _ _) (spec.hb_nonneg p)
        _ = R := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
    have hP3_norm : Real.sqrt (frobNormSq (blockProjCubicRaw spec.b_wt Xb)) ≤ R ^ 3 := by
      unfold blockProjCubicRaw
      have hpow2 : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Real.sqrt (frobNormSq A) ≤ R → Real.sqrt (frobNormSq (A ^ 2)) ≤ R ^ 2 := fun A hA => by
        rw [sq]; exact (hfrob_mul A A).trans (by rw [sq]; exact mul_le_mul hA hA (Real.sqrt_nonneg _) hR)
      have hpow3 : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Real.sqrt (frobNormSq A) ≤ R → Real.sqrt (frobNormSq (A ^ 3)) ≤ R ^ 3 := fun A hA => by
        rw [pow_succ]; exact (hfrob_mul (A ^ 2) A).trans
          (by rw [pow_succ]; exact mul_le_mul (hpow2 A hA) hA (Real.sqrt_nonneg _) (sq_nonneg R))
      have h1 : Real.sqrt (frobNormSq (((1 / 6 : ℝ) : ℂ) • ∑ p, (spec.b_wt p : ℂ) • Xb p ^ 3)) ≤
          (1 / 6 : ℝ) * R ^ 3 := by
        rw [hsmul_frob, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc _ ≤ ∑ p, spec.b_wt p * R ^ 3 := (hsum_tri _ _).trans (Finset.sum_le_sum fun p _ => by
              rw [hsmul_frob, abs_of_nonneg (spec.hb_nonneg p)]
              exact mul_le_mul_of_nonneg_left (hpow3 _ (hsqrt _ _)) (spec.hb_nonneg p))
          _ = R ^ 3 := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
      have h2 : Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) •
            ((∑ p, (spec.b_wt p : ℂ) • Xb p ^ 2) * Xbar))) ≤ (1 / 2 : ℝ) * R ^ 3 := by
        rw [hsmul_frob, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hsq_sum : Real.sqrt (frobNormSq (∑ p, (spec.b_wt p : ℂ) • Xb p ^ 2)) ≤ R ^ 2 := by
          calc _ ≤ ∑ p, spec.b_wt p * R ^ 2 := (hsum_tri _ _).trans (Finset.sum_le_sum fun p _ => by
                rw [hsmul_frob, abs_of_nonneg (spec.hb_nonneg p)]
                exact mul_le_mul_of_nonneg_left (hpow2 _ (hsqrt _ _)) (spec.hb_nonneg p))
            _ = R ^ 2 := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
        exact (hfrob_mul _ _).trans (by
          calc _ ≤ R ^ 2 * R := mul_le_mul hsq_sum hXbar_norm (Real.sqrt_nonneg _) (by positivity)
            _ = R ^ 3 := by ring)
      have h3 : Real.sqrt (frobNormSq (((1 / 3 : ℝ) : ℂ) • Xbar ^ 3)) ≤ (1 / 3 : ℝ) * R ^ 3 := by
        rw [hsmul_frob, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
        exact mul_le_mul_of_nonneg_left (hpow3 Xbar hXbar_norm) (by norm_num)
      have htri1 := hfrob_add
        (((1 / 6 : ℝ) : ℂ) • (∑ p, (spec.b_wt p : ℂ) • Xb p ^ 3) -
          ((1 / 2 : ℝ) : ℂ) • ((∑ p, (spec.b_wt p : ℂ) • Xb p ^ 2) * Xbar))
        (((1 / 3 : ℝ) : ℂ) • Xbar ^ 3)
      have htri2 := hfrob_sub
        (((1 / 6 : ℝ) : ℂ) • ∑ p, (spec.b_wt p : ℂ) • Xb p ^ 3)
        (((1 / 2 : ℝ) : ℂ) • ((∑ p, (spec.b_wt p : ℂ) • Xb p ^ 2) * Xbar))
      have hrew_p3 :
          (((1 / 6 : ℝ) : ℂ) • ∑ p, (spec.b_wt p : ℂ) • Xb p ^ 3) -
            (((1 / 2 : ℝ) : ℂ) • ∑ p, (spec.b_wt p : ℂ) • Xb p ^ 2) * Xbar +
            ((1 / 3 : ℝ) : ℂ) • Xbar ^ 3 =
          (((1 / 6 : ℝ) : ℂ) • ∑ p, (spec.b_wt p : ℂ) • Xb p ^ 3) -
            ((1 / 2 : ℝ) : ℂ) • ((∑ p, (spec.b_wt p : ℂ) • Xb p ^ 2) * Xbar) +
            ((1 / 3 : ℝ) : ℂ) • Xbar ^ 3 := by
        rw [Matrix.smul_mul]
      dsimp only [Xbar] at hrew_p3 htri1 htri2 h1 h2 h3 ⊢
      rw [hrew_p3]
      linarith only [h1, h2, h3, htri1, htri2]
    have hterm1 : |-2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt Xb)| ≤ 4 * R ^ 4 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hVX : Real.sqrt (frobNormSq (V - Xbar)) ≤ 2 * R := by
        have := hfrob_sub V Xbar; linarith only [this, hsqrt r.castSucc Y, hXbar_norm]
      have hcs := (hfrob_cs (V - Xbar) (blockProjCubicRaw spec.b_wt Xb)).trans
        (mul_le_mul hVX hP3_norm (Real.sqrt_nonneg _) (by linarith only [hR]))
      have h4R : 2 * (2 * R * R ^ 3) = 4 * R ^ 4 := by ring
      linarith only [hcs, h4R]
    have hterm2 := hpair V Xbar (hX_skew r.castSucc Y) hXbar_skew (hsqrt r.castSucc Y) hXbar_norm
    have hcomm_sym : frobNormSq (matAd V Xbar) + (((V - Xbar) ^ 4).trace).re =
        frobNormSq (matAd V Xbar) + (((Xbar - V) ^ 4).trace).re := by
      have hneg : V - Xbar = -(Xbar - V) := by abel
      have hpow4 : (-(Xbar - V)) ^ 4 = (Xbar - V) ^ 4 := by
        let A := Xbar - V
        change (-A) ^ 4 = A ^ 4
        have h2 : (-A) * (-A) = A * A := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        have h4a : (-A) ^ 4 = ((-A) * (-A)) * ((-A) * (-A)) := by
          rw [pow_succ, pow_succ, pow_succ, pow_one]; simp only [Matrix.mul_assoc]
        have h4b : A ^ 4 = (A * A) * (A * A) := by
          rw [pow_succ, pow_succ, pow_succ, pow_one]; simp only [Matrix.mul_assoc]
        rw [h4a, h2, ← h4b]
      have h4eq : (V - Xbar) ^ 4 = (Xbar - V) ^ 4 := by rw [hneg, hpow4]
      rw [h4eq]
    unfold obsChordQuarticPoly
    dsimp only [V, Xb, Xbar] at hterm1 hterm2 hcomm_sym ⊢
    have htri := abs_sub
      (-2 * frobInner (X r.castSucc Y - ∑ p, (spec.b_wt p : ℂ) •
          X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))
        (blockProjCubicRaw spec.b_wt fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)))
      ((1 / 12 : ℝ) * (frobNormSq (matAd (X r.castSucc Y)
          (∑ p, (spec.b_wt p : ℂ) • X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) +
        (((X r.castSucc Y - ∑ p, (spec.b_wt p : ℂ) •
          X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) ^ 4).trace).re))
    have hterm2' : |frobNormSq (matAd (X r.castSucc Y)
          (∑ p, (spec.b_wt p : ℂ) • X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) +
        (((X r.castSucc Y - ∑ p, (spec.b_wt p : ℂ) •
          X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) ^ 4).trace).re| ≤ 20 * R ^ 4 := by
      have hrew_eq : frobNormSq (matAd (X r.castSucc Y)
            (∑ p, (spec.b_wt p : ℂ) • X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) +
          (((X r.castSucc Y - ∑ p, (spec.b_wt p : ℂ) •
            X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) ^ 4).trace).re =
          frobNormSq (matAd (X r.castSucc Y)
            (∑ p, (spec.b_wt p : ℂ) • X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) +
          ((((∑ p, (spec.b_wt p : ℂ) •
            X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) - X r.castSucc Y) ^ 4).trace).re :=
        hcomm_sym
      rw [hrew_eq]; exact hterm2
    rw [abs_mul (1 / 12 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)] at htri
    linarith only [htri, hterm1, hterm2', pow_nonneg hR 4]
  have hobs_r_bd : ∀ r : Fin s,
      |∑ Y : TorusSite (torusDim m L r.castSucc.val),
        obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
          (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))| ≤
        ((torusDim m L r.castSucc.val : ℝ) ^ 2) * (10 * R ^ 4) := fun r =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun Y _ => hobs_pt r Y).trans_eq
      (by simp [TorusSite, Fintype.card_prod, ZMod.card, sq]))
  constructor
  · unfold multiLayerQuarticPoly
    have htri := abs_add_le
      (-(1 / 12 : ℝ) * ∑ x : TorusSite (torusDim m L (Fin.last s).val),
        ((frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
          (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re) +
         (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
          (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re)))
      (∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
        obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
          (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)))
    have hmicro : |-(1 / 12 : ℝ) * ∑ x : TorusSite (torusDim m L (Fin.last s).val),
        ((frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
          (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re) +
         (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
          (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re))| ≤
        4 * (n_top : ℝ) * R ^ 4 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
      have hsum : |∑ x : TorusSite (torusDim m L (Fin.last s).val),
          ((frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
            (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re) +
           (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
            (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re))| ≤
          (n_top : ℝ) * (40 * R ^ 4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun _ => 40 * R ^ 4) fun x _ =>
            (abs_add_le _ _).trans ?_).trans_eq ?_)
        · have h1 := hpair (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))
            (hX_skew _ _) (hX_skew _ _) (hsqrt _ _) (hsqrt _ _)
          have h2 := hpair (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))
            (hX_skew _ _) (hX_skew _ _) (hsqrt _ _) (hsqrt _ _)
          linarith only [h1, h2]
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : Fintype.card (TorusSite (torusDim m L (Fin.last s).val)) = n_top := by
            simp only [TorusSite, Fintype.card_prod, ZMod.card, n_top, sq]
          rw [hcard]
      have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR 4
      have hnt : (0 : ℝ) ≤ (n_top : ℝ) := Nat.cast_nonneg n_top
      nlinarith only [hsum, hR4, hnt]
    have hobs_all : |∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
        obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
          (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))| ≤
        10 * (n_obs : ℝ) * R ^ 4 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun r _ => hobs_r_bd r).trans_eq ?_)
      rw [← Finset.sum_mul]; dsimp only [n_obs]; push_cast; ring
    have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR 4
    have hCq_exp : C_q4 * R ^ 4 = 4 * (n_top : ℝ) * R ^ 4 + 10 * (n_obs : ℝ) * R ^ 4 +
        10 * ((torusDim m L (Fin.last s).val : ℝ) ^ 2) * R ^ 4 + R ^ 4 := by dsimp only [C_q4]; ring
    change |-(1 / 12 : ℝ) * ∑ x : TorusSite (torusDim m L (Fin.last s).val),
          ((frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
            (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re) +
           (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
            (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re)) +
        ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
            (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))| ≤ C_q4 * R ^ 4
    rw [hCq_exp]
    have hnn3 : 0 ≤ 10 * ((torusDim m L (Fin.last s).val : ℝ) ^ 2) * R ^ 4 := by positivity
    linarith only [htri, hmicro, hobs_all, hnn3, hR4]
  · intro r
    have hle : (torusDim m L r.castSucc.val : ℝ) ^ 2 ≤ (torusDim m L (Fin.last s).val : ℝ) ^ 2 := by
      have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
      have hdim_mono : ∀ a b : ℕ, a ≤ b → torusDim m L a ≤ torusDim m L b := by
        intro a b hab
        induction b with
        | zero => have ha : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha; exact le_rfl
        | succ b ih =>
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_mul_of_pos_right _ hL1)
      have hdim : torusDim m L r.castSucc.val ≤ torusDim m L (Fin.last s).val :=
        hdim_mono r.castSucc.val (Fin.last s).val (by rw [Fin.val_castSucc, Fin.val_last]; omega)
      have hdim_r : (torusDim m L r.castSucc.val : ℝ) ≤ (torusDim m L (Fin.last s).val : ℝ) := by
        exact_mod_cast hdim
      nlinarith only [hdim_r, Nat.cast_nonneg (α := ℝ) (torusDim m L r.castSucc.val)]
    have h1 := hobs_r_bd r
    have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR 4
    have h10 : ((torusDim m L r.castSucc.val : ℝ) ^ 2) * (10 * R ^ 4) ≤
        10 * ((torusDim m L (Fin.last s).val : ℝ) ^ 2) * R ^ 4 := by
      nlinarith only [hle, hR4]
    have hCq_exp : C_q4 * R ^ 4 = 4 * (n_top : ℝ) * R ^ 4 + 10 * (n_obs : ℝ) * R ^ 4 +
        10 * ((torusDim m L (Fin.last s).val : ℝ) ^ 2) * R ^ 4 + R ^ 4 := by dsimp only [C_q4]; ring
    rw [hCq_exp]
    have hnn1 : 0 ≤ 4 * (n_top : ℝ) * R ^ 4 := by positivity
    have hnn2 : 0 ≤ 10 * (n_obs : ℝ) * R ^ 4 := by positivity
    linarith only [h1, h10, hnn1, hnn2, hR4]

/-! ### 4. Actual Multi-Layer True-Projected Local Laplace `β⁻¹` Expansion & Shifted-Coupling Cancellation -/

/-- Actual pinned `(s + 1)`-layer shifted-coupling Haar partition function (`v1.tex:1436–1460`). -/
noncomputable def multiLayerShiftedZ (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) : ℝ :=
  ∫ cfg_unp : MultiLayerUnpinnedSite m L s → M.G,
    Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))
    ∂(M.productHaar (MultiLayerUnpinnedSite m L s))

private lemma lintegral_pi_prod_fin_ml {k : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : Fin k → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin k → α, (∏ i : Fin k, f i (x i)) ∂(Measure.pi fun _ : Fin k => μ) =
      ∏ i : Fin k, ∫⁻ y : α, f i y ∂μ := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    have h1 : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
    rw [h1, Measure.pi_pi]; simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => μ)
        (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hrew : (fun x : Fin (n + 1) → α => ∏ i : Fin (n + 1), f i (x i)) =
        fun x => f 0 (e x).1 * ∏ j : Fin n, f j.succ ((e x).2 j) := by
      funext x; simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl
    rw [hrew, hmp.lintegral_comp_emb e.measurableEmbedding
      (fun p : α × (Fin n → α) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))]
    have hmeas2 : Measurable (fun z : Fin n → α => ∏ j : Fin n, f j.succ (z j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable hmeas2.aemeasurable,
      ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_eq_ml {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (g : α → ℝ≥0∞) (hg : Measurable g)
    [SigmaFinite (μ.withDensity g)] :
    Measure.pi (fun _ : ι => μ.withDensity g) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x : ι → α => ∏ i : ι, g (x i)) := by
  refine Measure.pi_eq (μ := fun _ : ι => μ.withDensity g) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : ι → α => ∏ i : ι, g (x i)) =
      fun x : ι → α => ∏ i : ι, (s i).indicator g (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind]
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι)
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ) (Measure.pi fun _ : ι => μ) :=
    measurePreserving_piCongrLeft (fun _ : ι => μ) eι
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι).measurableEmbedding]
  have hcomp : (fun z : Fin (Fintype.card ι) → α =>
      ∏ i : ι, (s i).indicator g ((MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι z) i)) =
      fun z => ∏ j : Fin (Fintype.card ι), (s (eι j)).indicator g (z j) := by
    funext z; rw [← Equiv.prod_comp eι]
    refine Finset.prod_congr rfl fun j _ => by simp [MeasurableEquiv.piCongrLeft]
  rw [hcomp, lintegral_pi_prod_fin_ml μ _ (fun j => hg.indicator (hs (eι j))),
    Equiv.prod_comp eι (fun i => ∫⁻ y : α, (s i).indicator g y ∂μ)]
  refine Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i), ← withDensity_apply g (hs i)]

private lemma map_flatten_volume_ml {ι : Type*} [Fintype ι] {d k : ℕ}
    (eIdx : ι × Fin d ≃ Fin k) :
    Measure.map (fun (W : ι → Fin d → ℝ) (i : Fin k) => W (eIdx.symm i).1 (eIdx.symm i).2)
      (volume : Measure (ι → Fin d → ℝ)) = (volume : Measure (Fin k → ℝ)) := by
  let flat : (ι → Fin d → ℝ) → (Fin k → ℝ) := fun W i => W (eIdx.symm i).1 (eIdx.symm i).2
  have hflat_meas : Measurable flat :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (eIdx.symm i).2).comp (measurable_pi_apply (eIdx.symm i).1)
  change Measure.map flat volume = Measure.pi fun _ : Fin k => (volume : Measure ℝ)
  refine (Measure.pi_eq (μ := fun _ : Fin k => (volume : Measure ℝ)) fun s hs => ?_).symm
  rw [Measure.map_apply hflat_meas (MeasurableSet.univ_pi hs)]
  have hpre : flat ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : ι => Set.univ.pi (fun a : Fin d => s (eIdx (x, a)))) := by
    ext W; simp only [Set.mem_preimage, Set.mem_univ_pi, flat]
    constructor
    · intro h x a; simpa using h (eIdx (x, a))
    · intro h i; simpa using h (eIdx.symm i).1 (eIdx.symm i).2
  rw [hpre]
  change (Measure.pi fun _ : ι => Measure.pi fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi fun x : ι => Set.univ.pi fun a : Fin d => s (eIdx (x, a))) = _
  rw [Measure.pi_pi]; simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact Equiv.prod_comp eIdx (fun i => volume (s i))

private lemma continuous_const_smul_mat_ml {α : Type*} [TopologicalSpace α] {N : ℕ} {R : Type*}
    [CommRing R] [TopologicalSpace R] [ContinuousMul R]
    (c : R) (f : α → Matrix (Fin N) (Fin N) R) (hf : Continuous f) :
    Continuous (fun x => c • f x) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hf))

private lemma measurable_dexpBasisMat_ml {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Measurable (fun w : Fin M.dim → ℝ =>
      max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det)) := by
  let Xcoord : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun w => ∑ a : Fin M.dim, (w a : ℂ) • T a
  have hA_cont : Continuous (fun w : Fin M.dim → ℝ => adBasisMat T (Xcoord w)) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have heq : (fun w : Fin M.dim → ℝ => adBasisMat T (Xcoord w) a b) =
        fun w => ∑ c : Fin M.dim, w c * frobInner (T a) (matAd (T c) (T b)) := by
      funext w; dsimp only [adBasisMat, Xcoord]
      have hm : matAd (∑ c : Fin M.dim, (w c : ℂ) • T c) (T b) =
          ∑ c : Fin M.dim, (w c : ℂ) • matAd (T c) (T b) := by
        unfold matAd; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [hm]; unfold frobInner
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [heq]
    exact continuous_finsetSum _ fun c _ => (continuous_apply c).mul continuous_const
  have hdexp_meas : Measurable (fun w : Fin M.dim → ℝ => dexpBasisMat T (Xcoord w) 1) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    have hlim : ∀ w : Fin M.dim → ℝ,
        Filter.Tendsto (fun N : ℕ =>
          (∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
            (adBasisMat T (Xcoord w)) ^ k) a b)
          Filter.atTop (𝓝 ((dexpBasisMat T (Xcoord w) 1) a b)) := by
      intro w
      let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
      let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
      have hsumm : Summable (fun k : ℕ =>
          ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (adBasisMat T (Xcoord w)) ^ k) := by
        have : CompleteSpace (Matrix (Fin M.dim) (Fin M.dim) ℝ) := FiniteDimensional.complete ℝ _
        refine Summable.of_norm_bounded
          (g := fun k : ℕ => (‖adBasisMat T (Xcoord w)‖ ^ k + 1) / (k.factorial : ℝ)) ?_ fun k => ?_
        · have h1 := Real.summable_pow_div_factorial ‖adBasisMat T (Xcoord w)‖
          have h2 := Real.summable_pow_div_factorial (1 : ℝ)
          have heq : (fun k : ℕ => (‖adBasisMat T (Xcoord w)‖ ^ k + 1) / (k.factorial : ℝ)) =
              fun k => ‖adBasisMat T (Xcoord w)‖ ^ k / (k.factorial : ℝ) +
                (1 : ℝ) ^ k / (k.factorial : ℝ) := by funext k; simp [add_div]
          rw [heq]; exact h1.add h2
        · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by exact_mod_cast Nat.factorial_pos (k + 1) : (0 : ℝ) < ((k + 1).factorial : ℝ))]
          have hpow : ‖(adBasisMat T (Xcoord w)) ^ k‖ ≤ ‖adBasisMat T (Xcoord w)‖ ^ k + 1 := by
            cases k with
            | zero =>
              simp only [pow_zero]; rw [Matrix.linfty_opNorm_def]
              have h1 : (Finset.univ : Finset (Fin M.dim)).sup
                  (fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) r c‖₊) ≤ 1 := by
                refine Finset.sup_le fun r _ => ?_
                rw [Finset.sum_eq_single r]; · simp
                · intro c _ hcr; simp [Ne.symm hcr]
                · intro hr; exact absurd (Finset.mem_univ r) hr
              have h1r : (((Finset.univ : Finset (Fin M.dim)).sup
                  (fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) r c‖₊) : NNReal) : ℝ) ≤ 1 :=
                NNReal.coe_le_one.mpr h1
              linarith
            | succ k' =>
              have hle : ‖(adBasisMat T (Xcoord w)) ^ (k' + 1)‖ ≤ ‖adBasisMat T (Xcoord w)‖ ^ (k' + 1) :=
                norm_pow_le' (a := adBasisMat T (Xcoord w)) (Nat.succ_pos k')
              linarith
          have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ k)
          calc (1 / ((k + 1).factorial : ℝ)) * ‖(adBasisMat T (Xcoord w)) ^ k‖
              = ‖(adBasisMat T (Xcoord w)) ^ k‖ / ((k + 1).factorial : ℝ) := by ring
            _ ≤ (‖adBasisMat T (Xcoord w)‖ ^ k + 1) / (k.factorial : ℝ) :=
              div_le_div₀ (by positivity) hpow (by exact_mod_cast Nat.factorial_pos k) hfac
      have hts := hsumm.hasSum.tendsto_sum_nat
      have heval : Continuous (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A a b) :=
        (continuous_apply b).comp (continuous_apply a)
      simpa only [dexpBasisMat, dexpSeries, one_smul, Function.comp_def] using (heval.tendsto _).comp hts
    refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr hlim)
    have hcontN : Continuous (fun w : Fin M.dim → ℝ =>
        (∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
          (adBasisMat T (Xcoord w)) ^ k) a b) := by
      have hmat : Continuous (fun w : Fin M.dim → ℝ =>
          ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
            (adBasisMat T (Xcoord w)) ^ k) :=
        continuous_finsetSum _ fun k _ => continuous_const_smul_mat_ml _ _ (hA_cont.pow k)
      exact ((continuous_apply b).comp (continuous_apply a)).comp hmat
    exact hcontN.measurable
  exact measurable_const.max ((Continuous.matrix_det continuous_id).measurable.comp hdexp_meas)

private lemma log_one_add_approx {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hpos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hup : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos hpos; linarith
  have hlo : u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
    have h2 : u - 2 * u ^ 2 ≤ u / (1 + u) := by
      rw [le_div_iff₀ hpos]
      have hu_ge : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
      nlinarith [sq_nonneg u]
    linarith
  rw [abs_le]; constructor <;> linarith

private lemma rpow_half_mul_exp_neg_le_inv_sq {D : ℕ} {δ β : ℝ}
    (hδ : 0 < δ) (hβ8 : 8 ≤ β)
    (hβ_big : (((D + 3).factorial : ℝ) / (δ / 4) ^ (D + 3)) + 1 ≤ β) :
    β ^ ((D : ℝ) / 2) * Real.exp (-(β / 4) * δ) ≤ β ^ (-(2 : ℝ)) := by
  have hβ_pos : 0 < β := by linarith only [hβ8]
  have hpow_exp : ((δ / 4) * β) ^ (D + 3) / ((D + 3).factorial : ℝ) ≤ Real.exp ((δ / 4) * β) :=
    Real.pow_div_factorial_le_exp ((δ / 4) * β) (by positivity) (D + 3)
  have hexp_inv : Real.exp (-(β / 4) * δ) ≤ ((D + 3).factorial : ℝ) / ((δ / 4) * β) ^ (D + 3) := by
    rw [show -(β / 4) * δ = -((δ / 4) * β) by ring, Real.exp_neg,
      le_div_iff₀ (pow_pos (by positivity) _)]
    have hmul := mul_le_mul_of_nonneg_left hpow_exp (inv_nonneg.mpr (Real.exp_pos ((δ / 4) * β)).le)
    rw [inv_mul_cancel₀ (Real.exp_pos ((δ / 4) * β)).ne'] at hmul
    have hpos_f : (0 : ℝ) < ((D + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (D + 3)
    rw [← mul_div_assoc, div_le_iff₀ hpos_f, one_mul] at hmul
    linarith only [hmul]
  have hβ_pow_le : β ^ ((D : ℝ) / 2) * β ^ (2 : ℝ) ≤ β ^ ((D + 2 : ℕ) : ℝ) := by
    rw [← Real.rpow_add hβ_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hβ8]) ?_
    push_cast; linarith only [Nat.cast_nonneg (α := ℝ) D]
  have hinv_m2 : β ^ (-(2 : ℝ)) = (β ^ (2 : ℝ))⁻¹ := Real.rpow_neg hβ_pos.le 2
  rw [hinv_m2, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hβ_pos 2)]
  calc β ^ ((D : ℝ) / 2) * Real.exp (-(β / 4) * δ) * β ^ (2 : ℝ)
      = (β ^ ((D : ℝ) / 2) * β ^ (2 : ℝ)) * Real.exp (-(β / 4) * δ) := by ring
    _ ≤ β ^ ((D + 2 : ℕ) : ℝ) * (((D + 3).factorial : ℝ) / ((δ / 4) * β) ^ (D + 3)) :=
        mul_le_mul hβ_pow_le hexp_inv (Real.exp_pos _).le (Real.rpow_nonneg hβ_pos.le _)
    _ = ((((D + 3).factorial : ℝ) / (δ / 4) ^ (D + 3)) / β) := by
        rw [Real.rpow_natCast, mul_pow, show β ^ (D + 3) = β ^ (D + 2) * β by rw [← pow_succ]]
        field_simp [hβ_pos.ne', (show (δ / 4) ^ (D + 3) ≠ 0 by positivity)]
    _ ≤ 1 := by rw [div_le_one hβ_pos]; linarith only [hβ_big]

private lemma continuous_frobNormSq_ml {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A) := by
  unfold frobNormSq frobInner
  have hct : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have htr : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))

private lemma measurable_shiftedMultiLayerExp_ml (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) :
    Measurable (fun cfg_unp : MultiLayerUnpinnedSite m L s → M.G =>
      shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp)) := by
  have htube_meas : MeasurableSet { blk : (Fin L × Fin L) → M.G | inObsTube M spec blk } := by
    have hmean_cont : Continuous (blockMatrixMean M spec) := by
      unfold blockMatrixMean
      exact continuous_finsetSum _ fun p _ =>
        continuous_const_smul_mat_ml (spec.b_wt p : ℂ) _ (M.ρ_continuous.comp (continuous_apply p))
    have hopen : IsOpen { blk : (Fin L × Fin L) → M.G | inObsTube M spec blk } := by
      have heq : { blk : (Fin L × Fin L) → M.G | inObsTube M spec blk } =
          ⋃ g : M.G, { blk | frobNormSq (blockMatrixMean M spec blk - M.ρ g) < spec.δ ^ 2 } := by
        ext blk; simp [inObsTube]
      rw [heq]
      exact isOpen_iUnion fun g =>
        isOpen_lt (continuous_frobNormSq_ml.comp (hmean_cont.sub continuous_const)) continuous_const
    exact hopen.measurableSet
  have hcd_meas : Measurable (fun p : M.G × M.G => M.chordDist p.1 p.2) := by
    unfold PCMGroupRep.chordDist
    exact (Real.continuous_sqrt.comp (continuous_frobNormSq_ml.comp
      ((M.ρ_continuous.comp continuous_fst).sub (M.ρ_continuous.comp continuous_snd)))).measurable
  have hext_meas : Measurable (extendPinnedGroup (M := M) (m := m) (L := L) (s := s)) := by
    refine Measurable.of_eval fun r => Measurable.of_eval fun x => ?_
    unfold extendPinnedGroup
    split_ifs with h
    · exact measurable_const
    · exact measurable_pi_apply (⟨⟨r, x⟩, h⟩ : MultiLayerUnpinnedSite m L s)
  have hmicro_m : Measurable (fun cfg : MultiLayerTorusConfig M m L s =>
      torusSqChordEnergy M (cfg (Fin.last s))) := by
    unfold torusSqChordEnergy torusEdgeChord
    refine Finset.measurable_sum _ fun x _ => ?_
    have hx : Measurable (fun cfg : MultiLayerTorusConfig M m L s => cfg (Fin.last s) x) :=
      (measurable_pi_apply x).comp (measurable_pi_apply (Fin.last s))
    have hxx : Measurable (fun cfg : MultiLayerTorusConfig M m L s => cfg (Fin.last s) (x + stepX _)) :=
      (measurable_pi_apply (x + stepX _)).comp (measurable_pi_apply (Fin.last s))
    have hxy : Measurable (fun cfg : MultiLayerTorusConfig M m L s => cfg (Fin.last s) (x + stepY _)) :=
      (measurable_pi_apply (x + stepY _)).comp (measurable_pi_apply (Fin.last s))
    exact ((hcd_meas.comp (hx.prodMk hxx)).pow_const 2).add ((hcd_meas.comp (hx.prodMk hxy)).pow_const 2)
  have hobs_m : ∀ r : Fin s, Measurable (fun cfg : MultiLayerTorusConfig M m L s =>
      oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (tags r) (cfg r.succ) (cfg r.castSucc)) := by
    intro r
    unfold oneLayerTrueObsAction
    refine Finset.measurable_sum _ fun Y _ => ?_
    have hblk_m : Measurable (fun cfg : MultiLayerTorusConfig M m L s =>
        readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ)) :=
      Measurable.of_eval fun p => (measurable_pi_apply _).comp (measurable_pi_apply r.succ)
    have htgt_m : Measurable (fun cfg : MultiLayerTorusConfig M m L s =>
        letI : DecidablePred (inObsTube M spec) := Classical.decPred _
        let blk := readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ)
        if inObsTube M spec blk then spec.proj (blockMatrixMean M spec blk) else blk (tags r Y)) :=
      Measurable.ite (hblk_m htube_meas) (hproj_meas.comp hblk_m)
        ((measurable_pi_apply (tags r Y)).comp hblk_m)
    have hV_m : Measurable (fun cfg : MultiLayerTorusConfig M m L s => cfg r.castSucc Y) :=
      (measurable_pi_apply Y).comp (measurable_pi_apply r.castSucc)
    exact (hcd_meas.comp (hV_m.prodMk htgt_m)).pow_const 2
  exact ((measurable_const.mul hmicro_m).sub
    (Finset.measurable_sum _ fun r _ => measurable_const.mul (hobs_m r))).comp hext_meas

private lemma continuous_multilayer_polys_ml (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {D : ℕ} (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    let X_of : (Fin D → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x : ℂ) • T a
    Continuous (fun z : Fin D → ℝ => -(M.cG / 24) * ∑ i : Fin D, z i ^ 2) ∧
    (∀ r : Fin s, Continuous (fun z : Fin D → ℝ => multiLayerObsLayerQuad M spec m s r (X_of z))) ∧
    Continuous (fun z : Fin D → ℝ => multiLayerQuarticPoly M spec m s (X_of z)) := by
  intro X_of
  have hX_cont : ∀ r x, Continuous (fun z : Fin D → ℝ => X_of z r x) := fun r x => by
    dsimp only [X_of]
    refine continuous_finsetSum _ fun a _ => ?_
    unfold extendPinnedScalar
    split_ifs with h
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp (continuous_apply _)).smul continuous_const
  have hJ2_cont : Continuous (fun z : Fin D → ℝ => -(M.cG / 24) * ∑ i : Fin D, z i ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
  have hQr_cont : ∀ r : Fin s, Continuous (fun z : Fin D → ℝ => multiLayerObsLayerQuad M spec m s r (X_of z)) := by
    intro r; unfold multiLayerObsLayerQuad
    refine continuous_finsetSum _ fun Y _ => continuous_frobNormSq_ml.comp ((hX_cont r.castSucc Y).sub
      (continuous_finsetSum _ fun p _ => continuous_const_smul_mat_ml _ _ (hX_cont r.succ _)))
  have hV4_cont : Continuous (fun z : Fin D → ℝ => multiLayerQuarticPoly M spec m s (X_of z)) := by
    unfold multiLayerQuarticPoly
    have htr_c : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    have hmicro_c : Continuous (fun z : Fin D → ℝ => -(1 / 12 : ℝ) *
        ∑ x : TorusSite (torusDim m L (Fin.last s).val),
          ((frobNormSq (matAd (X_of z (Fin.last s) x) (X_of z (Fin.last s) (x + stepX _))) +
            (((X_of z (Fin.last s) (x + stepX _) - X_of z (Fin.last s) x) ^ 4).trace).re) +
           (frobNormSq (matAd (X_of z (Fin.last s) x) (X_of z (Fin.last s) (x + stepY _))) +
            (((X_of z (Fin.last s) (x + stepY _) - X_of z (Fin.last s) x) ^ 4).trace).re))) := by
      refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_)
      have hpair_c : ∀ st : TorusSite (torusDim m L (Fin.last s).val),
          Continuous (fun z : Fin D → ℝ =>
            frobNormSq (matAd (X_of z (Fin.last s) x) (X_of z (Fin.last s) (x + st))) +
            (((X_of z (Fin.last s) (x + st) - X_of z (Fin.last s) x) ^ 4).trace).re) := fun st => by
        have had_c : Continuous (fun z : Fin D → ℝ =>
            matAd (X_of z (Fin.last s) x) (X_of z (Fin.last s) (x + st))) := by
          unfold matAd
          exact ((hX_cont _ _).matrix_mul (hX_cont _ _)).sub ((hX_cont _ _).matrix_mul (hX_cont _ _))
        exact (continuous_frobNormSq_ml.comp had_c).add
          (Complex.continuous_re.comp (htr_c.comp (((hX_cont _ _).sub (hX_cont _ _)).pow 4)))
      exact (hpair_c (stepX _)).add (hpair_c (stepY _))
    have hobs_c : Continuous (fun z : Fin D → ℝ => ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
        obsChordQuarticPoly spec.b_wt (X_of z r.castSucc Y)
          (fun p => X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) := by
      refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun Y _ => ?_
      have hXb : ∀ p : Fin L × Fin L, Continuous (fun z : Fin D → ℝ =>
          X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) := fun p => hX_cont r.succ _
      have hXbar : Continuous (fun z : Fin D → ℝ => ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
          X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) :=
        continuous_finsetSum _ fun p _ => continuous_const_smul_mat_ml _ _ (hXb p)
      have hP3 : Continuous (fun z : Fin D → ℝ =>
          blockProjCubicRaw spec.b_wt (fun p => X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) := by
        unfold blockProjCubicRaw
        exact ((continuous_const_smul_mat_ml _ _ (continuous_finsetSum _ fun p _ =>
            continuous_const_smul_mat_ml _ _ ((hXb p).pow 3))).sub
          ((continuous_const_smul_mat_ml _ _ (continuous_finsetSum _ fun p _ =>
            continuous_const_smul_mat_ml _ _ ((hXb p).pow 2))).matrix_mul hXbar)).add
          (continuous_const_smul_mat_ml _ _ (hXbar.pow 3))
      have hfi_c : Continuous (fun p : Matrix (Fin M.repDim) (Fin M.repDim) ℂ × Matrix (Fin M.repDim) (Fin M.repDim) ℂ =>
          frobInner p.1 p.2) := by
        unfold frobInner
        have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
          continuous_pi fun i => continuous_pi fun j =>
            continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
        exact Complex.continuous_re.comp (htr_c.comp ((hct.comp continuous_fst).matrix_mul continuous_snd))
      have had_c : Continuous (fun z : Fin D → ℝ => matAd (X_of z r.castSucc Y)
          (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) := by
        unfold matAd
        exact ((hX_cont r.castSucc Y).matrix_mul hXbar).sub (hXbar.matrix_mul (hX_cont r.castSucc Y))
      unfold obsChordQuarticPoly
      change Continuous (fun z : Fin D → ℝ =>
        -2 * frobInner (X_of z r.castSucc Y - ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
              X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))
            (blockProjCubicRaw spec.b_wt (fun p => X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) -
          (1 / 12 : ℝ) * (frobNormSq (matAd (X_of z r.castSucc Y)
              (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) +
            (((X_of z r.castSucc Y - ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
              X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) ^ 4).trace).re))
      exact (continuous_const.mul (hfi_c.comp (((hX_cont r.castSucc Y).sub hXbar).prodMk hP3))).sub
        (continuous_const.mul ((continuous_frobNormSq_ml.comp had_c).add
          (Complex.continuous_re.comp (htr_c.comp (((hX_cont r.castSucc Y).sub hXbar).pow 4)))))
    exact hmicro_c.add hobs_c
  exact ⟨hJ2_cont, hQr_cont, hV4_cont⟩

private lemma multilayer_shiftedZ_pos_ml (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) (hβ_pos : 0 < β)
    (hβ_shift : ∀ r : Fin s, β / 2 ≤ β + B_seq (s - 1 - r.val)) :
    0 < multiLayerShiftedZ M spec m s B_seq tags β := by
  have hcd_le : ∀ u v : M.G, M.chordDist u v ^ 2 ≤ 4 * (M.repDim : ℝ) := by
    intro u v
    unfold PCMGroupRep.chordDist
    rw [Real.sq_sqrt (frobNormSq_nonneg_ml _)]
    have htr_u : frobNormSq (M.ρ u) = (M.repDim : ℝ) := by
      unfold frobNormSq frobInner; rw [M.ρ_unitary u, Matrix.trace_one, Fintype.card_fin]; simp
    have htr_v : frobNormSq (M.ρ v) = (M.repDim : ℝ) := by
      unfold frobNormSq frobInner; rw [M.ρ_unitary v, Matrix.trace_one, Fintype.card_fin]; simp
    have h2sq : frobNormSq (M.ρ u - M.ρ v) + frobNormSq (M.ρ u + M.ρ v) =
        2 * frobNormSq (M.ρ u) + 2 * frobNormSq (M.ρ v) := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.sub_mul, Matrix.add_mul,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Complex.sub_re, Complex.sub_re, Complex.sub_re,
        Complex.add_re, Complex.add_re, Complex.add_re]; ring
    linarith only [h2sq, htr_u, htr_v, frobNormSq_nonneg_ml (M.ρ u + M.ρ v)]
  let M_lo : ℝ := -(β / 2) * ((torusDim m L (Fin.last s).val : ℝ) ^ 2 * (8 * (M.repDim : ℝ))) -
    ∑ r : Fin s, ((β + |B_seq (s - 1 - r.val)|) / 2) * ((torusDim m L r.castSucc.val : ℝ) ^ 2 * (4 * (M.repDim : ℝ)))
  have hlow : ∀ cfg_unp : MultiLayerUnpinnedSite m L s → M.G,
      Real.exp M_lo ≤ Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp)) := by
    intro cfg_unp
    refine Real.exp_le_exp.mpr ?_
    unfold shiftedMultiLayerExp
    have h1 : torusSqChordEnergy M (extendPinnedGroup cfg_unp (Fin.last s)) ≤
        (torusDim m L (Fin.last s).val : ℝ) ^ 2 * (8 * (M.repDim : ℝ)) := by
      unfold torusSqChordEnergy torusEdgeChord
      calc ∑ x : TorusSite (torusDim m L (Fin.last s).val), _
          ≤ ∑ _x : TorusSite (torusDim m L (Fin.last s).val), (8 * (M.repDim : ℝ)) :=
            Finset.sum_le_sum fun x _ => by
              have hx := hcd_le (extendPinnedGroup cfg_unp (Fin.last s) x)
                (extendPinnedGroup cfg_unp (Fin.last s) (x + stepX (torusDim m L (Fin.last s).val)))
              have hy := hcd_le (extendPinnedGroup cfg_unp (Fin.last s) x)
                (extendPinnedGroup cfg_unp (Fin.last s) (x + stepY (torusDim m L (Fin.last s).val)))
              linarith only [hx, hy]
        _ = (torusDim m L (Fin.last s).val : ℝ) ^ 2 * (8 * (M.repDim : ℝ)) := by
            simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    have h2 : ∑ r : Fin s, ((β + B_seq (s - 1 - r.val)) / 2) *
          oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
            (tags r) (extendPinnedGroup cfg_unp r.succ) (extendPinnedGroup cfg_unp r.castSucc) ≤
        ∑ r : Fin s, ((β + |B_seq (s - 1 - r.val)|) / 2) *
          ((torusDim m L r.castSucc.val : ℝ) ^ 2 * (4 * (M.repDim : ℝ))) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hact_le : oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
          (tags r) (extendPinnedGroup cfg_unp r.succ) (extendPinnedGroup cfg_unp r.castSucc) ≤
          (torusDim m L r.castSucc.val : ℝ) ^ 2 * (4 * (M.repDim : ℝ)) := by
        unfold oneLayerTrueObsAction
        calc ∑ Y : TorusSite (torusDim m L r.castSucc.val), _
            ≤ ∑ _Y : TorusSite (torusDim m L r.castSucc.val), (4 * (M.repDim : ℝ)) :=
              Finset.sum_le_sum fun Y _ => hcd_le _ _
          _ = (torusDim m L r.castSucc.val : ℝ) ^ 2 * (4 * (M.repDim : ℝ)) := by
              simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
      have hact_nn : 0 ≤ oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
          (tags r) (extendPinnedGroup cfg_unp r.succ) (extendPinnedGroup cfg_unp r.castSucc) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hle_b : (β + B_seq (s - 1 - r.val)) / 2 ≤ (β + |B_seq (s - 1 - r.val)|) / 2 := by
        linarith only [le_abs_self (B_seq (s - 1 - r.val))]
      have hpos_b : 0 ≤ (β + |B_seq (s - 1 - r.val)|) / 2 := by linarith only [hβ_pos, abs_nonneg (B_seq (s - 1 - r.val))]
      calc ((β + B_seq (s - 1 - r.val)) / 2) * _
          ≤ ((β + |B_seq (s - 1 - r.val)|) / 2) * _ := mul_le_mul_of_nonneg_right hle_b hact_nn
        _ ≤ ((β + |B_seq (s - 1 - r.val)|) / 2) * ((torusDim m L r.castSucc.val : ℝ) ^ 2 * (4 * (M.repDim : ℝ))) :=
            mul_le_mul_of_nonneg_left hact_le hpos_b
    dsimp only [M_lo]; nlinarith only [h1, h2, hβ_pos]
  have hint_haar : Integrable (fun cfg_unp =>
      Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp)))
      (M.productHaar (MultiLayerUnpinnedSite m L s)) :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp
        (measurable_shiftedMultiLayerExp_ml M spec m s hproj_meas B_seq tags β)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun cfg => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hq := shiftedMultiLayerExp_le_quarter M spec m s B_seq β hβ_pos.le hβ_shift tags (extendPinnedGroup cfg)
        have hact_nn : 0 ≤ multiLayerTrueObsAction M spec m s tags (extendPinnedGroup cfg) :=
          add_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact Real.exp_le_one_iff.mpr (by nlinarith only [hq, hact_nn, hβ_pos]))
  have hle : Real.exp M_lo ≤ multiLayerShiftedZ M spec m s B_seq tags β := by
    unfold multiLayerShiftedZ
    calc Real.exp M_lo = ∫ _cfg : MultiLayerUnpinnedSite m L s → M.G, Real.exp M_lo
            ∂(M.productHaar (MultiLayerUnpinnedSite m L s)) := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint_haar hlow
  exact lt_of_lt_of_le (Real.exp_pos M_lo) hle

private lemma log_ge_two_of_ge_eight_ml {β : ℝ} (hβ8 : 8 ≤ β) : 2 ≤ Real.log β := by
  have he2 : Real.exp 2 ≤ 8 := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]; nlinarith only [he, Real.exp_pos 1]
  have h := Real.log_le_log (Real.exp_pos 2) (he2.trans hβ8); rwa [Real.log_exp] at h

private lemma exp_half_le_two_ml : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith only [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]

/-- Degree-4 homogeneity of `multiLayerQuarticPoly` and degree-2 homogeneity of
`multiLayerObsLayerQuad` under real scalar rescaling. -/
private lemma multilayer_poly_hom_ml
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ) (t : ℝ)
    (X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    multiLayerQuarticPoly M spec m s (fun r x => (t : ℂ) • X r x) =
      t ^ 4 * multiLayerQuarticPoly M spec m s X ∧
    ∀ r : Fin s, multiLayerObsLayerQuad M spec m s r (fun r' x => (t : ℂ) • X r' x) =
      t ^ 2 * multiLayerObsLayerQuad M spec m s r X := by
  have hf_smul : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      frobNormSq ((t : ℂ) • A) = t ^ 2 * frobNormSq A := fun A => by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have htr4_smul : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      ((((t : ℂ) • A) ^ 4).trace).re = t ^ 4 * ((A ^ 4).trace).re := fun A => by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul,
      show (t : ℂ) ^ 4 = ((t ^ 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have had_smul : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      matAd ((t : ℂ) • A) ((t : ℂ) • B) = ((t ^ 2 : ℝ) : ℂ) • matAd A B := fun A B => by
    unfold matAd
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp_rw [smul_smul, ← sq, ← Complex.ofReal_pow]
    rw [← smul_sub]
  have hf2_smul : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      frobNormSq (((t ^ 2 : ℝ) : ℂ) • A) = t ^ 4 * frobNormSq A := fun A => by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hP3_smul : ∀ (Xb : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      blockProjCubicRaw spec.b_wt (fun p => (t : ℂ) • Xb p) =
        ((t ^ 3 : ℝ) : ℂ) • blockProjCubicRaw spec.b_wt Xb := fun Xb => by
    unfold blockProjCubicRaw; dsimp only
    have h1 : ∑ p, (spec.b_wt p : ℂ) • ((t : ℂ) • Xb p) ^ 3 =
        ((t ^ 3 : ℝ) : ℂ) • ∑ p, (spec.b_wt p : ℂ) • Xb p ^ 3 := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_pow, smul_smul, smul_smul, show (t : ℂ) ^ 3 = ((t ^ 3 : ℝ) : ℂ) by push_cast; rfl, mul_comm]
    have h2 : ∑ p, (spec.b_wt p : ℂ) • ((t : ℂ) • Xb p) ^ 2 =
        ((t ^ 2 : ℝ) : ℂ) • ∑ p, (spec.b_wt p : ℂ) • Xb p ^ 2 := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [smul_pow, smul_smul, smul_smul, show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl, mul_comm]
    have h3 : ∑ p, (spec.b_wt p : ℂ) • ((t : ℂ) • Xb p) =
        (t : ℂ) • ∑ p, (spec.b_wt p : ℂ) • Xb p := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [smul_smul, smul_smul, mul_comm]
    rw [h1, h2, h3, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_pow]
    simp_rw [smul_smul, smul_add, smul_sub, Matrix.smul_mul, smul_smul]
    have hc1 : ((1 / 6 : ℝ) : ℂ) * ((t ^ 3 : ℝ) : ℂ) = ((t ^ 3 : ℝ) : ℂ) * ((1 / 6 : ℝ) : ℂ) := by ring
    have hc2 : ((1 / 2 : ℝ) : ℂ) * ((t : ℂ) * ((t ^ 2 : ℝ) : ℂ)) = ((t ^ 3 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hc3 : ((1 / 3 : ℝ) : ℂ) * (t : ℂ) ^ 3 = ((t ^ 3 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc1, hc2, hc3]
  have hfi_smul : ∀ (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      frobInner ((t : ℂ) • A) (((t ^ 3 : ℝ) : ℂ) • B) = t ^ 4 * frobInner A B := fun A B => by
    unfold frobInner
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im]; ring
  constructor
  · unfold multiLayerQuarticPoly
    simp_rw [← smul_sub, had_smul, hf2_smul, htr4_smul]
    have hobs_hom : ∀ (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)),
        obsChordQuarticPoly spec.b_wt ((t : ℂ) • X r.castSucc Y)
          (fun p => (t : ℂ) • X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) =
          t ^ 4 * obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
            (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) := by
      intro r Y; unfold obsChordQuarticPoly; dsimp only
      have hxb : ∑ p, (spec.b_wt p : ℂ) • ((t : ℂ) •
          X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) =
          (t : ℂ) • ∑ p, (spec.b_wt p : ℂ) •
            X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [smul_smul, smul_smul, mul_comm]
      rw [hxb, ← smul_sub, hP3_smul, hfi_smul, had_smul, hf2_smul, htr4_smul]; ring
    have hsum1 : ∑ x : TorusSite (torusDim m L (Fin.last s).val),
        (t ^ 4 * frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
         t ^ 4 * (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re +
         (t ^ 4 * frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
          t ^ 4 * (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re)) =
        t ^ 4 * ∑ x : TorusSite (torusDim m L (Fin.last s).val),
        (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
         (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re +
         (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
          (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    have hsum2 : ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
        obsChordQuarticPoly spec.b_wt ((t : ℂ) • X r.castSucc Y)
          (fun p => (t : ℂ) • X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
            ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val)))) =
        t ^ 4 * ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
            (fun p => X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
              ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val)))) := by
      unfold obsSubSiteNat at hobs_hom
      simp_rw [hobs_hom, ← Finset.mul_sum]
    rw [hsum1, hsum2]; ring
  · intro r; unfold multiLayerObsLayerQuad
    have hpt : ∀ Y, frobNormSq ((t : ℂ) • X r.castSucc Y - ∑ p, (spec.b_wt p : ℂ) •
        ((t : ℂ) • X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) =
        t ^ 2 * frobNormSq (X r.castSucc Y - ∑ p, (spec.b_wt p : ℂ) •
          X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) := fun Y => by
      have hxb : ∑ p, (spec.b_wt p : ℂ) • ((t : ℂ) •
          X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) =
          (t : ℂ) • ∑ p, (spec.b_wt p : ℂ) •
            X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [smul_smul, smul_smul, mul_comm]
      rw [hxb, ← smul_sub, hf_smul]
    simp_rw [hpt, ← Finset.mul_sum]

/-- Product-Haar chart pushforward onto `Metric.ball (0 : Fin D → ℝ) r₁` with Jacobian density
`J_prod`. -/
private lemma product_haar_chart_pushforward_ml
    (M : PCMGroupRep) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (eIdx : ι × Fin M.dim ≃ Fin D)
    {r₀ r₁ c₀ : ℝ} (hr₁_pos : 0 < r₁) (hr₁_le_r0 : r₁ ≤ r₀) (hc₀_pos : 0 < c₀)
    {W₀ : Set M.G} {ψ : M.G → Fin M.dim → ℝ}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hψ_meas : Measurable ψ)
    (hmap_haar : Measure.map ψ (M.haarProb.restrict W₀) =
      (volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₀)).withDensity
        (fun w => ENNReal.ofReal (c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det)))) :
    let W₁ : Set M.G := { g ∈ W₀ | ψ g ∈ Metric.ball (0 : Fin M.dim → ℝ) r₁ }
    let W_prod : Set (ι → M.G) := Set.univ.pi (fun _ => W₁)
    let Φ_chart : (ι → M.G) → (Fin D → ℝ) := fun cfg_unp i => ψ (cfg_unp (eIdx.symm i).1) (eIdx.symm i).2
    let ρ₁ : (Fin M.dim → ℝ) → ℝ := fun w =>
      c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det)
    let J_prod : (Fin D → ℝ) → ℝ := fun y => ∏ p : ι, ρ₁ (fun a => y (eIdx (p, a)))
    Measure.map Φ_chart ((M.productHaar ι).restrict W_prod) =
      (volume.restrict (Metric.ball (0 : Fin D → ℝ) r₁)).withDensity
        (fun y => ENNReal.ofReal (J_prod y)) := by
  intro W₁ W_prod Φ_chart ρ₁ J_prod
  have hρ₁_meas : Measurable ρ₁ := measurable_const.mul (measurable_dexpBasisMat_ml T)
  have hJ_prod_meas : Measurable J_prod :=
    Finset.measurable_prod _ fun p _ =>
      hρ₁_meas.comp (Measurable.of_eval fun a => measurable_pi_apply (eIdx (p, a)))
  have hmap_W1 : Measure.map ψ (M.haarProb.restrict W₁) =
      (volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₁)).withDensity
        (fun w => ENNReal.ofReal (ρ₁ w)) := by
    have hW1_eq : W₁ = ψ ⁻¹' Metric.ball (0 : Fin M.dim → ℝ) r₁ ∩ W₀ := Set.inter_comm _ _
    rw [hW1_eq, ← Measure.restrict_restrict (hψ_meas Metric.isOpen_ball.measurableSet),
      ← Measure.restrict_map hψ_meas Metric.isOpen_ball.measurableSet, hmap_haar,
      restrict_withDensity Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
      Set.inter_eq_left.mpr (Metric.ball_subset_ball hr₁_le_r0)]
  have hprod_rest : (M.productHaar ι).restrict W_prod =
      Measure.pi (fun _ : ι => M.haarProb.restrict W₁) := by
    unfold PCMGroupRep.productHaar W_prod
    exact Measure.restrict_pi_pi (fun _ => M.haarProb) (fun _ => W₁)
  let ψ_pi : (ι → M.G) → (ι → Fin M.dim → ℝ) := fun cfg p => ψ (cfg p)
  let flat : (ι → Fin M.dim → ℝ) → (Fin D → ℝ) := fun W i => W (eIdx.symm i).1 (eIdx.symm i).2
  have hψ_pi_meas : Measurable ψ_pi := Measurable.of_eval fun p => hψ_meas.comp (measurable_pi_apply p)
  have hflat_meas : Measurable flat :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (eIdx.symm i).2).comp (measurable_pi_apply (eIdx.symm i).1)
  have hΦ_comp : Φ_chart = flat ∘ ψ_pi := rfl
  rw [hΦ_comp, ← Measure.map_map hflat_meas hψ_pi_meas, hprod_rest]
  have hmap_pi : Measure.map ψ_pi (Measure.pi fun _ : ι => M.haarProb.restrict W₁) =
      Measure.pi fun _ : ι => Measure.map ψ (M.haarProb.restrict W₁) := by
    refine (Measure.pi_eq fun s' hs' => ?_).symm
    rw [Measure.map_apply hψ_pi_meas (MeasurableSet.univ_pi hs')]
    have hpre : ψ_pi ⁻¹' Set.univ.pi s' = Set.univ.pi (fun p => ψ ⁻¹' s' p) := by
      ext cfg; simp [ψ_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun p _ => (Measure.map_apply hψ_meas (hs' p)).symm
  rw [hmap_pi]
  simp_rw [hmap_W1]
  have : SigmaFinite ((volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₁)).withDensity
      (fun w => ENNReal.ofReal (ρ₁ w))) := by
    rw [← hmap_W1]; exact (Measure.isFiniteMeasure_map _ _).toSigmaFinite
  rw [pi_withDensity_eq_ml (volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₁))
    (fun w => ENNReal.ofReal (ρ₁ w)) (ENNReal.continuous_ofReal.measurable.comp hρ₁_meas)]
  let eFlat : (ι → Fin M.dim → ℝ) ≃ᵐ (Fin D → ℝ) :=
    { toFun := flat
      invFun := fun y p a => y (eIdx (p, a))
      left_inv := fun W => by funext p a; simp [flat]
      right_inv := fun y => by funext i; simp [flat]
      measurable_toFun := hflat_meas
      measurable_invFun := Measurable.of_eval fun p => Measurable.of_eval fun a =>
        measurable_pi_apply (eIdx (p, a)) }
  have hvol_map : Measure.map eFlat
      (Measure.pi fun _ : ι =>
        (volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball (0 : Fin M.dim → ℝ) r₁)) =
      (volume : Measure (Fin D → ℝ)).restrict (Metric.ball (0 : Fin D → ℝ) r₁) := by
    rw [← Measure.restrict_pi_pi (fun _ => (volume : Measure (Fin M.dim → ℝ)))
      (fun _ => Metric.ball (0 : Fin M.dim → ℝ) r₁)]
    have hpre_ball : eFlat ⁻¹' Metric.ball (0 : Fin D → ℝ) r₁ =
        Set.univ.pi (fun _ => Metric.ball (0 : Fin M.dim → ℝ) r₁) := by
      ext W
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_univ_pi,
        pi_norm_lt_iff hr₁_pos, eFlat, flat]
      constructor
      · intro h p a; simpa using h (eIdx (p, a))
      · intro h i; exact h (eIdx.symm i).1 (eIdx.symm i).2
    rw [← hpre_ball, ← Measure.restrict_map eFlat.measurable Metric.isOpen_ball.measurableSet]
    congr 1
    exact map_flatten_volume_ml eIdx
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hflat_meas hS, withDensity_apply _ (hflat_meas hS),
    withDensity_apply _ hS, ← hvol_map,
    setLIntegral_map hS (f := fun y => ENNReal.ofReal (J_prod y))
      (ENNReal.continuous_ofReal.measurable.comp hJ_prod_meas) eFlat.measurable]
  have hpre_eq : flat ⁻¹' S = eFlat ⁻¹' S := rfl
  rw [hpre_eq]
  refine setLIntegral_congr_fun (eFlat.measurable hS) fun W _ => ?_
  dsimp only [J_prod, eFlat, flat]
  rw [ENNReal.ofReal_prod_of_nonneg (fun p _ => mul_nonneg hc₀_pos.le (le_max_left _ _))]
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 2; funext a; simp

/-- Gaussian integrability and `O(β^{-2})` outer-annulus tail bounds for any polynomially bounded
continuous function under `centeredGaussProb Q`. -/
private lemma centeredGaussProb_poly_integrable_and_tails_ml
    {D : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ) (hQ_herm : Q.IsHermitian)
    {c_min : ℝ} (hc_min_pos : 0 < c_min)
    (hQ_lo : ∀ z : Fin D → ℝ, c_min * ∑ i : Fin D, z i ^ 2 ≤ dotProduct z (Q *ᵥ z)) :
    let C_ann2 : ℝ := ∫ z : Fin D → ℝ,
      (1 + (∑ i : Fin D, z i ^ 2) ^ 2) * Real.exp (-((c_min / 2) / 2) * ∑ i : Fin D, z i ^ 2)
    (∀ (f : (Fin D → ℝ) → ℝ) (Cf : ℝ), 0 ≤ Cf → Continuous f →
      (∀ z, |f z| ≤ Cf * (1 + (∑ i : Fin D, z i ^ 2) ^ 2)) →
      Integrable f (centeredGaussProb Q)) ∧
    (∀ β : ℝ, max 8 (Real.exp (4 / (c_min / 2))) ≤ β →
      ((centeredGaussProb Q) {z : Fin D → ℝ | (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2}).toReal ≤
        (1 / gaussZ Q) * C_ann2 * β ^ (-(2 : ℝ))) ∧
    (∀ (f : (Fin D → ℝ) → ℝ) (Cf : ℝ), 0 ≤ Cf → Continuous f →
      (∀ z, |f z| ≤ Cf * (1 + (∑ i : Fin D, z i ^ 2) ^ 2)) →
      ∀ β : ℝ, max 8 (Real.exp (4 / (c_min / 2))) ≤ β →
        (∫ z in {z : Fin D → ℝ | (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2}, |f z| ∂(centeredGaussProb Q)) ≤
          (Cf / gaussZ Q) * C_ann2 * β ^ (-(2 : ℝ))) := by
  intro C_ann2
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ_herm c_min hc_min_pos hQ_lo).2.1
  have : IsProbabilityMeasure (centeredGaussProb Q) :=
    centeredGaussProb_isProb Q hQ_herm c_min hc_min_pos hQ_lo
  have hgd_c : Continuous (gaussDensity Q) := by
    unfold gaussDensity dotProduct Matrix.mulVec
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))))
  have hmeas_d : Measurable (fun z : Fin D → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) :=
    ENNReal.continuous_ofReal.measurable.comp (hgd_c.div_const _).measurable
  have hnn_gd : ∀ z : Fin D → ℝ, 0 ≤ gaussDensity Q z / gaussZ Q := fun z =>
    div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hgd_le : ∀ z : Fin D → ℝ, gaussDensity Q z ≤ Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2) :=
    fun z => by unfold gaussDensity; exact Real.exp_le_exp.mpr (by have h := hQ_lo z; linarith only [h])
  have hann2 := (gaussian_l2_annulus_poly_tail (D := D) (c := c_min / 2) (by positivity) 2).2
  have hint_poly : ∀ (f : (Fin D → ℝ) → ℝ) (Cf : ℝ), 0 ≤ Cf → Continuous f →
      (∀ z, |f z| ≤ Cf * (1 + (∑ i : Fin D, z i ^ 2) ^ 2)) →
      Integrable f (centeredGaussProb Q) := by
    intro f Cf hCf hf_c hf_bd
    rw [centeredGaussProb, integrable_withDensity_iff hmeas_d
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hnn_gd _)]
    have hdom := (gaussian_l2_poly_integrable (D := D) (half_pos hc_min_pos) 2).const_mul (Cf / gaussZ Q)
    refine hdom.mono' (hf_c.mul (hgd_c.div_const _)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn_gd z)]
    calc |f z| * (gaussDensity Q z / gaussZ Q)
        ≤ (Cf * (1 + (∑ i : Fin D, z i ^ 2) ^ 2)) * (Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2) / gaussZ Q) :=
          mul_le_mul (hf_bd z) (div_le_div_of_nonneg_right (hgd_le z) hZ_pos.le) (hnn_gd z) (by positivity)
      _ = Cf / gaussZ Q * ((1 + (∑ i : Fin D, z i ^ 2) ^ 2) * Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2)) := by
          ring
  refine ⟨hint_poly, ?_, ?_⟩
  · intro β hβ
    let S : Set (Fin D → ℝ) := {z : Fin D → ℝ | (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2}
    have hS_meas : MeasurableSet S :=
      (isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet
    have h1 : ((centeredGaussProb Q) S).toReal = ∫ _z in S, (1 : ℝ) ∂(centeredGaussProb Q) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
    rw [h1, centeredGaussProb, restrict_withDensity hS_meas,
      integral_withDensity_eq_integral_toReal_smul hmeas_d
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hnn_gd _), smul_eq_mul, mul_one]
    have hint_g : IntegrableOn (fun z => gaussDensity Q z / gaussZ Q) S volume := by
      have h := (integrable_const (1 : ℝ) (μ := centeredGaussProb Q)).integrableOn (s := S)
      rw [IntegrableOn, centeredGaussProb, restrict_withDensity hS_meas,
        integrable_withDensity_iff hmeas_d (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
      simp_rw [ENNReal.toReal_ofReal (hnn_gd _), one_mul] at h
      exact h
    have hint_r : IntegrableOn (fun z => (1 / gaussZ Q) *
        ((1 + (∑ i : Fin D, z i ^ 2) ^ 2) * Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2))) S volume :=
      ((gaussian_l2_poly_integrable (D := D) (half_pos hc_min_pos) 2).const_mul _).integrableOn
    calc ∫ z in S, gaussDensity Q z / gaussZ Q
        ≤ ∫ z in S, (1 / gaussZ Q) *
            ((1 + (∑ i : Fin D, z i ^ 2) ^ 2) * Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2)) :=
          setIntegral_mono_on hint_g hint_r hS_meas fun z _ => by
            rw [one_div, ← div_eq_inv_mul]
            refine div_le_div_of_nonneg_right ?_ hZ_pos.le
            have h1' : 1 ≤ 1 + (∑ i : Fin D, z i ^ 2) ^ 2 := by linarith only [sq_nonneg (∑ i : Fin D, z i ^ 2)]
            exact (hgd_le z).trans (le_mul_of_one_le_left (Real.exp_pos _).le h1')
      _ = (1 / gaussZ Q) * ∫ z in S,
            (1 + (∑ i : Fin D, z i ^ 2) ^ 2) * Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2) :=
          integral_const_mul _ _
      _ ≤ (1 / gaussZ Q) * (C_ann2 * β ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hann2 β hβ) (div_nonneg zero_le_one hZ_pos.le)
      _ = (1 / gaussZ Q) * C_ann2 * β ^ (-(2 : ℝ)) := by ring
  · intro f Cf hCf hf_c hf_bd β hβ
    let S : Set (Fin D → ℝ) := {z : Fin D → ℝ | (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2}
    have hS_meas : MeasurableSet S :=
      (isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet
    rw [centeredGaussProb, restrict_withDensity hS_meas,
      integral_withDensity_eq_integral_toReal_smul hmeas_d
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hnn_gd _), smul_eq_mul]
    have hint_l : IntegrableOn (fun z => gaussDensity Q z / gaussZ Q * |f z|) S volume := by
      have h := (hint_poly f Cf hCf hf_c hf_bd).abs.integrableOn (s := S)
      rw [IntegrableOn, centeredGaussProb, restrict_withDensity hS_meas,
        integrable_withDensity_iff hmeas_d (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
      simp_rw [ENNReal.toReal_ofReal (hnn_gd _)] at h
      exact h.congr (Filter.Eventually.of_forall fun z => mul_comm _ _)
    have hint_r : IntegrableOn (fun z => (Cf / gaussZ Q) *
        ((1 + (∑ i : Fin D, z i ^ 2) ^ 2) * Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2))) S volume :=
      ((gaussian_l2_poly_integrable (D := D) (half_pos hc_min_pos) 2).const_mul _).integrableOn
    calc ∫ z in S, gaussDensity Q z / gaussZ Q * |f z|
        ≤ ∫ z in S, (Cf / gaussZ Q) *
            ((1 + (∑ i : Fin D, z i ^ 2) ^ 2) * Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2)) :=
          setIntegral_mono_on hint_l hint_r hS_meas fun z _ => by
            calc gaussDensity Q z / gaussZ Q * |f z|
                ≤ Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2) / gaussZ Q *
                    (Cf * (1 + (∑ i : Fin D, z i ^ 2) ^ 2)) :=
                  mul_le_mul (div_le_div_of_nonneg_right (hgd_le z) hZ_pos.le) (hf_bd z) (abs_nonneg _)
                    (div_nonneg (Real.exp_pos _).le hZ_pos.le)
              _ = (Cf / gaussZ Q) * ((1 + (∑ i : Fin D, z i ^ 2) ^ 2) *
                    Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2)) := by ring
      _ = (Cf / gaussZ Q) * ∫ z in S,
            (1 + (∑ i : Fin D, z i ^ 2) ^ 2) * Real.exp (-(c_min / 2) * ∑ i : Fin D, z i ^ 2) :=
          integral_const_mul _ _
      _ ≤ (Cf / gaussZ Q) * (C_ann2 * β ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hann2 β hβ) (div_nonneg hCf hZ_pos.le)
      _ = (Cf / gaussZ Q) * C_ann2 * β ^ (-(2 : ℝ)) := by ring

/-- Pointwise positivity and fourth-order log-Taylor bound for the product Haar Jacobian `J_prod`. -/
private lemma multilayer_jacobian_log_taylor_ml
    (M : PCMGroupRep) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (eIdx : ι × Fin M.dim ≃ Fin D)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hfrob_Xcoord : ∀ w : Fin M.dim → ℝ,
      frobNormSq (∑ a : Fin M.dim, (w a : ℂ) • T a) = ∑ a : Fin M.dim, (w a) ^ 2)
    {c₀ r₀ CJ : ℝ} (hc₀_pos : 0 < c₀) (hr₀_pos : 0 < r₀) (hCJ_nn : 0 ≤ CJ)
    (hdet_pos : ∀ w ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
      0 < (dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det)
    (hJ4 : ∀ X ∈ Submodule.span ℝ (Set.range T), frobNormSq X ≤ 1 ^ 2 →
      |(dexpBasisMat T X 1).det - (1 - (M.cG / 24) * frobNormSq X)| ≤ CJ * frobNormSq X ^ 2)
    {t β R : ℝ} (ht_sq : t ^ 2 = β⁻¹) (hR_nn : 0 ≤ R) (hR_lt_r0 : R < r₀) (hR_le1 : R ≤ 1)
    (hR_J : R ^ 2 ≤ 1 / (4 * (M.cG / 24 + CJ + 1)))
    (z : Fin D → ℝ) (hy_l2 : ∑ i : Fin D, (t • z) i ^ 2 ≤ R ^ 2) :
    let ρ₁ : (Fin M.dim → ℝ) → ℝ := fun w =>
      c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det)
    let J_prod : (Fin D → ℝ) → ℝ := fun y => ∏ p : ι, ρ₁ (fun a => y (eIdx (p, a)))
    let J₂ : (Fin D → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin D, z i ^ 2
    0 < J_prod (t • z) ∧
    |Real.log (J_prod (t • z) / J_prod 0) - β⁻¹ * J₂ z| ≤
      ((Fintype.card ι : ℝ) * (CJ + 2 * (M.cG / 24 + CJ) ^ 2 + 1)) * R ^ 4 := by
  intro ρ₁ J_prod J₂
  let y : Fin D → ℝ := t • z
  have hwp_all : ∀ p : ι, (fun a : Fin M.dim => y (eIdx (p, a))) ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀ := by
    intro p; rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₀_pos]
    intro a; rw [Real.norm_eq_abs]
    have ha2 : y (eIdx (p, a)) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (eIdx (p, a)))).trans hy_l2
    have ha : |y (eIdx (p, a))| ≤ R := by
      have := Real.sqrt_le_sqrt ha2; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR_nn] at this
    linarith only [ha, hR_lt_r0]
  have hJ_pos_y : 0 < J_prod y := by
    dsimp only [J_prod, ρ₁]
    refine Finset.prod_pos fun p _ => mul_pos hc₀_pos ?_
    have hd := hdet_pos _ (hwp_all p)
    rwa [max_eq_right hd.le]
  refine ⟨hJ_pos_y, ?_⟩
  have hJ_prod_0 : J_prod 0 = c₀ ^ Fintype.card ι := by
    dsimp only [J_prod, ρ₁]
    have hpt : ∀ p : ι,
        c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (((0 : Fin D → ℝ) (eIdx (p, a)) : ℝ) : ℂ) • T a) 1).det) = c₀ := by
      intro p
      have h0 : (∑ a : Fin M.dim, (((0 : Fin D → ℝ) (eIdx (p, a)) : ℝ) : ℂ) • T a) = 0 := by simp
      rw [h0, dexpBasisMat_zero_det T, max_eq_right zero_le_one, mul_one]
    simp_rw [hpt, Finset.prod_const, Finset.card_univ]
  have hprod_div : J_prod y / J_prod 0 =
      ∏ p : ι, (dexpBasisMat T (∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a) 1).det := by
    rw [hJ_prod_0]; dsimp only [J_prod, ρ₁]
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [max_eq_right (hdet_pos _ (hwp_all p)).le, mul_div_cancel_left₀ _ hc₀_pos.ne']
  rw [show t • z = y from rfl, hprod_div, Real.log_prod (fun p _ => (hdet_pos _ (hwp_all p)).ne')]
  have hJ2_sum : β⁻¹ * J₂ z = ∑ p : ι,
      (-(M.cG / 24) * frobNormSq (∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a)) := by
    dsimp only [J₂, y]
    simp_rw [hfrob_Xcoord, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hsum : ∑ i : Fin D, z i ^ 2 = ∑ p : ι, ∑ a : Fin M.dim, z (eIdx (p, a)) ^ 2 := by
      rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
    rw [hsum, ht_sq]; ring
  rw [hJ2_sum, ← Finset.sum_sub_distrib]
  calc |∑ p : ι, (Real.log (dexpBasisMat T (∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a) 1).det -
          -(M.cG / 24) * frobNormSq (∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a))|
      ≤ ∑ p : ι, |Real.log (dexpBasisMat T (∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a) 1).det -
          -(M.cG / 24) * frobNormSq (∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : ι, ((CJ + 2 * (M.cG / 24 + CJ) ^ 2 + 1) * R ^ 4) := by
        refine Finset.sum_le_sum fun p _ => ?_
        let Xp := ∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a
        have hXp_span : Xp ∈ Submodule.span ℝ (Set.range T) :=
          Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
        have hXp_frob : frobNormSq Xp ≤ R ^ 2 := by
          dsimp only [Xp]; rw [hfrob_Xcoord]
          calc ∑ a, y (eIdx (p, a)) ^ 2 ≤ ∑ i : Fin D, y i ^ 2 := by
                rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
                exact Finset.single_le_sum (f := fun q : ι => ∑ a : Fin M.dim, y (eIdx (q, a)) ^ 2)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
            _ ≤ R ^ 2 := hy_l2
        have hXp_nn : 0 ≤ frobNormSq Xp := by rw [hfrob_Xcoord]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hJ_err := hJ4 Xp hXp_span (hXp_frob.trans (pow_le_pow_left₀ hR_nn hR_le1 2))
        let u : ℝ := (dexpBasisMat T Xp 1).det - 1
        have hu_bd : |u| ≤ (M.cG / 24 + CJ) * R ^ 2 := by
          have hrew : u = ((dexpBasisMat T Xp 1).det - (1 - (M.cG / 24) * frobNormSq Xp)) +
              (-((M.cG / 24) * frobNormSq Xp)) := by dsimp only [u]; ring
          rw [hrew]
          have ht := abs_add_le ((dexpBasisMat T Xp 1).det - (1 - (M.cG / 24) * frobNormSq Xp))
            (-((M.cG / 24) * frobNormSq Xp))
          have hcG_pos : 0 < M.cG / 24 := by have := M.cG_pos; positivity
          rw [abs_neg, abs_mul, abs_of_pos hcG_pos, abs_of_nonneg hXp_nn] at ht
          have hsq : frobNormSq Xp ^ 2 ≤ R ^ 4 :=
            (pow_le_pow_left₀ hXp_nn hXp_frob 2).trans_eq (by ring)
          have hR2_le1 : R ^ 2 ≤ 1 := by nlinarith only [hR_nn, hR_le1]
          have hR42 : R ^ 4 ≤ R ^ 2 := by nlinarith only [hR2_le1, sq_nonneg R]
          nlinarith only [ht, hJ_err, hXp_frob, hsq, hR42, hCJ_nn, hcG_pos]
        have hu_half : |u| ≤ 1 / 2 := by
          have hcG := M.cG_pos
          have hmul : (M.cG / 24 + CJ + 1) * R ^ 2 ≤ 1 / 4 := by
            have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M.cG / 24 + CJ + 1))).mp hR_J
            linarith only [h]
          nlinarith only [hu_bd, hmul, sq_nonneg R]
        have hlog_u := log_one_add_approx hu_half
        have h1u : 1 + u = (dexpBasisMat T Xp 1).det := by dsimp only [u]; ring
        rw [h1u] at hlog_u
        have hu2_le : u ^ 2 ≤ (M.cG / 24 + CJ) ^ 2 * R ^ 4 := by
          have h := pow_le_pow_left₀ (abs_nonneg u) hu_bd 2
          simpa [sq_abs, mul_pow, show (R ^ 2) ^ 2 = R ^ 4 by ring] using h
        have htri := abs_add_le (Real.log (dexpBasisMat T Xp 1).det - u)
          (u - (-(M.cG / 24) * frobNormSq Xp))
        have hrew2 : (Real.log (dexpBasisMat T Xp 1).det - u) +
            (u - (-(M.cG / 24) * frobNormSq Xp)) =
            Real.log (dexpBasisMat T Xp 1).det - (-(M.cG / 24) * frobNormSq Xp) := by ring
        rw [hrew2] at htri
        have hu_diff : u - (-(M.cG / 24) * frobNormSq Xp) =
            (dexpBasisMat T Xp 1).det - (1 - (M.cG / 24) * frobNormSq Xp) := by dsimp only [u]; ring
        rw [hu_diff] at htri
        have hsq4 : frobNormSq Xp ^ 2 ≤ R ^ 4 :=
          (pow_le_pow_left₀ hXp_nn hXp_frob 2).trans_eq (by ring)
        nlinarith only [htri, hlog_u, hu2_le, hJ_err, hsq4, hCJ_nn, pow_nonneg hR_nn 4]
    _ = ((Fintype.card ι : ℝ) * (CJ + 2 * (M.cG / 24 + CJ) ^ 2 + 1)) * R ^ 4 := by
        simp [mul_assoc]

/-- Uniform upper bound `J_prod y ≤ (2 * c₀) ^ |ι|` on `Metric.ball 0 r₁`. -/
private lemma multilayer_jacobian_upper_bound_ml
    (M : PCMGroupRep) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (eIdx : ι × Fin M.dim ≃ Fin D)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hfrob_Xcoord : ∀ w : Fin M.dim → ℝ,
      frobNormSq (∑ a : Fin M.dim, (w a : ℂ) • T a) = ∑ a : Fin M.dim, (w a) ^ 2)
    {c₀ CJ r_l2 r₁ : ℝ} (hc₀_pos : 0 < c₀) (hCJ_nn : 0 ≤ CJ)
    (hr_l2_pos : 0 < r_l2) (hr_le1 : r_l2 ≤ 1)
    (hr_J : r_l2 ^ 2 ≤ 1 / (4 * (M.cG / 24 + CJ + 1)))
    (hball_l2 : ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₁, ∑ i : Fin D, y i ^ 2 ≤ r_l2 ^ 2)
    (hJ4 : ∀ X ∈ Submodule.span ℝ (Set.range T), frobNormSq X ≤ 1 ^ 2 →
      |(dexpBasisMat T X 1).det - (1 - (M.cG / 24) * frobNormSq X)| ≤ CJ * frobNormSq X ^ 2) :
    let ρ₁ : (Fin M.dim → ℝ) → ℝ := fun w =>
      c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det)
    let J_prod : (Fin D → ℝ) → ℝ := fun y => ∏ p : ι, ρ₁ (fun a => y (eIdx (p, a)))
    ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₁, J_prod y ≤ (2 * c₀) ^ Fintype.card ι := by
  intro ρ₁ J_prod y hy
  dsimp only [J_prod, ρ₁]
  have hl2 := hball_l2 y hy
  have hterm : ∀ p : ι,
      c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a) 1).det) ≤ 2 * c₀ := by
    intro p
    let Xp := ∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a
    have hXp_span : Xp ∈ Submodule.span ℝ (Set.range T) :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hXp_frob : frobNormSq Xp ≤ r_l2 ^ 2 := by
      dsimp only [Xp]; rw [hfrob_Xcoord]
      calc ∑ a : Fin M.dim, y (eIdx (p, a)) ^ 2
          ≤ ∑ i : Fin D, y i ^ 2 := by
            rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
            exact Finset.single_le_sum
              (f := fun q : ι => ∑ a : Fin M.dim, y (eIdx (q, a)) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
        _ ≤ r_l2 ^ 2 := hl2
    have hXp_le1 : frobNormSq Xp ≤ 1 ^ 2 := hXp_frob.trans (pow_le_pow_left₀ hr_l2_pos.le hr_le1 2)
    have hJ_err := hJ4 Xp hXp_span hXp_le1
    have hdet_le : (dexpBasisMat T Xp 1).det ≤ 2 := by
      have h1 := (abs_le.mp hJ_err).2
      have hf_nn : 0 ≤ frobNormSq Xp := frobNormSq_nonneg_ml Xp
      have hsq_le : frobNormSq Xp ^ 2 ≤ frobNormSq Xp := by nlinarith only [hf_nn, hXp_le1]
      have hCJ_le : CJ * frobNormSq Xp ^ 2 ≤ 1 := by
        have hcG := M.cG_pos
        have hmul : (M.cG / 24 + CJ + 1) * r_l2 ^ 2 ≤ 1 / 4 := by
          have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M.cG / 24 + CJ + 1))).mp hr_J
          linarith only [h]
        nlinarith only [hmul, hXp_frob, hsq_le, hf_nn, hCJ_nn, hcG, sq_nonneg r_l2]
      have hcG_nn : 0 ≤ M.cG / 24 := by have := M.cG_pos; positivity
      nlinarith only [h1, hCJ_le, hcG_nn, hf_nn]
    have hmax_le : max 0 ((dexpBasisMat T Xp 1).det) ≤ 2 := max_le (by norm_num) hdet_le
    nlinarith only [hmax_le, hc₀_pos]
  have hprod_le : ∀ (S : Finset ι),
      (∏ p ∈ S, c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (y (eIdx (p, a)) : ℂ) • T a) 1).det)) ≤
        (2 * c₀) ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hterm a) ih
        (Finset.prod_nonneg fun p _ => mul_nonneg hc₀_pos.le (le_max_left _ _))
        (by positivity)
  exact hprod_le Finset.univ

/-- Exact rescaled chart-integral identity for `F_phys β` under `centeredGaussProb Q`. -/
private lemma multilayer_chart_integral_identity_ml
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    {D : ℕ} (_eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (Q : Matrix (Fin D) (Fin D) ℝ) (hQ_herm : Q.IsHermitian)
    {c_min : ℝ} (hc_min_pos : 0 < c_min)
    (hQ_lo : ∀ z : Fin D → ℝ, c_min * ∑ i : Fin D, z i ^ 2 ≤ dotProduct z (Q *ᵥ z))
    (W_prod : Set (MultiLayerUnpinnedSite m L s → M.G)) (hW_prod_meas : MeasurableSet W_prod)
    (Φ_chart : (MultiLayerUnpinnedSite m L s → M.G) → (Fin D → ℝ))
    (exp_chart : (Fin D → ℝ) → (MultiLayerUnpinnedSite m L s → M.G))
    (hΦ_meas : Measurable Φ_chart) (hexp_ch_meas : Measurable exp_chart)
    (hchart_inv : ∀ cfg_unp ∈ W_prod, exp_chart (Φ_chart cfg_unp) = cfg_unp)
    {r₁ M_J : ℝ} (_hr₁_pos : 0 < r₁)
    (J_prod : (Fin D → ℝ) → ℝ) (hJ_prod_meas : Measurable J_prod)
    (hJ_prod_nn : ∀ y, 0 ≤ J_prod y) (hJ_prod_0_pos : 0 < J_prod 0)
    (hJ_bdd_all : ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₁, J_prod y ≤ M_J)
    (hmap_prod : Measure.map Φ_chart ((M.productHaar (MultiLayerUnpinnedSite m L s)).restrict W_prod) =
      (volume.restrict (Metric.ball (0 : Fin D → ℝ) r₁)).withDensity
        (fun y => ENNReal.ofReal (J_prod y)))
    {β : ℝ} (hβ_pos : 0 < β)
    (hβ_shift : ∀ r : Fin s, β / 2 ≤ β + B_seq (s - 1 - r.val))
    (hshifted_meas : Measurable (fun cfg_unp : MultiLayerUnpinnedSite m L s → M.G =>
      shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))) :
    let Z_ext : ℝ :=
      ∫ cfg_unp in W_prodᶜ,
        Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))
        ∂(M.productHaar (MultiLayerUnpinnedSite m L s))
    let F_chart : (Fin D → ℝ) → ℝ := fun z =>
      letI := Classical.propDecidable (z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁))
      if z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁) then
        (J_prod (β ^ (-(1 / 2 : ℝ)) • z) / J_prod 0) *
        Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags
          (extendPinnedGroup (exp_chart (β ^ (-(1 / 2 : ℝ)) • z))) +
          (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z))
      else 0
    let F_phys : (Fin D → ℝ) → ℝ := fun z =>
      F_chart z + (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext
    Integrable F_phys (centeredGaussProb Q) ∧
    ∫ z, F_phys z ∂(centeredGaussProb Q) =
      (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * multiLayerShiftedZ M spec m s B_seq tags β := by
  intro Z_ext F_chart F_phys
  classical
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ_herm c_min hc_min_pos hQ_lo).2.1
  have : IsProbabilityMeasure (centeredGaussProb Q) :=
    centeredGaussProb_isProb Q hQ_herm c_min hc_min_pos hQ_lo
  have hle1 : ∀ cfg_unp,
      Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp)) ≤ 1 := by
    intro cfg_unp
    rw [Real.exp_le_one_iff]
    have hq := shiftedMultiLayerExp_le_quarter M spec m s B_seq β hβ_pos.le hβ_shift tags
      (extendPinnedGroup cfg_unp)
    have hact_nn : 0 ≤ multiLayerTrueObsAction M spec m s tags (extendPinnedGroup cfg_unp) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith
  have hint_haar : Integrable (fun cfg_unp =>
      Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp)))
      (M.productHaar (MultiLayerUnpinnedSite m L s)) :=
    (integrable_const (1 : ℝ)).mono' (Real.continuous_exp.measurable.comp hshifted_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun cfg => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle1 cfg)
  have hsplit_Z : multiLayerShiftedZ M spec m s B_seq tags β =
      (∫ cfg_unp in W_prod, Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))
        ∂(M.productHaar (MultiLayerUnpinnedSite m L s))) + Z_ext := by
    unfold multiLayerShiftedZ Z_ext
    exact (integral_add_compl hW_prod_meas hint_haar).symm
  let g_y : (Fin D → ℝ) → ℝ := fun y =>
    Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart y)))
  have hgy_meas : Measurable g_y :=
    Real.continuous_exp.measurable.comp (hshifted_meas.comp hexp_ch_meas)
  have hW_eq_y : (∫ cfg_unp in W_prod,
      Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))
        ∂(M.productHaar (MultiLayerUnpinnedSite m L s))) =
      ∫ y in Metric.ball (0 : Fin D → ℝ) r₁, g_y y * J_prod y := by
    have hcongr : ∫ cfg_unp in W_prod,
        Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))
          ∂(M.productHaar (MultiLayerUnpinnedSite m L s)) =
        ∫ cfg_unp in W_prod, g_y (Φ_chart cfg_unp)
          ∂(M.productHaar (MultiLayerUnpinnedSite m L s)) :=
      setIntegral_congr_fun hW_prod_meas fun cfg hcfg => by
        dsimp only [g_y]; rw [hchart_inv cfg hcfg]
    rw [hcongr, ← integral_map hΦ_meas.aemeasurable hgy_meas.aestronglyMeasurable, hmap_prod]
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun y => ENNReal.ofReal (J_prod y))
      (ENNReal.continuous_ofReal.measurable.comp hJ_prod_meas)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ => ?_
    rw [ENNReal.toReal_ofReal (hJ_prod_nn y), smul_eq_mul, mul_comm]
  let t : ℝ := β ^ (-(1 / 2 : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hβ_pos _
  have ht_inv : t⁻¹ = Real.sqrt β := by
    dsimp only [t]
    rw [← Real.rpow_neg hβ_pos.le, neg_neg, Real.sqrt_eq_rpow]
  have hball_pre : (fun z : Fin D → ℝ => t • z) ⁻¹' Metric.ball (0 : Fin D → ℝ) r₁ =
      Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁) := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos]
    rw [← lt_div_iff₀' ht_pos, div_eq_inv_mul, ht_inv]
  have hscale : ∫ y in Metric.ball (0 : Fin D → ℝ) r₁, g_y y * J_prod y =
      β ^ (-(D : ℝ) / 2) *
        ∫ z in Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁), g_y (t • z) * J_prod (t • z) := by
    have hind_y : ∫ y in Metric.ball (0 : Fin D → ℝ) r₁, g_y y * J_prod y =
        ∫ y : Fin D → ℝ, (Metric.ball (0 : Fin D → ℝ) r₁).indicator (fun y => g_y y * J_prod y) y :=
      (integral_indicator Metric.isOpen_ball.measurableSet).symm
    rw [hind_y]
    have hsc := Measure.integral_comp_smul
      (μ := (volume : Measure (Fin D → ℝ)))
      (f := (Metric.ball (0 : Fin D → ℝ) r₁).indicator (fun y => g_y y * J_prod y)) t
    have hfr : Module.finrank ℝ (Fin D → ℝ) = D := Module.finrank_fin_fun ℝ
    rw [hfr, abs_of_pos (inv_pos.mpr (pow_pos ht_pos D)), smul_eq_mul] at hsc
    have hrew : ∫ z : Fin D → ℝ,
          (Metric.ball (0 : Fin D → ℝ) r₁).indicator (fun y => g_y y * J_prod y) (t • z) =
        ∫ z in Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁), g_y (t • z) * J_prod (t • z) := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      congr 1; funext z
      by_cases hz : z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁)
      · have htz : t • z ∈ Metric.ball (0 : Fin D → ℝ) r₁ := by rwa [← hball_pre] at hz
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem htz]
      · have htz : t • z ∉ Metric.ball (0 : Fin D → ℝ) r₁ := by rwa [← hball_pre] at hz
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem htz]
    rw [hrew] at hsc
    have htD : t ^ D = β ^ (-(D : ℝ) / 2) := by
      dsimp only [t]
      rw [← Real.rpow_natCast (β ^ (-(1 / 2 : ℝ))) D, ← Real.rpow_mul hβ_pos.le]
      congr 1; ring
    have hmul := congrArg (fun x => t ^ D * x) hsc
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero D ht_pos.ne'), one_mul, htD] at hmul
    exact hmul.symm
  have hgd_c : Continuous (gaussDensity Q) := by
    unfold gaussDensity dotProduct Matrix.mulVec
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))))
  have hmeas_d : Measurable (fun z : Fin D → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) :=
    ENNReal.continuous_ofReal.measurable.comp (hgd_c.div_const _).measurable
  have hnn_gd : ∀ z : Fin D → ℝ, 0 ≤ gaussDensity Q z / gaussZ Q := fun z =>
    div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hFc_prod_eq : ∀ z : Fin D → ℝ,
      F_chart z * (gaussDensity Q z / gaussZ Q) =
        (Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁)).indicator
          (fun z => (g_y (t • z) * J_prod (t • z)) / (J_prod 0 * gaussZ Q)) z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁)
    · have hFc_val : F_chart z = (J_prod (t • z) / J_prod 0) *
          Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags
            (extendPinnedGroup (exp_chart (t • z))) +
            (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z)) := by
        dsimp only [F_chart, t]; exact ite_eq_left_iff.mpr fun h => (h hz).elim
      rw [hFc_val, Set.indicator_of_mem hz]
      unfold gaussDensity; dsimp only [g_y]
      have hreg : (J_prod (t • z) / J_prod 0) *
            Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart (t • z))) +
              (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z)) *
            (Real.exp (-(1 / 2 : ℝ) * dotProduct z (Q *ᵥ z)) / gaussZ Q) =
          (Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart (t • z))) +
              (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z)) *
            Real.exp (-(1 / 2 : ℝ) * dotProduct z (Q *ᵥ z))) *
            J_prod (t • z) / (J_prod 0 * gaussZ Q) := by ring
      rw [hreg, ← Real.exp_add]
      have hcancel : shiftedMultiLayerExp M spec m s B_seq β tags
            (extendPinnedGroup (exp_chart (t • z))) +
          (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z) +
          -(1 / 2 : ℝ) * dotProduct z (Q *ᵥ z) =
          shiftedMultiLayerExp M spec m s B_seq β tags
            (extendPinnedGroup (exp_chart (t • z))) := by ring
      rw [hcancel]
    · have hFc_val : F_chart z = 0 := by
        dsimp only [F_chart]; exact ite_eq_right_iff.mpr fun h => (hz h).elim
      rw [hFc_val, zero_mul, Set.indicator_of_notMem hz]
  have hFc_int : Integrable F_chart (centeredGaussProb Q) := by
    rw [centeredGaussProb, integrable_withDensity_iff hmeas_d
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hnn_gd _), hFc_prod_eq]
    have hmeas_ind : Measurable ((Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁)).indicator
        (fun z => (g_y (t • z) * J_prod (t • z)) / (J_prod 0 * gaussZ Q))) :=
      (((hgy_meas.comp (measurable_const_smul t)).mul (hJ_prod_meas.comp (measurable_const_smul t))).div_const _).indicator
        Metric.isOpen_ball.measurableSet
    have hdom_ball : Integrable ((Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁)).indicator
        (fun _ => M_J / (J_prod 0 * gaussZ Q))) :=
      integrable_indicator_iff Metric.isOpen_ball.measurableSet |>.mpr
        (integrableOn_const (hs := measure_ball_lt_top.ne))
    refine hdom_ball.mono' hmeas_ind.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (hJ_prod_nn _)) (mul_pos hJ_prod_0_pos hZ_pos).le)]
      have htz : t • z ∈ Metric.ball (0 : Fin D → ℝ) r₁ := by rwa [← hball_pre] at hz
      refine div_le_div_of_nonneg_right ?_ (mul_pos hJ_prod_0_pos hZ_pos).le
      have hgy1 : g_y (t • z) ≤ 1 := hle1 (exp_chart (t • z))
      have hJle := hJ_bdd_all (t • z) htz
      nlinarith only [hgy1, hJle,
        Real.exp_pos (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart (t • z)))),
        hJ_prod_nn (t • z)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero]
  refine ⟨hFc_int.add (integrable_const _), ?_⟩
  rw [integral_add hFc_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hFc_val : ∫ z, F_chart z ∂(centeredGaussProb Q) =
      (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) *
        ∫ cfg_unp in W_prod,
          Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))
          ∂(M.productHaar (MultiLayerUnpinnedSite m L s)) := by
    rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeas_d
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hnn_gd _), smul_eq_mul,
      mul_comm (gaussDensity Q _ / gaussZ Q), hFc_prod_eq]
    rw [integral_indicator Metric.isOpen_ball.measurableSet, integral_div, hW_eq_y, hscale]
    have hpow_inv : β ^ ((D : ℝ) / 2) * β ^ (-(D : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hβ_pos, show (D : ℝ) / 2 + -(D : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc (∫ z in Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁), g_y (t • z) * J_prod (t • z)) / (J_prod 0 * gaussZ Q)
        = (β ^ ((D : ℝ) / 2) * β ^ (-(D : ℝ) / 2)) *
            ((∫ z in Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁), g_y (t • z) * J_prod (t • z)) / (J_prod 0 * gaussZ Q)) := by
            rw [hpow_inv, one_mul]
      _ = (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) *
            (β ^ (-(D : ℝ) / 2) * ∫ z in Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁), g_y (t • z) * J_prod (t • z)) := by
            ring
  rw [hFc_val, hsplit_Z]; ring

/-- Outer-annulus tail bound for `F_chart` on `{z | (Real.log β)^2 < ∑ z_i^2}` under `centeredGaussProb Q`. -/
private lemma multilayer_chart_annulus_tail_ml
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ) (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    {D : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ) (hQ_herm : Q.IsHermitian)
    {c_min r₁ M_J : ℝ} (hc_min_pos : 0 < c_min) (_hr₁_pos : 0 < r₁) (hM_J_nn : 0 ≤ M_J)
    (hQ_lo : ∀ z : Fin D → ℝ, c_min * ∑ i : Fin D, z i ^ 2 ≤ dotProduct z (Q *ᵥ z))
    (exp_chart : (Fin D → ℝ) → (MultiLayerUnpinnedSite m L s → M.G))
    (J_prod : (Fin D → ℝ) → ℝ) (hJ_prod_0_pos : 0 < J_prod 0)
    (hJ_bdd_all : ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₁, J_prod y ≤ M_J)
    (hact_lower_ball : ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₁,
      (c_min / 2) * (∑ i : Fin D, y i ^ 2) ≤
        multiLayerTrueObsAction M spec m s tags (extendPinnedGroup (exp_chart y)))
    {β : ℝ} (hβ_ann0 : max 8 (Real.exp (4 / (c_min / 8))) ≤ β)
    (hβ_shift : ∀ r : Fin s, β / 2 ≤ β + B_seq (s - 1 - r.val))
    (F_chart_β : (Fin D → ℝ) → ℝ)
    (hF_def : F_chart_β = fun z =>
      letI := Classical.propDecidable (z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁))
      if z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁) then
        (J_prod (β ^ (-(1 / 2 : ℝ)) • z) / J_prod 0) *
        Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags
          (extendPinnedGroup (exp_chart (β ^ (-(1 / 2 : ℝ)) • z))) +
          (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z))
      else 0)
    (hFc_int : Integrable F_chart_β (centeredGaussProb Q)) :
    let C_ann0 : ℝ := ∫ z : Fin D → ℝ,
      (1 + (∑ i : Fin D, z i ^ 2) ^ 0) * Real.exp (-((c_min / 8) / 2) * ∑ i : Fin D, z i ^ 2)
    (∫ z in {z : Fin D → ℝ | (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2},
        F_chart_β z ∂(centeredGaussProb Q)) ≤
      (M_J / (J_prod 0 * gaussZ Q)) * C_ann0 * β ^ (-(2 : ℝ)) := by
  intro C_ann0
  classical
  have hβ8 : 8 ≤ β := le_trans (le_max_left _ _) hβ_ann0
  have hβ_pos : 0 < β := by linarith only [hβ8]
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ_herm c_min hc_min_pos hQ_lo).2.1
  let t : ℝ := β ^ (-(1 / 2 : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hβ_pos _
  have ht_sq : t ^ 2 = β⁻¹ := by
    dsimp only [t]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ_pos.le]
    norm_num; exact Real.rpow_neg_one β
  let S : Set (Fin D → ℝ) := {z : Fin D → ℝ | (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet
  have hgd_c : Continuous (gaussDensity Q) := by
    unfold gaussDensity dotProduct Matrix.mulVec
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))))
  have hmeas_d : Measurable (fun z : Fin D → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) :=
    ENNReal.continuous_ofReal.measurable.comp (hgd_c.div_const _).measurable
  have hnn_gd2 : ∀ z : Fin D → ℝ, 0 ≤ gaussDensity Q z / gaussZ Q :=
    fun z => div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hFc_tail_pt : ∀ z : Fin D → ℝ,
      F_chart_β z * (gaussDensity Q z / gaussZ Q) ≤
        (M_J / (J_prod 0 * gaussZ Q)) *
          ((1 + (∑ i : Fin D, z i ^ 2) ^ 0) * Real.exp (-(c_min / 8) * ∑ i : Fin D, z i ^ 2)) := by
    intro z
    rw [hF_def]; dsimp only [gaussDensity]
    split_ifs with hz
    · have htz : t • z ∈ Metric.ball (0 : Fin D → ℝ) r₁ := by
        rw [Metric.mem_ball, dist_zero_right] at hz ⊢
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have ht_inv : t⁻¹ = Real.sqrt β := by
          dsimp only [t]; rw [← Real.rpow_neg hβ_pos.le, neg_neg, Real.sqrt_eq_rpow]
        have h := mul_lt_mul_of_pos_left hz ht_pos
        rwa [← mul_assoc, ← ht_inv, mul_inv_cancel₀ ht_pos.ne', one_mul] at h
      have hcancel : shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart (t • z))) +
          (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z) + -(1 / 2 : ℝ) * dotProduct z (Q *ᵥ z) =
          shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart (t • z))) := by ring
      have hrew : (J_prod (t • z) / J_prod 0) *
            Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart (t • z))) +
              (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z)) *
            (Real.exp (-(1 / 2 : ℝ) * dotProduct z (Q *ᵥ z)) / gaussZ Q) =
          (J_prod (t • z) / (J_prod 0 * gaussZ Q)) *
            Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart (t • z)))) := by
        rw [← mul_div_assoc, mul_assoc, ← Real.exp_add, hcancel]; ring
      change (J_prod (t • z) / J_prod 0) * _ * _ ≤ _
      rw [hrew]
      have hJle := hJ_bdd_all (t • z) htz
      have hexp_le : Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart (t • z)))) ≤
          Real.exp (-(c_min / 8) * ∑ i : Fin D, z i ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hq := shiftedMultiLayerExp_le_quarter M spec m s B_seq β hβ_pos.le hβ_shift tags
          (extendPinnedGroup (exp_chart (t • z)))
        have hlo := hact_lower_ball (t • z) htz
        have htz_l2 : ∑ i : Fin D, (t • z) i ^ 2 = β⁻¹ * ∑ i : Fin D, z i ^ 2 := by
          simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ht_sq]
        rw [htz_l2] at hlo
        have hmul : -(β / 4) * ((c_min / 2) * (β⁻¹ * ∑ i : Fin D, z i ^ 2)) =
            -(c_min / 8) * ∑ i : Fin D, z i ^ 2 := by field_simp [hβ_pos.ne']; ring
        nlinarith only [hq, hlo, hmul, hβ_pos]
      have h1pow : (1 : ℝ) + (∑ i : Fin D, z i ^ 2) ^ 0 = 2 := by norm_num
      rw [h1pow]
      have hJdiv : J_prod (t • z) / (J_prod 0 * gaussZ Q) ≤ M_J / (J_prod 0 * gaussZ Q) :=
        div_le_div_of_nonneg_right hJle (mul_pos hJ_prod_0_pos hZ_pos).le
      have h2e : Real.exp (-(c_min / 8) * ∑ i : Fin D, z i ^ 2) ≤
          2 * Real.exp (-(c_min / 8) * ∑ i : Fin D, z i ^ 2) := by
        linarith only [Real.exp_pos (-(c_min / 8) * ∑ i : Fin D, z i ^ 2)]
      exact mul_le_mul hJdiv (hexp_le.trans h2e) (Real.exp_pos _).le (by positivity)
    · rw [zero_mul]; positivity
  rw [centeredGaussProb, restrict_withDensity hS_meas,
    integral_withDensity_eq_integral_toReal_smul hmeas_d
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hnn_gd2 _), smul_eq_mul,
    mul_comm (gaussDensity Q _ / gaussZ Q)]
  have hint_lhs : IntegrableOn (fun z => F_chart_β z * (gaussDensity Q z / gaussZ Q)) S volume := by
    have h := hFc_int.integrableOn (s := S)
    rw [IntegrableOn, centeredGaussProb, restrict_withDensity hS_meas,
      integrable_withDensity_iff hmeas_d (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    simp_rw [ENNReal.toReal_ofReal (hnn_gd2 _)] at h
    exact h
  have hint_rhs : IntegrableOn (fun z => (M_J / (J_prod 0 * gaussZ Q)) *
      ((1 + (∑ i : Fin D, z i ^ 2) ^ 0) * Real.exp (-(c_min / 8) * ∑ i : Fin D, z i ^ 2))) S volume :=
    ((gaussian_l2_poly_integrable (D := D) (by positivity : 0 < c_min / 8) 0).const_mul _).integrableOn
  have hann0 := (gaussian_l2_annulus_poly_tail (D := D) (c := c_min / 8) (by positivity) 0).2
  calc ∫ z in S, F_chart_β z * (gaussDensity Q z / gaussZ Q)
      ≤ ∫ z in S, (M_J / (J_prod 0 * gaussZ Q)) *
          ((1 + (∑ i : Fin D, z i ^ 2) ^ 0) * Real.exp (-(c_min / 8) * ∑ i : Fin D, z i ^ 2)) :=
        setIntegral_mono_on hint_lhs hint_rhs hS_meas fun z _ => hFc_tail_pt z
    _ = (M_J / (J_prod 0 * gaussZ Q)) *
          ∫ z in S, (1 + (∑ i : Fin D, z i ^ 2) ^ 0) * Real.exp (-(c_min / 8) * ∑ i : Fin D, z i ^ 2) :=
        integral_const_mul _ _
    _ ≤ (M_J / (J_prod 0 * gaussZ Q)) * (C_ann0 * β ^ (-(2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hann0 β hβ_ann0)
          (div_nonneg hM_J_nn (mul_pos hJ_prod_0_pos hZ_pos).le)
    _ = (M_J / (J_prod 0 * gaussZ Q)) * C_ann0 * β ^ (-(2 : ℝ)) := by ring

/-- Quadratic upper bound `⟨z, Q z⟩ ≤ (∑_{i,j} |Q_{i,j}| + 1) * ∑_i z_i²`. -/
private lemma quadForm_upper_bound_ml {D : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ) (z : Fin D → ℝ) :
    dotProduct z (Q *ᵥ z) ≤ (∑ i : Fin D, ∑ j : Fin D, |Q i j| + 1) * (∑ i : Fin D, z i ^ 2) := by
  have h1 : |dotProduct z (Q *ᵥ z)| ≤ (∑ i : Fin D, ∑ j : Fin D, |Q i j|) * (∑ i : Fin D, z i ^ 2) := by
    unfold dotProduct Matrix.mulVec
    calc |∑ i, z i * ∑ j, Q i j * z j|
        ≤ ∑ i, |z i * ∑ j, Q i j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |Q i j| * (|z i| * |z j|) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            calc |z i| * |∑ j, Q i j * z j|
                ≤ |z i| * ∑ j, |Q i j * z j| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
              _ = ∑ j, |Q i j| * (|z i| * |z j|) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [abs_mul]; ring
      _ ≤ ∑ i, ∑ j, |Q i j| * ((z i ^ 2 + z j ^ 2) / 2) := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
              have := sq_nonneg (|z i| - |z j|); nlinarith [sq_abs (z i), sq_abs (z j)]) (abs_nonneg _)
      _ ≤ ∑ i, ∑ j, |Q i j| * (∑ k : Fin D, z k ^ 2) := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
              have hi : z i ^ 2 ≤ ∑ k : Fin D, z k ^ 2 :=
                Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
              have hj : z j ^ 2 ≤ ∑ k : Fin D, z k ^ 2 :=
                Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
              linarith) (abs_nonneg _)
      _ = (∑ i, ∑ j, |Q i j|) * (∑ k : Fin D, z k ^ 2) := by simp_rw [← Finset.sum_mul]
  have hnn : 0 ≤ ∑ k : Fin D, z k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [(abs_le.mp h1).2, hnn]

/-- Lower quadratic bound `(c_min / 2) ∑ y_i^2 ≤ multiLayerTrueObsAction` on `Metric.ball 0 r₁`. -/
private lemma multilayer_action_lower_ball_ml
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {D : ℕ} (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    {c_min r₁ r_l2 R₀_tay C_q4 C_tot : ℝ}
    (hc_min_pos : 0 < c_min) (hr_l2_pos : 0 < r_l2) (hCtot_nn : 0 ≤ C_tot) (hCq4_nn : 0 ≤ C_q4)
    (hr_le_tay : r_l2 ≤ R₀_tay) (hr_le1 : r_l2 ≤ 1)
    (hr_quad : r_l2 ≤ Real.sqrt (c_min / (2 * (C_q4 + C_tot + 1))))
    (hQ_lo : ∀ z : Fin D → ℝ, c_min * ∑ i : Fin D, z i ^ 2 ≤
      dotProduct z (multiLayerFullMatrix spec m s eIdx *ᵥ z))
    (hball_l2 : ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₁, ∑ i : Fin D, y i ^ 2 ≤ r_l2 ^ 2)
    (exp_chart : (Fin D → ℝ) → (MultiLayerUnpinnedSite m L s → M.G))
    (X_of : (Fin D → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hX_def : X_of = fun z r x =>
      ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x : ℂ) • T a)
    (hX_span : ∀ z r x, X_of z r x ∈ Submodule.span ℝ (Set.range T))
    (hX_skew : ∀ z r x, (X_of z r x)ᴴ = -(X_of z r x))
    (hX_frob_le_l2 : ∀ y r x, frobNormSq (X_of y r x) ≤ ∑ i : Fin D, y i ^ 2)
    (hchart_exp : ∀ y r x, M.ρ (extendPinnedGroup (exp_chart y) r x) = NormedSpace.exp (X_of y r x))
    (htay4 : ∀ R : ℝ, 0 ≤ R → R ≤ R₀_tay →
      ∀ (X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (cfg : MultiLayerTorusConfig M m L s)
        (tags' : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L),
        (∀ r x, X r x ∈ Submodule.span ℝ (Set.range T)) →
        (∀ r x, frobNormSq (X r x) ≤ R ^ 2) →
        (∀ r x, M.ρ (cfg r x) = NormedSpace.exp (X r x)) →
        (∀ (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)),
          inObsTube M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ))) ∧
        |multiLayerTrueObsAction M spec m s tags' cfg -
          (multiLayerQuadForm M spec m s X + multiLayerQuarticPoly M spec m s X)| ≤ C_tot * R ^ 5)
    (hq4_bd : ∀ R : ℝ, 0 ≤ R →
      ∀ (X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ r x, (X r x)ᴴ = -(X r x)) →
        (∀ r x, frobNormSq (X r x) ≤ R ^ 2) →
        |multiLayerQuarticPoly M spec m s X| ≤ C_q4 * R ^ 4 ∧
        ∀ r : Fin s,
          |∑ Y : TorusSite (torusDim m L r.castSucc.val),
            obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
              (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))| ≤ C_q4 * R ^ 4) :
    ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₁,
      (c_min / 2) * (∑ i : Fin D, y i ^ 2) ≤
        multiLayerTrueObsAction M spec m s tags (extendPinnedGroup (exp_chart y)) := by
  intro y hy
  let R := Real.sqrt (∑ i : Fin D, y i ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = ∑ i : Fin D, y i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hR_le_rl2 : R ≤ r_l2 := by
    have := Real.sqrt_le_sqrt (hball_l2 y hy)
    rwa [Real.sqrt_sq hr_l2_pos.le] at this
  have hR_le_tay : R ≤ R₀_tay := hR_le_rl2.trans hr_le_tay
  have hR_le1 : R ≤ 1 := hR_le_rl2.trans hr_le1
  have htay_y := (htay4 R hR_nn hR_le_tay (X_of y) (extendPinnedGroup (exp_chart y)) tags
    (hX_span y) (fun r x => by rw [hR_sq]; exact hX_frob_le_l2 y r x) (hchart_exp y)).2
  have hq4_y := (hq4_bd R hR_nn (X_of y) (hX_skew y)
    (fun r x => by rw [hR_sq]; exact hX_frob_le_l2 y r x)).1
  have hquad_y : c_min * R ^ 2 ≤ multiLayerQuadForm M spec m s (X_of y) := by
    rw [hX_def, ← multiLayerFullMatrix_quad_eq M spec T horth m s eIdx y, hR_sq]
    exact hQ_lo y
  have hR54 : R ^ 5 ≤ R ^ 4 := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hR_nn 4) hR_le1
  have hR2_small : R ^ 2 ≤ c_min / (2 * (C_q4 + C_tot + 1)) :=
    (pow_le_pow_left₀ hR_nn (hR_le_rl2.trans hr_quad) 2).trans_eq (Real.sq_sqrt (by positivity))
  have herr_half : (C_q4 + C_tot) * R ^ 4 ≤ (c_min / 2) * R ^ 2 := by
    have hmul : (C_q4 + C_tot + 1) * R ^ 2 ≤ c_min / 2 := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C_q4 + C_tot + 1))).mp hR2_small
      linarith only [h]
    nlinarith only [hmul, sq_nonneg R]
  have h1 := (abs_le.mp htay_y).1
  have h2 := (abs_le.mp hq4_y).1
  rw [hR_sq] at hquad_y herr_half
  have hCtot_R5 : C_tot * R ^ 5 ≤ C_tot * R ^ 4 := mul_le_mul_of_nonneg_left hR54 hCtot_nn
  linarith only [h1, h2, hquad_y, herr_half, hCtot_R5]

/-- Exterior complement exponential decay `Z_ext β ≤ exp(-(β/4) δ_ext)` and normalized `O(β^{-2})` bound. -/
private lemma multilayer_exterior_decay_ml
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ) (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    {D : ℕ} {W₁ : Set M.G}
    (hW_prod_meas : MeasurableSet (Set.univ.pi (fun _ : MultiLayerUnpinnedSite m L s => W₁)))
    {δ_ext norm_denom β : ℝ}
    (hδ_ext_pos : 0 < δ_ext) (hdenom_pos : 0 < norm_denom) (hβ8 : 8 ≤ β)
    (hβ_ext : (((D + 3).factorial : ℝ) / (δ_ext / 4) ^ (D + 3)) + 1 ≤ β)
    (hβ_shift : ∀ r : Fin s, β / 2 ≤ β + B_seq (s - 1 - r.val))
    (hshifted_meas : Measurable (fun cfg_unp : MultiLayerUnpinnedSite m L s → M.G =>
      shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp)))
    (hδ_ext_gap : ∀ (cfg : MultiLayerTorusConfig M m L s)
      (tags' : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L),
      multiLayerTop cfg 0 = 1 →
      cfg ∉ {cfg | ∀ p : MultiLayerUnpinnedSite m L s, cfg p.1.1 p.1.2 ∈ W₁} →
      δ_ext ≤ multiLayerTrueObsAction M spec m s tags' cfg) :
    (β ^ ((D : ℝ) / 2) / norm_denom) *
      (∫ cfg_unp in (Set.univ.pi (fun _ : MultiLayerUnpinnedSite m L s => W₁))ᶜ,
        Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))
        ∂(M.productHaar (MultiLayerUnpinnedSite m L s))) ≤
      (1 / norm_denom + 1) * β ^ (-(2 : ℝ)) := by
  have hβ_pos : 0 < β := by linarith only [hβ8]
  let W_prod : Set (MultiLayerUnpinnedSite m L s → M.G) := Set.univ.pi (fun _ => W₁)
  have hZext_le :
      (∫ cfg_unp in W_prodᶜ,
        Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))
        ∂(M.productHaar (MultiLayerUnpinnedSite m L s))) ≤ Real.exp (-(β / 4) * δ_ext) := by
    have hmeas_e : Measurable (fun cfg_unp : MultiLayerUnpinnedSite m L s → M.G =>
        Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))) :=
      Real.continuous_exp.measurable.comp hshifted_meas
    have hle_pt : ∀ cfg_unp ∈ W_prodᶜ,
        Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp)) ≤
          Real.exp (-(β / 4) * δ_ext) := by
      intro cfg_unp hnot
      have hnotU : extendPinnedGroup cfg_unp ∉
          {cfg : MultiLayerTorusConfig M m L s | ∀ p : MultiLayerUnpinnedSite m L s, cfg p.1.1 p.1.2 ∈ W₁} := by
        intro hU; apply hnot; intro p _
        have hp := hU p
        simpa [extendPinnedGroup, p.2] using hp
      have hgap := hδ_ext_gap (extendPinnedGroup cfg_unp) tags (extendPinnedGroup_top_zero cfg_unp) hnotU
      have hq := shiftedMultiLayerExp_le_quarter M spec m s B_seq β hβ_pos.le hβ_shift tags
        (extendPinnedGroup cfg_unp)
      exact Real.exp_le_exp.mpr (by nlinarith only [hgap, hq, hβ_pos])
    have hint_e : IntegrableOn (fun cfg_unp =>
        Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp)))
        W_prodᶜ (M.productHaar (MultiLayerUnpinnedSite m L s)) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _)).mono' hmeas_e.aestronglyMeasurable
        (Filter.Eventually.of_forall fun cfg => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hq := shiftedMultiLayerExp_le_quarter M spec m s B_seq β hβ_pos.le hβ_shift tags
            (extendPinnedGroup cfg)
          have hact_nn : 0 ≤ multiLayerTrueObsAction M spec m s tags (extendPinnedGroup cfg) :=
            add_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact Real.exp_le_one_iff.mpr (by nlinarith only [hq, hact_nn, hβ_pos]))
    calc ∫ cfg_unp in W_prodᶜ, _ ∂(M.productHaar (MultiLayerUnpinnedSite m L s))
        ≤ ∫ _cfg_unp in W_prodᶜ, Real.exp (-(β / 4) * δ_ext)
            ∂(M.productHaar (MultiLayerUnpinnedSite m L s)) :=
          setIntegral_mono_on hint_e (integrableOn_const (hs := measure_ne_top _ _))
            hW_prod_meas.compl hle_pt
      _ = ((M.productHaar (MultiLayerUnpinnedSite m L s)).real W_prodᶜ) * Real.exp (-(β / 4) * δ_ext) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.exp (-(β / 4) * δ_ext) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact measureReal_le_one
      _ = Real.exp (-(β / 4) * δ_ext) := one_mul _
  have hexp_le_m2 : β ^ ((D : ℝ) / 2) * Real.exp (-(β / 4) * δ_ext) ≤ β ^ (-(2 : ℝ)) :=
    rpow_half_mul_exp_neg_le_inv_sq hδ_ext_pos hβ8 hβ_ext
  have hmul := mul_le_mul_of_nonneg_left hZext_le
    (div_nonneg (Real.rpow_nonneg hβ_pos.le ((D : ℝ) / 2)) hdenom_pos.le)
  have hrew : (β ^ ((D : ℝ) / 2) / norm_denom) * Real.exp (-(β / 4) * δ_ext) =
      (1 / norm_denom) * (β ^ ((D : ℝ) / 2) * Real.exp (-(β / 4) * δ_ext)) := by ring
  have h1 : (1 / norm_denom) * (β ^ ((D : ℝ) / 2) * Real.exp (-(β / 4) * δ_ext)) ≤
      (1 / norm_denom + 1) * β ^ (-(2 : ℝ)) := by
    have hnn : 0 ≤ 1 / norm_denom := div_nonneg zero_le_one hdenom_pos.le
    have h2 := mul_le_mul_of_nonneg_left hexp_le_m2 hnn
    have hbm2 : 0 ≤ β ^ (-(2 : ℝ)) := Real.rpow_nonneg hβ_pos.le _
    nlinarith only [h2, hbm2]
  linarith only [hmul, hrew, h1]

/-- Layerwise observation-action quartic residual `|oneLayerTrueObsAction - multiLayerObsLayerQuad| ≤ (C_q4 + n_r^2 C₅_obs) R^4`. -/
private lemma multilayer_obs_layer_quartic_err_ml
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {R C_q4 C₅_obs : ℝ} (hR_nn : 0 ≤ R) (hR_le1 : R ≤ 1) (hC5_nn : 0 ≤ C₅_obs)
    (X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (cfg : MultiLayerTorusConfig M m L s)
    (hX_span : ∀ r x, X r x ∈ Submodule.span ℝ (Set.range T))
    (hX_norm : ∀ r x, frobNormSq (X r x) ≤ R ^ 2)
    (hcfg_exp : ∀ r x, M.ρ (cfg r x) = NormedSpace.exp (X r x))
    (htube : ∀ (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)),
      inObsTube M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ)))
    (hq4_r_all : ∀ r : Fin s,
      |∑ Y : TorusSite (torusDim m L r.castSucc.val),
        obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
          (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))| ≤ C_q4 * R ^ 4)
    (hobs4_pt : ∀ (V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (v : M.G)
      (Xb : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (Ub : (Fin L × Fin L) → M.G),
      V ∈ Submodule.span ℝ (Set.range T) → frobNormSq V ≤ R ^ 2 → M.ρ v = NormedSpace.exp V →
      (∀ p, Xb p ∈ Submodule.span ℝ (Set.range T)) → (∀ p, frobNormSq (Xb p) ≤ R ^ 2) →
      (∀ p, M.ρ (Ub p) = NormedSpace.exp (Xb p)) →
      inObsTube M spec Ub ∧
      |M.chordDist v (spec.proj (blockMatrixMean M spec Ub)) ^ 2 -
        (frobNormSq (V - ∑ p, (spec.b_wt p : ℂ) • Xb p) + obsChordQuarticPoly spec.b_wt V Xb)| ≤
        C₅_obs * R ^ 5) :
    ∀ r : Fin s,
      |oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
          (tags r) (cfg r.succ) (cfg r.castSucc) -
        multiLayerObsLayerQuad M spec m s r X| ≤
        (C_q4 + (torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs) * R ^ 4 := by
  intro r
  have hperY : ∀ Y : TorusSite (torusDim m L r.castSucc.val),
      |M.chordDist (cfg r.castSucc Y)
          (spec.proj (blockMatrixMean M spec
            (readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ)))) ^ 2 -
        (frobNormSq (X r.castSucc Y - ∑ p, (spec.b_wt p : ℂ) •
            X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)) +
          obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
            (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)))| ≤
        C₅_obs * R ^ 5 := fun Y =>
    (hobs4_pt (X r.castSucc Y) (cfg r.castSucc Y)
      (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))
      (readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ))
      (hX_span r.castSucc Y) (hX_norm r.castSucc Y) (hcfg_exp r.castSucc Y)
      (fun p => hX_span r.succ _) (fun p => hX_norm r.succ _) (fun p => hcfg_exp r.succ _)).2
  have hsum_err : |oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (tags r) (cfg r.succ) (cfg r.castSucc) -
      (multiLayerObsLayerQuad M spec m s r X +
        ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
            (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)))| ≤
      (torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs * R ^ 5 := by
    unfold oneLayerTrueObsAction multiLayerObsLayerQuad
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    calc |∑ Y : TorusSite (torusDim m L r.castSucc.val), _|
        ≤ ∑ Y : TorusSite (torusDim m L r.castSucc.val), _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Y : TorusSite (torusDim m L r.castSucc.val), (C₅_obs * R ^ 5) :=
          Finset.sum_le_sum fun Y _ => by
            have ht := htube r Y
            simpa only [ht, ↓reduceIte] using hperY Y
      _ = (torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs * R ^ 5 := by
          simp [TorusSite, Fintype.card_prod, ZMod.card, sq, mul_assoc]
  have hq4_r := hq4_r_all r
  have hR54 : R ^ 5 ≤ R ^ 4 := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hR_nn 4) hR_le1
  have htri := abs_add_le
    (oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (tags r) (cfg r.succ) (cfg r.castSucc) -
      (multiLayerObsLayerQuad M spec m s r X +
        ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
            (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))))
    (∑ Y : TorusSite (torusDim m L r.castSucc.val),
      obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
        (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)))
  have hrew : (oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (tags r) (cfg r.succ) (cfg r.castSucc) -
      (multiLayerObsLayerQuad M spec m s r X +
        ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
            (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p)))) +
      (∑ Y : TorusSite (torusDim m L r.castSucc.val),
        obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
          (fun p => X r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) =
      oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
        (tags r) (cfg r.succ) (cfg r.castSucc) -
      multiLayerObsLayerQuad M spec m s r X := by ring
  rw [hrew] at htri
  have hmul : (torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs * R ^ 5 ≤
      (torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs * R ^ 4 :=
    mul_le_mul_of_nonneg_left hR54 (by positivity)
  linarith only [htri, hsum_err, hq4_r, hmul]

/-- Polynomial growth bound `|V₂ z| ≤ C_V2 * (1 + (∑ z_i^2)^2)`. -/
private lemma multilayer_v2_poly_bound_ml
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ) (B_seq : ℕ → ℝ) {D : ℕ}
    {C_q4 C_Qhi : ℝ} (hCq4_nn : 0 ≤ C_q4) (hCQhi_nn : 0 ≤ C_Qhi)
    (X_of : (Fin D → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hV4_le : ∀ z : Fin D → ℝ, |multiLayerQuarticPoly M spec m s (X_of z)| ≤ C_q4 * (∑ i : Fin D, z i ^ 2) ^ 2)
    (hQr_le : ∀ (r : Fin s) (z : Fin D → ℝ),
      multiLayerObsLayerQuad M spec m s r (X_of z) ≤ C_Qhi * ∑ i : Fin D, z i ^ 2)
    (hQr_nn : ∀ (r : Fin s) (z : Fin D → ℝ), 0 ≤ multiLayerObsLayerQuad M spec m s r (X_of z)) :
    let B_sum : ℝ := ∑ r : Fin s, |B_seq (s - 1 - r.val)|
    let C_V2 : ℝ := (1 / 2 : ℝ) * C_q4 + (1 / 2 : ℝ) * B_sum * C_Qhi + M.cG / 24 + 1
    ∀ z : Fin D → ℝ,
      |(1 / 2 : ℝ) * multiLayerQuarticPoly M spec m s (X_of z) +
        (1 / 2 : ℝ) * (∑ r : Fin s, B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z)) -
        (-(M.cG / 24) * ∑ i : Fin D, z i ^ 2)| ≤
        C_V2 * (1 + (∑ i : Fin D, z i ^ 2) ^ 2) := by
  intro B_sum C_V2 z
  let s2 : ℝ := ∑ i : Fin D, z i ^ 2
  have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs2_le : s2 ≤ 1 + s2 ^ 2 := by nlinarith [sq_nonneg (s2 - 1)]
  have hBsum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_term : |∑ r : Fin s, B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z)| ≤
      B_sum * C_Qhi * s2 := by
    calc |∑ r : Fin s, _| ≤ ∑ r : Fin s, |B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin s, |B_seq (s - 1 - r.val)| * (C_Qhi * s2) := Finset.sum_le_sum fun r _ => by
          rw [abs_mul, abs_of_nonneg (hQr_nn r z)]
          exact mul_le_mul_of_nonneg_left (hQr_le r z) (abs_nonneg _)
      _ = B_sum * C_Qhi * s2 := by rw [← Finset.sum_mul]; dsimp only [B_sum]; ring
  have hJ2_le : |-(M.cG / 24) * s2| ≤ (M.cG / 24) * s2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by have := M.cG_pos; positivity), abs_of_nonneg hs2_nn]
  have ht1 := abs_sub ((1 / 2 : ℝ) * multiLayerQuarticPoly M spec m s (X_of z) +
      (1 / 2 : ℝ) * ∑ r : Fin s, B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z))
    (-(M.cG / 24) * s2)
  have ht2 := abs_add_le ((1 / 2 : ℝ) * multiLayerQuarticPoly M spec m s (X_of z))
    ((1 / 2 : ℝ) * ∑ r : Fin s, B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht2
  have hcG_nn : 0 ≤ M.cG / 24 := by have := M.cG_pos; positivity
  have hB1 : B_sum * C_Qhi * s2 ≤ B_sum * C_Qhi * (1 + s2 ^ 2) :=
    mul_le_mul_of_nonneg_left hs2_le (mul_nonneg hBsum_nn hCQhi_nn)
  have hJ1 : (M.cG / 24) * s2 ≤ (M.cG / 24) * (1 + s2 ^ 2) :=
    mul_le_mul_of_nonneg_left hs2_le hcG_nn
  have hV4_1 : C_q4 * s2 ^ 2 ≤ C_q4 * (1 + s2 ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only []) hCq4_nn
  have hV4_2 : (1 / 2 : ℝ) * |multiLayerQuarticPoly M spec m s (X_of z)| ≤
      (1 / 2 : ℝ) * (C_q4 * (1 + s2 ^ 2)) :=
    mul_le_mul_of_nonneg_left ((hV4_le z).trans hV4_1) (by norm_num)
  have hB_2 : (1 / 2 : ℝ) * |∑ r : Fin s, B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z)| ≤
      (1 / 2 : ℝ) * (B_sum * C_Qhi * (1 + s2 ^ 2)) :=
    mul_le_mul_of_nonneg_left (hB_term.trans hB1) (by norm_num)
  have hJ_2 : |-(M.cG / 24) * s2| ≤ (M.cG / 24) * (1 + s2 ^ 2) := hJ2_le.trans hJ1
  have h1_le : 0 ≤ 1 * (1 + s2 ^ 2) := by linarith only [sq_nonneg s2]
  have hmul_c : C_V2 * (1 + s2 ^ 2) =
      (1 / 2 : ℝ) * (C_q4 * (1 + s2 ^ 2)) + (1 / 2 : ℝ) * (B_sum * C_Qhi * (1 + s2 ^ 2)) +
        (M.cG / 24) * (1 + s2 ^ 2) + 1 * (1 + s2 ^ 2) := by dsimp only [C_V2]; ring
  rw [hmul_c]
  linarith only [ht1, ht2, hV4_2, hB_2, hJ_2, h1_le]

/-- **Actual Multi-Layer True-Projected Local Laplace `β⁻¹` Expansion (`v1.tex:1436–1490`):**
for ANY simple non-Abelian `M : PCMGroupRep`, `spec : GroupObsSpec M L`, terminal period `m`,
depth `s`, running coupling shifts `B_seq : ℕ → ℝ`, and fallback tags `tags`, proves directly from
`local_cumulant_growing_cutoff_inv_beta` (no outside Laplace input, pure standard axioms!):
there exists an explicit constant `c_multi : ℝ` such that
`Real.log (multiLayerShiftedZ M spec m s B_seq tags β) = c_multi - (D / 2) * Real.log β + A_multi / β + o(β⁻¹)`
where `D = Fintype.card (MultiLayerUnpinnedSite m L s) * M.dim` and
`A_multi = E_{γ_Q}[J₂_multi] - (1/2) E_{γ_Q}[V₄_multi] - (1/2) ∑_{r < s} B_seq (s - 1 - r) * (M.dim * (torusDim m L r)^2)`! -/
public theorem multilayer_true_projected_laplace_inv_beta
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {D : ℕ} (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let X_of : (Fin D → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x : ℂ) • T a
    let J₂ : (Fin D → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin D, z i ^ 2
    let V₄ : (Fin D → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec m s (X_of z)
    ∃ c_multi : ℝ,
      ∀ ε > 0, ∃ β₀ : ℝ, 8 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        |β * (Real.log (multiLayerShiftedZ M spec m s B_seq tags β) -
            (c_multi - ((D : ℝ) / 2) * Real.log β)) -
          ((∫ z, J₂ z ∂(centeredGaussProb Q)) -
            (1 / 2 : ℝ) * (∫ z, V₄ z ∂(centeredGaussProb Q)) -
            (1 / 2 : ℝ) * ∑ r : Fin s,
              B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2))| < ε := by
  intro Q X_of J₂ V₄
  classical
  -- 1. Gather single-site Cartan Haar chart, Jacobian Taylor-4, positive-definite Q, and multi-layer Taylor-4!
  rcases exists_local_exp_haar_chart M T hskew horth hexp hspan hclosed with
    ⟨r₀, hr₀_pos, W₀, hW₀_open, h1_mem, ψ, expMap, c₀, hc₀_pos,
     hψ_meas, hψ_contOn, hexp_cont, hψ1, hexp0, hexp_eq, hmaps_ψ, hmaps_exp,
     hleft_inv, hright_inv, hdet_pos, hmap_haar⟩
  obtain ⟨c_min, hc_min_pos, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ_herm c_min hc_min_pos hQ_lo).2.1
  have : IsProbabilityMeasure (centeredGaussProb Q) :=
    centeredGaussProb_isProb Q hQ_herm c_min hc_min_pos hQ_lo
  obtain ⟨R₀_tay, C_tot, hR₀_tay_pos, hCtot_nn, htay4⟩ :=
    multilayer_true_projected_local_action_taylor4 M spec T hskew horth hexp hspan m s
  obtain ⟨C_q4, hCq4_nn, hq4_bd⟩ := multiLayerQuarticPoly_bound M spec m s
  obtain ⟨R_obs, C₅_obs, hRobs_pos, hC5_nn, hobs4_pt⟩ :=
    physicalObsChord_taylor4_uniform_ball M spec T hskew horth hexp hspan
  obtain ⟨CJ, hCJ_nn, hJ4⟩ :=
    haar_jacobian_fourth_order_uniform_ball M hM T hskew horth hexp hspan hclosed 1 zero_le_one
  -- Helper: Lie-algebra coordinate properties
  have hX_span : ∀ (z : Fin D → ℝ) r x, X_of z r x ∈ Submodule.span ℝ (Set.range T) := fun z r x =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hX_skew : ∀ (z : Fin D → ℝ) r x, (X_of z r x)ᴴ = -(X_of z r x) := fun z r x => by
    dsimp only [X_of]
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew a, smul_neg]
  have hfrob_Xcoord : ∀ w : Fin M.dim → ℝ,
      frobNormSq (∑ a : Fin M.dim, (w a : ℂ) • T a) = ∑ a : Fin M.dim, (w a) ^ 2 := by
    intro w; unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hinner : (((T a)ᴴ * ∑ b : Fin M.dim, (w b : ℂ) • T b).trace).re = w a := by
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_eq_single a]
      · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        have h1 := horth a a; unfold frobInner at h1; simp only [ite_true] at h1; rw [h1]; ring
      · intro b _ hba
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        have h0 := horth a b; unfold frobInner at h0
        rw [ite_eq_right_iff.mpr fun h => (hba h.symm).elim] at h0; rw [h0]; ring
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hinner]; ring
  have hX_frob_le_l2 : ∀ (y : Fin D → ℝ) r x, frobNormSq (X_of y r x) ≤ ∑ i : Fin D, y i ^ 2 := by
    intro y r x
    dsimp only [X_of]; rw [hfrob_Xcoord]
    unfold extendPinnedScalar
    split_ifs with h
    · simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun p : MultiLayerUnpinnedSite m L s =>
          ∑ a : Fin M.dim, y (eIdx (p, a)) ^ 2)
        (fun p _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨⟨r, x⟩, h⟩ : MultiLayerUnpinnedSite m L s))
  -- 2. Choose shrunk radius `r₁ > 0` inside `r₀` where:
  --    (a) `y ∈ Metric.ball 0 r₁` implies `‖y‖₂ ≤ min R₀_tay (min R_obs 1)` and `(1/2) Q(y) ≤ multiLayerTrueObsAction`
  --    (b) `|det dexp(X_p) - 1| ≤ 1/2` (so `1/2 ≤ det dexp ≤ 3/2` and `log` error is `≤ u^2`!)
  let N_sites : ℕ := Fintype.card (MultiLayerUnpinnedSite m L s)
  let r_l2 : ℝ := min (min R₀_tay (min R_obs 1))
    (min (Real.sqrt (c_min / (2 * (C_q4 + C_tot + 1))))
      (Real.sqrt (1 / (4 * (M.cG / 24 + CJ + 1)))))
  have hr_l2_pos : 0 < r_l2 := by
    have hcG := M.cG_pos
    exact lt_min (lt_min hR₀_tay_pos (lt_min hRobs_pos zero_lt_one))
      (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  let r₁ : ℝ := min r₀ (r_l2 / Real.sqrt ((D : ℝ) + 1))
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (div_pos hr_l2_pos (Real.sqrt_pos.mpr (by positivity)))
  have hr₁_le_r0 : r₁ ≤ r₀ := min_le_left _ _
  have hball_l2 : ∀ y : Fin D → ℝ, y ∈ Metric.ball (0 : Fin D → ℝ) r₁ →
      ∑ i : Fin D, y i ^ 2 ≤ r_l2 ^ 2 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h1 : ∑ i : Fin D, y i ^ 2 ≤ (D : ℝ) * r₁ ^ 2 := by
      calc ∑ i : Fin D, y i ^ 2 ≤ ∑ _i : Fin D, r₁ ^ 2 := Finset.sum_le_sum fun i _ => by
            have hi : |y i| ≤ r₁ := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) hy.le
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (D : ℝ) * r₁ ^ 2 := by simp
    have h2 : r₁ ^ 2 ≤ r_l2 ^ 2 / ((D : ℝ) + 1) := by
      have hle : r₁ ≤ r_l2 / Real.sqrt ((D : ℝ) + 1) := min_le_right _ _
      have hsq := pow_le_pow_left₀ hr₁_pos.le hle 2
      rwa [div_pow, Real.sq_sqrt (by positivity)] at hsq
    calc ∑ i : Fin D, y i ^ 2 ≤ (D : ℝ) * (r_l2 ^ 2 / ((D : ℝ) + 1)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D))
      _ ≤ ((D : ℝ) + 1) * (r_l2 ^ 2 / ((D : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = r_l2 ^ 2 := mul_div_cancel₀ _ (by positivity)
  -- 3. Build the pinned product open chart `W_prod ⊂ (MultiLayerUnpinnedSite → M.G)` with exact
  --    compact exterior gap `δ_ext > 0`!
  let W₁ : Set M.G := { g ∈ W₀ | ψ g ∈ Metric.ball (0 : Fin M.dim → ℝ) r₁ }
  have hW₁_open : IsOpen W₁ :=
    hψ_contOn.isOpen_inter_preimage hW₀_open Metric.isOpen_ball
  have h1_W₁ : (1 : M.G) ∈ W₁ := ⟨h1_mem, by rw [hψ1]; exact Metric.mem_ball_self hr₁_pos⟩
  let W_prod : Set (MultiLayerUnpinnedSite m L s → M.G) :=
    Set.univ.pi (fun _ => W₁)
  have hW_prod_open : IsOpen W_prod := isOpen_set_pi Set.finite_univ fun _ _ => hW₁_open
  have hW_prod_meas : MeasurableSet W_prod := hW_prod_open.measurableSet
  -- Lift `W_prod` to an open neighborhood `U_full` of `multiLayerConst M m L 1 s` in `MultiLayerTorusConfig`
  let U_full : Set (MultiLayerTorusConfig M m L s) :=
    { cfg | ∀ p : MultiLayerUnpinnedSite m L s, cfg p.1.1 p.1.2 ∈ W₁ }
  have hU_full_open : IsOpen U_full := by
    have heq : U_full = ⋂ p : MultiLayerUnpinnedSite m L s,
        (fun cfg : MultiLayerTorusConfig M m L s => cfg p.1.1 p.1.2) ⁻¹' W₁ := by
      ext cfg; simp [U_full]
    rw [heq]
    exact isOpen_iInter_of_finite fun p =>
      hW₁_open.preimage ((continuous_apply p.1.2).comp (continuous_apply p.1.1))
  have h1_U_full : multiLayerConst M m L 1 s ∈ U_full := fun _ => h1_W₁
  obtain ⟨δ_ext, hδ_ext_pos, hδ_ext_gap⟩ :=
    exists_multilayer_true_projected_exterior_gap M spec m s U_full hU_full_open h1_U_full
  -- 4. Product chart pushforward: `Measure.map Φ_chart (productHaar.restrict W_prod) = (volume.restrict (ball 0 r₁)).withDensity J_prod`!
  let Φ_chart : (MultiLayerUnpinnedSite m L s → M.G) → (Fin D → ℝ) :=
    fun cfg_unp i => ψ (cfg_unp (eIdx.symm i).1) (eIdx.symm i).2
  let exp_chart : (Fin D → ℝ) → (MultiLayerUnpinnedSite m L s → M.G) :=
    fun y p => expMap (fun a => y (eIdx (p, a)))
  let ρ₁ : (Fin M.dim → ℝ) → ℝ := fun w =>
    c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det)
  let J_prod : (Fin D → ℝ) → ℝ := fun y =>
    ∏ p : MultiLayerUnpinnedSite m L s, ρ₁ (fun a => y (eIdx (p, a)))
  have hρ₁_meas : Measurable ρ₁ := measurable_const.mul (measurable_dexpBasisMat_ml T)
  have hJ_prod_meas : Measurable J_prod :=
    Finset.measurable_prod _ fun p _ =>
      hρ₁_meas.comp (Measurable.of_eval fun a => measurable_pi_apply (eIdx (p, a)))
  have hJ_prod_nn : ∀ y, 0 ≤ J_prod y := fun y =>
    Finset.prod_nonneg fun p _ => mul_nonneg hc₀_pos.le (le_max_left _ _)
  have hJ_prod_0 : J_prod 0 = c₀ ^ N_sites := by
    dsimp only [J_prod, ρ₁]
    have hpt : ∀ p : MultiLayerUnpinnedSite m L s,
        c₀ * max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (((0 : Fin D → ℝ) (eIdx (p, a)) : ℝ) : ℂ) • T a) 1).det) = c₀ := by
      intro p
      have h0 : (∑ a : Fin M.dim, (((0 : Fin D → ℝ) (eIdx (p, a)) : ℝ) : ℂ) • T a) = 0 := by simp
      rw [h0, dexpBasisMat_zero_det T, max_eq_right zero_le_one, mul_one]
    simp_rw [hpt, Finset.prod_const, Finset.card_univ]; rfl
  have hJ_prod_0_pos : 0 < J_prod 0 := by rw [hJ_prod_0]; exact pow_pos hc₀_pos N_sites
  have hmap_prod : Measure.map Φ_chart ((M.productHaar (MultiLayerUnpinnedSite m L s)).restrict W_prod) =
      (volume.restrict (Metric.ball (0 : Fin D → ℝ) r₁)).withDensity
        (fun y => ENNReal.ofReal (J_prod y)) :=
    product_haar_chart_pushforward_ml M eIdx hr₁_pos hr₁_le_r0 hc₀_pos T hψ_meas hmap_haar
  -- 5. Relate `exp_chart` and `Φ_chart` on `W_prod` ↔ `Metric.ball 0 r₁`, and prove `multiLayerShiftedZ`
  --    equals `Z_ext + J_prod(0) * β^{-D/2} * gaussZ Q * ∫_{ball(0, √β r₁)} F_chart(β, z) dγ_Q`!
  have hchart_inv : ∀ cfg_unp ∈ W_prod, exp_chart (Φ_chart cfg_unp) = cfg_unp := by
    intro cfg_unp hmem
    funext p
    dsimp only [exp_chart, Φ_chart]
    have heq : (fun a : Fin M.dim => ψ (cfg_unp (eIdx.symm (eIdx (p, a))).1) (eIdx.symm (eIdx (p, a))).2) =
        ψ (cfg_unp p) := by funext a; simp
    rw [heq]
    exact hleft_inv (cfg_unp p) (hmem p (Set.mem_univ p)).1
  have hchart_exp : ∀ y : Fin D → ℝ, ∀ r x,
      M.ρ (extendPinnedGroup (exp_chart y) r x) = NormedSpace.exp (X_of y r x) := by
    intro y r x
    unfold extendPinnedGroup
    split_ifs with h
    · dsimp only [X_of, extendPinnedScalar]
      simp [h, NormedSpace.exp_zero]
    · dsimp only [exp_chart, X_of, extendPinnedScalar]
      simp only [h, ↓reduceDIte]
      exact hexp_eq (fun a => y (eIdx (⟨⟨r, x⟩, h⟩, a)))
  -- Measurability of `shiftedMultiLayerExp ∘ extendPinnedGroup`
  have hshifted_meas : ∀ β : ℝ, Measurable (fun cfg_unp : MultiLayerUnpinnedSite m L s → M.G =>
      shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp)) :=
    fun β => measurable_shiftedMultiLayerExp_ml M spec m s hproj_meas B_seq tags β
  -- 6. Explicit polynomial bounds on `J₂`, `V₄`, `Q_r`, `V₂`, and integrability under `centeredGaussProb Q`!
  let V₂ : (Fin D → ℝ) → ℝ := fun z =>
    (1 / 2 : ℝ) * V₄ z +
    (1 / 2 : ℝ) * (∑ r : Fin s, B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z)) -
    J₂ z
  let B_sum : ℝ := ∑ r : Fin s, |B_seq (s - 1 - r.val)|
  have hBsum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_le_sum : ∀ r : Fin s, |B_seq (s - 1 - r.val)| ≤ B_sum := fun r =>
    Finset.single_le_sum (f := fun r' : Fin s => |B_seq (s - 1 - r'.val)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
  -- Uniform polynomial growth bound on `Q_r(z)` (`≤ C_Q * ∑ z_i^2`)
  have hQr_le_l2 : ∀ (r : Fin s) (z : Fin D → ℝ),
      multiLayerObsLayerQuad M spec m s r (X_of z) ≤
        dotProduct z (Q *ᵥ z) := by
    intro r z
    rw [multiLayerFullMatrix_quad_eq M spec T horth m s eIdx z]
    unfold multiLayerQuadForm multiLayerObsLayerQuad
    have h1 : 0 ≤ ∑ x : TorusSite (torusDim m L (Fin.last s).val),
        (frobNormSq (X_of z (Fin.last s) (x + stepX _) - X_of z (Fin.last s) x) +
         frobNormSq (X_of z (Fin.last s) (x + stepY _) - X_of z (Fin.last s) x)) :=
      Finset.sum_nonneg fun x _ => add_nonneg (frobNormSq_nonneg_ml _) (frobNormSq_nonneg_ml _)
    have h2 : (∑ Y : TorusSite (torusDim m L r.castSucc.val),
        frobNormSq (X_of z r.castSucc Y - ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
          X_of z r.succ (obsSubSiteNat m L r.castSucc.val r.succ.val Y p))) ≤
        ∑ r' : Fin s, ∑ Y : TorusSite (torusDim m L r'.castSucc.val),
          frobNormSq (X_of z r'.castSucc Y - ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
            X_of z r'.succ (obsSubSiteNat m L r'.castSucc.val r'.succ.val Y p)) :=
      Finset.single_le_sum
        (f := fun r' : Fin s => ∑ Y : TorusSite (torusDim m L r'.castSucc.val),
          frobNormSq (X_of z r'.castSucc Y - ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
            X_of z r'.succ (obsSubSiteNat m L r'.castSucc.val r'.succ.val Y p)))
        (fun r' _ => Finset.sum_nonneg fun Y _ => frobNormSq_nonneg_ml _) (Finset.mem_univ r)
    exact le_add_of_nonneg_of_le h1 h2
  let C_Qhi : ℝ := ∑ i : Fin D, ∑ j : Fin D, |Q i j| + 1
  have hQ_hi : ∀ z : Fin D → ℝ, dotProduct z (Q *ᵥ z) ≤ C_Qhi * (∑ i : Fin D, z i ^ 2) :=
    quadForm_upper_bound_ml Q
  have hQr_nn : ∀ (r : Fin s) (z : Fin D → ℝ), 0 ≤ multiLayerObsLayerQuad M spec m s r (X_of z) :=
    fun r z => Finset.sum_nonneg fun Y _ => frobNormSq_nonneg_ml _
  let C_V2 : ℝ := (1 / 2 : ℝ) * C_q4 + (1 / 2 : ℝ) * B_sum * C_Qhi + M.cG / 24 + 1
  have hCV2_pos : 0 < C_V2 := by have := M.cG_pos; dsimp only [C_V2]; positivity
  have hV2_poly_bd : ∀ z : Fin D → ℝ, |V₂ z| ≤ C_V2 * (1 + (∑ i : Fin D, z i ^ 2) ^ 2) :=
    multilayer_v2_poly_bound_ml M spec m s B_seq hCq4_nn (by dsimp only [C_Qhi]; positivity) X_of
      (fun z => by
        let s2 := ∑ i : Fin D, z i ^ 2
        have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 := (hq4_bd (Real.sqrt s2) (Real.sqrt_nonneg s2) (X_of z) (hX_skew z)
          (fun r x => by rw [Real.sq_sqrt hs2_nn]; exact hX_frob_le_l2 z r x)).1
        have hpow : (Real.sqrt s2) ^ 4 = s2 ^ 2 := by
          rw [show (Real.sqrt s2) ^ 4 = ((Real.sqrt s2) ^ 2) ^ 2 by ring, Real.sq_sqrt hs2_nn]
        rwa [hpow] at h1)
      (fun r z => (hQr_le_l2 r z).trans (hQ_hi z)) hQr_nn
  -- Continuity and integrability of `J₂`, `V₄`, `Q_r`, `V₂` under `centeredGaussProb Q`
  have ⟨hJ2_cont, hQr_cont, hV4_cont⟩ := continuous_multilayer_polys_ml M spec m s T eIdx
  have hV2_cont : Continuous V₂ :=
    ((continuous_const.mul hV4_cont).add
      (continuous_const.mul (continuous_finsetSum _ fun r _ => continuous_const.mul (hQr_cont r)))).sub hJ2_cont
  have ⟨hgauss_int_of_poly, hP_bad_gen, hpoly_tail_gen⟩ :=
    centeredGaussProb_poly_integrable_and_tails_ml Q hQ_herm hc_min_pos hQ_lo
  have hJ2_int : Integrable J₂ (centeredGaussProb Q) :=
    hgauss_int_of_poly J₂ (M.cG / 24) (by have := M.cG_pos; positivity) hJ2_cont fun z => by
      dsimp only [J₂]; rw [abs_mul, abs_neg, abs_of_pos (by have := M.cG_pos; positivity),
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h1 : (∑ i : Fin D, z i ^ 2) ≤ 1 + (∑ i : Fin D, z i ^ 2) ^ 2 := by
        nlinarith [sq_nonneg ((∑ i : Fin D, z i ^ 2) - 1)]
      exact mul_le_mul_of_nonneg_left h1 (by have := M.cG_pos; positivity)
  have hV4_int : Integrable V₄ (centeredGaussProb Q) :=
    hgauss_int_of_poly V₄ C_q4 hCq4_nn hV4_cont fun z => by
      let s2 := ∑ i : Fin D, z i ^ 2
      have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := (hq4_bd (Real.sqrt s2) (Real.sqrt_nonneg s2) (X_of z) (hX_skew z)
        (fun r x => by rw [Real.sq_sqrt hs2_nn]; exact hX_frob_le_l2 z r x)).1
      rw [show (Real.sqrt s2) ^ 4 = s2 ^ 2 by rw [show (Real.sqrt s2) ^ 4 = ((Real.sqrt s2) ^ 2) ^ 2 by ring, Real.sq_sqrt hs2_nn]] at h1
      nlinarith [sq_nonneg s2]
  have hQr_int : ∀ r : Fin s, Integrable (fun z => multiLayerObsLayerQuad M spec m s r (X_of z)) (centeredGaussProb Q) :=
    fun r => hgauss_int_of_poly _ C_Qhi (by dsimp only [C_Qhi]; positivity) (hQr_cont r) fun z => by
      rw [abs_of_nonneg (hQr_nn r z)]
      have h1 := (hQr_le_l2 r z).trans (hQ_hi z)
      have h2 : (∑ i : Fin D, z i ^ 2) ≤ 1 + (∑ i : Fin D, z i ^ 2) ^ 2 := by
        nlinarith [sq_nonneg ((∑ i : Fin D, z i ^ 2) - 1)]
      have hC_nn : 0 ≤ C_Qhi := by dsimp only [C_Qhi]; positivity
      nlinarith
  have hV2_int : Integrable V₂ (centeredGaussProb Q) :=
    hgauss_int_of_poly V₂ C_V2 hCV2_pos.le hV2_cont hV2_poly_bd
  -- 7. Compute the exact threshold `β_* ≥ 8` where all chart, shift, local, annulus, and exterior bounds hold!
  let C_loc_act : ℝ := (1 / 2 : ℝ) * C_tot + (1 / 2 : ℝ) * B_sum * C_q4 + (1 / 2 : ℝ) * B_sum * (∑ r : Fin s, (torusDim m L r.castSucc.val : ℝ) ^ 2) * C₅_obs + 1
  let C_loc_J : ℝ := (N_sites : ℝ) * (CJ + 2 * (M.cG / 24 + CJ) ^ 2 + 1)
  let C_ext_norm : ℝ := 1 / (J_prod 0 * gaussZ Q) + 1
  let C_loc_tot : ℝ := 4 * (C_loc_act + C_loc_J) + C_ext_norm + 1
  let C_K_tot : ℝ := 2 * C_V2 + 1
  obtain ⟨u_rad, hu_rad, hrad_dec⟩ := poly_exp_decay_single (c := 1 / 2) (C := 1) (ε := r₁ / 2)
    (by norm_num) zero_le_one (half_pos hr₁_pos) 1
  obtain ⟨u_loc1, hu_loc1, hloc1_dec⟩ := poly_exp_decay_single (c := 1) (C := C_K_tot) (ε := 1 / 2)
    zero_lt_one (by dsimp only [C_K_tot]; positivity) (by norm_num) 4
  obtain ⟨u_loc2, hu_loc2, hloc2_dec⟩ := poly_exp_decay_single (c := 3 / 2)
    (C := C_loc_act + C_loc_J) (ε := 1) (by norm_num) (by dsimp only [C_loc_act, C_loc_J]; positivity)
    zero_lt_one 5
  let β_ext_thr : ℝ := max 8 (((((D + 3).factorial : ℝ) / (δ_ext / 4) ^ (D + 3)) + 1) / (1 : ℝ))
  let β_ann_thr : ℝ := max (Real.exp (32 / c_min)) (Real.exp (8 / c_min))
  let β_loc_thr : ℝ := max (Real.exp u_loc1) (Real.exp u_loc2)
  let β_star : ℝ := max (max (max 8 (2 * B_sum + 8)) (Real.exp u_rad))
    (max (max β_ext_thr β_ann_thr) β_loc_thr)
  have hβstar8 : 8 ≤ β_star := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hJ_bdd_all : ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₁, J_prod y ≤ ((2 * c₀) ^ N_sites) := by
    have hr_le1 : r_l2 ≤ 1 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hr_J : r_l2 ^ 2 ≤ 1 / (4 * (M.cG / 24 + CJ + 1)) := by
      have hle : r_l2 ≤ Real.sqrt (1 / (4 * (M.cG / 24 + CJ + 1))) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hcG := M.cG_pos
      exact (pow_le_pow_left₀ hr_l2_pos.le hle 2).trans_eq (Real.sq_sqrt (by positivity))
    exact multilayer_jacobian_upper_bound_ml M eIdx T hfrob_Xcoord hc₀_pos hCJ_nn
      hr_l2_pos hr_le1 hr_J hball_l2 hJ4
  -- Define `F_phys β` for `β ≥ β_star` and extend by `1` below `β_star` for `local_cumulant_growing_cutoff_inv_beta`!
  let Z_ext : ℝ → ℝ := fun β =>
    ∫ cfg_unp in W_prodᶜ,
      Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup cfg_unp))
      ∂(M.productHaar (MultiLayerUnpinnedSite m L s))
  let F_chart : ℝ → (Fin D → ℝ) → ℝ := fun β z =>
    letI := Classical.propDecidable (z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁))
    if z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁) then
      (J_prod (β ^ (-(1 / 2 : ℝ)) • z) / J_prod 0) *
      Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags
        (extendPinnedGroup (exp_chart (β ^ (-(1 / 2 : ℝ)) • z))) +
        (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z))
    else 0
  let F_phys : ℝ → (Fin D → ℝ) → ℝ := fun β z =>
    F_chart β z + (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β
  let F_ext : ℝ → (Fin D → ℝ) → ℝ := fun β z =>
    if β_star ≤ β then F_phys β z else 1
  let E_good : ℝ → Set (Fin D → ℝ) := fun β =>
    if β_star ≤ β then {z | ∑ i : Fin D, z i ^ 2 ≤ (Real.log β) ^ 2} else ∅
  -- Prove exact integral identity `∫ z, F_phys β z ∂(centeredGaussProb Q) = (β^(D/2) / (J_prod 0 * gaussZ Q)) * multiLayerShiftedZ β` for `β ≥ β_star`!
  have hΦ_meas_all : Measurable Φ_chart :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (eIdx.symm i).2).comp (hψ_meas.comp (measurable_pi_apply (eIdx.symm i).1))
  have hexp_ch_meas_all : Measurable exp_chart :=
    Measurable.of_eval fun p => hexp_cont.measurable.comp
      (Measurable.of_eval fun a => measurable_pi_apply (eIdx (p, a)))
  have hF_phys_int_eq : ∀ β : ℝ, β_star ≤ β →
      Integrable (F_phys β) (centeredGaussProb Q) ∧
      ∫ z, F_phys β z ∂(centeredGaussProb Q) =
        (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * multiLayerShiftedZ M spec m s B_seq tags β := by
    intro β hβ
    have hβ8 : 8 ≤ β := hβstar8.trans hβ
    have hβ_pos : 0 < β := by linarith only [hβ8]
    have hβ_shift : ∀ r : Fin s, β / 2 ≤ β + B_seq (s - 1 - r.val) := fun r => by
      have h1 : 2 * B_sum + 8 ≤ β :=
        (le_max_right 8 (2 * B_sum + 8)).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
      have h2 := (abs_le.mp (hB_le_sum r)).1
      linarith only [h1, h2]
    exact multilayer_chart_integral_identity_ml M spec m s B_seq tags eIdx Q hQ_herm hc_min_pos hQ_lo
      W_prod hW_prod_meas Φ_chart exp_chart hΦ_meas_all hexp_ch_meas_all hchart_inv hr₁_pos
      J_prod hJ_prod_meas hJ_prod_nn hJ_prod_0_pos hJ_bdd_all hmap_prod hβ_pos hβ_shift
      (hshifted_meas β)
  -- 8. Verify ALL `local_cumulant_growing_cutoff_inv_beta` hypotheses for `F_ext` (with `V₁ = 0`, `V₂`)!
  -- Annulus and Gaussian moment constants
  have h_ann0 := gaussian_l2_annulus_poly_tail (D := D) (c := c_min / 8) (by positivity) 0
  let C_ann0 : ℝ := ∫ z : Fin D → ℝ,
    (1 + (∑ i : Fin D, z i ^ 2) ^ 0) * Real.exp (-((c_min / 8) / 2) * ∑ i : Fin D, z i ^ 2)
  have hCann0_nn : 0 ≤ C_ann0 := h_ann0.1
  have hann0 := h_ann0.2
  have h_ann2 := gaussian_l2_annulus_poly_tail (D := D) (c := c_min / 2) (by positivity) 2
  let C_ann2 : ℝ := ∫ z : Fin D → ℝ,
    (1 + (∑ i : Fin D, z i ^ 2) ^ 2) * Real.exp (-((c_min / 2) / 2) * ∑ i : Fin D, z i ^ 2)
  have hCann2_nn : 0 ≤ C_ann2 := h_ann2.1
  have hann2 := h_ann2.2
  have hCext_nn : 0 ≤ C_ext_norm :=
    add_nonneg (div_nonneg zero_le_one (mul_pos hJ_prod_0_pos hZ_pos).le) zero_le_one
  have hCK_nn : 0 ≤ C_K_tot := add_nonneg (mul_nonneg (by norm_num) hCV2_pos.le) zero_le_one
  have hCloc_act_nn : 0 ≤ C_loc_act :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCtot_nn)
      (mul_nonneg (mul_nonneg (by norm_num) hBsum_nn) hCq4_nn))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBsum_nn)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hC5_nn)) zero_le_one
  have hCloc_J_nn : 0 ≤ C_loc_J :=
    mul_nonneg (Nat.cast_nonneg N_sites) (add_nonneg (add_nonneg hCJ_nn
      (mul_nonneg (by norm_num) (sq_nonneg _))) zero_le_one)
  have hCloc_tot_nn : 0 ≤ C_loc_tot :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) (add_nonneg hCloc_act_nn hCloc_J_nn))
      hCext_nn) zero_le_one
  have hpart0_nn : 0 ≤ ((2 * c₀) ^ N_sites / (J_prod 0 * gaussZ Q)) * C_ann0 :=
    mul_nonneg (div_nonneg (pow_nonneg (by linarith only [hc₀_pos]) _) (mul_pos hJ_prod_0_pos hZ_pos).le) hCann0_nn
  have hpart2_nn : 0 ≤ (1 / gaussZ Q) * C_ann2 :=
    mul_nonneg (div_nonneg zero_le_one hZ_pos.le) hCann2_nn
  have hpartV2_nn : 0 ≤ (C_V2 / gaussZ Q) * C_ann2 :=
    mul_nonneg (div_nonneg hCV2_pos.le hZ_pos.le) hCann2_nn
  let C_tail_hi : ℝ :=
    ((2 * c₀) ^ N_sites / (J_prod 0 * gaussZ Q)) * C_ann0 + C_ext_norm +
    (1 / gaussZ Q) * C_ann2 + (C_V2 / gaussZ Q) * C_ann2 + 1
  let C_tail_tot : ℝ := max C_tail_hi (β_star ^ 2 * (1 + (∫ z, |V₂ z| ∂(centeredGaussProb Q)) + 1))
  have hC_tail_nn : 0 ≤ C_tail_tot :=
    le_trans (add_nonneg (add_nonneg (add_nonneg (add_nonneg hpart0_nn hCext_nn) hpart2_nn) hpartV2_nn) zero_le_one)
      (le_max_left _ _)
  -- Helper: `β^(D/2) * exp(-(δ_ext / 4) * β) ≤ β^(-2)` for `β ≥ β_ext_thr`!
  have hext_decay : ∀ β : ℝ, β_star ≤ β →
      (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β ≤ C_ext_norm * β ^ (-(2 : ℝ)) := by
    intro β hβ
    have hβ8 : 8 ≤ β := hβstar8.trans hβ
    have hβ_shift : ∀ r : Fin s, β / 2 ≤ β + B_seq (s - 1 - r.val) := fun r => by
      have h1 : 2 * B_sum + 8 ≤ β :=
        (le_max_right 8 (2 * B_sum + 8)).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
      have h2 := (abs_le.mp (hB_le_sum r)).1
      linarith only [h1, h2]
    have hβ_ext : (((D + 3).factorial : ℝ) / (δ_ext / 4) ^ (D + 3)) + 1 ≤ β := by
      have h1 : β_ext_thr ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
      have h2 : (((D + 3).factorial : ℝ) / (δ_ext / 4) ^ (D + 3) + 1) / 1 ≤ β_ext_thr := le_max_right _ _
      rw [div_one] at h2
      exact h2.trans h1
    exact multilayer_exterior_decay_ml M spec m s B_seq tags hW_prod_meas hδ_ext_pos
      (mul_pos hJ_prod_0_pos hZ_pos) hβ8 hβ_ext hβ_shift (hshifted_meas β) hδ_ext_gap
  -- Apply `local_cumulant_growing_cutoff_inv_beta` to `F_ext` with `V₁ = 0`, `V₂`!
  have hmain_cum := local_cumulant_growing_cutoff_inv_beta (centeredGaussProb Q)
    F_ext (fun _ => 0) V₂ measurable_const hV2_cont.measurable (integrable_const 0) hV2_int
    (by simp) E_good
    (fun _ => 0) (fun β => C_K_tot * (Real.log β) ^ 4)
    (fun β => C_loc_tot * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5)
    (fun β => C_tail_tot * β ^ (-(2 : ℝ)))
    C_K_tot C_loc_tot C_tail_tot 4 5 hCK_nn hCloc_tot_nn hC_tail_nn
    (fun β hβ8 => by
      have hβ_pos : 0 < β := by linarith only [hβ8]
      have hlog_ge2 : 2 ≤ Real.log β := log_ge_two_of_ge_eight_ml hβ8
      have hlog_pos : 0 < Real.log β := by linarith only [hlog_ge2]
      have hlog_ge1 : 1 ≤ Real.log β := by linarith only [hlog_ge2]
      by_cases hβ : β_star ≤ β
      · -- Main physical regime `β ≥ β_star`!
        have hF_int := (hF_phys_int_eq β hβ).1
        have hZext_nn : 0 ≤ Z_ext β := integral_nonneg fun _ => (Real.exp_pos _).le
        have hF_nn : ∀ z, 0 ≤ F_ext β z := fun z => by
          simp only [F_ext, hβ, ↓reduceIte, F_phys, F_chart]
          refine add_nonneg ?_ (mul_nonneg (div_nonneg (Real.rpow_nonneg hβ_pos.le _) (mul_pos hJ_prod_0_pos hZ_pos).le) hZext_nn)
          split_ifs
          · exact mul_nonneg (div_nonneg (hJ_prod_nn _) hJ_prod_0_pos.le) (Real.exp_pos _).le
          · exact le_rfl
        have hE_eq : E_good β = {z | ∑ i : Fin D, z i ^ 2 ≤ (Real.log β) ^ 2} := by
          simp only [E_good, hβ, ↓reduceIte]
        have hE_meas : MeasurableSet (E_good β) := by
          rw [hE_eq]
          exact (isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
            continuous_const).measurableSet
        have hV2_good : ∀ z ∈ E_good β, |V₂ z| ≤ C_K_tot * (Real.log β) ^ 4 := by
          intro z hz; rw [hE_eq] at hz
          have hs2 : ∑ i : Fin D, z i ^ 2 ≤ (Real.log β) ^ 2 := hz
          have h1 := hV2_poly_bd z
          have hpow : (∑ i : Fin D, z i ^ 2) ^ 2 ≤ (Real.log β) ^ 4 := by
            calc (∑ i : Fin D, z i ^ 2) ^ 2 ≤ ((Real.log β) ^ 2) ^ 2 :=
                  pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hs2 2
              _ = (Real.log β) ^ 4 := by ring
          have hlog4 : 1 ≤ (Real.log β) ^ 4 := one_le_pow₀ hlog_ge1
          dsimp only [C_K_tot]; nlinarith only [h1, hpow, hlog4, hCV2_pos]
        -- Radius check: on `E_good β`, `t • z ∈ Metric.ball 0 r₁` and `‖t • z‖₂ ≤ R := log β / √β ≤ r₁ / 2 ≤ r_l2`!
        let t : ℝ := β ^ (-(1 / 2 : ℝ))
        have ht_pos : 0 < t := Real.rpow_pos_of_pos hβ_pos _
        have ht_sq : t ^ 2 = β⁻¹ := by
          dsimp only [t]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ_pos.le]
          norm_num; exact Real.rpow_neg_one β
        have hR_le_half : Real.log β * t ≤ r₁ / 2 := by
          have hu_ge : u_rad ≤ Real.log β := by
            have h1 : Real.exp u_rad ≤ β :=
              (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
            have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
          have hdec := hrad_dec (Real.log β) hu_ge
          have ht_exp : t = Real.exp (-(1 / 2 : ℝ) * Real.log β) := by
            dsimp only [t]; conv_lhs => rw [← Real.exp_log hβ_pos]
            rw [← Real.exp_mul]; congr 1; ring
          rw [ht_exp]; simpa using hdec
        have hR_le_r1 : Real.log β * t ≤ r₁ := by linarith only [hR_le_half, hr₁_pos]
        have hR_le_rl2 : Real.log β * t ≤ r_l2 := by
          have h1 : r₁ ≤ r_l2 / Real.sqrt ((D : ℝ) + 1) := min_le_right _ _
          have h2 : 1 ≤ Real.sqrt ((D : ℝ) + 1) := by
            conv_lhs => rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) D])
          have h3 : r_l2 / Real.sqrt ((D : ℝ) + 1) ≤ r_l2 := div_le_self hr_l2_pos.le h2
          linarith only [hR_le_r1, h1, h3]
        -- Local exponential approximation on `E_good β`!
        have hlocal : ∀ z ∈ E_good β,
            |F_ext β z - Real.exp (-(β ^ (-(1 / 2 : ℝ))) * 0 - β⁻¹ * V₂ z)| ≤
              C_loc_tot * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by
          intro z hz
          simp only [F_ext, hβ, ↓reduceIte, mul_zero, zero_sub, F_phys]
          rw [hE_eq] at hz
          have hs2 : ∑ i : Fin D, z i ^ 2 ≤ (Real.log β) ^ 2 := hz
          have htz_in_ball : z ∈ Metric.ball (0 : Fin D → ℝ) (Real.sqrt β * r₁) := by
            rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by positivity)]
            intro i
            rw [Real.norm_eq_abs]
            have hi2 : z i ^ 2 ≤ (Real.log β) ^ 2 :=
              (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs2
            have hi : |z i| ≤ Real.log β := by
              have h := Real.sqrt_le_sqrt hi2
              rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hlog_pos.le] at h
            have hlt : Real.log β < Real.sqrt β * r₁ := by
              have hmul : Real.log β * t < r₁ := by linarith only [hR_le_half, hr₁_pos]
              have ht_inv : t⁻¹ = Real.sqrt β := by
                dsimp only [t]; rw [← Real.rpow_neg hβ_pos.le, neg_neg, Real.sqrt_eq_rpow]
              have h2 := mul_lt_mul_of_pos_right hmul (inv_pos.mpr ht_pos)
              rw [mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one, ht_inv, mul_comm] at h2
              exact h2
            linarith only [hi, hlt]
          let R : ℝ := Real.log β * t
          have hR_nn : 0 ≤ R := mul_nonneg hlog_pos.le ht_pos.le
          have hR_le_tay : R ≤ R₀_tay := hR_le_rl2.trans (le_trans (min_le_left _ _) (min_le_left _ _))
          have hR_le_obs : R ≤ R_obs := hR_le_rl2.trans (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
          have hR_le1 : R ≤ 1 := hR_le_rl2.trans (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
          let y : Fin D → ℝ := t • z
          have hy_l2 : ∑ i : Fin D, y i ^ 2 ≤ R ^ 2 := by
            dsimp only [y, R]
            simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
            rw [mul_comm (Real.log β ^ 2)]
            exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg t)
          have hXy_norm : ∀ r x, frobNormSq (X_of y r x) ≤ R ^ 2 := fun r x =>
            (hX_frob_le_l2 y r x).trans hy_l2
          have hXy_smul : ∀ r x, X_of y r x = (t : ℂ) • X_of z r x := fun r x => by
            dsimp only [X_of, y, extendPinnedScalar]
            split_ifs with h
            · simp
            · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]
          -- Homogeneity of `multiLayerQuadForm`, `multiLayerQuarticPoly`, `multiLayerObsLayerQuad` under `y = t • z`!
          have hQ_hom : multiLayerQuadForm M spec m s (X_of y) = β⁻¹ * dotProduct z (Q *ᵥ z) := by
            rw [← multiLayerFullMatrix_quad_eq M spec T horth m s eIdx y]
            dsimp only [y]
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
              ← mul_assoc, ← sq, ht_sq]
          have hhom := multilayer_poly_hom_ml M spec m s t (X_of z)
          have hXy_fn : X_of y = fun r x => (t : ℂ) • X_of z r x := by
            funext r x; exact hXy_smul r x
          have hV4_hom : multiLayerQuarticPoly M spec m s (X_of y) = β⁻¹ ^ 2 * V₄ z := by
            rw [hXy_fn, hhom.1, show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq]
          have hQr_hom : ∀ r : Fin s,
              multiLayerObsLayerQuad M spec m s r (X_of y) =
                β⁻¹ * multiLayerObsLayerQuad M spec m s r (X_of z) := fun r => by
            rw [hXy_fn, hhom.2 r, ht_sq]
          -- (i) Action Taylor-4 residual `R_act`!
          have htay := htay4 R hR_nn hR_le_tay (X_of y) (extendPinnedGroup (exp_chart y)) tags
            (hX_span y) hXy_norm (hchart_exp y)
          have hobs_r_err : ∀ r : Fin s,
              |oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
                  (tags r) (extendPinnedGroup (exp_chart y) r.succ) (extendPinnedGroup (exp_chart y) r.castSucc) -
                multiLayerObsLayerQuad M spec m s r (X_of y)| ≤
                (C_q4 + (torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs) * R ^ 4 :=
            multilayer_obs_layer_quartic_err_ml M spec m s tags T hR_nn hR_le1 hC5_nn
              (X_of y) (extendPinnedGroup (exp_chart y)) (hX_span y) hXy_norm (hchart_exp y)
              htay.1 (hq4_bd R hR_nn (X_of y) (hX_skew y) hXy_norm).2 (hobs4_pt R hR_nn hR_le_obs)
          -- (ii) Jacobian log-expansion `log (J_prod y / J_prod 0) = β⁻¹ * J₂ z + R_J`!
          have hR_J : R ^ 2 ≤ 1 / (4 * (M.cG / 24 + CJ + 1)) := by
            have h1 : R ≤ Real.sqrt (1 / (4 * (M.cG / 24 + CJ + 1))) :=
              hR_le_rl2.trans (le_trans (min_le_right _ _) (min_le_right _ _))
            have hcG := M.cG_pos
            exact (pow_le_pow_left₀ hR_nn h1 2).trans_eq (Real.sq_sqrt (by positivity))
          have ⟨hJ_pos_y, hlogJ_err⟩ := multilayer_jacobian_log_taylor_ml M eIdx T hfrob_Xcoord
            hc₀_pos hr₀_pos hCJ_nn hdet_pos hJ4 ht_sq hR_nn (by linarith only [hR_le_half, hr₁_pos, hr₁_le_r0])
            hR_le1 hR_J z hy_l2
          -- (iii) Combine action + Jacobian into `F_chart β z = exp(-β⁻¹ * V₂ z + R_loc)`!
          let R_loc : ℝ :=
            (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart y)) +
              (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z) + Real.log (J_prod y / J_prod 0)) -
            (-β⁻¹ * V₂ z)
          have hFc_exp : F_chart β z = Real.exp (-β⁻¹ * V₂ z + R_loc) := by
            have hFc_v : F_chart β z = (J_prod (t • z) / J_prod 0) *
                Real.exp (shiftedMultiLayerExp M spec m s B_seq β tags (extendPinnedGroup (exp_chart (t • z))) +
                  (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z)) := by
              dsimp only [F_chart, t]; exact ite_eq_left_iff.mpr fun h => (h htz_in_ball).elim
            rw [hFc_v]
            dsimp only [R_loc, y]
            rw [add_sub_cancel]
            conv_rhs => rw [Real.exp_add, Real.exp_log (div_pos hJ_pos_y hJ_prod_0_pos), mul_comm]
          have hRloc_bd : |R_loc| ≤ (C_loc_act + C_loc_J) * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by
            have hβR5 : β * R ^ 5 = β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by
              dsimp only [R, t]; rw [mul_pow]
              have hp : β * (β ^ (-(1 / 2 : ℝ))) ^ 5 = β ^ (-(3 / 2 : ℝ)) := by
                rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hβ_pos.le]
                conv_lhs => arg 1; rw [← Real.rpow_one β]
                rw [← Real.rpow_add hβ_pos]; congr 1; norm_num
              calc β * ((Real.log β) ^ 5 * (β ^ (-(1 / 2 : ℝ))) ^ 5)
                  = (β * (β ^ (-(1 / 2 : ℝ))) ^ 5) * (Real.log β) ^ 5 := by ring
                _ = β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by rw [hp]
            have hR4_le : R ^ 4 ≤ β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by
              dsimp only [R, t]; rw [mul_pow]
              have h1 : (β ^ (-(1 / 2 : ℝ))) ^ 4 ≤ β ^ (-(3 / 2 : ℝ)) := by
                rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hβ_pos.le]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hβ8]) (by norm_num)
              have h2 : (Real.log β) ^ 4 ≤ (Real.log β) ^ 5 := by
                rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hlog_pos.le 4) hlog_ge1
              calc (Real.log β) ^ 4 * (β ^ (-(1 / 2 : ℝ))) ^ 4
                  ≤ (Real.log β) ^ 5 * β ^ (-(3 / 2 : ℝ)) :=
                    mul_le_mul h2 h1 (pow_nonneg ht_pos.le 4) (pow_nonneg hlog_pos.le 5)
                _ = β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := mul_comm _ _
            have hRloc_split : R_loc =
                -(β / 2) * (multiLayerTrueObsAction M spec m s tags (extendPinnedGroup (exp_chart y)) -
                  (multiLayerQuadForm M spec m s (X_of y) + multiLayerQuarticPoly M spec m s (X_of y))) -
                (1 / 2 : ℝ) * (∑ r : Fin s, B_seq (s - 1 - r.val) *
                  (oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
                    (tags r) (extendPinnedGroup (exp_chart y) r.succ) (extendPinnedGroup (exp_chart y) r.castSucc) -
                   multiLayerObsLayerQuad M spec m s r (X_of y))) +
                (Real.log (J_prod y / J_prod 0) - β⁻¹ * J₂ z) := by
              dsimp only [R_loc, V₂]
              rw [shiftedMultiLayerExp_decomp, hQ_hom, hV4_hom]
              simp_rw [hQr_hom]
              have hsum_sub :
                  ∑ r : Fin s, B_seq (s - 1 - r.val) *
                    (oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
                      (tags r) (extendPinnedGroup (exp_chart y) r.succ) (extendPinnedGroup (exp_chart y) r.castSucc) -
                     β⁻¹ * multiLayerObsLayerQuad M spec m s r (X_of z)) =
                  (∑ r : Fin s, B_seq (s - 1 - r.val) *
                    oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
                      (tags r) (extendPinnedGroup (exp_chart y) r.succ) (extendPinnedGroup (exp_chart y) r.castSucc)) -
                  β⁻¹ * (∑ r : Fin s, B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z)) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib]
                rw [Finset.mul_sum]
                congr 1; refine Finset.sum_congr rfl fun r _ => by ring
              rw [hsum_sub]; field_simp [hβ_pos.ne']; ring
            rw [hRloc_split]
            have ht1 := abs_add_le
              (-(β / 2) * (multiLayerTrueObsAction M spec m s tags (extendPinnedGroup (exp_chart y)) -
                  (multiLayerQuadForm M spec m s (X_of y) + multiLayerQuarticPoly M spec m s (X_of y))) -
                (1 / 2 : ℝ) * (∑ r : Fin s, B_seq (s - 1 - r.val) *
                  (oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
                    (tags r) (extendPinnedGroup (exp_chart y) r.succ) (extendPinnedGroup (exp_chart y) r.castSucc) -
                   multiLayerObsLayerQuad M spec m s r (X_of y))))
              (Real.log (J_prod y / J_prod 0) - β⁻¹ * J₂ z)
            have ht2 := abs_sub
              (-(β / 2) * (multiLayerTrueObsAction M spec m s tags (extendPinnedGroup (exp_chart y)) -
                  (multiLayerQuadForm M spec m s (X_of y) + multiLayerQuarticPoly M spec m s (X_of y))))
              ((1 / 2 : ℝ) * (∑ r : Fin s, B_seq (s - 1 - r.val) *
                (oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
                  (tags r) (extendPinnedGroup (exp_chart y) r.succ) (extendPinnedGroup (exp_chart y) r.castSucc) -
                 multiLayerObsLayerQuad M spec m s r (X_of y))))
            have hp1 : |-(β / 2) * (multiLayerTrueObsAction M spec m s tags (extendPinnedGroup (exp_chart y)) -
                  (multiLayerQuadForm M spec m s (X_of y) + multiLayerQuarticPoly M spec m s (X_of y)))| ≤
                (1 / 2 : ℝ) * C_tot * (β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5) := by
              rw [abs_mul, abs_neg, abs_of_pos (half_pos hβ_pos)]
              have h1 := mul_le_mul_of_nonneg_left htay.2 (half_pos hβ_pos).le
              calc β / 2 * _ ≤ β / 2 * (C_tot * R ^ 5) := h1
                _ = (1 / 2 : ℝ) * C_tot * (β * R ^ 5) := by ring
                _ = (1 / 2 : ℝ) * C_tot * (β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5) := by rw [hβR5]
            have hp2 : |(1 / 2 : ℝ) * ∑ r : Fin s, B_seq (s - 1 - r.val) *
                  (oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
                    (tags r) (extendPinnedGroup (exp_chart y) r.succ) (extendPinnedGroup (exp_chart y) r.castSucc) -
                   multiLayerObsLayerQuad M spec m s r (X_of y))| ≤
                ((1 / 2 : ℝ) * B_sum * C_q4 + (1 / 2 : ℝ) * B_sum *
                  (∑ r : Fin s, (torusDim m L r.castSucc.val : ℝ) ^ 2) * C₅_obs) *
                  (β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5) := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              have hs_bd : |∑ r : Fin s, B_seq (s - 1 - r.val) *
                    (oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val) (torusDim m L r.succ.val)
                      (tags r) (extendPinnedGroup (exp_chart y) r.succ) (extendPinnedGroup (exp_chart y) r.castSucc) -
                     multiLayerObsLayerQuad M spec m s r (X_of y))| ≤
                  (B_sum * C_q4 + B_sum * (∑ r : Fin s, (torusDim m L r.castSucc.val : ℝ) ^ 2) * C₅_obs) * R ^ 4 := by
                calc |∑ r : Fin s, _| ≤ ∑ r : Fin s, |B_seq (s - 1 - r.val)| *
                      ((C_q4 + (torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs) * R ^ 4) :=
                      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => by
                        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hobs_r_err r) (abs_nonneg _))
                  _ = (∑ r : Fin s, |B_seq (s - 1 - r.val)| * C_q4 +
                       ∑ r : Fin s, |B_seq (s - 1 - r.val)| * ((torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs)) * R ^ 4 := by
                      rw [← Finset.sum_add_distrib, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun r _ => by ring
                  _ ≤ (B_sum * C_q4 + B_sum * (∑ r : Fin s, (torusDim m L r.castSucc.val : ℝ) ^ 2) * C₅_obs) * R ^ 4 := by
                      refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (pow_nonneg hR_nn 4)
                      · rw [← Finset.sum_mul]
                      · calc ∑ r : Fin s, |B_seq (s - 1 - r.val)| * ((torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs)
                            ≤ ∑ r : Fin s, B_sum * ((torusDim m L r.castSucc.val : ℝ) ^ 2 * C₅_obs) :=
                              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hB_le_sum r) (by positivity)
                          _ = B_sum * (∑ r : Fin s, (torusDim m L r.castSucc.val : ℝ) ^ 2) * C₅_obs := by
                              rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
              have hnn_c : 0 ≤ B_sum * C_q4 + B_sum * (∑ r : Fin s, (torusDim m L r.castSucc.val : ℝ) ^ 2) * C₅_obs :=
                add_nonneg (mul_nonneg hBsum_nn hCq4_nn)
                  (mul_nonneg (mul_nonneg hBsum_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hC5_nn)
              have h2 := hs_bd.trans (mul_le_mul_of_nonneg_left hR4_le hnn_c)
              nlinarith only [h2]
            have hp3 : |Real.log (J_prod y / J_prod 0) - β⁻¹ * J₂ z| ≤
                C_loc_J * (β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5) :=
              hlogJ_err.trans (mul_le_mul_of_nonneg_left hR4_le hCloc_J_nn)
            have hnn_b : 0 ≤ β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 :=
              mul_nonneg (Real.rpow_nonneg hβ_pos.le _) (pow_nonneg hlog_pos.le 5)
            dsimp only [C_loc_act]; nlinarith only [ht1, ht2, hp1, hp2, hp3, hnn_b]
          -- Now bound `|F_chart β z - exp(-β⁻¹ V₂ z)|` using `u_loc1` and `u_loc2`!
          have hFc_diff : |F_chart β z - Real.exp (-β⁻¹ * V₂ z)| ≤
              4 * (C_loc_act + C_loc_J) * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by
            have hu1 : u_loc1 ≤ Real.log β := by
              have h1 : Real.exp u_loc1 ≤ β :=
                (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
              have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
            have hu2 : u_loc2 ≤ Real.log β := by
              have h1 : Real.exp u_loc2 ≤ β :=
                (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
              have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
            have hV2_half : |-β⁻¹ * V₂ z| ≤ 1 / 2 := by
              rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hβ_pos)]
              have h1 := hV2_good z (by rw [hE_eq]; exact hs2)
              have hdec := hloc1_dec (Real.log β) hu1
              have hinv_exp : β⁻¹ = Real.exp (-1 * Real.log β) := by
                rw [neg_one_mul, Real.exp_neg, Real.exp_log hβ_pos]
              calc β⁻¹ * |V₂ z| ≤ β⁻¹ * (C_K_tot * (Real.log β) ^ 4) :=
                    mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ_pos.le)
                _ = C_K_tot * (Real.log β) ^ 4 * Real.exp (-1 * Real.log β) := by rw [← hinv_exp]; ring
                _ ≤ 1 / 2 := hdec
            have hexp_le2 : Real.exp (-β⁻¹ * V₂ z) ≤ 2 :=
              (Real.exp_le_exp.mpr (abs_le.mp hV2_half).2).trans exp_half_le_two_ml
            have hRloc_le1 : |R_loc| ≤ 1 := by
              have hdec := hloc2_dec (Real.log β) hu2
              have hexp32 : β ^ (-(3 / 2 : ℝ)) = Real.exp (-(3 / 2 : ℝ) * Real.log β) := by
                conv_lhs => rw [← Real.exp_log hβ_pos]
                rw [← Real.exp_mul]; congr 1; ring
              calc |R_loc| ≤ (C_loc_act + C_loc_J) * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := hRloc_bd
                _ = (C_loc_act + C_loc_J) * (Real.log β) ^ 5 * Real.exp (-(3 / 2 : ℝ) * Real.log β) := by
                    rw [hexp32]; ring
                _ ≤ 1 := hdec
            rw [hFc_exp, Real.exp_add, show Real.exp (-β⁻¹ * V₂ z) * Real.exp R_loc - Real.exp (-β⁻¹ * V₂ z) =
                Real.exp (-β⁻¹ * V₂ z) * (Real.exp R_loc - 1) by ring,
                abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp_r : |Real.exp R_loc - 1| ≤ 2 * |R_loc| := Real.abs_exp_sub_one_le hRloc_le1
            calc Real.exp (-β⁻¹ * V₂ z) * |Real.exp R_loc - 1|
                ≤ 2 * (2 * |R_loc|) := mul_le_mul hexp_le2 hexp_r (abs_nonneg _) (by norm_num)
              _ ≤ 2 * (2 * ((C_loc_act + C_loc_J) * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5)) := by linarith only [hRloc_bd]
              _ = 4 * (C_loc_act + C_loc_J) * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by ring
          -- Add exterior constant `c_ext β ≤ C_ext_norm * β^{-2} ≤ C_ext_norm * β^{-3/2} * (log β)^5`!
          have hext_le : (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β ≤
              C_ext_norm * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by
            have h1 := hext_decay β hβ
            have hm2_le : β ^ (-(2 : ℝ)) ≤ β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by
              have hpow : β ^ (-(2 : ℝ)) ≤ β ^ (-(3 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hβ8]) (by norm_num)
              have hlog5 : 1 ≤ (Real.log β) ^ 5 := one_le_pow₀ hlog_ge1
              exact hpow.trans (le_mul_of_one_le_right (Real.rpow_nonneg hβ_pos.le _) hlog5)
            calc _ ≤ C_ext_norm * β ^ (-(2 : ℝ)) := h1
              _ ≤ C_ext_norm * (β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5) := mul_le_mul_of_nonneg_left hm2_le hCext_nn
              _ = C_ext_norm * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 := by ring
          have htri := abs_add_le (F_chart β z - Real.exp (-β⁻¹ * V₂ z))
            ((β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β)
          have hrew : (F_chart β z - Real.exp (-β⁻¹ * V₂ z)) +
              (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β =
              (F_chart β z + (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β) -
                Real.exp (-β⁻¹ * V₂ z) := by ring
          rw [hrew] at htri
          rw [abs_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hβ_pos.le _) (mul_pos hJ_prod_0_pos hZ_pos).le) hZext_nn)] at htri
          have hnn_b : 0 ≤ β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ 5 :=
            mul_nonneg (Real.rpow_nonneg hβ_pos.le _) (pow_nonneg hlog_pos.le 5)
          rw [← neg_mul]
          dsimp only [C_loc_tot]; nlinarith only [htri, hFc_diff, hext_le, hnn_b]
        -- Now prove the three `O(β^{-2})` tail bounds on `(E_good β)ᶜ`!
        have hcompl_eq : (E_good β)ᶜ = {z : Fin D → ℝ | (Real.log β) ^ 2 < ∑ i : Fin D, z i ^ 2} := by
          rw [hE_eq]; ext z; simp [not_le]
        have hβ_ann0 : max 8 (Real.exp (4 / (c_min / 8))) ≤ β := by
          refine max_le hβ8 ?_
          have hrew : 4 / (c_min / 8) = 32 / c_min := by field_simp [hc_min_pos.ne']; ring
          rw [hrew]
          exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ)))
        have hβ_ann2 : max 8 (Real.exp (4 / (c_min / 2))) ≤ β := by
          refine max_le hβ8 ?_
          have hrew : 4 / (c_min / 2) = 8 / c_min := by field_simp [hc_min_pos.ne']; ring
          rw [hrew]
          exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ)))
        -- Tail 1: `∫ in (E_good β)ᶜ, F_phys β z ∂γ_Q ≤ C_tail_tot * β^(-2)`
        have hF_tail : (∫ z in (E_good β)ᶜ, F_ext β z ∂(centeredGaussProb Q)) ≤ C_tail_tot * β ^ (-(2 : ℝ)) := by
          have hFext_eq : F_ext β = F_phys β := by funext z; simp [F_ext, hβ]
          rw [hFext_eq]
          have hβ_shift : ∀ r : Fin s, β / 2 ≤ β + B_seq (s - 1 - r.val) := fun r => by
            have h1 : 2 * B_sum + 8 ≤ β :=
              (le_max_right 8 (2 * B_sum + 8)).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
            have h2 := (abs_le.mp (hB_le_sum r)).1; linarith only [h1, h2]
          have hact_lower_ball : ∀ y ∈ Metric.ball (0 : Fin D → ℝ) r₁,
              (c_min / 2) * (∑ i : Fin D, y i ^ 2) ≤
                multiLayerTrueObsAction M spec m s tags (extendPinnedGroup (exp_chart y)) :=
            multilayer_action_lower_ball_ml M spec m s tags T horth eIdx hc_min_pos hr_l2_pos
              hCtot_nn hCq4_nn (le_trans (min_le_left _ _) (min_le_left _ _))
              (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
              (le_trans (min_le_right _ _) (min_le_left _ _)) hQ_lo hball_l2 exp_chart X_of rfl
              hX_span hX_skew hX_frob_le_l2 hchart_exp htay4 hq4_bd
          have hFc_int : Integrable (F_chart β) (centeredGaussProb Q) := by
            have h1 : F_chart β = fun z => F_phys β z - (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β := by
              funext z; dsimp only [F_phys]; ring
            rw [h1]; exact hF_int.sub (integrable_const _)
          have hFc_tail : (∫ z in (E_good β)ᶜ, F_chart β z ∂(centeredGaussProb Q)) ≤
              ((2 * c₀) ^ N_sites / (J_prod 0 * gaussZ Q)) * C_ann0 * β ^ (-(2 : ℝ)) := by
            rw [hcompl_eq]
            exact multilayer_chart_annulus_tail_ml M spec m s B_seq tags Q hQ_herm hc_min_pos hr₁_pos
              (pow_nonneg (by linarith only [hc₀_pos]) _) hQ_lo exp_chart J_prod hJ_prod_0_pos
              hJ_bdd_all hact_lower_ball hβ_ann0 hβ_shift (F_chart β) rfl hFc_int
          have hconst_tail : (∫ _z in (E_good β)ᶜ, (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β
                ∂(centeredGaussProb Q)) ≤ C_ext_norm * β ^ (-(2 : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul]
            have h1 := hext_decay β hβ
            have hm1 : ((centeredGaussProb Q).real (E_good β)ᶜ) ≤ 1 := measureReal_le_one
            have hnn : 0 ≤ (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β :=
              mul_nonneg (div_nonneg (Real.rpow_nonneg hβ_pos.le _) (mul_pos hJ_prod_0_pos hZ_pos).le) hZext_nn
            nlinarith only [h1, hm1, hnn]
          have hsum_int : ∫ z in (E_good β)ᶜ, F_phys β z ∂(centeredGaussProb Q) =
              (∫ z in (E_good β)ᶜ, F_chart β z ∂(centeredGaussProb Q)) +
              (∫ _z in (E_good β)ᶜ, (β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) * Z_ext β ∂(centeredGaussProb Q)) :=
            integral_add hFc_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
          rw [hsum_int]
          have hhi_le : ((2 * c₀) ^ N_sites / (J_prod 0 * gaussZ Q)) * C_ann0 + C_ext_norm ≤ C_tail_tot := by
            have h1 : ((2 * c₀) ^ N_sites / (J_prod 0 * gaussZ Q)) * C_ann0 + C_ext_norm ≤ C_tail_hi := by
              dsimp only [C_tail_hi]; linarith only [hpart2_nn, hpartV2_nn]
            exact h1.trans (le_max_left _ _)
          have hbm2_nn : 0 ≤ β ^ (-(2 : ℝ)) := Real.rpow_nonneg hβ_pos.le _
          nlinarith only [hFc_tail, hconst_tail, hhi_le, hbm2_nn]
        -- Tail 2: `(centeredGaussProb Q (E_good β)ᶜ).toReal ≤ C_tail_tot * β^(-2)`
        have hP_bad : ((centeredGaussProb Q) (E_good β)ᶜ).toReal ≤ C_tail_tot * β ^ (-(2 : ℝ)) := by
          rw [hcompl_eq]
          have hstep := hP_bad_gen β hβ_ann2
          have hhi_le : (1 / gaussZ Q) * C_ann2 ≤ C_tail_tot :=
            (by dsimp only [C_tail_hi]; linarith only [hpart0_nn, hCext_nn, hpartV2_nn] :
              (1 / gaussZ Q) * C_ann2 ≤ C_tail_hi).trans (le_max_left _ _)
          have hbm2_nn : 0 ≤ β ^ (-(2 : ℝ)) := Real.rpow_nonneg hβ_pos.le _
          nlinarith only [hstep, hhi_le, hbm2_nn]
        -- Tail 3: `∫ in (E_good β)ᶜ, |V₂ z| ∂γ_Q ≤ C_tail_tot * β^(-2)`
        have hV2_tail : (∫ z in (E_good β)ᶜ, |V₂ z| ∂(centeredGaussProb Q)) ≤ C_tail_tot * β ^ (-(2 : ℝ)) := by
          rw [hcompl_eq]
          have hstep := hpoly_tail_gen V₂ C_V2 hCV2_pos.le hV2_cont hV2_poly_bd β hβ_ann2
          have hhi_le : (C_V2 / gaussZ Q) * C_ann2 ≤ C_tail_tot :=
            (by dsimp only [C_tail_hi]; linarith only [hpart0_nn, hCext_nn, hpart2_nn] :
              (C_V2 / gaussZ Q) * C_ann2 ≤ C_tail_hi).trans (le_max_left _ _)
          have hbm2_nn : 0 ≤ β ^ (-(2 : ℝ)) := Real.rpow_nonneg hβ_pos.le _
          nlinarith only [hstep, hhi_le, hbm2_nn]
        have htail_nn : 0 ≤ C_tail_tot * β ^ (-(2 : ℝ)) :=
          mul_nonneg hC_tail_nn (Real.rpow_nonneg hβ_pos.le _)
        have hFext_eq' : F_ext β = F_phys β := by funext z; simp only [F_ext, hβ, ↓reduceIte]
        refine ⟨hF_nn, by rw [hFext_eq']; exact hF_int, hE_meas, le_rfl,
          mul_nonneg hCK_nn (pow_nonneg hlog_pos.le 4),
          mul_nonneg hCK_nn (pow_nonneg hlog_pos.le 4), le_rfl,
          mul_nonneg (mul_nonneg hCloc_tot_nn (Real.rpow_nonneg hβ_pos.le _)) (pow_nonneg hlog_pos.le 5), le_rfl,
          fun _ _ => by simp only [abs_zero, le_refl], hV2_good, hlocal, hF_tail, le_rfl, hP_bad,
          by simp only [abs_zero, integral_zero]; exact htail_nn, hV2_tail,
          by simp only [zero_pow (by decide : 2 ≠ 0), integral_zero]; exact htail_nn⟩
      · -- Trivial regime `8 ≤ β < β_star`: `F_ext β ≡ 1`, `E_good β = ∅`!
        have hlt : β < β_star := not_le.mp hβ
        have hβ2_ge : β ^ (2 : ℝ) ≤ β_star ^ 2 := by
          rw [Real.rpow_two]; exact pow_le_pow_left₀ hβ_pos.le hlt.le 2
        have h1_le_tail : 1 ≤ C_tail_tot * β ^ (-(2 : ℝ)) := by
          have h1 : β_star ^ 2 ≤ C_tail_tot := by
            have h2 := le_max_right C_tail_hi (β_star ^ 2 * (1 + (∫ z, |V₂ z| ∂(centeredGaussProb Q)) + 1))
            have h3 : 0 ≤ ∫ z, |V₂ z| ∂(centeredGaussProb Q) := integral_nonneg fun _ => abs_nonneg _
            nlinarith only [h2, h3, sq_nonneg β_star]
          rw [Real.rpow_neg hβ_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hβ_pos 2)]
          exact hβ2_ge.trans h1
        have hV2_le_tail : (∫ z, |V₂ z| ∂(centeredGaussProb Q)) ≤ C_tail_tot * β ^ (-(2 : ℝ)) := by
          have h1 : β_star ^ 2 * (∫ z, |V₂ z| ∂(centeredGaussProb Q)) ≤ C_tail_tot := by
            have h2 := le_max_right C_tail_hi (β_star ^ 2 * (1 + (∫ z, |V₂ z| ∂(centeredGaussProb Q)) + 1))
            have h3 : 0 ≤ ∫ z, |V₂ z| ∂(centeredGaussProb Q) := integral_nonneg fun _ => abs_nonneg _
            nlinarith only [h2, h3, sq_nonneg β_star]
          rw [Real.rpow_neg hβ_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hβ_pos 2)]
          have h3 : 0 ≤ ∫ z, |V₂ z| ∂(centeredGaussProb Q) := integral_nonneg fun _ => abs_nonneg _
          nlinarith only [h1, hβ2_ge, h3]
        have hF1 : F_ext β = fun _ => (1 : ℝ) := by funext z; simp only [F_ext, hβ, ↓reduceIte]
        have hE0 : E_good β = ∅ := by simp only [E_good, hβ, ↓reduceIte]
        have htail_nn : 0 ≤ C_tail_tot * β ^ (-(2 : ℝ)) :=
          mul_nonneg hC_tail_nn (Real.rpow_nonneg hβ_pos.le _)
        refine ⟨fun z => by rw [hF1]; exact zero_le_one,
          by rw [hF1]; exact integrable_const 1,
          by rw [hE0]; exact MeasurableSet.empty, le_rfl,
          mul_nonneg hCK_nn (pow_nonneg hlog_pos.le 4),
          mul_nonneg hCK_nn (pow_nonneg hlog_pos.le 4), le_rfl,
          mul_nonneg (mul_nonneg hCloc_tot_nn (Real.rpow_nonneg hβ_pos.le _)) (pow_nonneg hlog_pos.le 5), le_rfl,
          fun _ h => by rw [hE0] at h; exact h.elim,
          fun _ h => by rw [hE0] at h; exact h.elim,
          fun _ h => by rw [hE0] at h; exact h.elim,
          by rw [hF1, hE0, Set.compl_empty, Measure.restrict_univ, integral_const, probReal_univ, one_smul]; exact h1_le_tail,
          le_rfl,
          by rw [hE0, Set.compl_empty, measure_univ, ENNReal.toReal_one]; exact h1_le_tail,
          by simp only [abs_zero, integral_zero]; exact htail_nn,
          by rw [hE0, Set.compl_empty, Measure.restrict_univ]; exact hV2_le_tail,
          by simp only [zero_pow (by decide : 2 ≠ 0), integral_zero]; exact htail_nn⟩)
  -- Conclude the exact `β → ∞` limit for `multiLayerShiftedZ`!
  refine ⟨Real.log (J_prod 0 * gaussZ Q), fun ε hε => ?_⟩
  obtain ⟨β₀, hβ₀_8, hbound⟩ := hmain_cum ε hε
  refine ⟨max β₀ β_star, hβ₀_8.trans (le_max_left _ _), fun β hβ => ?_⟩
  have hβ0 : β₀ ≤ β := le_trans (le_max_left _ _) hβ
  have hβs : β_star ≤ β := le_trans (le_max_right _ _) hβ
  have hβ8 : 8 ≤ β := hβ₀_8.trans hβ0
  have hβ_pos : 0 < β := by linarith
  have hcum := hbound β hβ0
  have hFext_eq : F_ext β = F_phys β := by funext z; simp [F_ext, hβs]
  rw [hFext_eq, (hF_phys_int_eq β hβs).2] at hcum
  have hZ_multi_pos : 0 < multiLayerShiftedZ M spec m s B_seq tags β :=
    multilayer_shiftedZ_pos_ml M spec m s hproj_meas B_seq tags β hβ_pos fun r => by
      have h1 : 2 * B_sum + 8 ≤ β :=
        (le_max_right 8 (2 * B_sum + 8)).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβs))
      have h2 := (abs_le.mp (hB_le_sum r)).1
      linarith only [h1, h2]
  have hlog_rew : -Real.log ((β ^ ((D : ℝ) / 2) / (J_prod 0 * gaussZ Q)) *
        multiLayerShiftedZ M spec m s B_seq tags β) =
      -(Real.log (multiLayerShiftedZ M spec m s B_seq tags β) -
        (Real.log (J_prod 0 * gaussZ Q) - ((D : ℝ) / 2) * Real.log β)) := by
    rw [Real.log_mul (div_pos (Real.rpow_pos_of_pos hβ_pos _) (mul_pos hJ_prod_0_pos hZ_pos)).ne' hZ_multi_pos.ne',
      Real.log_div (Real.rpow_pos_of_pos hβ_pos _).ne' (mul_pos hJ_prod_0_pos hZ_pos).ne',
      Real.log_rpow hβ_pos]
    ring
  have hEV2 : -(∫ z, V₂ z ∂(centeredGaussProb Q)) =
      (∫ z, J₂ z ∂(centeredGaussProb Q)) -
      (1 / 2 : ℝ) * (∫ z, V₄ z ∂(centeredGaussProb Q)) -
      (1 / 2 : ℝ) * ∑ r : Fin s,
        B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2) := by
    dsimp only [V₂]
    have hsum_int : Integrable (fun z => ∑ r : Fin s, B_seq (s - 1 - r.val) *
        multiLayerObsLayerQuad M spec m s r (X_of z)) (centeredGaussProb Q) :=
      integrable_finsetSum _ fun r _ => (hQr_int r).const_mul _
    have hadd_int : Integrable (fun z => (1 / 2 : ℝ) * V₄ z + (1 / 2 : ℝ) *
        ∑ r : Fin s, B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z))
        (centeredGaussProb Q) :=
      (hV4_int.const_mul (1 / 2 : ℝ)).add (hsum_int.const_mul (1 / 2 : ℝ))
    rw [integral_sub hadd_int hJ2_int,
      integral_add (hV4_int.const_mul (1 / 2 : ℝ)) (hsum_int.const_mul (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun r _ => (hQr_int r).const_mul _]
    have hQr_vals : ∀ r : Fin s,
        ∫ z, B_seq (s - 1 - r.val) * multiLayerObsLayerQuad M spec m s r (X_of z) ∂(centeredGaussProb Q) =
          B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2) := fun r => by
      rw [integral_const_mul, multiLayerGauss_obsLayerQuad_expect M spec T horth m s eIdx r]
    simp_rw [hQr_vals]; ring
  simp only [integral_zero, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at hcum
  rw [hlog_rew] at hcum
  rw [← hEV2]
  have hneg_abs : |β * (Real.log (multiLayerShiftedZ M spec m s B_seq tags β) -
        (Real.log (J_prod 0 * gaussZ Q) - ((D : ℝ) / 2) * Real.log β)) -
        -(∫ z, V₂ z ∂(centeredGaussProb Q))| =
      |β * -(Real.log (multiLayerShiftedZ M spec m s B_seq tags β) -
        (Real.log (J_prod 0 * gaussZ Q) - ((D : ℝ) / 2) * Real.log β)) -
        ∫ z, V₂ z ∂(centeredGaussProb Q)| := by
    rw [← abs_neg]; congr 1; ring
  rw [hneg_abs]; exact hcum

/-- The normalized `s`-layer shifted log-partition function obtained by dividing
`multiLayerShiftedZ M spec m s B_seq tags β` by the product of single-site observation
normalizers `obsZ M (β + B_seq (s - 1 - r))` over all `r : Fin s` and `(torusDim m L r)^2`
block sites. -/
public noncomputable def normalizedMultiLayerLogZ
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ) (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (β : ℝ) : ℝ :=
  Real.log (multiLayerShiftedZ M spec m s B_seq tags β) -
    ∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2) *
      Real.log (obsZ M (β + B_seq (s - 1 - r.val)))

/-- **Exact Shifted-Coupling Normalizer Cancellation (`v1.tex:1436–1490`):**
given the single-site normalizer asymptotics `(c_obs, A_obs)` (shared uniformly across all
periods `m`, depths `s`, coupling shifts `B_seq`, and tags — e.g., obtained once from
`obsZ_shifted_large_beta_asymp`), `normalizedMultiLayerLogZ M spec m s B_seq tags β` satisfies:
1. Exact `log β` coefficient `-((M.dim : ℝ) * (((torusDim m L (Fin.last s).val : ℝ) ^ 2) - 1) / 2)`
   (matching the bare pinned microscopic torus `torusZ M (m * L^s) β` identically!), AND
2. Exact cancellation of ALL running coupling shifts `B_seq (s - 1 - r)` at order `β⁻¹`! -/
public theorem multilayer_normalized_shifted_cancellation
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {D : ℕ} (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (c_obs A_obs : ℝ)
    (hobs : ∀ (B_h : ℝ) (ε : ℝ), 0 < ε → ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (obsZ M (β + B_h)) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
        (A_obs - ((M.dim : ℝ) / 2) * B_h)| < ε) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let X_of : (Fin D → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x : ℂ) • T a
    let J₂ : (Fin D → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin D, z i ^ 2
    let V₄ : (Fin D → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec m s (X_of z)
    let n_obs_tot : ℝ := ∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2)
    ∃ c_norm : ℝ,
      ∀ ε > 0, ∃ β₀ : ℝ, 8 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        |β * (normalizedMultiLayerLogZ M spec m s B_seq tags β -
              (c_norm - ((M.dim : ℝ) * (((torusDim m L (Fin.last s).val : ℝ) ^ 2) - 1) / 2) * Real.log β)) -
          ((∫ z, J₂ z ∂(centeredGaussProb Q)) -
            (1 / 2 : ℝ) * (∫ z, V₄ z ∂(centeredGaussProb Q)) -
            n_obs_tot * A_obs)| < ε := by
  intro Q X_of J₂ V₄ n_obs_tot
  obtain ⟨c_multi, hmulti⟩ := multilayer_true_projected_laplace_inv_beta M hM spec m s hproj_meas
    B_seq tags T hskew horth hexp hspan hclosed eIdx
  -- Exact dimension accounting: `D = M.dim * ((n_s^2 - 1) + ∑_{r < s} n_r^2)`!
  have hD_eq : (D : ℝ) = (M.dim : ℝ) * (((torusDim m L (Fin.last s).val : ℝ) ^ 2 - 1) + n_obs_tot) := by
    have hcard_D : D = Fintype.card (MultiLayerUnpinnedSite m L s) * M.dim := by
      have h := Fintype.card_congr eIdx
      simpa [Fintype.card_prod, Fintype.card_fin] using h.symm
    have hcard_sites : Fintype.card (MultiLayerUnpinnedSite m L s) + 1 =
        Fintype.card (MultiLayerSite m L s) := by
      have hcompl := Fintype.card_subtype_compl (fun p : MultiLayerSite m L s => p.1 = 0 ∧ p.2 = 0)
      have hle := Fintype.card_subtype_le (fun p : MultiLayerSite m L s => p.1 = 0 ∧ p.2 = 0)
      have h1 : Fintype.card { p : MultiLayerSite m L s // p.1 = 0 ∧ p.2 = 0 } = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨⟨0, 0⟩, ⟨rfl, rfl⟩⟩, ?_⟩
        rintro ⟨⟨r, x⟩, hr, hx⟩
        dsimp only at hr hx
        subst hr
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq hx))
      change Fintype.card { p : MultiLayerSite m L s // ¬ (p.1 = 0 ∧ p.2 = 0) } + 1 = _
      omega
    have hcard_all : (Fintype.card (MultiLayerSite m L s) : ℝ) =
        (torusDim m L (Fin.last s).val : ℝ) ^ 2 + n_obs_tot := by
      rw [Fintype.card_sigma, Fin.sum_univ_castSucc]
      simp only [TorusSite, Fintype.card_prod, ZMod.card, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
      dsimp only [n_obs_tot]
      simp_rw [← sq]
      ring
    have hcard_unp : (Fintype.card (MultiLayerUnpinnedSite m L s) : ℝ) =
        ((torusDim m L (Fin.last s).val : ℝ) ^ 2 - 1) + n_obs_tot := by
      have h : (Fintype.card (MultiLayerUnpinnedSite m L s) : ℝ) + 1 =
          (Fintype.card (MultiLayerSite m L s) : ℝ) := by exact_mod_cast hcard_sites
      linarith
    rw [hcard_D, Nat.cast_mul, hcard_unp]; ring
  refine ⟨c_multi - n_obs_tot * c_obs, fun ε hε => ?_⟩
  obtain ⟨β₁, hβ₁_8, h1⟩ := hmulti (ε / 2) (half_pos hε)
  -- Uniform threshold across all `r : Fin s` for `obsZ M (β + B_seq (s - 1 - r.val))`
  let W_tot : ℝ := n_obs_tot + 1
  have hW_pos : 0 < W_tot := by dsimp only [W_tot, n_obs_tot]; positivity
  have hobs_all : ∀ r : Fin s, ∃ β_r > 0, ∀ β ≥ β_r,
      |β * (Real.log (obsZ M (β + B_seq (s - 1 - r.val))) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
        (A_obs - ((M.dim : ℝ) / 2) * B_seq (s - 1 - r.val))| < ε / (2 * W_tot) := fun r =>
    hobs (B_seq (s - 1 - r.val)) (ε / (2 * W_tot)) (by positivity)
  choose β_r hβr_pos hβr_bd using hobs_all
  let β_obs : ℝ := ∑ r : Fin s, max 0 (β_r r)
  have hβ_obs_ge : ∀ r : Fin s, β_r r ≤ β_obs := fun r =>
    (le_max_right 0 (β_r r)).trans
      (Finset.single_le_sum (fun r' _ => le_max_left 0 (β_r r')) (Finset.mem_univ r))
  refine ⟨max β₁ β_obs, hβ₁_8.trans (le_max_left _ _), fun β hβ => ?_⟩
  have hm := h1 β (le_trans (le_max_left _ _) hβ)
  have ho : ∀ r : Fin s,
      |β * (Real.log (obsZ M (β + B_seq (s - 1 - r.val))) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
        (A_obs - ((M.dim : ℝ) / 2) * B_seq (s - 1 - r.val))| < ε / (2 * W_tot) := fun r =>
    hβr_bd r β ((hβ_obs_ge r).trans (le_trans (le_max_right _ _) hβ))
  unfold normalizedMultiLayerLogZ
  have hrew :
      β * ((Real.log (multiLayerShiftedZ M spec m s B_seq tags β) -
            ∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2) *
              Real.log (obsZ M (β + B_seq (s - 1 - r.val)))) -
          ((c_multi - n_obs_tot * c_obs) -
            ((M.dim : ℝ) * (((torusDim m L (Fin.last s).val : ℝ) ^ 2) - 1) / 2) * Real.log β)) -
        ((∫ z, J₂ z ∂(centeredGaussProb Q)) -
          (1 / 2 : ℝ) * (∫ z, V₄ z ∂(centeredGaussProb Q)) -
          n_obs_tot * A_obs) =
      (β * (Real.log (multiLayerShiftedZ M spec m s B_seq tags β) -
          (c_multi - ((D : ℝ) / 2) * Real.log β)) -
        ((∫ z, J₂ z ∂(centeredGaussProb Q)) -
          (1 / 2 : ℝ) * (∫ z, V₄ z ∂(centeredGaussProb Q)) -
          (1 / 2 : ℝ) * ∑ r : Fin s,
            B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2))) -
      ∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2) *
        (β * (Real.log (obsZ M (β + B_seq (s - 1 - r.val))) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
          (A_obs - ((M.dim : ℝ) / 2) * B_seq (s - 1 - r.val))) := by
    rw [hD_eq]
    have hsum_exp :
        ∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2) *
          (β * (Real.log (obsZ M (β + B_seq (s - 1 - r.val))) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
            (A_obs - ((M.dim : ℝ) / 2) * B_seq (s - 1 - r.val))) =
        β * (∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2) * Real.log (obsZ M (β + B_seq (s - 1 - r.val)))) -
        β * n_obs_tot * c_obs + β * ((M.dim : ℝ) / 2) * n_obs_tot * Real.log β -
        n_obs_tot * A_obs +
        (1 / 2 : ℝ) * ∑ r : Fin s, B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2) := by
      dsimp only [n_obs_tot]
      have hpt : ∀ r : Fin s,
          ((torusDim m L r.castSucc.val : ℝ) ^ 2) *
            (β * (Real.log (obsZ M (β + B_seq (s - 1 - r.val))) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
              (A_obs - ((M.dim : ℝ) / 2) * B_seq (s - 1 - r.val))) =
          β * (((torusDim m L r.castSucc.val : ℝ) ^ 2) * Real.log (obsZ M (β + B_seq (s - 1 - r.val)))) -
          β * ((torusDim m L r.castSucc.val : ℝ) ^ 2) * c_obs +
          β * ((M.dim : ℝ) / 2) * ((torusDim m L r.castSucc.val : ℝ) ^ 2) * Real.log β -
          ((torusDim m L r.castSucc.val : ℝ) ^ 2) * A_obs +
          (1 / 2 : ℝ) * (B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2)) :=
        fun r => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have h1 : ∑ r : Fin s, (β * ((torusDim m L r.castSucc.val : ℝ) ^ 2 *
            Real.log (obsZ M (β + B_seq (s - 1 - r.val)))) -
          β * (torusDim m L r.castSucc.val : ℝ) ^ 2 * c_obs +
          β * ((M.dim : ℝ) / 2) * (torusDim m L r.castSucc.val : ℝ) ^ 2 * Real.log β) =
          β * (∑ r : Fin s, (torusDim m L r.castSucc.val : ℝ) ^ 2 *
            Real.log (obsZ M (β + B_seq (s - 1 - r.val)))) -
          β * (∑ r : Fin s, (torusDim m L r.castSucc.val : ℝ) ^ 2) * c_obs +
          β * ((M.dim : ℝ) / 2) * (∑ r : Fin s, (torusDim m L r.castSucc.val : ℝ) ^ 2) * Real.log β := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [h1]
    rw [hsum_exp]; ring
  rw [hrew]
  have hobs_sum : |∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2) *
        (β * (Real.log (obsZ M (β + B_seq (s - 1 - r.val))) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
          (A_obs - ((M.dim : ℝ) / 2) * B_seq (s - 1 - r.val)))| ≤
      n_obs_tot * (ε / (2 * W_tot)) := by
    calc |∑ r : Fin s, _| ≤ ∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2) * (ε / (2 * W_tot)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_left (ho r).le (sq_nonneg _))
      _ = n_obs_tot * (ε / (2 * W_tot)) := by rw [← Finset.sum_mul]
  have hobs_lt : n_obs_tot * (ε / (2 * W_tot)) ≤ ε / 2 := by
    have h1 : n_obs_tot ≤ W_tot := by dsimp only [W_tot]; linarith
    calc n_obs_tot * (ε / (2 * W_tot)) ≤ W_tot * (ε / (2 * W_tot)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε / 2 := by field_simp [hW_pos.ne']
  have htri := abs_sub
    (β * (Real.log (multiLayerShiftedZ M spec m s B_seq tags β) -
        (c_multi - ((D : ℝ) / 2) * Real.log β)) -
      ((∫ z, J₂ z ∂(centeredGaussProb Q)) -
        (1 / 2 : ℝ) * (∫ z, V₄ z ∂(centeredGaussProb Q)) -
        (1 / 2 : ℝ) * ∑ r : Fin s,
          B_seq (s - 1 - r.val) * ((M.dim : ℝ) * (torusDim m L r.castSucc.val : ℝ) ^ 2)))
    (∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2) *
      (β * (Real.log (obsZ M (β + B_seq (s - 1 - r.val))) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
        (A_obs - ((M.dim : ℝ) / 2) * B_seq (s - 1 - r.val))))
  linarith

/-- **Doubled-Period Exact Normalizer & Shift Cancellation (`v1.tex:1490–1520`):**
in the doubled combination `4 * normalizedMultiLayerLogZ(m) - normalizedMultiLayerLogZ(2 * m)`
at common depth `s` and shared coupling shifts `B_seq`:
1. ALL running coupling shifts `B_seq (s - 1 - r)` cancel identically at order `β⁻¹`,
2. BOTH `c_obs` and `A_obs` cancel identically (since `4 * n_obs_tot(m) - n_obs_tot(2 * m) = 0`),
3. The `log β` coefficient is identically `+(3 * M.dim / 2)` (matching `4 * log Z_torus(m * L^s) - log Z_torus(2 * m * L^s)`), and
4. The order-`β⁻¹` coefficient is purely `4 * E_{γ_{Q_m}}[J₂ - (1/2) V₄] - E_{γ_{Q_{2m}}}[J₂ - (1/2) V₄]`! -/
public theorem multilayer_doubled_normalized_cancellation
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (m : ℕ) [NeZero m] (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (B_seq : ℕ → ℝ)
    (tags_m : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L)
    (tags_2m : ∀ r : Fin s, TorusSite (torusDim (2 * m) L r.castSucc.val) → Fin L × Fin L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {Dm D2m : ℕ}
    (eIdx_m : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin Dm)
    (eIdx_2m : MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim ≃ Fin D2m)
    (hobs_ex : ∃ c_obs A_obs : ℝ, ∀ (B_h : ℝ) (ε : ℝ), 0 < ε → ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (obsZ M (β + B_h)) - (c_obs - ((M.dim : ℝ) / 2) * Real.log β)) -
        (A_obs - ((M.dim : ℝ) / 2) * B_h)| < ε) :
    let Qm := multiLayerFullMatrix spec m s eIdx_m
    let Q2m := multiLayerFullMatrix spec (2 * m) s eIdx_2m
    let Xm : (Fin Dm → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_m (p, a))) r x : ℂ) • T a
    let X2m : (Fin D2m → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim (2 * m) L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_2m (p, a))) r x : ℂ) • T a
    let J2m : (Fin Dm → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin Dm, z i ^ 2
    let J22m : (Fin D2m → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin D2m, z i ^ 2
    let V4m : (Fin Dm → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec m s (Xm z)
    let V42m : (Fin D2m → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec (2 * m) s (X2m z)
    ∃ c_dbl : ℝ,
      ∀ ε > 0, ∃ β₀ : ℝ, 8 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        |β * ((4 * normalizedMultiLayerLogZ M spec m s B_seq tags_m β -
                normalizedMultiLayerLogZ M spec (2 * m) s B_seq tags_2m β) -
              (c_dbl + (3 * (M.dim : ℝ) / 2) * Real.log β)) -
          (4 * ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm))) -
            ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m))))| < ε := by
  intro Qm Q2m Xm X2m J2m J22m V4m V42m
  obtain ⟨c_obs, A_obs, hobs⟩ := hobs_ex
  obtain ⟨c_m, hm⟩ := multilayer_normalized_shifted_cancellation M hM spec m s hproj_meas
    B_seq tags_m T hskew horth hexp hspan hclosed eIdx_m c_obs A_obs hobs
  obtain ⟨c_2m, h2m⟩ := multilayer_normalized_shifted_cancellation M hM spec (2 * m) s hproj_meas
    B_seq tags_2m T hskew horth hexp hspan hclosed eIdx_2m c_obs A_obs hobs
  have hdim_2m : ∀ k : ℕ, (torusDim (2 * m) L k : ℝ) = 2 * (torusDim m L k : ℝ) := fun k => by
    have hnat : torusDim (2 * m) L k = 2 * torusDim m L k := by
      induction k with
      | zero => rfl
      | succ k ih => simp [torusDim, ih]; ring
    rw [hnat]; push_cast; ring
  have hn_obs_2m :
      (∑ r : Fin s, ((torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2)) =
      4 * (∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hdim_2m]; ring
  refine ⟨4 * c_m - c_2m, fun ε hε => ?_⟩
  obtain ⟨β₁, hβ₁_8, hb1⟩ := hm (ε / 8) (by positivity)
  obtain ⟨β₂, hβ₂_8, hb2⟩ := h2m (ε / 2) (by positivity)
  refine ⟨max β₁ β₂, hβ₁_8.trans (le_max_left _ _), fun β hβ => ?_⟩
  have h1 := hb1 β (le_trans (le_max_left _ _) hβ)
  have h2 := hb2 β (le_trans (le_max_right _ _) hβ)
  have hrew :
      β * ((4 * normalizedMultiLayerLogZ M spec m s B_seq tags_m β -
            normalizedMultiLayerLogZ M spec (2 * m) s B_seq tags_2m β) -
          ((4 * c_m - c_2m) + (3 * (M.dim : ℝ) / 2) * Real.log β)) -
        (4 * ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm))) -
          ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)))) =
      4 * (β * (normalizedMultiLayerLogZ M spec m s B_seq tags_m β -
            (c_m - ((M.dim : ℝ) * (((torusDim m L (Fin.last s).val : ℝ) ^ 2) - 1) / 2) * Real.log β)) -
          ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm)) -
            (∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2)) * A_obs)) -
      (β * (normalizedMultiLayerLogZ M spec (2 * m) s B_seq tags_2m β -
            (c_2m - ((M.dim : ℝ) * (((torusDim (2 * m) L (Fin.last s).val : ℝ) ^ 2) - 1) / 2) * Real.log β)) -
          ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)) -
            (∑ r : Fin s, ((torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2)) * A_obs)) := by
    rw [hn_obs_2m, hdim_2m (Fin.last s).val]; ring
  rw [hrew]
  have htri := abs_sub
    (4 * (β * (normalizedMultiLayerLogZ M spec m s B_seq tags_m β -
          (c_m - ((M.dim : ℝ) * (((torusDim m L (Fin.last s).val : ℝ) ^ 2) - 1) / 2) * Real.log β)) -
        ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm)) -
          (∑ r : Fin s, ((torusDim m L r.castSucc.val : ℝ) ^ 2)) * A_obs)))
    (β * (normalizedMultiLayerLogZ M spec (2 * m) s B_seq tags_2m β -
          (c_2m - ((M.dim : ℝ) * (((torusDim (2 * m) L (Fin.last s).val : ℝ) ^ 2) - 1) / 2) * Real.log β)) -
        ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)) -
          (∑ r : Fin s, ((torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2)) * A_obs))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri
  linarith

end PCMMassGap