-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundComm
public import PCMMassGap.Proofs.TransverseBoundAlgebra

/-!
# Gaussian moments, and the noise part of the Hessian term together with the commutator

The part of the Hessian term that is linear in the noise has no pointwise small bound. Its mean
against two currents is computed here with the second moments of the noise. Added to the commutator
term, half of the resulting terms cancel, and what remains contains the matrices `E_c(u)` of single
modes only. It is small by the factor (number of frequencies per direction) divided by `L`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

lemma smooth_of_ring {f : X.Ring → ℝ} (hf : RingSmooth M X.R X.L f) :
    X.alg.Smooth (fun p => f p.1) := jointSmoothPoly_of_ringSmooth M X.R X.L hf

lemma smooth_coord (i : CellNoiseIdx M X.L) : X.alg.Smooth (fun p => p.2 i) :=
  jointSmoothPoly_noiseCoord M X.R X.L i

lemma aff_smooth {j0 : X.Ring → ℝ} {g : CellNoiseIdx M X.L → X.Ring → ℝ}
    (hj : RingSmooth M X.R X.L j0) (hg : ∀ i, RingSmooth M X.R X.L (g i)) :
    X.alg.Smooth (X.Aff j0 g) :=
  X.alg.smooth_add (X.smooth_of_ring hj) (X.alg.smooth_sum _ fun i _ =>
    X.alg.smooth_mul (X.smooth_of_ring (hg i)) (X.smooth_coord i))

/-- Reflection of the noise preserves the joint law. -/
lemma measurePreserving_reflect :
    MeasurePreserving (fun p : X.Om => (p.1, fun i => -p.2 i)) X.mu X.mu := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_neg, ?_⟩
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    simpa using h
  have hpi : MeasurePreserving (fun (n : CellNoiseIdx M X.L → ℝ) i => -n i)
      (cellGaussianMeasure M X.L) (cellGaussianMeasure M X.L) :=
    measurePreserving_pi _ _ fun _ => hneg
  have : IsProbabilityMeasure (ringProbMeasure M X.C) := ringProbMeasure_isProb M X.hR X.hL X.C
  exact (MeasurePreserving.id (ringProbMeasure M X.C)).prod hpi

/-- An odd function of the noise has mean zero. -/
lemma integral_odd {F : X.Om → ℝ} (hF : ∀ p : X.Om, F (p.1, fun i => -p.2 i) = -F p)
    (hs : X.alg.Smooth F) : ∫ p, F p ∂X.mu = 0 := by
  have h1 : ∫ p, F (p.1, fun i => -p.2 i) ∂X.mu = ∫ p, F p ∂X.mu := by
    have hmp := X.measurePreserving_reflect
    have hm : AEStronglyMeasurable F (Measure.map (fun p : X.Om => (p.1, fun i => -p.2 i)) X.mu) := by
      rw [hmp.map_eq]; exact (X.alg.smooth_integrable hs).aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hm, hmp.map_eq]
  simp_rw [hF] at h1
  rw [integral_neg] at h1
  linarith

/-- The mean of a ring function times a product of two noise coordinates. -/
lemma integral_ring_mul_coord (f : X.Ring → ℝ) (i k : CellNoiseIdx M X.L) :
    ∫ p, f p.1 * (p.2 i * p.2 k) ∂X.mu = if i = k then ∫ p, f p.1 ∂X.mu else 0 := by
  have : IsProbabilityMeasure (ringProbMeasure M X.C) := ringProbMeasure_isProb M X.hR X.hL X.C
  have h1 : ∫ p, f p.1 * (p.2 i * p.2 k) ∂X.mu =
      (∫ ω, f ω ∂(ringProbMeasure M X.C)) * ∫ n, n i * n k ∂(cellGaussianMeasure M X.L) :=
    integral_prod_mul (μ := ringProbMeasure M X.C) (ν := cellGaussianMeasure M X.L) f
      (fun n => n i * n k)
  have h2 : ∫ p, f p.1 ∂X.mu = ∫ ω, f ω ∂(ringProbMeasure M X.C) := by
    have h := integral_prod_mul (μ := ringProbMeasure M X.C) (ν := cellGaussianMeasure M X.L) f
      (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
    exact h
  rw [h1, h2]
  by_cases h : i = k
  · subst h
    simp only [ite_true]
    have := integral_cellGaussian_coord_sq M X.L i
    simp only [sq] at this
    rw [this, mul_one]
  · simp only [h, ite_false]
    rw [integral_cellGaussian_coord_mul_ne M X.L h, mul_zero]

/-- The mean of a product of two affine observables and a linear one. -/
lemma integral_aff_aff_lin {j0 j1 : X.Ring → ℝ} {g0 g1 v : CellNoiseIdx M X.L → X.Ring → ℝ}
    (hj0 : RingSmooth M X.R X.L j0) (hj1 : RingSmooth M X.R X.L j1)
    (hg0 : ∀ i, RingSmooth M X.R X.L (g0 i)) (hg1 : ∀ i, RingSmooth M X.R X.L (g1 i))
    (hv : ∀ i, RingSmooth M X.R X.L (v i)) :
    ∫ p, X.Aff j0 g0 p * X.Aff j1 g1 p * (∑ i, v i p.1 * p.2 i) ∂X.mu =
      ∫ p, ∑ i, v i p.1 * (j0 p.1 * g1 i p.1 + j1 p.1 * g0 i p.1) ∂X.mu := by
  have sl : ∀ {g : CellNoiseIdx M X.L → X.Ring → ℝ}, (∀ i, RingSmooth M X.R X.L (g i)) →
      X.alg.Smooth (fun p => ∑ i, g i p.1 * p.2 i) := fun hg =>
    X.alg.smooth_sum _ fun i _ => X.alg.smooth_mul (X.smooth_of_ring (hg i)) (X.smooth_coord i)
  have s0 := X.smooth_of_ring hj0
  have s1 := X.smooth_of_ring hj1
  set O : X.Om → ℝ := fun p => j0 p.1 * j1 p.1 * (∑ i, v i p.1 * p.2 i) +
    (∑ i, g0 i p.1 * p.2 i) * (∑ i, g1 i p.1 * p.2 i) * (∑ i, v i p.1 * p.2 i) with hO
  have hOs : X.alg.Smooth O := X.alg.smooth_add (X.alg.smooth_mul (X.alg.smooth_mul s0 s1) (sl hv))
    (X.alg.smooth_mul (X.alg.smooth_mul (sl hg0) (sl hg1)) (sl hv))
  have hO0 : ∫ p, O p ∂X.mu = 0 := by
    refine X.integral_odd (fun p => ?_) hOs
    simp only [hO, mul_neg, Finset.sum_neg_distrib]; ring
  let c : CellNoiseIdx M X.L → CellNoiseIdx M X.L → X.Ring → ℝ := fun i k ω =>
    v i ω * (j0 ω * g1 k ω + j1 ω * g0 k ω)
  have hc : ∀ i k, RingSmooth M X.R X.L (c i k) := fun i k =>
    ringSmooth_mul M _ _ (hv i) (ringSmooth_add M _ _ (ringSmooth_mul M _ _ hj0 (hg1 k))
      (ringSmooth_mul M _ _ hj1 (hg0 k)))
  have hterm : ∀ i k, X.alg.Smooth (fun p => c i k p.1 * (p.2 i * p.2 k)) := fun i k =>
    X.alg.smooth_mul (X.smooth_of_ring (hc i k))
      (X.alg.smooth_mul (X.smooth_coord i) (X.smooth_coord k))
  have hEs : X.alg.Smooth (fun p => ∑ i, ∑ k, c i k p.1 * (p.2 i * p.2 k)) :=
    X.alg.smooth_sum _ fun i _ => X.alg.smooth_sum _ fun k _ => hterm i k
  have hdec : ∀ p : X.Om, X.Aff j0 g0 p * X.Aff j1 g1 p * (∑ i, v i p.1 * p.2 i) =
      O p + ∑ i, ∑ k, c i k p.1 * (p.2 i * p.2 k) := by
    intro p
    have h1 : ∑ i, ∑ k, c i k p.1 * (p.2 i * p.2 k) =
        (∑ i, v i p.1 * p.2 i) * (j0 p.1 * (∑ k, g1 k p.1 * p.2 k) + j1 p.1 * ∑ k, g0 k p.1 * p.2 k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [c]; ring
    rw [h1]; simp only [hO, Aff]; ring
  simp_rw [hdec]
  rw [integral_add (X.alg.smooth_integrable hOs) (X.alg.smooth_integrable hEs), hO0, zero_add,
    X.alg.integral_sum' _ fun i _ => X.alg.smooth_sum _ fun k _ => hterm i k,
    X.alg.integral_sum' _ fun i _ => X.smooth_of_ring (hc i i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [X.alg.integral_sum' _ fun k _ => hterm i k]
  simp_rw [X.integral_ring_mul_coord]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The mean of an affine observable times a ring function. -/
lemma integral_aff_ring {j0 f : X.Ring → ℝ} {g0 : CellNoiseIdx M X.L → X.Ring → ℝ}
    (hj0 : RingSmooth M X.R X.L j0) (hg0 : ∀ i, RingSmooth M X.R X.L (g0 i))
    (hf : RingSmooth M X.R X.L f) :
    ∫ p, X.Aff j0 g0 p * f p.1 ∂X.mu = ∫ p, j0 p.1 * f p.1 ∂X.mu := by
  have s1 : X.alg.Smooth (fun p => j0 p.1 * f p.1) :=
    X.alg.smooth_mul (X.smooth_of_ring hj0) (X.smooth_of_ring hf)
  have s2 : X.alg.Smooth (fun p => (∑ i, g0 i p.1 * p.2 i) * f p.1) :=
    X.alg.smooth_mul (X.alg.smooth_sum _ fun i _ =>
      X.alg.smooth_mul (X.smooth_of_ring (hg0 i)) (X.smooth_coord i)) (X.smooth_of_ring hf)
  have h0 : ∫ p, (∑ i, g0 i p.1 * p.2 i) * f p.1 ∂X.mu = 0 := by
    refine X.integral_odd (fun p => ?_) s2
    simp only [mul_neg, Finset.sum_neg_distrib, neg_mul]
  have hd : ∀ p : X.Om, X.Aff j0 g0 p * f p.1 = j0 p.1 * f p.1 + (∑ i, g0 i p.1 * p.2 i) * f p.1 :=
    fun p => by unfold Aff; ring
  simp_rw [hd]
  rw [integral_add (X.alg.smooth_integrable s1) (X.alg.smooth_integrable s2), h0, add_zero]

/-- The second moment of the constant part is at most the second moment of the observable. -/
lemma integral_const_sq_le {j0 : X.Ring → ℝ} {g0 : CellNoiseIdx M X.L → X.Ring → ℝ}
    (hj0 : RingSmooth M X.R X.L j0) (hg0 : ∀ i, RingSmooth M X.R X.L (g0 i)) :
    ∫ p, j0 p.1 ^ 2 ∂X.mu ≤ ∫ p, X.Aff j0 g0 p ^ 2 ∂X.mu := by
  have hA := X.aff_smooth hj0 hg0
  have h1 := X.integral_aff_ring hj0 hg0 hj0
  have sj := X.smooth_of_ring hj0
  have hd : ∀ p : X.Om, (X.Aff j0 g0 p - j0 p.1) ^ 2 =
      X.Aff j0 g0 p ^ 2 - 2 * (X.Aff j0 g0 p * j0 p.1) + j0 p.1 ^ 2 := fun p => by ring
  have s1 : Integrable (fun p => X.Aff j0 g0 p ^ 2) X.mu := by
    simpa only [sq] using X.alg.smooth_integrable (X.alg.smooth_mul hA hA)
  have s2 : Integrable (fun p : X.Om => 2 * (X.Aff j0 g0 p * j0 p.1)) X.mu :=
    (X.alg.smooth_integrable (X.alg.smooth_mul hA sj)).const_mul 2
  have s3 : Integrable (fun p : X.Om => j0 p.1 ^ 2) X.mu := by
    simpa only [sq] using X.alg.smooth_integrable (X.alg.smooth_mul sj sj)
  have h2 : 0 ≤ ∫ p, (X.Aff j0 g0 p - j0 p.1) ^ 2 ∂X.mu := integral_nonneg fun p => sq_nonneg _
  simp_rw [hd] at h2
  have e1 := integral_add (s1.sub s2) s3
  simp only [Pi.sub_apply] at e1
  rw [e1, integral_sub s1 s2, integral_const_mul, h1] at h2
  have h3 : ∫ p : X.Om, j0 p.1 * j0 p.1 ∂X.mu = ∫ p : X.Om, j0 p.1 ^ 2 ∂X.mu := by
    simp only [sq]
  rw [h3] at h2
  linarith

/-- The vector `L⁻¹ E_c(u) (d_S φ · a)_c`, as a function on the noise indices. -/
noncomputable def WE (d : ConcreteRotDir M X.R X.L) (a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : Fin 2 → ℝ → ℝ → ℝ) (i : CellNoiseIdx M X.L) (ω : X.Ring) : ℝ :=
  (X.L : ℝ)⁻¹ * (X.Ec d ω i.1).mulVec ((X.anc a f i.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv i.2)

lemma Ec_smooth (d : ConcreteRotDir M X.R X.L) (c : Fin X.L × Fin X.L) (i k : Fin (2 * M.dim)) :
    RingSmooth M X.R X.L (fun ω => X.Ec d ω c i k) := by
  unfold Ec
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  refine ringSmooth_sub M _ _ (ringSmooth_ringDeriv M d.u d.hu (X.sqrt_smooth c i k))
    (ringSmooth_sub M _ _ (ringSmooth_sum M _ _ _ _ fun l _ => ?_)
      (ringSmooth_sum M _ _ _ _ fun l _ => ?_))
  · exact ringSmooth_mul M _ _ (ringSmooth_const M _ _ _) (X.sqrt_smooth c l k)
  · exact ringSmooth_mul M _ _ (X.sqrt_smooth c i l) (ringSmooth_const M _ _ _)

lemma WE_smooth (d : ConcreteRotDir M X.R X.L) (a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : Fin 2 → ℝ → ℝ → ℝ) (i : CellNoiseIdx M X.L) : RingSmooth M X.R X.L (X.WE d a f i) := by
  unfold WE Matrix.mulVec dotProduct
  exact ringSmooth_mul M _ _ (ringSmooth_const M _ _ _) (ringSmooth_sum M _ _ _ _ fun k _ =>
    ringSmooth_mul M _ _ (X.Ec_smooth d i.1 _ k) (ringSmooth_const M _ _ _))

/-- The noise part of the remainder as a linear function of the noise. -/
lemma noiseErr_eq {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : Fin 2 → ℝ → ℝ → ℝ) (p : X.Om) :
    X.noiseErr ha hφ B f p = ∑ i, X.WE (X.dir ha hφ) B f i p.1 * p.2 i := by
  unfold noiseErr WE
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp finProdFinEquiv.symm]
  simp only [Equiv.apply_symm_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [X.Ec_symm (X.dir ha hφ) p.1 c l k]; ring

/-- The noise part of the Hessian term and the commutator term together. -/
theorem noise_add_commutator {ι : Type*} [Fintype ι]
    {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ι → ℝ → ℝ → ℝ} (hφ : ∀ i, X.Vanish (φ i)) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : ι → Fin 2 → ℝ → ℝ → ℝ) :
    ∑ l, ∑ i, ((∫ p, X.J B (f l) p * X.J B (f i) p *
          X.noiseErr ha (hφ l) a (tbCd X.S (φ i)) p ∂X.mu) +
        ∫ p, X.J B (f l) p *
          (X.alg.D (X.dir ha (hφ i)) (X.alg.D (X.dir ha (hφ l)) (X.J B (f i))) p -
            X.alg.D (X.dir ha (hφ l)) (X.alg.D (X.dir ha (hφ i)) (X.J B (f i))) p) ∂X.mu) =
      2 * ∫ p : X.Om, ∑ l, ∑ i, X.j B (f i) p.1 *
        ∑ k, X.gJ B (f l) k p.1 * X.WE (X.dir ha (hφ l)) a (tbCd X.S (φ i)) k p.1 ∂X.mu := by
  have hj := fun i => X.j_smooth B (f i)
  have hg := fun i k => X.gJ_smooth B (f i) k
  have hW := fun l i k => X.WE_smooth (X.dir ha (hφ l)) a (tbCd X.S (φ i)) k
  -- the three scalar products
  let q : ι → ι → ι → X.Ring → ℝ := fun m l i ω =>
    ∑ k, X.gJ B (f m) k ω * X.WE (X.dir ha (hφ l)) a (tbCd X.S (φ i)) k ω
  have hq : ∀ m l i, RingSmooth M X.R X.L (q m l i) := fun m l i =>
    ringSmooth_sum M _ _ _ _ fun k _ => ringSmooth_mul M _ _ (hg m k) (hW l i k)
  have hjq : ∀ n m l i, X.alg.Smooth (fun p => X.j B (f n) p.1 * q m l i p.1) := fun n m l i =>
    X.alg.smooth_mul (X.smooth_of_ring (hj n)) (X.smooth_of_ring (hq m l i))
  have h1 : ∀ l i, ∫ p, X.J B (f l) p * X.J B (f i) p *
      X.noiseErr ha (hφ l) a (tbCd X.S (φ i)) p ∂X.mu =
        (∫ p : X.Om, X.j B (f l) p.1 * q i l i p.1 ∂X.mu) +
          ∫ p : X.Om, X.j B (f i) p.1 * q l l i p.1 ∂X.mu := by
    intro l i
    simp_rw [X.noiseErr_eq, X.J_eq_aff]
    rw [X.integral_aff_aff_lin (hj l) (hj i) (hg l) (hg i) (hW l i),
      ← integral_add (X.alg.smooth_integrable (hjq l i l i)) (X.alg.smooth_integrable (hjq i l l i))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [q]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∀ l i, ∫ p, X.J B (f l) p *
      (X.alg.D (X.dir ha (hφ i)) (X.alg.D (X.dir ha (hφ l)) (X.J B (f i))) p -
        X.alg.D (X.dir ha (hφ l)) (X.alg.D (X.dir ha (hφ i)) (X.J B (f i))) p) ∂X.mu =
        (∫ p : X.Om, X.j B (f l) p.1 * q i i l p.1 ∂X.mu) -
          ∫ p : X.Om, X.j B (f l) p.1 * q i l i p.1 ∂X.mu := by
    intro l i
    have hc : ∀ p : X.Om, X.alg.D (X.dir ha (hφ i)) (X.alg.D (X.dir ha (hφ l)) (X.J B (f i))) p -
        X.alg.D (X.dir ha (hφ l)) (X.alg.D (X.dir ha (hφ i)) (X.J B (f i))) p =
          q i i l p.1 - q i l i p.1 := by
      intro p
      rw [X.J_eq_aff B (f i), X.commutator_aff ha (hφ i) (hφ l) (hj i) (hg i) p]
      dsimp only [q, WE]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hc, X.J_eq_aff]
    rw [X.integral_aff_ring (hj l) (hg l) (ringSmooth_sub M _ _ (hq i i l) (hq i l i)),
      ← integral_sub (X.alg.smooth_integrable (hjq l i i l)) (X.alg.smooth_integrable (hjq l i l i))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
  simp_rw [h1, h2]
  have h3 : ∀ l i, (∫ p : X.Om, X.j B (f l) p.1 * q i l i p.1 ∂X.mu) +
        (∫ p : X.Om, X.j B (f i) p.1 * q l l i p.1 ∂X.mu) +
        ((∫ p : X.Om, X.j B (f l) p.1 * q i i l p.1 ∂X.mu) -
          ∫ p : X.Om, X.j B (f l) p.1 * q i l i p.1 ∂X.mu) =
      (∫ p : X.Om, X.j B (f i) p.1 * q l l i p.1 ∂X.mu) +
        ∫ p : X.Om, X.j B (f l) p.1 * q i i l p.1 ∂X.mu := fun l i => by ring
  simp_rw [h3, Finset.sum_add_distrib]
  have h4 : ∑ l, ∑ i, ∫ p : X.Om, X.j B (f l) p.1 * q i i l p.1 ∂X.mu =
      ∑ l, ∑ i, ∫ p : X.Om, X.j B (f i) p.1 * q l l i p.1 ∂X.mu := Finset.sum_comm
  have h5 : ∫ p : X.Om, ∑ l, ∑ i, X.j B (f i) p.1 *
        ∑ k, X.gJ B (f l) k p.1 * X.WE (X.dir ha (hφ l)) a (tbCd X.S (φ i)) k p.1 ∂X.mu =
      ∑ l, ∑ i, ∫ p : X.Om, X.j B (f i) p.1 * q l l i p.1 ∂X.mu := by
    rw [X.alg.integral_sum' _ fun l _ => X.alg.smooth_sum _ fun i _ => hjq i l l i]
    exact Finset.sum_congr rfl fun l _ => X.alg.integral_sum' _ fun i _ => hjq i l l i
  rw [h4, h5]; ring

end TBCell

end PCMMassGap
