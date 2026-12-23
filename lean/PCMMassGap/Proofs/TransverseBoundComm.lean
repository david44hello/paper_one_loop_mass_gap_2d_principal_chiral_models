-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import PCMMassGap.Proofs.TransverseBoundSetup

/-!
# The commutator of two rotations about the same axis

Rotations of the ring about one fixed axis commute. The vector fields of the joint law commute up to
the derivative of the square root of the conditional covariance. This module computes the commutator
on observables that are affine in the noise. It is constant in the noise and contains only the
matrices `E_c(u)` of `v1.tex:438`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Rules for derivatives along ring rotations -/

section RingDeriv

variable (M : PCMGroupRep) {R L : ℕ} (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
  (hu : ∀ x, IsInLieAlg M (u x))

lemma ringDeriv_hasDerivAt {f : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f)
    (ω : {x // x ∈ ringSites R L} → M.G) :
    HasDerivAt (fun s : ℝ => f (ringRotFlow M u hu s ω)) (ringDeriv M u hu f ω) 0 := by
  have h := ringSmooth_hasDerivAt_ringRot M u hu hf ω 0
  rwa [ringRotFlow_zero] at h

lemma ringDeriv_add' {f g : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f)
    (hg : RingSmooth M R L g) (ω : {x // x ∈ ringSites R L} → M.G) :
    ringDeriv M u hu (fun ω => f ω + g ω) ω = ringDeriv M u hu f ω + ringDeriv M u hu g ω :=
  ((ringDeriv_hasDerivAt M u hu hf ω).add (ringDeriv_hasDerivAt M u hu hg ω)).deriv

lemma ringDeriv_mul' {f g : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f)
    (hg : RingSmooth M R L g) (ω : {x // x ∈ ringSites R L} → M.G) :
    ringDeriv M u hu (fun ω => f ω * g ω) ω =
      ringDeriv M u hu f ω * g ω + f ω * ringDeriv M u hu g ω := by
  have h := ((ringDeriv_hasDerivAt M u hu hf ω).fun_mul (ringDeriv_hasDerivAt M u hu hg ω)).deriv
  simp only [ringRotFlow_zero] at h
  exact h

lemma ringDeriv_const_mul' (r : ℝ) {f : ({x // x ∈ ringSites R L} → M.G) → ℝ}
    (hf : RingSmooth M R L f) (ω : {x // x ∈ ringSites R L} → M.G) :
    ringDeriv M u hu (fun ω => r * f ω) ω = r * ringDeriv M u hu f ω :=
  ((ringDeriv_hasDerivAt M u hu hf ω).const_mul r).deriv

lemma ringDeriv_sum' {ι : Type*} (s : Finset ι) {f : ι → ({x // x ∈ ringSites R L} → M.G) → ℝ}
    (hf : ∀ i ∈ s, RingSmooth M R L (f i)) (ω : {x // x ∈ ringSites R L} → M.G) :
    ringDeriv M u hu (fun ω => ∑ i ∈ s, f i ω) ω = ∑ i ∈ s, ringDeriv M u hu (f i) ω :=
  (HasDerivAt.fun_sum fun i hi => ringDeriv_hasDerivAt M u hu (hf i hi) ω).deriv

/-- Derivatives along two rotations with commuting angles commute. -/
lemma ringDeriv_comm (v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hv : ∀ x, IsInLieAlg M (v x)) (huv : ∀ x, u x * v x = v x * u x)
    {f : ({x // x ∈ ringSites R L} → M.G) → ℝ} (hf : RingSmooth M R L f)
    (ω : {x // x ∈ ringSites R L} → M.G) :
    ringDeriv M u hu (ringDeriv M v hv f) ω = ringDeriv M v hv (ringDeriv M u hu f) ω := by
  rcases hf with ⟨g, heq, hd⟩
  have key : ∀ (w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (hw : ∀ x, IsInLieAlg M (w x)) (k : RingEuclid M R L → ℝ)
      (f' : ({x // x ∈ ringSites R L} → M.G) → ℝ), (∀ ω, f' ω = k (ringRho M R L ω)) →
      ∀ ω, DifferentiableAt ℝ k (ringRho M R L ω) →
        ringDeriv M w hw f' ω =
          fderiv ℝ k (ringRho M R L ω) (ringRotVecField M R L w (ringRho M R L ω)) := by
    intro w hw k f' hk ω hdk
    have hfun : (fun δ : ℝ => f' (ringRotFlow M w hw δ ω)) =
        fun δ : ℝ => k (ringRho M R L (ringRotFlow M w hw δ ω)) := funext fun δ => hk _
    have hg : HasFDerivAt k (fderiv ℝ k (ringRho M R L ω))
        (ringRho M R L (ringRotFlow M w hw 0 ω)) := by
      simpa [ringRotFlow_zero] using hdk.hasFDerivAt
    have h0 : HasDerivAt (fun δ : ℝ => f' (ringRotFlow M w hw δ ω))
        (fderiv ℝ k (ringRho M R L ω) (ringRotVecField M R L w (ringRho M R L ω))) 0 := by
      rw [hfun]; exact hg.comp_hasDerivAt (0 : ℝ) (hasDerivAt_ringRho_ringRot M w hw ω)
    exact h0.deriv
  have hfd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) (ringRho M R L ω) :=
    (hd ω).fderiv_right (by simp)
  have hfdd : DifferentiableAt ℝ (fderiv ℝ g) (ringRho M R L ω) := hfd.differentiableAt (by simp)
  have second : ∀ (w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (hw : ∀ x, IsInLieAlg M (w x)) (z : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (hz : ∀ x, IsInLieAlg M (z x)),
      ringDeriv M w hw (ringDeriv M z hz f) ω =
        fderiv ℝ (fderiv ℝ g) (ringRho M R L ω) (ringRotVecField M R L w (ringRho M R L ω))
            (ringRotVecField M R L z (ringRho M R L ω)) +
          fderiv ℝ g (ringRho M R L ω)
            (ringRotVecField M R L z (ringRotVecField M R L w (ringRho M R L ω))) := by
    intro w hw z hz
    have hH : HasFDerivAt (fun U => fderiv ℝ g U (ringRotVecField M R L z U))
        ((fderiv ℝ g (ringRho M R L ω)).comp (ringRotVecField M R L z) +
          (fderiv ℝ (fderiv ℝ g) (ringRho M R L ω)).flip
            (ringRotVecField M R L z (ringRho M R L ω))) (ringRho M R L ω) :=
      hfdd.hasFDerivAt.clm_apply (ringRotVecField M R L z).hasFDerivAt
    rw [key w hw (fun U => fderiv ℝ g U (ringRotVecField M R L z U)) _
      (fun ω' => key z hz g f heq ω' ((hd ω').differentiableAt (by simp))) ω hH.differentiableAt,
      hH.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    ring
  rw [second u hu v hv, second v hv u hu]
  have hsymm : IsSymmSndFDerivAt ℝ g (ringRho M R L ω) :=
    (hd ω).isSymmSndFDerivAt (by simp)
  have hvec : ringRotVecField M R L v (ringRotVecField M R L u (ringRho M R L ω)) =
      ringRotVecField M R L u (ringRotVecField M R L v (ringRho M R L ω)) := by
    funext x i j
    have h1 : ∀ (w z : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (U : RingEuclid M R L),
        ringRotVecField M R L w (ringRotVecField M R L z U) x i j =
          ((w x.1 * z x.1) * Matrix.of (U x)) i j := by
      intro w z U
      have h2 : Matrix.of (ringRotVecField M R L z U x) = z x.1 * Matrix.of (U x) := rfl
      change (w x.1 * Matrix.of (ringRotVecField M R L z U x)) i j = _
      rw [h2, Matrix.mul_assoc]
    rw [h1, h1, huv]
  rw [hvec, hsymm.eq]

end RingDeriv

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

/-- Ring configurations. -/
abbrev Ring : Type := {x // x ∈ ringSites X.R X.L} → M.G

/-- An observable that is affine in the noise. -/
def Aff (j0 : X.Ring → ℝ) (g : CellNoiseIdx M X.L → X.Ring → ℝ) (p : X.Om) : ℝ :=
  j0 p.1 + ∑ i, g i p.1 * p.2 i

/-- The noise translation of the direction `d`. -/
noncomputable def tr (d : ConcreteRotDir M X.R X.L) (i : CellNoiseIdx M X.L) (ω : X.Ring) : ℝ :=
  (X.L : ℝ)⁻¹ * (subcellSqrtMat M X.C X.h X.T ω i.1).mulVec
    ((d.dSu_anc i.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv i.2)

lemma sqrt_smooth (c : Fin X.L × Fin X.L) (i k : Fin (2 * M.dim)) :
    RingSmooth M X.R X.L (fun ω => subcellSqrtMat M X.C X.h X.T ω c i k) :=
  ringSmooth_subcellSqrtMat M X.hM X.hβ X.hh X.hR X.C X.T X.hskew X.horth X.hexp X.hsup c i k

lemma tr_smooth (d : ConcreteRotDir M X.R X.L) (i : CellNoiseIdx M X.L) :
    RingSmooth M X.R X.L (X.tr d i) := by
  unfold tr Matrix.mulVec dotProduct
  exact ringSmooth_mul M _ _ (ringSmooth_const M _ _ _) (ringSmooth_sum M _ _ _ _ fun k _ =>
    ringSmooth_mul M _ _ (X.sqrt_smooth i.1 _ k) (ringSmooth_const M _ _ _))

/-- Constant part of the derivative of an affine observable. -/
noncomputable def aff0 (d : ConcreteRotDir M X.R X.L) (j0 : X.Ring → ℝ)
    (g : CellNoiseIdx M X.L → X.Ring → ℝ) (ω : X.Ring) : ℝ :=
  ringDeriv M d.u d.hu j0 ω + ∑ i, X.tr d i ω * g i ω

/-- Linear part of the derivative of an affine observable. -/
noncomputable def aff1 (d : ConcreteRotDir M X.R X.L)
    (g : CellNoiseIdx M X.L → X.Ring → ℝ) (k : CellNoiseIdx M X.L) (ω : X.Ring) : ℝ :=
  ringDeriv M d.u d.hu (g k) ω + ∑ i, jointBlockSkewMat M X.L X.T d.u_anc i k * g i ω

lemma aff0_smooth (d : ConcreteRotDir M X.R X.L) {j0 : X.Ring → ℝ}
    {g : CellNoiseIdx M X.L → X.Ring → ℝ} (hj : RingSmooth M X.R X.L j0)
    (hg : ∀ i, RingSmooth M X.R X.L (g i)) : RingSmooth M X.R X.L (X.aff0 d j0 g) :=
  ringSmooth_add M _ _ (ringSmooth_ringDeriv M d.u d.hu hj)
    (ringSmooth_sum M _ _ _ _ fun i _ => ringSmooth_mul M _ _ (X.tr_smooth d i) (hg i))

lemma aff1_smooth (d : ConcreteRotDir M X.R X.L)
    {g : CellNoiseIdx M X.L → X.Ring → ℝ}
    (hg : ∀ i, RingSmooth M X.R X.L (g i)) (k : CellNoiseIdx M X.L) :
    RingSmooth M X.R X.L (X.aff1 d g k) :=
  ringSmooth_add M _ _ (ringSmooth_ringDeriv M d.u d.hu (hg k))
    (ringSmooth_sum M _ _ _ _ fun i _ => ringSmooth_mul M _ _ (ringSmooth_const M _ _ _) (hg i))

/-- The derivative of an affine observable is affine. -/
lemma D_aff (d : ConcreteRotDir M X.R X.L) {j0 : X.Ring → ℝ}
    {g : CellNoiseIdx M X.L → X.Ring → ℝ} (hj : RingSmooth M X.R X.L j0)
    (hg : ∀ i, RingSmooth M X.R X.L (g i)) :
    X.alg.D d (X.Aff j0 g) = X.Aff (X.aff0 d j0 g) (X.aff1 d g) := by
  funext p
  change jointDeriv M X.C X.h X.T d.u d.hu d.u_anc d.dSu_anc (X.Aff j0 g) p = _
  unfold jointDeriv
  have h1 : deriv (fun t : ℝ => X.Aff j0 g (ringRotFlow M d.u d.hu t p.1, p.2)) 0 =
      ringDeriv M d.u d.hu j0 p.1 + ∑ i, ringDeriv M d.u d.hu (g i) p.1 * p.2 i :=
    ((ringDeriv_hasDerivAt M d.u d.hu hj p.1).add (HasDerivAt.fun_sum fun i _ =>
      (ringDeriv_hasDerivAt M d.u d.hu (hg i) p.1).mul_const (p.2 i))).deriv
  have h2 : ∀ idx : CellNoiseIdx M X.L,
      deriv (fun s : ℝ => X.Aff j0 g (p.1, Function.update p.2 idx s)) (p.2 idx) = g idx p.1 := by
    intro idx
    have h3 : ∀ i ∈ (Finset.univ : Finset (CellNoiseIdx M X.L)),
        HasDerivAt (fun s : ℝ => g i p.1 * Function.update p.2 idx s i)
          (if i = idx then g i p.1 else 0) (p.2 idx) := by
      intro i _
      by_cases h : i = idx
      · subst h
        simpa using (hasDerivAt_id (p.2 i)).const_mul (g i p.1)
      · simpa [h] using hasDerivAt_const (p.2 idx) (g i p.1 * p.2 i)
    have h4 := ((hasDerivAt_const (p.2 idx) (j0 p.1)).add (HasDerivAt.fun_sum h3)).deriv
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add] at h4
    exact h4
  rw [h1]
  simp_rw [h2]
  unfold Aff aff0 aff1 tr
  simp only [add_mul, Finset.sum_add_distrib]
  have h5 : ∑ x : CellNoiseIdx M X.L, (∑ idx' : CellNoiseIdx M X.L,
        jointBlockSkewMat M X.L X.T d.u_anc x idx' * p.2 idx') * g x p.1 =
      ∑ k : CellNoiseIdx M X.L, (∑ i : CellNoiseIdx M X.L,
        jointBlockSkewMat M X.L X.T d.u_anc i k * g i p.1) * p.2 k := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h5]; ring

/-- Linear part of the current `J B f`. -/
noncomputable def gJ (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ)
    (i : CellNoiseIdx M X.L) (ω : X.Ring) : ℝ :=
  (X.L : ℝ)⁻¹ * (subcellSqrtMat M X.C X.h X.T ω i.1).mulVec
    ((X.anc B f i.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv i.2)

lemma J_eq_aff (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ) :
    X.J B f = X.Aff (X.j B f) (X.gJ B f) := by
  funext p
  unfold J jointCurrentOfField Aff j gJ
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma j_smooth (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ) :
    RingSmooth M X.R X.L (X.j B f) := ringSmooth_ringFieldCurrent M X.C _ _

lemma gJ_smooth (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ)
    (i : CellNoiseIdx M X.L) : RingSmooth M X.R X.L (X.gJ B f i) := by
  unfold gJ Matrix.mulVec dotProduct
  exact ringSmooth_mul M _ _ (ringSmooth_const M _ _ _) (ringSmooth_sum M _ _ _ _ fun k _ =>
    ringSmooth_mul M _ _ (X.sqrt_smooth i.1 _ k) (ringSmooth_const M _ _ _))

lemma adMatrix_smul (r : ℝ) (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i k : Fin (2 * M.dim)) :
    adMatrix M X.T (((r : ℝ) : ℂ) • U) i k = r * adMatrix M X.T U i k := by
  unfold adMatrix
  simp only [Matrix.of_apply]
  split_ifs
  · have h1 : ∀ Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        matAd (((r : ℝ) : ℂ) • U) Y = ((r : ℝ) : ℂ) • matAd U Y := by
      intro Y; unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [h1]
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  · simp

/-- Two corner rotations about the same axis commute, entry by entry. -/
lemma skew_mul_comm {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ₁ φ₂ : ℝ → ℝ → ℝ} (h₁ : X.Vanish φ₁) (h₂ : X.Vanish φ₂) (i k l : CellNoiseIdx M X.L) :
    jointBlockSkewMat M X.L X.T (X.dir ha h₁).u_anc i k *
        jointBlockSkewMat M X.L X.T (X.dir ha h₂).u_anc k l =
      jointBlockSkewMat M X.L X.T (X.dir ha h₂).u_anc i k *
        jointBlockSkewMat M X.L X.T (X.dir ha h₁).u_anc k l := by
  unfold jointBlockSkewMat
  simp only [Matrix.of_apply]
  by_cases h : i.1 = k.1
  · by_cases h' : k.1 = l.1
    · simp only [h, h', ite_true, X.u_anc_dir ha, X.adMatrix_smul]; ring
    · simp [h']
  · simp [h]

/-- The matrix `E_c(u)` is symmetric. -/
lemma Ec_symm (d : ConcreteRotDir M X.R X.L) (ω : X.Ring) (c : Fin X.L × Fin X.L)
    (i k : Fin (2 * M.dim)) : X.Ec d ω c i k = X.Ec d ω c k i := by
  have hC : ∀ i k, subcellSqrtMat M X.C X.h X.T ω c i k = subcellSqrtMat M X.C X.h X.T ω c k i := by
    intro i k
    have h := (subcellSqrtMat_spec M X.hM X.hβ X.hh X.hR X.C X.T X.hskew X.horth X.hexp X.hsup c).1 ω
    have h1 := congrFun (congrFun h.eq k) i
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hA : ∀ i k, adMatrix M X.T (d.u_anc c) i k = -adMatrix M X.T (d.u_anc c) k i :=
    adMatrix_skew M X.T X.hskew _ (d.hu_anc_skew c)
  unfold Ec
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [subcellSqrtDeriv_symm M X.hM X.hβ X.hh X.hR X.C X.T X.hskew X.horth X.hexp X.hsup d.u d.hu ω c i k]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hA i l, hA l k, hC l k, hC i l]; ring

/-- The adjoint action of the axis annihilates gradients of angles about the same axis. -/
lemma adMatrix_self {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ : ℝ → ℝ → ℝ} (hφ : X.Vanish φ) (f : Fin 2 → ℝ → ℝ → ℝ) (c : Fin X.L × Fin X.L) :
    (adMatrix M X.T ((X.dir ha hφ).u_anc c)).mulVec ((X.anc a f c) ∘ finProdFinEquiv.symm) = 0 := by
  rw [X.adMatrix_anc ha hφ ha f c]
  funext i
  have h0 : matAd a a = 0 := by unfold matAd; exact sub_self _
  simp [anc, h0, frobInner]

/-- The derivative of the noise translation, minus the corner rotation of it. -/
lemma ringDeriv_tr {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ₁ φ₂ : ℝ → ℝ → ℝ} (h₁ : X.Vanish φ₁) (h₂ : X.Vanish φ₂) (i : CellNoiseIdx M X.L)
    (ω : X.Ring) :
    ringDeriv M (X.dir ha h₁).u (X.dir ha h₁).hu (X.tr (X.dir ha h₂) i) ω -
        ∑ k, jointBlockSkewMat M X.L X.T (X.dir ha h₁).u_anc i k * X.tr (X.dir ha h₂) k ω =
      (X.L : ℝ)⁻¹ * (X.Ec (X.dir ha h₁) ω i.1).mulVec
        ((X.anc a (tbCd X.S φ₂) i.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv i.2) := by
  set d₁ := X.dir ha h₁
  set w : Fin (2 * M.dim) → ℝ := (X.anc a (tbCd X.S φ₂) i.1) ∘ finProdFinEquiv.symm with hw
  have e1 : ringDeriv M d₁.u d₁.hu (X.tr (X.dir ha h₂) i) ω =
      (X.L : ℝ)⁻¹ * ((subcellSqrtDeriv M X.C X.h X.T d₁.u d₁.hu ω i.1).mulVec w)
        (finProdFinEquiv i.2) := by
    have h3 : X.tr (X.dir ha h₂) i = fun ω => (X.L : ℝ)⁻¹ * ∑ k,
        w k * subcellSqrtMat M X.C X.h X.T ω i.1 (finProdFinEquiv i.2) k := by
      funext ω; unfold tr Matrix.mulVec dotProduct
      congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h3, ringDeriv_const_mul' M _ _ _ (ringSmooth_sum M _ _ _ _ fun k _ =>
      ringSmooth_mul M _ _ (ringSmooth_const M _ _ _) (X.sqrt_smooth i.1 _ k)),
      ringDeriv_sum' M _ _ _ fun k _ =>
        ringSmooth_mul M _ _ (ringSmooth_const M _ _ _) (X.sqrt_smooth i.1 _ k)]
    congr 1
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ringDeriv_const_mul' M _ _ _ (X.sqrt_smooth i.1 _ k), mul_comm]; rfl
  have e2 : ∑ k, jointBlockSkewMat M X.L X.T d₁.u_anc i k * X.tr (X.dir ha h₂) k ω =
      (X.L : ℝ)⁻¹ * ((adMatrix M X.T (d₁.u_anc i.1)).mulVec
        ((subcellSqrtMat M X.C X.h X.T ω i.1).mulVec w)) (finProdFinEquiv i.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
    · unfold jointBlockSkewMat tr
      simp only [Matrix.of_apply, ite_true]
      conv_rhs => rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hw]; simp only [dir]; ring
    · intro c _ hc
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold jointBlockSkewMat
      simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have e3 : (X.Ec d₁ ω i.1).mulVec w =
      (subcellSqrtDeriv M X.C X.h X.T d₁.u d₁.hu ω i.1).mulVec w -
        (adMatrix M X.T (d₁.u_anc i.1)).mulVec ((subcellSqrtMat M X.C X.h X.T ω i.1).mulVec w) := by
    unfold Ec
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hw, X.adMatrix_self ha h₁, Matrix.mulVec_zero, sub_zero]
  rw [e1, e2, e3, Pi.sub_apply]; ring

/-- The commutator of two rotations about the same axis on an affine observable. It does not depend
on the noise. -/
theorem commutator_aff {a : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ha : a ∈ X.lie)
    {φ₁ φ₂ : ℝ → ℝ → ℝ} (h₁ : X.Vanish φ₁) (h₂ : X.Vanish φ₂) {j0 : X.Ring → ℝ}
    {g : CellNoiseIdx M X.L → X.Ring → ℝ} (hj : RingSmooth M X.R X.L j0)
    (hg : ∀ i, RingSmooth M X.R X.L (g i)) (p : X.Om) :
    X.alg.D (X.dir ha h₁) (X.alg.D (X.dir ha h₂) (X.Aff j0 g)) p -
        X.alg.D (X.dir ha h₂) (X.alg.D (X.dir ha h₁) (X.Aff j0 g)) p =
      ∑ i, g i p.1 * ((X.L : ℝ)⁻¹ *
        ((X.Ec (X.dir ha h₁) p.1 i.1).mulVec
            ((X.anc a (tbCd X.S φ₂) i.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv i.2) -
          (X.Ec (X.dir ha h₂) p.1 i.1).mulVec
            ((X.anc a (tbCd X.S φ₁) i.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv i.2))) := by
  have huv : ∀ x, (X.dir ha h₁).u x * (X.dir ha h₂).u x = (X.dir ha h₂).u x * (X.dir ha h₁).u x := by
    intro x
    dsimp only [dir]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]
  have ht := fun i => X.ringDeriv_tr ha h₁ h₂ i p.1
  have ht' := fun i => X.ringDeriv_tr ha h₂ h₁ i p.1
  have hsk := X.skew_mul_comm ha h₁ h₂
  set d₁ := X.dir ha h₁ with hd₁
  set d₂ := X.dir ha h₂ with hd₂
  rw [X.D_aff d₂ hj hg, X.D_aff d₁ hj hg,
    X.D_aff d₁ (X.aff0_smooth d₂ hj hg) (X.aff1_smooth d₂ hg),
    X.D_aff d₂ (X.aff0_smooth d₁ hj hg) (X.aff1_smooth d₁ hg)]
  -- expansion of the constant part
  have hc : ∀ (d e : ConcreteRotDir M X.R X.L) (ω : X.Ring),
      X.aff0 d (X.aff0 e j0 g) (X.aff1 e g) ω =
        ringDeriv M d.u d.hu (ringDeriv M e.u e.hu j0) ω +
          ∑ i, (ringDeriv M d.u d.hu (X.tr e i) ω * g i ω + X.tr e i ω * ringDeriv M d.u d.hu (g i) ω +
            X.tr d i ω * ringDeriv M e.u e.hu (g i) ω) +
          ∑ k, g k ω * ∑ i, jointBlockSkewMat M X.L X.T e.u_anc k i * X.tr d i ω := by
    intro d e ω
    have h1 : ringDeriv M d.u d.hu (X.aff0 e j0 g) ω =
        ringDeriv M d.u d.hu (ringDeriv M e.u e.hu j0) ω +
          ∑ i, (ringDeriv M d.u d.hu (X.tr e i) ω * g i ω + X.tr e i ω * ringDeriv M d.u d.hu (g i) ω) := by
      have h2 := ringDeriv_add' M d.u d.hu (ringSmooth_ringDeriv M e.u e.hu hj)
        (ringSmooth_sum M X.R X.L Finset.univ (fun i ω => X.tr e i ω * g i ω) fun i _ =>
          ringSmooth_mul M _ _ (X.tr_smooth e i) (hg i)) ω
      rw [ringDeriv_sum' M d.u d.hu Finset.univ fun i _ =>
          ringSmooth_mul M _ _ (X.tr_smooth e i) (hg i)] at h2
      refine h2.trans ?_
      congr 1
      exact Finset.sum_congr rfl fun i _ => ringDeriv_mul' M d.u d.hu (X.tr_smooth e i) (hg i) ω
    have h3 : ∑ i, X.tr d i ω * X.aff1 e g i ω =
        ∑ i, X.tr d i ω * ringDeriv M e.u e.hu (g i) ω +
          ∑ k, g k ω * ∑ i, jointBlockSkewMat M X.L X.T e.u_anc k i * X.tr d i ω := by
      unfold aff1
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    change ringDeriv M d.u d.hu (X.aff0 e j0 g) ω + ∑ i, X.tr d i ω * X.aff1 e g i ω = _
    rw [h1, h3]
    simp_rw [Finset.sum_add_distrib]; ring
  -- expansion of the linear part
  have hl : ∀ (d e : ConcreteRotDir M X.R X.L) (k : CellNoiseIdx M X.L) (ω : X.Ring),
      X.aff1 d (X.aff1 e g) k ω =
        ringDeriv M d.u d.hu (ringDeriv M e.u e.hu (g k)) ω +
          ∑ i, (jointBlockSkewMat M X.L X.T e.u_anc i k * ringDeriv M d.u d.hu (g i) ω +
            jointBlockSkewMat M X.L X.T d.u_anc i k * ringDeriv M e.u e.hu (g i) ω) +
          ∑ l, ∑ i, g l ω * (jointBlockSkewMat M X.L X.T e.u_anc l i *
            jointBlockSkewMat M X.L X.T d.u_anc i k) := by
    intro d e k ω
    have h1 : ringDeriv M d.u d.hu (X.aff1 e g k) ω =
        ringDeriv M d.u d.hu (ringDeriv M e.u e.hu (g k)) ω +
          ∑ i, jointBlockSkewMat M X.L X.T e.u_anc i k * ringDeriv M d.u d.hu (g i) ω := by
      have h2 := ringDeriv_add' M d.u d.hu (ringSmooth_ringDeriv M e.u e.hu (hg k))
        (ringSmooth_sum M X.R X.L Finset.univ
          (fun i ω => jointBlockSkewMat M X.L X.T e.u_anc i k * g i ω) fun i _ =>
          ringSmooth_mul M _ _ (ringSmooth_const M _ _ _) (hg i)) ω
      rw [ringDeriv_sum' M d.u d.hu Finset.univ fun i _ =>
          ringSmooth_mul M _ _ (ringSmooth_const M _ _ _) (hg i)] at h2
      refine h2.trans ?_
      congr 1
      exact Finset.sum_congr rfl fun i _ => ringDeriv_const_mul' M d.u d.hu _ (hg i) ω
    have h3 : ∑ i, jointBlockSkewMat M X.L X.T d.u_anc i k * X.aff1 e g i ω =
        ∑ i, jointBlockSkewMat M X.L X.T d.u_anc i k * ringDeriv M e.u e.hu (g i) ω +
          ∑ l, ∑ i, g l ω * (jointBlockSkewMat M X.L X.T e.u_anc l i *
            jointBlockSkewMat M X.L X.T d.u_anc i k) := by
      unfold aff1
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    change ringDeriv M d.u d.hu (X.aff1 e g k) ω +
      ∑ i, jointBlockSkewMat M X.L X.T d.u_anc i k * X.aff1 e g i ω = _
    rw [h1, h3]
    simp_rw [Finset.sum_add_distrib]; ring
  have hlin : ∀ k, X.aff1 d₁ (X.aff1 d₂ g) k p.1 = X.aff1 d₂ (X.aff1 d₁ g) k p.1 := by
    intro k
    rw [hl d₁ d₂ k p.1, hl d₂ d₁ k p.1, ringDeriv_comm M d₁.u d₁.hu d₂.u d₂.hu huv (hg k) p.1]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [hsk l i k]
  unfold Aff
  simp_rw [hlin]
  rw [hc d₁ d₂ p.1, hc d₂ d₁ p.1, ringDeriv_comm M d₁.u d₁.hu d₂.u d₂.hu huv hj p.1]
  have hfin : ∀ i, g i p.1 * ((X.L : ℝ)⁻¹ *
        ((X.Ec d₁ p.1 i.1).mulVec
            ((X.anc a (tbCd X.S φ₂) i.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv i.2) -
          (X.Ec d₂ p.1 i.1).mulVec
            ((X.anc a (tbCd X.S φ₁) i.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv i.2))) =
      g i p.1 * (ringDeriv M d₁.u d₁.hu (X.tr d₂ i) p.1 -
          ∑ k, jointBlockSkewMat M X.L X.T d₁.u_anc i k * X.tr d₂ k p.1) -
        g i p.1 * (ringDeriv M d₂.u d₂.hu (X.tr d₁ i) p.1 -
          ∑ k, jointBlockSkewMat M X.L X.T d₂.u_anc i k * X.tr d₁ k p.1) := by
    intro i; rw [ht i, ht' i]; ring
  simp_rw [hfin, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∀ (d e : ConcreteRotDir M X.R X.L), ∑ i, ringDeriv M d.u d.hu (X.tr e i) p.1 * g i p.1 =
      ∑ i, g i p.1 * ringDeriv M d.u d.hu (X.tr e i) p.1 := fun d e =>
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e1, e1]; ring

end TBCell

end PCMMassGap
