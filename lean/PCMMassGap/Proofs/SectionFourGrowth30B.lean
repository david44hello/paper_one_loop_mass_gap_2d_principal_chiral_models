-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourBase30B
import Mathlib

/-!
# Section 4: integrability of the layer terms

Every term of the layer telescope is a polynomial of degree at most four in the Gaussian variables. This
file proves that such functions are integrable, and integrates the pointwise telescope of
`-(J₂ - V₄ / 2)` over the layers (`v1.tex` lines 1465-1505).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- `f` is continuous and grows at most like the `k`-th power of `1 + ‖z‖`. -/
def PolyGrowth {D : ℕ} {E : Type*} [NormedAddCommGroup E] (k : ℕ) (f : (Fin D → ℝ) → E) : Prop :=
  Continuous f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k

namespace PolyGrowth

variable {D : ℕ}

lemma mono {E : Type*} [NormedAddCommGroup E] {k l : ℕ} (hkl : k ≤ l) {f : (Fin D → ℝ) → E}
    (hf : PolyGrowth k f) : PolyGrowth l f := by
  obtain ⟨hc, C, hC, hb⟩ := hf
  refine ⟨hc, C, hC, fun z => (hb z).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hkl) hC

lemma const {E : Type*} [NormedAddCommGroup E] (k : ℕ) (c : E) :
    PolyGrowth (D := D) k (fun _ => c) :=
  mono (Nat.zero_le k) ⟨continuous_const, ‖c‖, norm_nonneg c, fun z => by simp⟩

lemma add {E : Type*} [NormedAddCommGroup E] {k : ℕ} {f g : (Fin D → ℝ) → E}
    (hf : PolyGrowth k f) (hg : PolyGrowth k g) : PolyGrowth k (fun z => f z + g z) := by
  obtain ⟨hfc, C, hC, hfb⟩ := hf
  obtain ⟨hgc, C', hC', hgb⟩ := hg
  refine ⟨hfc.add hgc, C + C', add_nonneg hC hC', fun z => ?_⟩
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖z‖) ^ k + C' * (1 + ‖z‖) ^ k := add_le_add (hfb z) (hgb z)
    _ = _ := by ring

lemma sub {E : Type*} [NormedAddCommGroup E] {k : ℕ} {f g : (Fin D → ℝ) → E}
    (hf : PolyGrowth k f) (hg : PolyGrowth k g) : PolyGrowth k (fun z => f z - g z) := by
  obtain ⟨hfc, C, hC, hfb⟩ := hf
  obtain ⟨hgc, C', hC', hgb⟩ := hg
  refine ⟨hfc.sub hgc, C + C', add_nonneg hC hC', fun z => ?_⟩
  calc ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
    _ ≤ C * (1 + ‖z‖) ^ k + C' * (1 + ‖z‖) ^ k := add_le_add (hfb z) (hgb z)
    _ = _ := by ring

lemma sum {E ι : Type*} [NormedAddCommGroup E] (S : Finset ι) {k : ℕ} {f : ι → (Fin D → ℝ) → E}
    (hf : ∀ i, PolyGrowth k (f i)) : PolyGrowth k (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const k (0 : E)
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (hf a) ih

lemma mul {R : Type*} [NormedRing R] {k l : ℕ} {f g : (Fin D → ℝ) → R}
    (hf : PolyGrowth k f) (hg : PolyGrowth l g) : PolyGrowth (k + l) (fun z => f z * g z) := by
  obtain ⟨hfc, C, hC, hfb⟩ := hf
  obtain ⟨hgc, C', hC', hgb⟩ := hg
  refine ⟨hfc.mul hgc, C * C', mul_nonneg hC hC', fun z => ?_⟩
  have hz : (0 : ℝ) ≤ 1 + ‖z‖ := by positivity
  calc ‖f z * g z‖ ≤ ‖f z‖ * ‖g z‖ := norm_mul_le _ _
    _ ≤ (C * (1 + ‖z‖) ^ k) * (C' * (1 + ‖z‖) ^ l) :=
        mul_le_mul (hfb z) (hgb z) (norm_nonneg _) (mul_nonneg hC (pow_nonneg hz k))
    _ = _ := by rw [pow_add]; ring

lemma const_mul {R : Type*} [NormedRing R] {k : ℕ} (c : R) {f : (Fin D → ℝ) → R}
    (hf : PolyGrowth k f) : PolyGrowth k (fun z => c * f z) := by
  simpa using mul (const 0 c) hf

lemma div_const {k : ℕ} {f : (Fin D → ℝ) → ℝ} (hf : PolyGrowth k f) (c : ℝ) :
    PolyGrowth k (fun z => f z / c) := by
  simpa [div_eq_inv_mul] using const_mul c⁻¹ hf

lemma star_complex {k : ℕ} {f : (Fin D → ℝ) → ℂ} (hf : PolyGrowth k f) :
    PolyGrowth k (fun z => star (f z)) := by
  obtain ⟨hfc, C, hC, hfb⟩ := hf
  exact ⟨hfc.star, C, hC, fun z => by rw [norm_star]; exact hfb z⟩

lemma re {k : ℕ} {f : (Fin D → ℝ) → ℂ} (hf : PolyGrowth k f) : PolyGrowth k (fun z => (f z).re) := by
  obtain ⟨hfc, C, hC, hfb⟩ := hf
  exact ⟨Complex.continuous_re.comp hfc, C, hC, fun z =>
    ((Real.norm_eq_abs _).le.trans (Complex.abs_re_le_norm _)).trans (hfb z)⟩

lemma ofReal {k : ℕ} {f : (Fin D → ℝ) → ℝ} (hf : PolyGrowth k f) :
    PolyGrowth k (fun z => (f z : ℂ)) := by
  obtain ⟨hfc, C, hC, hfb⟩ := hf
  exact ⟨Complex.continuous_ofReal.comp hfc, C, hC, fun z => by rw [Complex.norm_real]; exact hfb z⟩

lemma coord (i : Fin D) : PolyGrowth 1 (fun z : Fin D → ℝ => z i) :=
  ⟨continuous_apply i, 1, zero_le_one, fun z => by
    rw [one_mul, pow_one]; exact (norm_le_pi_norm z i).trans (by linarith)⟩

/-- A function of polynomial growth of degree four is integrable against a centered Gaussian. -/
lemma integrable {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hlo : ∀ v : Fin D → ℝ, c_min * (∑ i : Fin D, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    {f : (Fin D → ℝ) → ℝ} (hf : PolyGrowth 4 f) : Integrable f (centeredGaussProb Q) := by
  obtain ⟨hfc, C, hC, hfb⟩ := hf
  have hdet : 0 < Q.det := (gaussZ_exact_formula Q hQ c_min hc hlo).1
  have hinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hdet.ne')
  have h4 := (centeredGaussProb_wick_moments Q Q⁻¹ hQ c_min hc hlo hinv).2.2
  have : IsProbabilityMeasure (centeredGaussProb Q) := centeredGaussProb_isProb Q hQ c_min hc hlo
  have hdom : Integrable (fun z : Fin D → ℝ =>
      (8 * C) * (1 + ∑ i : Fin D, ∑ j : Fin D, z i * z i * z j * z j)) (centeredGaussProb Q) :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (h4 i i j j).1)).const_mul _
  refine hdom.mono' hfc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => (hfb z).trans ?_)
  have hsum : ∑ i : Fin D, ∑ j : Fin D, z i * z i * z j * z j = (∑ i : Fin D, z i ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS0 : 0 ≤ ∑ i : Fin D, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : ‖z‖ ^ 2 ≤ ∑ i : Fin D, z i ^ 2 := by
    have hz : ‖z‖ ≤ Real.sqrt (∑ i : Fin D, z i ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
        rw [Real.norm_eq_abs]
        refine Real.abs_le_sqrt ?_
        exact Finset.single_le_sum (f := fun j : Fin D => z j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    calc ‖z‖ ^ 2 ≤ Real.sqrt (∑ i : Fin D, z i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      _ = _ := Real.sq_sqrt hS0
  have hn4 : ‖z‖ ^ 4 ≤ (∑ i : Fin D, z i ^ 2) ^ 2 := by
    calc ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hn 2
  have hpow : (1 + ‖z‖) ^ 4 ≤ 8 * (1 + ‖z‖ ^ 4) := by
    nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ ^ 2 - 1), norm_nonneg z,
      mul_nonneg (norm_nonneg z) (sq_nonneg (‖z‖ - 1)), sq_nonneg (‖z‖ ^ 2 - ‖z‖)]
  rw [hsum]
  calc C * (1 + ‖z‖) ^ 4 ≤ C * (8 * (1 + (∑ i : Fin D, z i ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by ring

end PolyGrowth

/-- Every entry of a matrix-valued function has polynomial growth of degree `k`. -/
def MatGrowth {D N : ℕ} (k : ℕ) (F : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j, PolyGrowth k (fun z => F z i j)

namespace MatGrowth

variable {D N : ℕ}

lemma add {k : ℕ} {F G : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hF : MatGrowth k F) (hG : MatGrowth k G) : MatGrowth k (fun z => F z + G z) :=
  fun i j => (hF i j).add (hG i j)

lemma sub {k : ℕ} {F G : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hF : MatGrowth k F) (hG : MatGrowth k G) : MatGrowth k (fun z => F z - G z) :=
  fun i j => (hF i j).sub (hG i j)

lemma smul {k : ℕ} (c : ℂ) {F : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hF : MatGrowth k F) : MatGrowth k (fun z => c • F z) :=
  fun i j => (hF i j).const_mul c

lemma sum {ι : Type*} (S : Finset ι) {k : ℕ} {F : ι → (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hF : ∀ i, MatGrowth k (F i)) : MatGrowth k (fun z => ∑ i ∈ S, F i z) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact PolyGrowth.sum S fun a => hF a i j

lemma mul {k l : ℕ} {F G : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hF : MatGrowth k F) (hG : MatGrowth l G) : MatGrowth (k + l) (fun z => F z * G z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact PolyGrowth.sum _ fun a => (hF i a).mul (hG a j)

lemma sq {k : ℕ} {F : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hF : MatGrowth k F) :
    MatGrowth (k + k) (fun z => F z ^ 2) := by
  simpa only [pow_two] using hF.mul hF

lemma cube {k : ℕ} {F : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hF : MatGrowth k F) :
    MatGrowth (k + k + k) (fun z => F z ^ 3) := by
  simpa only [pow_succ, pow_zero, one_mul] using (hF.mul hF).mul hF

lemma frobInner {k l : ℕ} {F G : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hF : MatGrowth k F) (hG : MatGrowth l G) :
    PolyGrowth (k + l) (fun z => PCMMassGap.frobInner (F z) (G z)) := by
  unfold PCMMassGap.frobInner Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact PolyGrowth.re (PolyGrowth.sum _ fun i => PolyGrowth.sum _ fun j =>
    (PolyGrowth.star_complex (hF j i)).mul (hG j i))

end MatGrowth

/-- The matrix field of a layer is linear in the Gaussian variables. -/
lemma layerField_growth (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ} (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin (s + 1)) (x : TorusSite (torusDim m L r.val)) :
    MatGrowth 1 (fun z : Fin D → ℝ =>
      ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x : ℂ) • T a) := by
  refine MatGrowth.sum _ fun a i j => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h1 : PolyGrowth 1 (fun z : Fin D → ℝ => extendPinnedScalar (fun p => z (eIdx (p, a))) r x) := by
    unfold extendPinnedScalar
    split_ifs with h
    · exact PolyGrowth.const 1 0
    · exact PolyGrowth.coord _
  simpa using h1.ofReal.mul (PolyGrowth.const 0 (T a i j))

/-- The increment of one layer has degree at most four in the fields. -/
lemma stepSchurDelta_growth (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ) (r : Fin s) {D : ℕ}
    {V : (Fin D → ℝ) → TorusSite (torusDim m L r.castSucc.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {X : (Fin D → ℝ) → TorusSite (torusDim m L r.succ.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hV : ∀ y, MatGrowth 1 (fun z => V z y)) (hX : ∀ x, MatGrowth 1 (fun z => X z x)) :
    PolyGrowth 4 (fun z => stepSchurDelta M fam m s r (V z) (X z)) := by
  unfold stepSchurDelta
  dsimp only
  have hD : ∀ i : TorusSite (torusDim m L r.castSucc.val * L), MatGrowth 2 (fun z => X z i ^ 2 -
      ∑ y, ((torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) i y : ℝ) : ℂ) • V z y ^ 2) :=
    fun i => (hX i).sq.sub (MatGrowth.sum _ fun y => (hV y).sq.smul _)
  have hZ : ∀ i : TorusSite (torusDim m L r.castSucc.val * L), MatGrowth 1 (fun z => X z i -
      ∑ y, ((torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) i y : ℝ) : ℂ) • V z y) :=
    fun i => (hX i).sub (MatGrowth.sum _ fun y => (hV y).smul _)
  have hμ : ∀ y, MatGrowth 1 (fun z => ∑ i : TorusSite (torusDim m L r.castSucc.val * L),
      ((torusQ smoothL5Profile1D L (torusDim m L r.castSucc.val) y i : ℝ) : ℂ) • X z i) :=
    fun y => MatGrowth.sum _ fun i => (hX i).smul _
  have hS : ∀ y, MatGrowth 2 (fun z => (∑ i : TorusSite (torusDim m L r.castSucc.val * L),
      ((torusQ smoothL5Profile1D L (torusDim m L r.castSucc.val) y i : ℝ) : ℂ) • X z i ^ 2) -
      (∑ i : TorusSite (torusDim m L r.castSucc.val * L),
        ((torusQ smoothL5Profile1D L (torusDim m L r.castSucc.val) y i : ℝ) : ℂ) • X z i) ^ 2) :=
    fun y => (MatGrowth.sum _ fun i => (hX i).sq.smul _).sub (hμ y).sq
  refine PolyGrowth.add (PolyGrowth.add (PolyGrowth.div_const (PolyGrowth.sub (PolyGrowth.add
    (PolyGrowth.sum _ fun i => ?_) (PolyGrowth.const_mul _ (PolyGrowth.sum _ fun y => ?_)))
    (PolyGrowth.sum _ fun y => ?_)) _)
    (PolyGrowth.div_const (PolyGrowth.sum _ fun i => ?_) _))
    (PolyGrowth.const_mul _ (PolyGrowth.sum _ fun i => ?_))
  · exact (hD i).frobInner (MatGrowth.sum _ fun j => (hD j).smul _)
  · exact ((hV y).sub (hμ y)).sq.frobInner (hS y)
  · exact (hS y).frobInner (hS y)
  · exact (MatGrowth.sum _ fun j => (hZ j).smul _).frobInner
      ((hX i).cube.sub (MatGrowth.sum _ fun y => (hV y).cube.smul _))
  · exact ((hX i).frobInner (hX i)).mono (by norm_num)

/-- The term of the coarsest layer has degree at most four in the field. -/
lemma topBoundary_growth (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    {X : (Fin D → ℝ) → TorusSite m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hX : ∀ x, MatGrowth 1 (fun z => X z x)) :
    PolyGrowth 4 (fun z => layerQuarticE4 fam m s 0 (X z) +
      (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X z y)) := by
  unfold layerQuarticE4
  dsimp only
  refine PolyGrowth.add (PolyGrowth.add (PolyGrowth.div_const (PolyGrowth.sum _ fun i => ?_) _)
    (PolyGrowth.div_const (PolyGrowth.sum _ fun i => ?_) _))
    (PolyGrowth.const_mul _ (PolyGrowth.sum _ fun i => ?_))
  · exact (hX i).sq.frobInner (MatGrowth.sum _ fun j => (hX j).sq.smul _)
  · exact (MatGrowth.sum _ fun j => (hX j).smul _).frobInner (hX i).cube
  · exact ((hX i).frobInner (hX i)).mono (by norm_num)

/-- Linearity of the integral, in the shape used below. -/
lemma integral_two_add_sum_sfg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {f g : Ω → ℝ} {φ : ι → Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hφ : ∀ i, Integrable (φ i) μ) :
    ∫ ω, (2 * f ω + 2 * (g ω + ∑ i, φ i ω)) ∂μ =
      2 * (∫ ω, f ω ∂μ) + 2 * ((∫ ω, g ω ∂μ) + ∑ i, ∫ ω, φ i ω ∂μ) := by
  have hs : Integrable (fun ω => ∑ i, φ i ω) μ := integrable_finsetSum _ fun i _ => hφ i
  have hgs : Integrable (fun ω => g ω + ∑ i, φ i ω) μ := hg.add hs
  rw [integral_add (hf.const_mul 2) (hgs.const_mul 2), integral_const_mul, integral_const_mul,
    integral_add hg hs, integral_finsetSum _ fun i _ => hφ i]

/-- The layer telescope in expectation: `E[J₂] - E[V₄] / 2` is minus the coarsest term, minus the sum over
the layers of the constant, quadratic and quartic terms of one integration step. -/
theorem J2_sub_half_V4_expect_eq
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let X : (Fin D → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x : ℂ) • T a
    (∫ z, -(M.cG / 24) * ∑ i : Fin D, z i ^ 2 ∂(centeredGaussProb Q)) -
        (1 / 2 : ℝ) * (∫ z, multiLayerQuarticPoly M spec m s (X z) ∂(centeredGaussProb Q)) =
      -((∫ z, (layerQuarticE4 fam m s 0 (X z 0) +
          (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X z 0 y)) ∂(centeredGaussProb Q)) +
        ∑ r : Fin s, (stepSchurConst M T fam m s r +
          (∫ z, stepSchurFreshQuad M T fam m s r (X z r.castSucc) ∂(centeredGaussProb Q)) +
          (∫ z, stepSchurFreshQuart M fam m s r (X z r.castSucc) ∂(centeredGaussProb Q)))) := by
  intro Q X
  obtain ⟨c_min, hc, hlo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hherm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hX : ∀ (r : Fin (s + 1)) (x : TorusSite (torusDim m L r.val)), MatGrowth 1 (fun z => X z r x) :=
    fun r x => layerField_growth M T m s eIdx r x
  have hJ : Integrable (fun z : Fin D → ℝ => -(M.cG / 24) * ∑ i : Fin D, z i ^ 2) (centeredGaussProb Q) := by
    refine PolyGrowth.integrable hherm hc hlo (PolyGrowth.const_mul _ (PolyGrowth.sum _ fun i => ?_))
    simpa only [pow_two] using ((PolyGrowth.coord i).mul (PolyGrowth.coord i)).mono (by norm_num : 1 + 1 ≤ 4)
  have hTop : Integrable (fun z => layerQuarticE4 fam m s 0 (X z 0) +
      (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X z 0 y)) (centeredGaussProb Q) :=
    PolyGrowth.integrable hherm hc hlo (topBoundary_growth M fam m s fun x => hX 0 x)
  have hDel : ∀ r : Fin s, Integrable (fun z => stepSchurDelta M fam m s r (X z r.castSucc) (X z r.succ))
      (centeredGaussProb Q) := fun r =>
    PolyGrowth.integrable hherm hc hlo
      (stepSchurDelta_growth M fam m s r (fun y => hX r.castSucc y) (fun x => hX r.succ x))
  have hpt := fun z : Fin D → ℝ =>
    multilayer_neg_J2_half_V4_telescope_eq M hL fam spec hbwt T hskew horth m s eIdx z
  have hDelSum : Integrable (fun z => ∑ r : Fin s, stepSchurDelta M fam m s r (X z r.castSucc) (X z r.succ))
      (centeredGaussProb Q) := integrable_finsetSum _ fun r _ => hDel r
  have hV : ∀ z, multiLayerQuarticPoly M spec m s (X z) =
      2 * (-(M.cG / 24) * ∑ i : Fin D, z i ^ 2) +
      2 * ((layerQuarticE4 fam m s 0 (X z 0) + (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X z 0 y)) +
        ∑ r : Fin s, stepSchurDelta M fam m s r (X z r.castSucc) (X z r.succ)) := fun z => by
    have h := hpt z
    dsimp only at h
    dsimp only [X]
    linarith
  have hsum : (∫ z, multiLayerQuarticPoly M spec m s (X z) ∂(centeredGaussProb Q)) =
      2 * (∫ z, -(M.cG / 24) * ∑ i : Fin D, z i ^ 2 ∂(centeredGaussProb Q)) +
      2 * ((∫ z, (layerQuarticE4 fam m s 0 (X z 0) +
          (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X z 0 y)) ∂(centeredGaussProb Q)) +
        ∑ r : Fin s, ∫ z, stepSchurDelta M fam m s r (X z r.castSucc) (X z r.succ) ∂(centeredGaussProb Q)) := by
    simp_rw [hV]
    exact integral_two_add_sum_sfg hJ hTop hDel
  have hstep := fun r : Fin s =>
    multilayer_step_delta_expect_eq M hL fam hL_hist spec hbwt T hskew horth hclosed hsimple hcas m s eIdx r
  have hstep' : ∑ r : Fin s, ∫ z, stepSchurDelta M fam m s r (X z r.castSucc) (X z r.succ)
        ∂(centeredGaussProb Q) =
      ∑ r : Fin s, (stepSchurConst M T fam m s r +
        (∫ z, stepSchurFreshQuad M T fam m s r (X z r.castSucc) ∂(centeredGaussProb Q)) +
        (∫ z, stepSchurFreshQuart M fam m s r (X z r.castSucc) ∂(centeredGaussProb Q))) :=
    Finset.sum_congr rfl fun r _ => hstep r
  rw [hsum, hstep']
  ring

end PCMMassGap
