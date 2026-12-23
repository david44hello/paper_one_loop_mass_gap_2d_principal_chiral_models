-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourFreshTorus30B
import Mathlib

/-!
# Section 4: the color trace of the fresh quadratic term

For a Gaussian field that is diagonal in the colors, with the same covariance for every color, the
expectation of the exact quadratic term `stepSchurFreshQuad` is the form `torusFreshQuadForm` of a
field with values in a Hilbert space that has this covariance. The colors contribute the two numbers
`J = |∑ T_a²|²` and `W = ∑ |T_a T_b + T_b T_a|²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

section frob

variable {N : ℕ}

lemma frobInner_smul_left_sff (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((c : ℂ) • A) B = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma frobInner_smul_right_sff (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((c : ℂ) • B) = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma frobInner_sub_left_sff (A₁ A₂ B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  unfold frobInner
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

lemma frobInner_sum_left_sff {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, frobInner (A i) B := by
  unfold frobInner
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

lemma frobInner_sum_right_sff {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (B : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  unfold frobInner
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

end frob

section expect

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The function `g` is integrable with integral `v`. -/
def HasE (μ : Measure Ω) (g : Ω → ℝ) (v : ℝ) : Prop := Integrable g μ ∧ ∫ ω, g ω ∂μ = v

namespace HasE

variable {μ : Measure Ω} {g g' : Ω → ℝ} {v v' : ℝ}

lemma add (hg : HasE μ g v) (hg' : HasE μ g' v') : HasE μ (fun ω => g ω + g' ω) (v + v') :=
  ⟨hg.1.add hg'.1, by rw [integral_add hg.1 hg'.1, hg.2, hg'.2]⟩

lemma sub (hg : HasE μ g v) (hg' : HasE μ g' v') : HasE μ (fun ω => g ω - g' ω) (v - v') :=
  ⟨hg.1.sub hg'.1, by rw [integral_sub hg.1 hg'.1, hg.2, hg'.2]⟩

lemma const_mul (c : ℝ) (hg : HasE μ g v) : HasE μ (fun ω => c * g ω) (c * v) :=
  ⟨hg.1.const_mul c, by rw [integral_const_mul, hg.2]⟩

lemma div_const (hg : HasE μ g v) (c : ℝ) : HasE μ (fun ω => g ω / c) (v / c) :=
  ⟨hg.1.div_const c, by rw [integral_div, hg.2]⟩

lemma sum {ι : Type*} (S : Finset ι) {G : ι → Ω → ℝ} {c : ι → ℝ} (h : ∀ i ∈ S, HasE μ (G i) (c i)) :
    HasE μ (fun ω => ∑ i ∈ S, G i ω) (∑ i ∈ S, c i) :=
  ⟨integrable_finsetSum S fun i hi => (h i hi).1, by
    rw [integral_finsetSum S fun i hi => (h i hi).1]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2⟩

lemma congr (hg : HasE μ g v) (h : ∀ ω, g' ω = g ω) (hv : v' = v) : HasE μ g' v' := by
  rw [show g' = g from funext h, hv]; exact hg

end HasE

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)

/-- The matrix with color coordinates `g`. -/
noncomputable def colMat (g : Fin M.dim → ℝ) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ∑ a : Fin M.dim, (g a : ℂ) • T a

lemma colMat_sub_sff (g g' : Fin M.dim → ℝ) :
    colMat T (fun a => g a - g' a) = colMat T g - colMat T g' := by
  unfold colMat
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by push_cast; rw [sub_smul]

lemma colMat_sum_sff {ι : Type*} (S : Finset ι) (c : ι → ℝ) (g : ι → Fin M.dim → ℝ) :
    colMat T (fun a => ∑ i ∈ S, c i * g i a) = ∑ i ∈ S, (c i : ℂ) • colMat T (g i) := by
  unfold colMat
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]

lemma frobInner_colMat_sq_sff (g : Fin M.dim → ℝ) (G : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    frobInner (colMat T g ^ 2) G =
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, frobInner (T a * T b) G * (g a * g b) := by
  have h1 : colMat T g ^ 2 =
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((g a * g b : ℝ) : ℂ) • (T a * T b) := by
    unfold colMat
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rfl
  rw [h1, frobInner_sum_left_sff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_sum_left_sff]
  exact Finset.sum_congr rfl fun b _ => by rw [frobInner_smul_left_sff, mul_comm]

lemma lieAnticommBilin_colMat_sff (g g' : Fin M.dim → ℝ) :
    lieAnticommBilin T (colMat T g) (colMat T g') =
      ∑ c : Fin M.dim, ∑ a : Fin M.dim, ∑ b : Fin M.dim,
        frobInner (T a * T c + T c * T a) (T b * T c + T c * T b) * (g a * g' b) := by
  have h1 : ∀ (g : Fin M.dim → ℝ) (c : Fin M.dim), colMat T g * T c + T c * colMat T g =
      ∑ a : Fin M.dim, (g a : ℂ) • (T a * T c + T c * T a) := fun g c => by
    unfold colMat
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_add]
  unfold lieAnticommBilin
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h1, h1, frobInner_sum_left_sff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_sum_right_sff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [frobInner_smul_left_sff, frobInner_smul_right_sff]; ring

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The random matrix `U` and the vector `x` are the same linear combination of the field. -/
def Lnk (f : Ω → TorusSite n → Fin M.dim → ℝ) (F : TorusSite n → E)
    (U : Ω → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : E) : Prop :=
  ∃ α : TorusSite n → ℝ, (∀ ω, U ω = colMat T (fun a => ∑ y, α y * f ω y a)) ∧ x = ∑ y, α y • F y

variable {T} {f : Ω → TorusSite n → Fin M.dim → ℝ} {F : TorusSite n → E}

omit [MeasurableSpace Ω] in
lemma Lnk.base (y : TorusSite n) : Lnk T f F (fun ω => colMat T (f ω y)) (F y) := by
  classical
  refine ⟨Pi.single y 1, fun ω => ?_, ?_⟩
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

omit [MeasurableSpace Ω] in
lemma Lnk.sub {U U' : Ω → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {x x' : E}
    (h : Lnk T f F U x) (h' : Lnk T f F U' x') : Lnk T f F (fun ω => U ω - U' ω) (x - x') := by
  obtain ⟨α, hα, rfl⟩ := h
  obtain ⟨β, hβ, rfl⟩ := h'
  refine ⟨fun y => α y - β y, fun ω => ?_, ?_⟩
  · change U ω - U' ω = _
    rw [hα, hβ, ← colMat_sub_sff]
    congr 1; funext a; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  · rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ => by rw [sub_smul]

omit [MeasurableSpace Ω] in
lemma Lnk.sum {ι : Type*} (S : Finset ι) (c : ι → ℝ) {U : ι → Ω → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {x : ι → E} (h : ∀ i, Lnk T f F (U i) (x i)) :
    Lnk T f F (fun ω => ∑ i ∈ S, (c i : ℂ) • U i ω) (∑ i ∈ S, c i • x i) := by
  choose α hα hx using h
  refine ⟨fun y => ∑ i ∈ S, c i * α i y, fun ω => ?_, ?_⟩
  · simp_rw [hα]
    rw [← colMat_sum_sff]
    congr 1; funext a
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
  · simp_rw [hx, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by rw [mul_smul]

variable {μ : Measure Ω}
  (hcov : ∀ (y z : TorusSite n) (a b : Fin M.dim),
    HasE μ (fun ω => f ω y a * f ω z b) (if a = b then inner ℝ (F y) (F z) else 0))

include hcov

lemma hasE_comb_sff (α β : TorusSite n → ℝ) (a b : Fin M.dim) :
    HasE μ (fun ω => (∑ y, α y * f ω y a) * ∑ z, β z * f ω z b)
      (if a = b then inner ℝ (∑ y, α y • F y) (∑ z, β z • F z) else 0) := by
  refine (HasE.sum Finset.univ fun y _ => HasE.sum Finset.univ fun z _ =>
    (hcov y z a b).const_mul (α y * β z)).congr (fun ω => ?_) ?_
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  · split_ifs
    · rw [sum_inner]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [real_inner_smul_left, real_inner_smul_right]; ring
    · simp

/-- The Casimir trace of a square. -/
lemma Lnk.casimir {U : Ω → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {x : E} (h : Lnk T f F U x) :
    HasE μ (fun ω => frobInner (U ω ^ 2) (lieCasimirMat T)) (lieCasimirSqNorm T * inner ℝ x x) := by
  obtain ⟨α, hα, rfl⟩ := h
  refine (HasE.sum Finset.univ fun a _ => HasE.sum Finset.univ fun b _ =>
    (hasE_comb_sff hcov α α a b).const_mul (frobInner (T a * T b) (lieCasimirMat T))).congr
    (fun ω => ?_) ?_
  · rw [hα, frobInner_colMat_sq_sff]
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, ← frobInner_sum_left_sff]
    unfold lieCasimirSqNorm frobNormSq
    congr 2
    unfold lieCasimirMat; exact Finset.sum_congr rfl fun a _ => sq (T a)

/-- The color trace of the anticommutator form. -/
lemma Lnk.anticomm {U U' : Ω → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {x x' : E}
    (h : Lnk T f F U x) (h' : Lnk T f F U' x') :
    HasE μ (fun ω => lieAnticommBilin T (U ω) (U' ω)) (lieAnticommSqSum T * inner ℝ x x') := by
  obtain ⟨α, hα, rfl⟩ := h
  obtain ⟨β, hβ, rfl⟩ := h'
  refine (HasE.sum Finset.univ fun c _ => HasE.sum Finset.univ fun a _ => HasE.sum Finset.univ fun b _ =>
    (hasE_comb_sff hcov α β a b).const_mul
      (frobInner (T a * T c + T c * T a) (T b * T c + T c * T b))).congr (fun ω => ?_) ?_
  · rw [hα, hβ, lieAnticommBilin_colMat_sff]
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    unfold lieAnticommSqSum frobNormSq
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]

end expect

/-- Expectation of the exact quadratic term of one integration step. -/
theorem hasE_stepSchurFreshQuad_sff (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ) (r : Fin s)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Ω → TorusSite (torusDim m L r.castSucc.val) → Fin M.dim → ℝ)
    (F : TorusSite (torusDim m L r.castSucc.val) → E)
    (hcov : ∀ y z (a b : Fin M.dim),
      HasE μ (fun ω => f ω y a * f ω z b) (if a = b then inner ℝ (F y) (F z) else 0)) :
    HasE μ (fun ω => stepSchurFreshQuad M T fam m s r (fun Y => colMat T (f ω Y)))
      (torusFreshQuadForm fam (s - 1 - r.val) (torusDim m L r.castSucc.val)
        (lieCasimirSqNorm T) (lieAnticommSqSum T) F) := by
  have lV : ∀ y, Lnk T f F (fun ω => colMat T (f ω y)) (F y) := fun y => Lnk.base y
  have lY := fun i : TorusSite (torusDim m L r.castSucc.val * L) =>
    Lnk.sum Finset.univ (fun y => torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) i y) lV
  have lA := fun y : TorusSite (torusDim m L r.castSucc.val) =>
    Lnk.sum Finset.univ (fun i => torusQ smoothL5Profile1D L (torusDim m L r.castSucc.val) y i) lY
  have lR := fun y => (lV y).sub (lA y)
  have lL := fun y i => (lY i).sub (lA y)
  have lD := fun i j => (lY i).sub (lY j)
  unfold stepSchurFreshQuad torusFreshQuadForm
  dsimp only
  refine HasE.add (HasE.sub (HasE.div_const (HasE.sum _ fun i _ => HasE.sum _ fun j _ =>
    HasE.const_mul _ ?_) _) (HasE.const_mul _ (HasE.sum _ fun i _ => HasE.sum _ fun j _ => ?_)))
    (HasE.const_mul _ (HasE.sum _ fun y _ => HasE.sub (HasE.sub (HasE.add (HasE.const_mul _ ?_)
      (HasE.const_mul _ ?_)) (HasE.const_mul _ (HasE.sum _ fun i _ => HasE.const_mul _ ?_)))
      (HasE.sum _ fun i _ => HasE.sum _ fun j _ => HasE.const_mul _ ?_)))
  · -- the defect against the Casimir matrix
    refine (HasE.const_mul (torusC fam (s - 1 - r.val) (torusDim m L r.castSucc.val) j j)
      (((lY i).casimir hcov).sub (HasE.sum Finset.univ fun y _ => ((lV y).casimir hcov).const_mul
        (torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) i y)))).congr (fun ω => ?_) ?_
    · rw [frobInner_smul_right_sff, frobInner_sub_left_sff, frobInner_sum_left_sff]
      simp_rw [frobInner_smul_left_sff]
    · unfold torD torY
      rw [mul_sub, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun y _ => by ring
  · exact (((lD i j).anticomm hcov (lD i j)).const_mul _).congr (fun ω => rfl) (by
      unfold torY; rw [mul_assoc])
  · exact (lR y).casimir hcov
  · refine (HasE.sum Finset.univ fun i _ => ((lL y i).casimir hcov).const_mul
      (torusQ smoothL5Profile1D L (torusDim m L r.castSucc.val) y i)).congr (fun ω => ?_) ?_
    · rw [frobInner_sum_left_sff]
      simp_rw [frobInner_smul_left_sff]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold torAvg torY; ring
  · exact (lR y).anticomm hcov (lL y i)
  · exact (lL y i).anticomm hcov (lL y j)

end PCMMassGap
