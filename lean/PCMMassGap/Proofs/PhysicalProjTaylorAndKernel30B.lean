-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.AncestralBlockKernels
public import PCMMassGap.Proofs.GeneralObsKernel
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.ExpChordAsymptotic
public import PCMMassGap.Proofs.CalibrationDrift30B

/-!
# Physical Projected Block-Observation Kernel: Constant-Input Tilted Marginals,
Uniform-Ball Tangent-Chart Taylor-4 Expansion of Nearest-Point Projection & Multi-Layer Local Action

Proves four concrete physical results directly on the actual group-target nearest-point projected
block-observation Markov kernel `oneStepTorusObsKernel` / `generalOneStepTorusObsKernel` and
the true two-branch multi-layer action `multiLayerTrueObsAction` (`v1.tex §§3–4`, `1170–1185`,
`1436–1460`), with pure standard axioms:

1. **Constant-Input Tilted Marginal Separation (`physicalObsKernel_const_input_tilted`):**
   - On any aligned constant fine configuration `U ≡ g₀`, every block mean equals `M.ρ g₀`,
     lies strictly inside `inObsTube M spec`, projects to `g₀`, and produces the exact independent
     product `Measure.pi (fun _ => obsTargetMeasure M b g₀)` whose single-site density
     `obsDensity M b g₀` is strictly maximized at `v = g₀` for every `b > 0` (rigorously
     separating the physical kernel from any input-independent Haar-marginal Gibbs kernel).
2. **Uniform-Ball Exact Cubic Tangent-Chart Expansion of `spec.proj`
   (`tubeProj_tangent_taylor3_uniform_ball`):**
   - From `tubeProj_normal_orthogonal`, skew-Hermitian/Hermitian orthogonality, `frobInner_matAd_skew`,
     `cartan_local_exp_chart`, and `exp_chord_fourth_order_uniform_ball`, proves uniformly on a
     small ball `max_p ‖X_p‖_HS ≤ R ≤ R₀` (with `M.ρ (U p) = exp (X p)`) that the block mean lies
     strictly in `inObsTube M spec` and `M.ρ (spec.proj (blockMatrixMean M spec U)) = exp Y` with:
     - **Zero quadratic error (`O(R³)`):** `‖Y - X̄‖_HS ≤ C₃ * R³` (exact skew-Hermitian parity!),
     - **Exact cubic formula (`O(R⁴)`):** `‖Y - (X̄ + Y₃ X)‖_HS ≤ C₄ * R⁴`, where `X̄ = ∑ b_p X_p`
       is the exact scalar block average `Q X` and `Y₃ X` is the orthogonal projection onto `𝔤` of
       `P₃(X) = (1/6) ∑ b_p X_p³ - (1/2) (∑ b_p X_p²) X̄ + (1/3) X̄³` (vanishing identically on
       constant blocks `X_p ≡ X₀`).
3. **Exact Uniform-Ball 4th-Order Expansion of the Physical Projected Observation Chord
   (`physicalObsChord_taylor4_uniform_ball`):**
   - Combines `tubeProj_tangent_taylor3_uniform_ball` with `exp_chord_fourth_order_uniform_ball`
     to prove uniformly for `‖V‖_HS, ‖X_p‖_HS ≤ R ≤ R₀`:
     `‖exp V - ρ(spec.proj (∑ b_p exp(X_p)))‖_HS² = ‖V - X̄‖_HS² - 2 frobInner (V - X̄) (P₃ X) - (1/12)(‖[V, X̄]‖_HS² + Re Tr((V - X̄)⁴)) + O(R⁵)`
     — exact Gaussian quadratic observation term, ZERO cubic term, explicit homogeneous quartic
     polynomial, and `O(R⁵)` uniform local remainder (`β R⁵ = O(β^{-3/2} (log β)^{5p})`).
4. **Multi-Layer True Projected Local Action Taylor-4 Expansion
   (`multilayer_true_projected_local_action_taylor4`):**
   - Sums `exp_chord_fourth_order_uniform_ball` over all microscopic torus bonds plus
     `physicalObsChord_taylor4_uniform_ball` over all `s` coarse-graining layers on any `(s + 1)`-layer
     stack `MultiLayerTorusConfig M m L s` inside the Cartan chart, proving EVERY block lies in
     `inObsTube` (eliminating all fallback tags!) and expanding `multiLayerTrueObsAction` into
     exact quadratic Gaussian form `Q_{m, s}(X)` + exact homogeneous quartic `V_{4, m, s}(X)` +
     uniform `O(R⁵)` remainder!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 0. Frobenius-Norm & Matrix-Exponential Elementary Helpers -/

private lemma frobNormSq_eq_sum_sq_30p {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2 := by
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma frobNormSq_nonneg_30p {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_sq_30p]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobNormSq_eq_zero_iff_30p {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_sum_sq_30p]
  constructor
  · intro h
    ext j i
    have hi : ∑ j' : Fin N, ‖A j' i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h
        i (Finset.mem_univ i)
    have hj : ‖A j i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro rfl; simp

private lemma frobInner_comm_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have hct : (Bᴴ * A)ᴴ = Aᴴ * B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr : ((Bᴴ * A)ᴴ).trace = starRingEnd ℂ ((Bᴴ * A).trace) := Matrix.trace_conjTranspose _
  rw [← hct, htr, Complex.conj_re]

private lemma frobInner_add_left_30p {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_sub_left_30p {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_add_right_30p {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  rw [frobInner_comm_30p, frobInner_add_left_30p, frobInner_comm_30p B A, frobInner_comm_30p C A]

private lemma frobInner_sub_right_30p {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  rw [frobInner_comm_30p, frobInner_sub_left_30p, frobInner_comm_30p B A, frobInner_comm_30p C A]

private lemma frobInner_neg_left_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (-A) B = -frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]

private lemma frobInner_smul_left_30p {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((c : ℂ) • A) B = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma frobInner_smul_right_30p {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((c : ℂ) • B) = c * frobInner A B := by
  rw [frobInner_comm_30p, frobInner_smul_left_30p, frobInner_comm_30p]

private lemma frobNormSq_add_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq
  rw [frobInner_add_left_30p, frobInner_add_right_30p, frobInner_add_right_30p,
    frobInner_comm_30p B A]
  ring

private lemma frobNormSq_sub_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq
  rw [frobInner_sub_left_30p, frobInner_sub_right_30p, frobInner_sub_right_30p,
    frobInner_comm_30p B A]
  ring

private lemma frobNormSq_neg_30p {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (-A) = frobNormSq A := by
  unfold frobNormSq; rw [frobInner_neg_left_30p, frobInner_comm_30p, frobInner_neg_left_30p, neg_neg]

private lemma frobNormSq_smul_30p {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq ((c : ℂ) • A) = c ^ 2 * frobNormSq A := by
  unfold frobNormSq; rw [frobInner_smul_left_30p, frobInner_smul_right_30p]; ring

private lemma frobInner_abs_le_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hquad : ∀ t : ℝ, 0 ≤ frobNormSq A + 2 * t * frobInner A B + t ^ 2 * frobNormSq B := by
    intro t
    have h := frobNormSq_nonneg_30p (A + (t : ℂ) • B)
    rw [frobNormSq_add_30p, frobInner_smul_right_30p, frobNormSq_smul_30p] at h
    linarith only [h]
  have hsq : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    by_cases hB : frobNormSq B = 0
    · have hB0 : B = 0 := (frobNormSq_eq_zero_iff_30p B).mp hB
      subst hB0; simp [frobInner, frobNormSq]
    · have hBp : 0 < frobNormSq B := lt_of_le_of_ne (frobNormSq_nonneg_30p B) (Ne.symm hB)
      have h := hquad (-frobInner A B / frobNormSq B)
      have hrew : frobNormSq A + 2 * (-frobInner A B / frobNormSq B) * frobInner A B +
          (-frobInner A B / frobNormSq B) ^ 2 * frobNormSq B =
          (frobNormSq A * frobNormSq B - (frobInner A B) ^ 2) / frobNormSq B := by
        field_simp [hBp.ne']; ring
      rw [hrew, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith only [h1]
      · linarith only [h2, hBp]
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (frobNormSq_nonneg_30p A)] at h1
  exact h1

private lemma frobNorm_add_le_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A + B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have hcs := frobInner_abs_le_30p A B
  have h1 : frobNormSq (A + B) ≤ (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 := by
    rw [frobNormSq_add_30p, add_sq, Real.sq_sqrt (frobNormSq_nonneg_30p A),
      Real.sq_sqrt (frobNormSq_nonneg_30p B)]
    linarith only [(abs_le.mp hcs).2]
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))

private lemma frobNorm_sub_le_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A - B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  rw [sub_eq_add_neg]
  simpa only [frobNormSq_neg_30p] using frobNorm_add_le_30p A (-B)

private lemma frobNorm_sum_le_30p {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (∑ x ∈ s, f x)) ≤ ∑ x ∈ s, Real.sqrt (frobNormSq (f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNormSq, frobInner]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobNorm_add_le_30p (f a) (∑ x ∈ s, f x)).trans (add_le_add le_rfl ih)

private lemma frobNormSq_mul_le_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  rw [frobNormSq_eq_sum_sq_30p, frobNormSq_eq_sum_sq_30p, frobNormSq_eq_sum_sq_30p]
  have hentry : ∀ j i : Fin N,
      ‖(A * B) j i‖ ^ 2 ≤ (∑ k : Fin N, ‖A j k‖ ^ 2) * (∑ k : Fin N, ‖B k i‖ ^ 2) := by
    intro j i
    rw [Matrix.mul_apply]
    have htri : ‖∑ k : Fin N, A j k * B k i‖ ≤ ∑ k : Fin N, ‖A j k‖ * ‖B k i‖ := by
      calc ‖∑ k : Fin N, A j k * B k i‖
          ≤ ∑ k : Fin N, ‖A j k * B k i‖ := norm_sum_le _ _
        _ = ∑ k : Fin N, ‖A j k‖ * ‖B k i‖ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    have hsq : ‖∑ k : Fin N, A j k * B k i‖ ^ 2 ≤ (∑ k : Fin N, ‖A j k‖ * ‖B k i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A j k‖) (fun k => ‖B k i‖))
  calc (∑ i : Fin N, ∑ j : Fin N, ‖(A * B) j i‖ ^ 2)
      ≤ ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, ‖A j k‖ ^ 2) * (∑ k : Fin N, ‖B k i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry j i
    _ = (∑ j : Fin N, ∑ k : Fin N, ‖A j k‖ ^ 2) * (∑ i : Fin N, ∑ k : Fin N, ‖B k i‖ ^ 2) := by
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ = (∑ k : Fin N, ∑ j : Fin N, ‖A j k‖ ^ 2) * (∑ i : Fin N, ∑ k : Fin N, ‖B k i‖ ^ 2) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k => ‖A j k‖ ^ 2)]

private lemma frobNorm_mul_le_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A * B)) ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  rw [← Real.sqrt_mul (frobNormSq_nonneg_30p A)]
  exact Real.sqrt_le_sqrt (frobNormSq_mul_le_30p A B)

private lemma real_smul_eq_complex_smul_30p {N : ℕ} (r : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private lemma conjTranspose_sum_30p {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    (∑ x ∈ s, f x)ᴴ = ∑ x ∈ s, (f x)ᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.conjTranspose_add, ih]

private lemma frobInner_herm_skew_zero_30p {N : ℕ} (H X : Matrix (Fin N) (Fin N) ℂ)
    (hH : Hᴴ = H) (hX : Xᴴ = -X) :
    frobInner H X = 0 := by
  unfold frobInner
  have h1 : (Hᴴ * X).trace = star ((Xᴴ * H).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 : (Xᴴ * H).trace = -(Hᴴ * X).trace := by
    rw [hX, hH, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  rw [h2, star_neg, Complex.star_def] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith only [hre]

/-- Operator-norm vs Frobenius-norm equivalence on `M_N(ℂ)`:
`‖A‖_linfty ≤ √N * ‖A‖_HS` and `‖A‖_HS ≤ N * ‖A‖_linfty`. -/
private lemma linfty_frob_equiv_30p {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    letI := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
    ‖A‖ ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq A) ∧
      Real.sqrt (frobNormSq A) ≤ (N : ℝ) * ‖A‖ := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  constructor
  · have hrow : ∀ r : Fin N, (∑ c : Fin N, ‖A r c‖) ^ 2 ≤ (N : ℝ) * frobNormSq A := by
      intro r
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ => (1 : ℝ)) (fun c => ‖A r c‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hsub : ∑ c : Fin N, ‖A r c‖ ^ 2 ≤ frobNormSq A := by
        rw [frobNormSq_eq_sum_sq_30p]
        refine Finset.sum_le_sum fun c _ => ?_
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖A j c‖) (Finset.mem_univ r)
      exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg N))
    rw [Matrix.linfty_opNorm_def]
    have hnn : 0 ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq A) := by positivity
    rw [← NNReal.coe_mk _ hnn, NNReal.coe_le_coe]
    refine Finset.sup_le fun r _ => ?_
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_mk]
    have hsq : (∑ c : Fin N, ‖A r c‖) ^ 2 ≤ (Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq A)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (frobNormSq_nonneg_30p A)]
      exact hrow r
    nlinarith only [hsq, hnn, Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N))) (fun c _ => norm_nonneg (A r c))]
  · have hsq : frobNormSq A ≤ ((N : ℝ) * ‖A‖) ^ 2 := by
      rw [frobNormSq_eq_sum_sq_30p]
      have hentry : ∀ j i : Fin N, ‖A j i‖ ≤ ‖A‖ := fun j i => by
        have hrow : (∑ c : Fin N, ‖A j c‖) ≤ ‖A‖ := by
          rw [Matrix.linfty_opNorm_def]
          have h1 : (∑ c : Fin N, ‖A j c‖₊) ≤
              Finset.univ.sup (fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) :=
            Finset.le_sup (f := fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) (Finset.mem_univ j)
          simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr h1
        exact (Finset.single_le_sum (fun c _ => norm_nonneg (A j c)) (Finset.mem_univ i)).trans hrow
      calc (∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2)
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, ‖A‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hentry j i) 2
        _ = ((N : ℝ) * ‖A‖) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg A)))

/-- Uniform 4th-order Frobenius remainder bound for `NormedSpace.exp Z`:
for ALL `Z : Matrix (Fin N) (Fin N) ℂ` with `Real.sqrt (frobNormSq Z) ≤ 1`,
`‖exp Z - (1 + Z + Z²/2 + Z³/6)‖_HS ≤ (N : ℝ) ^ 3 * Real.exp (Real.sqrt N) * ‖Z‖_HS ^ 4`! -/
private lemma exp_sub_poly3_frob_le_30p {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ)
    (hZ : Real.sqrt (frobNormSq Z) ≤ 1) :
    Real.sqrt (frobNormSq (NormedSpace.exp Z -
        (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3))) ≤
      (N : ℝ) ^ 3 * Real.exp (Real.sqrt (N : ℝ)) * (Real.sqrt (frobNormSq Z)) ^ 4 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  have hsum := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) Z
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • Z ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) Z
  have hsplit := hsumm.sum_add_tsum_nat_add 4
  have hpoly : ∑ i ∈ Finset.range 4, ((i.factorial : ℂ)⁻¹) • Z ^ i =
      1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3 := by
    have h2 : ((Nat.factorial 2 : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by norm_num [Nat.factorial]
    have h3 : ((Nat.factorial 3 : ℂ)⁻¹) = ((1 / 6 : ℝ) : ℂ) := by norm_num [Nat.factorial]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, h2, h3]
  have hdiff_eq : NormedSpace.exp Z -
        (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3) =
      ∑' k : ℕ, (((k + 4).factorial : ℂ)⁻¹) • Z ^ (k + 4) := by
    rw [hsum, ← hsplit, hpoly, add_sub_cancel_left]
  have hop_le : ‖NormedSpace.exp Z -
        (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3)‖ ≤
      Real.exp ‖Z‖ * ‖Z‖ ^ 4 := by
    rw [hdiff_eq]
    have htail_le :
        ‖∑' k : ℕ, (((k + 4).factorial : ℂ)⁻¹) • Z ^ (k + 4)‖ ≤
          ∑' k : ℕ, ‖(((k + 4).factorial : ℂ)⁻¹) • Z ^ (k + 4)‖ :=
      norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective 4)).norm
    have hterm_le : ∀ k : ℕ,
        ‖(((k + 4).factorial : ℂ)⁻¹) • Z ^ (k + 4)‖ ≤
          (‖Z‖ ^ k / (k.factorial : ℝ)) * ‖Z‖ ^ 4 := by
      intro k
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have hpow : ‖Z ^ (k + 4)‖ ≤ ‖Z‖ ^ (k + 4) := norm_pow_le' _ (by omega)
      have hfac : (k.factorial : ℝ) ≤ ((k + 4).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hinv : (((k + 4).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ :=
        inv_anti₀ (by exact_mod_cast Nat.factorial_pos k) hfac
      calc (((k + 4).factorial : ℝ))⁻¹ * ‖Z ^ (k + 4)‖
          ≤ ((k.factorial : ℝ))⁻¹ * ‖Z‖ ^ (k + 4) :=
            mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
        _ = (‖Z‖ ^ k / (k.factorial : ℝ)) * ‖Z‖ ^ 4 := by rw [pow_add]; ring
    have hexp_summ : Summable (fun k : ℕ => (‖Z‖ ^ k / (k.factorial : ℝ)) * ‖Z‖ ^ 4) :=
      (Real.summable_pow_div_factorial ‖Z‖).mul_right _
    have htsum_le := (hsumm.comp_injective (add_left_injective 4)).norm.tsum_le_tsum hterm_le hexp_summ
    have hexp_val : (∑' k : ℕ, ‖Z‖ ^ k / (k.factorial : ℝ)) = Real.exp ‖Z‖ := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [tsum_mul_right, hexp_val] at htsum_le
    exact htail_le.trans htsum_le
  have hZ_op := (linfty_frob_equiv_30p Z).1
  have hrem_frob := (linfty_frob_equiv_30p (NormedSpace.exp Z -
    (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3))).2
  have hZ_op_le : ‖Z‖ ≤ Real.sqrt (N : ℝ) :=
    hZ_op.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hZ)
  have hZ4 : ‖Z‖ ^ 4 ≤ (N : ℝ) ^ 2 * (Real.sqrt (frobNormSq Z)) ^ 4 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg Z) hZ_op 4
    rw [mul_pow, show (Real.sqrt (N : ℝ)) ^ 4 = (N : ℝ) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg N)]] at h1
    exact h1
  calc Real.sqrt (frobNormSq (NormedSpace.exp Z -
          (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3)))
      ≤ (N : ℝ) * ‖NormedSpace.exp Z -
          (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3)‖ := hrem_frob
    _ ≤ (N : ℝ) * (Real.exp ‖Z‖ * ‖Z‖ ^ 4) := mul_le_mul_of_nonneg_left hop_le (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * (Real.exp (Real.sqrt (N : ℝ)) * ((N : ℝ) ^ 2 * (Real.sqrt (frobNormSq Z)) ^ 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
        exact mul_le_mul (Real.exp_le_exp.mpr hZ_op_le) hZ4 (pow_nonneg (norm_nonneg Z) 4)
          (Real.exp_pos _).le
    _ = (N : ℝ) ^ 3 * Real.exp (Real.sqrt (N : ℝ)) * (Real.sqrt (frobNormSq Z)) ^ 4 := by ring

/-- Uniform 1st-order Frobenius bound `‖exp Z - 1‖_HS ≤ C * ‖Z‖_HS` for `‖Z‖_HS ≤ 1`. -/
private lemma exp_sub_one_frob_le_30p {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ)
    (hZ : Real.sqrt (frobNormSq Z) ≤ 1) :
    Real.sqrt (frobNormSq (NormedSpace.exp Z - 1)) ≤
      (2 + (N : ℝ) ^ 3 * Real.exp (Real.sqrt (N : ℝ))) * Real.sqrt (frobNormSq Z) := by
  have hrem := exp_sub_poly3_frob_le_30p Z hZ
  have hsplit : NormedSpace.exp Z - 1 =
      (NormedSpace.exp Z - (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3)) +
        Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3 := by abel
  rw [hsplit]
  have hn2 : Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • Z ^ 2)) ≤ (1 / 2 : ℝ) * Real.sqrt (frobNormSq Z) := by
    rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), sq]
    have h1 := frobNorm_mul_le_30p Z Z
    have h2 : Real.sqrt (frobNormSq Z) * Real.sqrt (frobNormSq Z) ≤ Real.sqrt (frobNormSq Z) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) hZ
    linarith only [h1, h2]
  have hn3 : Real.sqrt (frobNormSq (((1 / 6 : ℝ) : ℂ) • Z ^ 3)) ≤ (1 / 6 : ℝ) * Real.sqrt (frobNormSq Z) := by
    rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), pow_succ, sq]
    have h1 := (frobNorm_mul_le_30p (Z * Z) Z).trans
      (mul_le_mul_of_nonneg_right (frobNorm_mul_le_30p Z Z) (Real.sqrt_nonneg _))
    have h2 : Real.sqrt (frobNormSq Z) * Real.sqrt (frobNormSq Z) * Real.sqrt (frobNormSq Z) ≤
        Real.sqrt (frobNormSq Z) := by
      have ha : Real.sqrt (frobNormSq Z) * Real.sqrt (frobNormSq Z) ≤ Real.sqrt (frobNormSq Z) :=
        mul_le_of_le_one_right (Real.sqrt_nonneg _) hZ
      exact (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)).trans
        (mul_le_of_le_one_right (Real.sqrt_nonneg _) hZ)
    linarith only [h1, h2]
  have hZ4 : (Real.sqrt (frobNormSq Z)) ^ 4 ≤ Real.sqrt (frobNormSq Z) := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (Real.sqrt_nonneg _) hZ)
  have hrem1 : Real.sqrt (frobNormSq (NormedSpace.exp Z -
      (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3))) ≤
      (N : ℝ) ^ 3 * Real.exp (Real.sqrt (N : ℝ)) * Real.sqrt (frobNormSq Z) :=
    hrem.trans (mul_le_mul_of_nonneg_left hZ4 (by positivity))
  have ht1 := frobNorm_add_le_30p
    ((NormedSpace.exp Z - (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3)) + Z +
      ((1 / 2 : ℝ) : ℂ) • Z ^ 2)
    (((1 / 6 : ℝ) : ℂ) • Z ^ 3)
  have ht2 := frobNorm_add_le_30p
    ((NormedSpace.exp Z - (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3)) + Z)
    (((1 / 2 : ℝ) : ℂ) • Z ^ 2)
  have ht3 := frobNorm_add_le_30p
    (NormedSpace.exp Z - (1 + Z + ((1 / 2 : ℝ) : ℂ) • Z ^ 2 + ((1 / 6 : ℝ) : ℂ) • Z ^ 3)) Z
  linarith only [ht1, ht2, ht3, hrem1, hn2, hn3, Real.sqrt_nonneg (frobNormSq Z)]

/-! ### 1. Constant-Input Tilted Marginal Separation of the Physical Kernel -/

/-- **Physical observation kernel constant-input tilted marginal (`v1.tex §3`):**
on ANY aligned constant fine configuration `U ≡ g₀`:
1. `blockMatrixMean M spec (fun _ => g₀) = M.ρ g₀`, `inObsTube M spec (fun _ => g₀)`, and
   `spec.proj (M.ρ g₀) = g₀`;
2. `oneStepTorusObsKernel M spec hproj_meas m b (fun _ => g₀)` equals the exact independent
   product `Measure.pi (fun _ : TorusSite m => obsTargetMeasure M b g₀)`;
3. For every `b > 0`, the single-site output density `obsDensity M b g₀` attains its **strict
   global maximum at `v = g₀`** (`obsDensity M b g₀ v < obsDensity M b g₀ g₀` for every `v ≠ g₀`),
   rigorously distinguishing the physical observation kernel from any Haar-marginal Gibbs kernel! -/
public theorem physicalObsKernel_const_input_tilted (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (b : ℝ) (g₀ : M.G) :
    blockMatrixMean M spec (fun _ => g₀) = M.ρ g₀ ∧
    inObsTube M spec (fun _ => g₀) ∧
    spec.proj (M.ρ g₀) = g₀ ∧
    oneStepTorusObsKernel M spec hproj_meas m b (fun _ => g₀) =
      Measure.pi (fun _ : TorusSite m => obsTargetMeasure M b g₀) ∧
    (0 < b → ∀ v : M.G, v ≠ g₀ → obsDensity M b g₀ v < obsDensity M b g₀ g₀) := by
  have hmean : blockMatrixMean M spec (fun _ => g₀) = M.ρ g₀ := by
    unfold blockMatrixMean
    rw [← Finset.sum_smul]
    have hsum : (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, spec.hb_sum, Complex.ofReal_one]
    rw [hsum, one_smul]
  have htube : inObsTube M spec (fun _ => g₀) := by
    refine ⟨g₀, ?_⟩
    rw [hmean, sub_self]
    have h0 : frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 0 := by
      simp [frobNormSq, frobInner]
    rw [h0]
    exact sq_pos_of_pos spec.hδ_pos
  have hproj : spec.proj (M.ρ g₀) = g₀ := by
    have hmem : ∃ g : M.G, frobNormSq (M.ρ g₀ - M.ρ g) < spec.δ ^ 2 := by
      refine ⟨g₀, ?_⟩
      rw [sub_self]
      simp [frobNormSq, frobInner, sq_pos_of_pos spec.hδ_pos]
    have hnear := spec.proj_nearest (M.ρ g₀) hmem g₀
    rw [sub_self] at hnear
    have h0 : frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 0 := by
      simp [frobNormSq, frobInner]
    rw [h0] at hnear
    have heq0 : frobNormSq (M.ρ g₀ - M.ρ (spec.proj (M.ρ g₀))) = 0 :=
      le_antisymm hnear (frobNormSq_nonneg_30p _)
    have hmat : M.ρ g₀ - M.ρ (spec.proj (M.ρ g₀)) = 0 := (frobNormSq_eq_zero_iff_30p _).mp heq0
    exact (M.ρ_faithful (sub_eq_zero.mp hmat)).symm
  have hker : oneStepTorusObsKernel M spec hproj_meas m b (fun _ => g₀) =
      Measure.pi (fun _ : TorusSite m => obsTargetMeasure M b g₀) := by
    unfold oneStepTorusObsKernel piKernel singleBlockObsKernel
    simp only [Kernel.coe_mk, Kernel.comap_apply]
    congr 1
    ext Y
    have hblk : readTorusBlock m L Y (fun _ => g₀) = fun _ => g₀ := rfl
    rw [hblk]
    unfold singleBlockObsMeasure
    simp only [htube, ↓reduceIte, hmean, hproj]
  refine ⟨hmean, htube, hproj, hker, fun hb v hne => ?_⟩
  unfold obsDensity obsWeight
  refine div_lt_div_of_pos_right ?_ (obsZ_pos M b)
  apply Real.exp_lt_exp.mpr
  have hdist0 : M.chordDist g₀ g₀ = 0 := by
    unfold PCMGroupRep.chordDist; simp [frobNormSq, frobInner]
  have hdist_pos : 0 < M.chordDist v g₀ ^ 2 := by
    unfold PCMGroupRep.chordDist
    rw [Real.sq_sqrt (frobNormSq_nonneg_30p _)]
    refine lt_of_le_of_ne (frobNormSq_nonneg_30p _) (Ne.symm fun h0 => ?_)
    have hmat := (frobNormSq_eq_zero_iff_30p _).mp h0
    exact hne (M.ρ_faithful (sub_eq_zero.mp hmat))
  rw [hdist0]
  nlinarith only [hb, hdist_pos]

/-! ### 2. Uniform-Ball Exact Cubic Tangent-Chart Expansion of `spec.proj` -/

/-- Exact degree-3 unprojected block-mean Lie polynomial (`v1.tex:1170–1180`):
`P₃(X) = (1/6) ∑ b_p X_p³ - (1/2) (∑ b_p X_p²) X̄ + (1/3) X̄³`, where `X̄ = ∑ b_p X_p`.
Vanishes identically on every constant block `X_p ≡ X₀` (`1/6 - 1/2 + 1/3 = 0`)! -/
noncomputable def blockProjCubicRaw {N L : ℕ} (b_wt : (Fin L × Fin L) → ℝ)
    (X : (Fin L × Fin L) → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let Xbar := ∑ p : Fin L × Fin L, (b_wt p : ℂ) • X p
  let S₂ := ((1 / 2 : ℝ) : ℂ) • ∑ p : Fin L × Fin L, (b_wt p : ℂ) • (X p) ^ 2
  let S₃ := ((1 / 6 : ℝ) : ℂ) • ∑ p : Fin L × Fin L, (b_wt p : ℂ) • (X p) ^ 3
  S₃ - S₂ * Xbar + ((1 / 3 : ℝ) : ℂ) • Xbar ^ 3

/-- Orthogonal projection of `blockProjCubicRaw` onto the Lie algebra `span ℝ (range T)`. -/
noncomputable def blockProjCubicLie {N d L : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (b_wt : (Fin L × Fin L) → ℝ)
    (X : (Fin L × Fin L) → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ a : Fin d, ((frobInner (blockProjCubicRaw b_wt X) (T a) : ℝ) : ℂ) • T a

/-- Exact constant-block vanishing of `blockProjCubicRaw` and `blockProjCubicLie`:
when `X p = X₀` for all `p` and `∑ b_p = 1`, `P₃(X) = 0` and `Y₃(X) = 0` identically! -/
public lemma blockProjCubicRaw_const {N L : ℕ} (b_wt : (Fin L × Fin L) → ℝ)
    (hsum : ∑ p : Fin L × Fin L, b_wt p = 1) (X₀ : Matrix (Fin N) (Fin N) ℂ) :
    blockProjCubicRaw b_wt (fun _ => X₀) = 0 := by
  unfold blockProjCubicRaw
  have h1 : (∑ p : Fin L × Fin L, (b_wt p : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  have hXbar : (∑ p : Fin L × Fin L, (b_wt p : ℂ) • X₀) = X₀ := by
    rw [← Finset.sum_smul, h1, one_smul]
  have hS2 : (∑ p : Fin L × Fin L, (b_wt p : ℂ) • X₀ ^ 2) = X₀ ^ 2 := by
    rw [← Finset.sum_smul, h1, one_smul]
  have hS3 : (∑ p : Fin L × Fin L, (b_wt p : ℂ) • X₀ ^ 3) = X₀ ^ 3 := by
    rw [← Finset.sum_smul, h1, one_smul]
  have hmul3 : X₀ ^ 2 * X₀ = X₀ ^ 3 := (pow_succ X₀ 2).symm
  simp only [hXbar, hS2, hS3, Matrix.smul_mul, hmul3]
  rw [← sub_smul, ← add_smul]
  have hcoeff : ((1 / 6 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) + ((1 / 3 : ℝ) : ℂ) = 0 := by
    push_cast; norm_num
  rw [hcoeff, zero_smul]

/-- Helper: any matrix in `Submodule.span ℝ (Set.range T)` expands uniquely in the orthonormal
basis `T` with exact Parseval identity `frobNormSq Z = ∑ a, (frobInner Z (T a))²`. -/
private lemma span_expand_and_parseval_30p {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ Submodule.span ℝ (Set.range T)) :
    Z = ∑ a : Fin d, ((frobInner Z (T a) : ℝ) : ℂ) • T a ∧
    frobNormSq Z = ∑ a : Fin d, (frobInner Z (T a)) ^ 2 := by
  have hex : ∃ c : Fin d → ℝ, Z = ∑ a : Fin d, (c a : ℂ) • T a := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨a, rfl⟩
      refine ⟨fun b => if b = a then 1 else 0, ?_⟩
      simp [Finset.sum_ite_eq']
    · exact ⟨fun _ => 0, by simp⟩
    · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
      refine ⟨fun a => cx a + cy a, ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by push_cast; rw [add_smul]
    · rintro r x _ ⟨cx, rfl⟩
      refine ⟨fun a => r * cx a, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [real_smul_eq_complex_smul_30p, smul_smul]; push_cast; rfl
  rcases hex with ⟨c, rfl⟩
  have hinner : ∀ b : Fin d, frobInner (∑ a : Fin d, (c a : ℂ) • T a) (T b) = c b := by
    intro b
    have hsum_in : ∀ (s : Finset (Fin d)) (f : Fin d → Matrix (Fin N) (Fin N) ℂ),
        frobInner (∑ a ∈ s, f a) (T b) = ∑ a ∈ s, frobInner (f a) (T b) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp [frobInner]
      | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, frobInner_add_left_30p, ih]
    rw [hsum_in]
    simp only [frobInner_smul_left_30p, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hre : (∑ a : Fin d, (c a : ℂ) • T a) =
      ∑ a : Fin d, ((frobInner (∑ a' : Fin d, (c a' : ℂ) • T a') (T a) : ℝ) : ℂ) • T a :=
    Finset.sum_congr rfl fun a _ => by rw [hinner a]
  refine ⟨hre, ?_⟩
  have hsum_in2 : ∀ (s : Finset (Fin d)) (f : Fin d → Matrix (Fin N) (Fin N) ℂ)
      (W : Matrix (Fin N) (Fin N) ℂ),
      frobInner (∑ a ∈ s, f a) W = ∑ a ∈ s, frobInner (f a) W := by
    intro s f W; classical
    induction s using Finset.induction_on with
    | empty => simp [frobInner]
    | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, frobInner_add_left_30p, ih]
  unfold frobNormSq
  rw [hsum_in2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_smul_left_30p, frobInner_comm_30p (T a), hinner a, sq]

private lemma span_skew_30p {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (hskew : ∀ a, (T a)ᴴ = -T a)
    {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ Submodule.span ℝ (Set.range T)) :
    Zᴴ = -Z := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
  · rintro _ ⟨a, rfl⟩; exact hskew a
  · simp
  · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add, hx, hy]; abel
  · intro r x _ hx
    rw [real_smul_eq_complex_smul_30p, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hx, smul_neg]

private lemma span_frobInner_zero_of_basis_30p {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ a : Fin d, frobInner A (T a) = 0)
    {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z ∈ Submodule.span ℝ (Set.range T)) :
    frobInner A Z = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
  · rintro _ ⟨a, rfl⟩; exact hA a
  · simp [frobInner]
  · intro x y _ _ hx hy; rw [frobInner_add_right_30p, hx, hy, add_zero]
  · intro r x _ hx; rw [real_smul_eq_complex_smul_30p, frobInner_smul_right_30p, hx, mul_zero]

private lemma sq_sub_sq_noncomm_30p {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    A ^ 2 - B ^ 2 = (A - B) * A + B * (A - B) := by
  symm; rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, ← sq, ← sq]

private lemma exp_conjTranspose_30p {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (NormedSpace.exp A)ᴴ = NormedSpace.exp (Aᴴ) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  have hsumA : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) A).hasSum
  have hsumAh : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n) (NormedSpace.exp (Aᴴ)) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) Aᴴ).hasSum
  let ctLin : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r X => by
        rw [real_smul_eq_complex_smul_30p, real_smul_eq_complex_smul_30p,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        rfl }
  have hct_cont : Continuous ctLin := LinearMap.continuous_of_finiteDimensional ctLin
  have hmap : HasSum (fun n : ℕ => ((((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ)) (NormedSpace.exp A)ᴴ :=
    hsumA.map ctLin.toAddMonoidHom hct_cont
  have hterm : (fun n : ℕ => ((((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ)) =
      fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n := by
    ext n
    rw [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, map_natCast,
      Matrix.conjTranspose_pow]
  rw [hterm] at hmap
  exact hmap.unique hsumAh

/-- Pure algebraic degree-1..4 matrix decomposition of `A * expNegY - 1` around `Xbar` with `Δ = Y - Xbar`. -/
private lemma block_exp_decomp_30p {N : ℕ}
    (A Xbar S₂ S₃ E_A expNegY Y E_Y : Matrix (Fin N) (Fin N) ℂ)
    (hA_eq : A = 1 + Xbar + S₂ + S₃ + E_A)
    (hEY_eq : expNegY = 1 - Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3 + E_Y) :
    let Δ := Y - Xbar
    A * expNegY - 1 =
      -Δ +
      ((S₂ - ((1 / 2 : ℝ) : ℂ) • Xbar ^ 2) + ((1 / 2 : ℝ) : ℂ) • Δ ^ 2) +
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) • matAd Xbar Δ +
      (S₃ - S₂ * Xbar + ((1 / 3 : ℝ) : ℂ) • Xbar ^ 3) +
      (-S₂ * Δ + ((1 / 2 : ℝ) : ℂ) • (Xbar * (Xbar * Δ + Δ * Xbar + Δ ^ 2)) -
        ((1 / 6 : ℝ) : ℂ) • (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
          Xbar * Δ ^ 2 + Δ * Xbar * Δ + Δ ^ 2 * Xbar + Δ ^ 3)) +
      (-((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3) +
        S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) +
        S₃ * (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) +
        E_A * expNegY + A * E_Y - E_A * E_Y) := by
  intro Δ
  have hY_eq : Y = Xbar + Δ := by dsimp only [Δ]; abel
  let pA : Matrix (Fin N) (Fin N) ℂ := 1 + Xbar + S₂ + S₃
  let pY : Matrix (Fin N) (Fin N) ℂ :=
    1 - Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3
  have h1 : A * expNegY - 1 = pA * pY - 1 + E_A * expNegY + A * E_Y - E_A * E_Y := by
    have hA' : A = pA + E_A := hA_eq
    have hY' : expNegY = pY + E_Y := hEY_eq
    conv_lhs => rw [hA', hY']
    conv_rhs => arg 1; arg 1; arg 2; rw [hY']
    conv_rhs => arg 1; arg 2; arg 1; rw [hA']
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [h1]
  have hpA : pA * pY - 1 =
      (Xbar - Y) + (S₂ - Xbar * Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2) +
      (S₃ - S₂ * Y + ((1 / 2 : ℝ) : ℂ) • (Xbar * Y ^ 2) - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) +
      (-((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3)) +
      S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) +
      S₃ * (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) := by
    dsimp only [pA, pY]
    have hS2 : S₂ * (1 - Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) =
        S₂ - S₂ * Y + S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) := by
      rw [show (1 - Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) =
          (1 - Y) + (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) by abel,
        Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
    have hS3 : S₃ * (1 - Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) =
        S₃ + S₃ * (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) := by
      rw [show (1 - Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) =
          1 + (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) by abel,
        Matrix.mul_add, Matrix.mul_one]
    have hXb : Xbar * (1 - Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) =
        Xbar - Xbar * Y + ((1 / 2 : ℝ) : ℂ) • (Xbar * Y ^ 2) - ((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3) := by
      simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, hXb, hS2, hS3, neg_smul]
    abel
  rw [hpA]
  dsimp only [matAd]
  have hdeg1 : Xbar - Y = -Δ := by rw [hY_eq]; abel
  have hdeg2 : S₂ - Xbar * Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 =
      ((S₂ - ((1 / 2 : ℝ) : ℂ) • Xbar ^ 2) + ((1 / 2 : ℝ) : ℂ) • Δ ^ 2) +
        ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (Xbar * Δ - Δ * Xbar) := by
    rw [hY_eq, sq, sq, sq]
    simp only [Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub, Complex.ofReal_neg, neg_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hdeg3 : S₃ - S₂ * Y + ((1 / 2 : ℝ) : ℂ) • (Xbar * Y ^ 2) -
        ((1 / 6 : ℝ) : ℂ) • Y ^ 3 =
      (S₃ - S₂ * Xbar + ((1 / 3 : ℝ) : ℂ) • Xbar ^ 3) +
      (-S₂ * Δ + ((1 / 2 : ℝ) : ℂ) • (Xbar * (Xbar * Δ + Δ * Xbar + Δ ^ 2)) -
        ((1 / 6 : ℝ) : ℂ) • (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
          Xbar * Δ ^ 2 + Δ * Xbar * Δ + Δ ^ 2 * Xbar + Δ ^ 3)) := by
    rw [hY_eq]
    have hsq2 : (Xbar + Δ) ^ 2 = Xbar ^ 2 + (Xbar * Δ + Δ * Xbar + Δ ^ 2) := by
      rw [sq, sq, sq]; simp only [Matrix.add_mul, Matrix.mul_add]; abel
    have hcub : (Xbar + Δ) ^ 3 = Xbar ^ 3 + (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
        Xbar * Δ ^ 2 + Δ * Xbar * Δ + Δ ^ 2 * Xbar + Δ ^ 3) := by
      rw [pow_succ, hsq2]
      have hxb3 : Xbar ^ 2 * Xbar = Xbar ^ 3 := (pow_succ Xbar 2).symm
      have hΔ3 : Δ ^ 2 * Δ = Δ ^ 3 := (pow_succ Δ 2).symm
      have hxb2r : (Xbar * Δ) * Xbar = Xbar * Δ * Xbar := rfl
      have hΔxb2 : (Δ * Xbar) * Xbar = Δ * Xbar ^ 2 := by rw [sq, Matrix.mul_assoc]
      have hxbΔ2 : (Xbar * Δ) * Δ = Xbar * Δ ^ 2 := by rw [sq, Matrix.mul_assoc]
      have hΔxbΔ : (Δ * Xbar) * Δ = Δ * Xbar * Δ := rfl
      simp only [Matrix.add_mul, Matrix.mul_add, hxb3, hΔ3, hΔxb2, hxbΔ2]
      abel
    rw [hsq2, hcub, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, smul_add, smul_add]
    have hmul3 : Xbar * Xbar ^ 2 = Xbar ^ 3 := (pow_succ' Xbar 2).symm
    rw [hmul3]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.neg_mul, smul_eq_mul]
    push_cast; ring
  rw [hdeg1, hdeg2, hdeg3]; abel

private lemma block_D3_norm_le_30p {N : ℕ}
    (Xbar S₂ Δ : Matrix (Fin N) (Fin N) ℂ) {R C₁ : ℝ}
    (hR_nn : 0 ≤ R) (hC1_ge1 : 1 ≤ C₁)
    (hXbar_norm : Real.sqrt (frobNormSq Xbar) ≤ R)
    (hS2_norm : Real.sqrt (frobNormSq S₂) ≤ (1 / 2 : ℝ) * R ^ 2)
    (hΔ_crude : Real.sqrt (frobNormSq Δ) ≤ 2 * C₁ * R) :
    Real.sqrt (frobNormSq (-S₂ * Δ +
      ((1 / 2 : ℝ) : ℂ) • (Xbar * (Xbar * Δ + Δ * Xbar + Δ ^ 2)) -
      ((1 / 6 : ℝ) : ℂ) • (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
        Xbar * Δ ^ 2 + Δ * Xbar * Δ + Δ ^ 2 * Xbar + Δ ^ 3))) ≤
      (1 + 4 * C₁ ^ 2) * R ^ 2 * Real.sqrt (frobNormSq Δ) := by
  let nΔ := Real.sqrt (frobNormSq Δ)
  have hnΔ_nn : 0 ≤ nΔ := Real.sqrt_nonneg _
  have hS2Δ : Real.sqrt (frobNormSq (-S₂ * Δ)) ≤ (1 / 2 : ℝ) * R ^ 2 * nΔ := by
    rw [Matrix.neg_mul, frobNormSq_neg_30p]
    exact (frobNorm_mul_le_30p S₂ Δ).trans (mul_le_mul_of_nonneg_right hS2_norm hnΔ_nn)
  have hXXΔ : Real.sqrt (frobNormSq (Xbar * (Xbar * Δ))) ≤ R ^ 2 * nΔ := by
    have h1 := (frobNorm_mul_le_30p Xbar (Xbar * Δ)).trans
      (mul_le_mul_of_nonneg_left (frobNorm_mul_le_30p Xbar Δ) (Real.sqrt_nonneg _))
    have h2 : Real.sqrt (frobNormSq Xbar) * (Real.sqrt (frobNormSq Xbar) * nΔ) ≤ R * (R * nΔ) :=
      mul_le_mul hXbar_norm (mul_le_mul_of_nonneg_right hXbar_norm hnΔ_nn) (by positivity) hR_nn
    calc _ ≤ R * (R * nΔ) := h1.trans h2
      _ = R ^ 2 * nΔ := by ring
  have hXΔX : Real.sqrt (frobNormSq (Xbar * (Δ * Xbar))) ≤ R ^ 2 * nΔ := by
    have h1 := (frobNorm_mul_le_30p Xbar (Δ * Xbar)).trans
      (mul_le_mul_of_nonneg_left (frobNorm_mul_le_30p Δ Xbar) (Real.sqrt_nonneg _))
    have h2 : Real.sqrt (frobNormSq Xbar) * (nΔ * Real.sqrt (frobNormSq Xbar)) ≤ R * (nΔ * R) :=
      mul_le_mul hXbar_norm (mul_le_mul_of_nonneg_left hXbar_norm hnΔ_nn) (by positivity) hR_nn
    calc _ ≤ R * (nΔ * R) := h1.trans h2
      _ = R ^ 2 * nΔ := by ring
  have hXΔ2 : Real.sqrt (frobNormSq (Xbar * Δ ^ 2)) ≤ 2 * C₁ * R ^ 2 * nΔ := by
    rw [sq]
    have h1 := (frobNorm_mul_le_30p Xbar (Δ * Δ)).trans
      (mul_le_mul_of_nonneg_left (frobNorm_mul_le_30p Δ Δ) (Real.sqrt_nonneg _))
    have h2 : Real.sqrt (frobNormSq Xbar) * (nΔ * nΔ) ≤ R * ((2 * C₁ * R) * nΔ) :=
      mul_le_mul hXbar_norm (mul_le_mul_of_nonneg_right hΔ_crude hnΔ_nn) (by positivity) hR_nn
    calc _ ≤ R * ((2 * C₁ * R) * nΔ) := h1.trans h2
      _ = 2 * C₁ * R ^ 2 * nΔ := by ring
  have hΔXX : Real.sqrt (frobNormSq (Δ * Xbar ^ 2)) ≤ R ^ 2 * nΔ := by
    rw [sq]
    have h1 := (frobNorm_mul_le_30p Δ (Xbar * Xbar)).trans
      (mul_le_mul_of_nonneg_left (frobNorm_mul_le_30p Xbar Xbar) hnΔ_nn)
    have h2 : nΔ * (Real.sqrt (frobNormSq Xbar) * Real.sqrt (frobNormSq Xbar)) ≤ nΔ * (R * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hXbar_norm hXbar_norm (Real.sqrt_nonneg _) hR_nn) hnΔ_nn
    calc _ ≤ nΔ * (R * R) := h1.trans h2
      _ = R ^ 2 * nΔ := by ring
  have hΔXΔ : Real.sqrt (frobNormSq (Δ * Xbar * Δ)) ≤ 2 * C₁ * R ^ 2 * nΔ := by
    have h1 := (frobNorm_mul_le_30p (Δ * Xbar) Δ).trans
      (mul_le_mul_of_nonneg_right (frobNorm_mul_le_30p Δ Xbar) hnΔ_nn)
    have h2 : (nΔ * Real.sqrt (frobNormSq Xbar)) * nΔ ≤ (2 * C₁ * R * R) * nΔ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hΔ_crude hXbar_norm (Real.sqrt_nonneg _) (by positivity)) hnΔ_nn
    calc _ ≤ (2 * C₁ * R * R) * nΔ := h1.trans h2
      _ = 2 * C₁ * R ^ 2 * nΔ := by ring
  have hΔ2X : Real.sqrt (frobNormSq (Δ ^ 2 * Xbar)) ≤ 2 * C₁ * R ^ 2 * nΔ := by
    rw [sq]
    have h1 := (frobNorm_mul_le_30p (Δ * Δ) Xbar).trans
      (mul_le_mul_of_nonneg_right (frobNorm_mul_le_30p Δ Δ) (Real.sqrt_nonneg _))
    have h2 : (nΔ * nΔ) * Real.sqrt (frobNormSq Xbar) ≤ (2 * C₁ * R * nΔ) * R :=
      mul_le_mul (mul_le_mul_of_nonneg_right hΔ_crude hnΔ_nn) hXbar_norm (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ (2 * C₁ * R * nΔ) * R := h1.trans h2
      _ = 2 * C₁ * R ^ 2 * nΔ := by ring
  have hΔ3 : Real.sqrt (frobNormSq (Δ ^ 3)) ≤ 4 * C₁ ^ 2 * R ^ 2 * nΔ := by
    rw [pow_succ, sq]
    have h1 := (frobNorm_mul_le_30p (Δ * Δ) Δ).trans
      (mul_le_mul_of_nonneg_right (frobNorm_mul_le_30p Δ Δ) hnΔ_nn)
    have h2 : (nΔ * nΔ) * nΔ ≤ (2 * C₁ * R * (2 * C₁ * R)) * nΔ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hΔ_crude hΔ_crude hnΔ_nn (by positivity)) hnΔ_nn
    calc _ ≤ (2 * C₁ * R * (2 * C₁ * R)) * nΔ := h1.trans h2
      _ = 4 * C₁ ^ 2 * R ^ 2 * nΔ := by ring
  have hP1 : Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (Xbar * (Xbar * Δ + Δ * Xbar + Δ ^ 2)))) ≤
      (1 + C₁) * R ^ 2 * nΔ := by
    rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
      Matrix.mul_add, Matrix.mul_add]
    have ha := frobNorm_add_le_30p (Xbar * (Xbar * Δ) + Xbar * (Δ * Xbar)) (Xbar * Δ ^ 2)
    have hb := frobNorm_add_le_30p (Xbar * (Xbar * Δ)) (Xbar * (Δ * Xbar))
    linarith only [ha, hb, hXXΔ, hXΔX, hXΔ2]
  have hP2 : Real.sqrt (frobNormSq (((1 / 6 : ℝ) : ℂ) •
      (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
        Xbar * Δ ^ 2 + Δ * Xbar * Δ + Δ ^ 2 * Xbar + Δ ^ 3))) ≤
      (1 / 2 + C₁ + (2 / 3 : ℝ) * C₁ ^ 2) * R ^ 2 * nΔ := by
    rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hXXΔ' : Real.sqrt (frobNormSq (Xbar ^ 2 * Δ)) ≤ R ^ 2 * nΔ := by
      rw [sq, Matrix.mul_assoc]; exact hXXΔ
    have hXΔX' : Real.sqrt (frobNormSq (Xbar * Δ * Xbar)) ≤ R ^ 2 * nΔ := by
      rw [Matrix.mul_assoc]; exact hXΔX
    have ht1 := frobNorm_add_le_30p (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
      Xbar * Δ ^ 2 + Δ * Xbar * Δ + Δ ^ 2 * Xbar) (Δ ^ 3)
    have ht2 := frobNorm_add_le_30p (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
      Xbar * Δ ^ 2 + Δ * Xbar * Δ) (Δ ^ 2 * Xbar)
    have ht3 := frobNorm_add_le_30p (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
      Xbar * Δ ^ 2) (Δ * Xbar * Δ)
    have ht4 := frobNorm_add_le_30p (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2) (Xbar * Δ ^ 2)
    have ht5 := frobNorm_add_le_30p (Xbar ^ 2 * Δ + Xbar * Δ * Xbar) (Δ * Xbar ^ 2)
    have ht6 := frobNorm_add_le_30p (Xbar ^ 2 * Δ) (Xbar * Δ * Xbar)
    linarith only [ht1, ht2, ht3, ht4, ht5, ht6, hXXΔ', hXΔX', hΔXX, hXΔ2, hΔXΔ, hΔ2X, hΔ3]
  have ht1 := frobNorm_sub_le_30p (-S₂ * Δ + ((1 / 2 : ℝ) : ℂ) • (Xbar * (Xbar * Δ + Δ * Xbar + Δ ^ 2)))
    (((1 / 6 : ℝ) : ℂ) • (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
      Xbar * Δ ^ 2 + Δ * Xbar * Δ + Δ ^ 2 * Xbar + Δ ^ 3))
  have ht2 := frobNorm_add_le_30p (-S₂ * Δ)
    (((1 / 2 : ℝ) : ℂ) • (Xbar * (Xbar * Δ + Δ * Xbar + Δ ^ 2)))
  have hcoeff : (1 / 2 : ℝ) + (1 + C₁) + (1 / 2 + C₁ + (2 / 3 : ℝ) * C₁ ^ 2) ≤ 1 + 4 * C₁ ^ 2 := by
    nlinarith only [hC1_ge1]
  have hfin := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg R) hnΔ_nn)
  linarith only [ht1, ht2, hS2Δ, hP1, hP2, hfin]

/-- **Uniform-Ball Exact Cubic Tangent-Chart Expansion of the True Nearest-Point Projection
`spec.proj` (`v1.tex:1170–1185`):**
for ANY `M : PCMGroupRep`, ANY `L ≥ 1`, ANY `spec : GroupObsSpec M L`, and ANY orthonormal
Lie basis `(T, hskew, horth, hexp, hspan)`, there exist `R₀ > 0` and `C₃, C₄ ≥ 0` (independent
of `X`, `U`, and `R`!) such that for EVERY `R ∈ [0, R₀]`, EVERY block of Lie-algebra elements
`X : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ` (`X p ∈ span ℝ (range T)`,
`frobNormSq (X p) ≤ R²`), and EVERY `U : (Fin L × Fin L) → M.G` with `M.ρ (U p) = exp (X p)`:
1. `inObsTube M spec U` holds strictly (no fallback branch!);
2. `M.ρ (spec.proj (blockMatrixMean M spec U)) = NormedSpace.exp Y` for a Lie element
   `Y ∈ Submodule.span ℝ (Set.range T)` satisfying:
   - `Real.sqrt (frobNormSq Y) ≤ C₁ * R`,
   - **Zero quadratic error (`O(R³)`):** `Real.sqrt (frobNormSq (Y - X̄)) ≤ C₃ * R ^ 3`, AND
   - **Exact cubic formula (`O(R⁴)`):** `Real.sqrt (frobNormSq (Y - (X̄ + Y₃ X))) ≤ C₄ * R ^ 4`! -/
public theorem tubeProj_tangent_taylor3_uniform_ball (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T)) :
    ∃ (R₀ C₁ C₃ C₄ : ℝ), 0 < R₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      ∀ (R : ℝ), 0 ≤ R → R ≤ R₀ →
      ∀ (X : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (U : (Fin L × Fin L) → M.G),
        (∀ p, X p ∈ Submodule.span ℝ (Set.range T)) →
        (∀ p, frobNormSq (X p) ≤ R ^ 2) →
        (∀ p, M.ρ (U p) = NormedSpace.exp (X p)) →
        inObsTube M spec U ∧
        ∃ Y ∈ Submodule.span ℝ (Set.range T),
          M.ρ (spec.proj (blockMatrixMean M spec U)) = NormedSpace.exp Y ∧
          Real.sqrt (frobNormSq Y) ≤ C₁ * R ∧
          Real.sqrt (frobNormSq (Y - ∑ p, (spec.b_wt p : ℂ) • X p)) ≤ C₃ * R ^ 3 ∧
          Real.sqrt (frobNormSq (Y - ((∑ p, (spec.b_wt p : ℂ) • X p) +
            blockProjCubicLie T spec.b_wt X))) ≤ C₄ * R ^ 4 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin M.repDim) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.repDim) (R := ℂ) (α := ℂ)
  -- Step 1: Uniform constants from `exp_chord_fourth_order_uniform_ball` at `R = 1` & `cartan_local_exp_chart`
  obtain ⟨C_ch, hCch_nn, hchord⟩ := exp_chord_fourth_order_uniform_ball (N := M.repDim) 1 zero_le_one
  let C_e4 : ℝ := (M.repDim : ℝ) ^ 3 * Real.exp (Real.sqrt (M.repDim : ℝ))
  let C_e1 : ℝ := 2 + C_e4
  have hCe4_nn : 0 ≤ C_e4 := by positivity
  have hCe1_pos : 0 < C_e1 := by dsimp only [C_e1]; positivity
  -- Choose `η₀ ∈ (0, 1]` so `(1/2) ‖Y‖² ≤ ‖exp Y - 1‖²` for `‖Y‖ ≤ η₀`!
  -- Using `|Re Tr(Y⁴)| = |frobInner (Y²) (Y²)| = frobNormSq (Y²) ≤ (frobNormSq Y)²` (since `Y²` Hermitian!):
  -- `‖Y‖² - (1/12) ‖Y‖⁴ - C_ch ‖Y‖⁶ ≥ (1/2) ‖Y‖²` whenever `(1/12 + C_ch) η₀² ≤ 1/2`!
  let η₀ : ℝ := min 1 (1 / Real.sqrt (2 * (1 + C_ch)))
  have hη₀_pos : 0 < η₀ := lt_min zero_lt_one (div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith)))
  have hη₀_le1 : η₀ ≤ 1 := min_le_left _ _
  obtain ⟨ε_ch, hε_ch_pos, hcartan⟩ :=
    cartan_local_exp_chart M T hskew horth hexp hspan η₀ hη₀_pos
  -- Linear ratio `‖Y‖ ≤ 4 * C_e1 * R` once `‖A - 1‖ ≤ C_e1 * R`
  let C₁ : ℝ := 4 * C_e1
  have hC1_ge1 : 1 ≤ C₁ := by dsimp only [C₁, C_e1]; linarith
  -- Choose `R₀ > 0` small enough for tube membership, Cartan chart, `‖Y‖ ≤ 1`, and `C_D3 * R₀² ≤ 1/2`!
  let C_D3 : ℝ := 1 + 4 * C₁ ^ 2
  let R₀ : ℝ := min (min 1 (1 / (2 * C₁)))
    (min (min (spec.δ / (2 * C_e1)) (ε_ch / (4 * C_e1))) (1 / Real.sqrt (2 * C_D3 + 1)))
  have hR₀_pos : 0 < R₀ := by
    have h1 : 0 < min 1 (1 / (2 * C₁)) := lt_min zero_lt_one (by positivity)
    have h2 : 0 < min (spec.δ / (2 * C_e1)) (ε_ch / (4 * C_e1)) :=
      lt_min (div_pos spec.hδ_pos (by positivity)) (div_pos hε_ch_pos (by positivity))
    have h3 : 0 < 1 / Real.sqrt (2 * C_D3 + 1) := div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))
    exact lt_min h1 (lt_min h2 h3)
  have hR₀_le1 : R₀ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  let C_P3 : ℝ := 1
  let C_E4 : ℝ := 2 * C₁ ^ 3 + 2 * C₁ ^ 4 + 2 * C_e4 * (1 + C₁ ^ 4) + C_e4 ^ 2 * C₁ ^ 4 + 4
  let C₃ : ℝ := 2 * (C_P3 + C_E4 * R₀)
  let C_a : ℝ := C₃ + C_D3 * C₃ + C_E4
  let C₄ : ℝ := Real.sqrt (M.dim : ℝ) * C_a
  have hC4_nn : 0 ≤ C₄ := by positivity
  refine ⟨R₀, C₁, C₃, C₄, hR₀_pos, by positivity, by positivity, hC4_nn, ?_⟩
  intro R hR_nn hR_le X U hX_span hX_norm hU_exp
  have hR_le1 : R ≤ 1 := hR_le.trans hR₀_le1
  have hX_sqrt : ∀ p, Real.sqrt (frobNormSq (X p)) ≤ R := fun p =>
    (Real.sqrt_le_sqrt (hX_norm p)).trans_eq (Real.sqrt_sq hR_nn)
  have hX_skew : ∀ p, (X p)ᴴ = -X p := fun p => span_skew_30p T hskew (hX_span p)
  let A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := blockMatrixMean M spec U
  -- Step 2: Bound `‖A - 1‖_HS ≤ C_e1 * R`, proving `inObsTube M spec U` and Cartan chart membership of `g*`
  have hA_sub1 : Real.sqrt (frobNormSq (A - 1)) ≤ C_e1 * R := by
    have h1 : A - 1 = ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (NormedSpace.exp (X p) - 1) := by
      dsimp only [A]; unfold blockMatrixMean
      have hsum1 : (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) =
          ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) := by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, spec.hb_sum, Complex.ofReal_one, one_smul]
      conv_lhs => arg 2; rw [hsum1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by rw [hU_exp p, smul_sub]
    rw [h1]
    calc Real.sqrt (frobNormSq (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (NormedSpace.exp (X p) - 1)))
        ≤ ∑ p : Fin L × Fin L, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • (NormedSpace.exp (X p) - 1))) :=
          frobNorm_sum_le_30p _ _
      _ ≤ ∑ p : Fin L × Fin L, spec.b_wt p * (C_e1 * R) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (spec.hb_nonneg p)]
          have hxp1 : Real.sqrt (frobNormSq (X p)) ≤ 1 := (hX_sqrt p).trans hR_le1
          exact mul_le_mul_of_nonneg_left
            ((exp_sub_one_frob_le_30p (X p) hxp1).trans
              (mul_le_mul_of_nonneg_left (hX_sqrt p) hCe1_pos.le))
            (spec.hb_nonneg p)
      _ = C_e1 * R := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
  have hA_lt_δ : frobNormSq (A - 1) < spec.δ ^ 2 := by
    have hR_δ : R ≤ spec.δ / (2 * C_e1) :=
      hR_le.trans (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hlt : Real.sqrt (frobNormSq (A - 1)) < spec.δ := by
      have h1 : C_e1 * R ≤ spec.δ / 2 := by
        have := mul_le_mul_of_nonneg_left hR_δ hCe1_pos.le
        have heq : C_e1 * (spec.δ / (2 * C_e1)) = spec.δ / 2 := by field_simp [hCe1_pos.ne']
        linarith only [this, heq]
      linarith only [hA_sub1, h1, spec.hδ_pos]
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (frobNormSq_nonneg_30p _)] at hsq
  have htube : inObsTube M spec U := ⟨1, by simpa [map_one M.ρ] using hA_lt_δ⟩
  let gstar : M.G := spec.proj A
  have hnear : frobNormSq (A - M.ρ gstar) ≤ frobNormSq (A - 1) := by
    simpa [map_one M.ρ] using spec.proj_nearest A htube 1
  have hgstar_sub1 : Real.sqrt (frobNormSq (M.ρ gstar - 1)) ≤ 2 * C_e1 * R := by
    have hrew : M.ρ gstar - 1 = (A - 1) - (A - M.ρ gstar) := by abel
    rw [hrew]
    have htri := frobNorm_sub_le_30p (A - 1) (A - M.ρ gstar)
    have h2 : Real.sqrt (frobNormSq (A - M.ρ gstar)) ≤ Real.sqrt (frobNormSq (A - 1)) :=
      Real.sqrt_le_sqrt hnear
    linarith only [htri, h2, hA_sub1]
  have hgstar_lt_ε : frobNormSq (M.ρ gstar - 1) < ε_ch ^ 2 := by
    have hR_ε : R ≤ ε_ch / (4 * C_e1) :=
      hR_le.trans (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hlt : Real.sqrt (frobNormSq (M.ρ gstar - 1)) < ε_ch := by
      have h1 : 2 * C_e1 * R ≤ ε_ch / 2 := by
        have := mul_le_mul_of_nonneg_left hR_ε (by positivity : (0 : ℝ) ≤ 2 * C_e1)
        have heq : 2 * C_e1 * (ε_ch / (4 * C_e1)) = ε_ch / 2 := by field_simp [hCe1_pos.ne']; ring
        linarith only [this, heq]
      linarith only [hgstar_sub1, h1, hε_ch_pos]
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (frobNormSq_nonneg_30p _)] at hsq
  obtain ⟨Y, hY_span, hY_lt_η, hY_exp⟩ := hcartan gstar hgstar_lt_ε
  have hY_skew : Yᴴ = -Y := span_skew_30p T hskew hY_span
  have hY_le_η : Real.sqrt (frobNormSq Y) ≤ η₀ :=
    ((Real.sqrt_lt_sqrt (frobNormSq_nonneg_30p Y) hY_lt_η).trans_eq (Real.sqrt_sq hη₀_pos.le)).le
  have hY_le1 : Real.sqrt (frobNormSq Y) ≤ 1 := hY_le_η.trans hη₀_le1
  -- Step 3: Linear bound `‖Y‖_HS ≤ 4 * C_e1 * R = C₁ * R` from `exp_chord_fourth_order_uniform_ball`!
  have hY_lin : Real.sqrt (frobNormSq Y) ≤ C₁ * R := by
    have hYsq1 : frobNormSq Y ≤ 1 ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hY_le1 2
      rwa [Real.sq_sqrt (frobNormSq_nonneg_30p Y)] at h1
    have h0sq : frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) ≤ 1 ^ 2 := by
      simp [frobNormSq, frobInner]
    have hch := hchord 0 Y (by simp) hY_skew h0sq hYsq1
    have h0fn : frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 0 :=
      (frobNormSq_eq_zero_iff_30p _).mpr rfl
    have hmatAd0 : matAd (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) Y = 0 := by
      unfold matAd; simp
    rw [NormedSpace.exp_zero, sub_zero, hmatAd0, h0fn, Real.sqrt_zero, zero_add, zero_add] at hch
    have htr4 : |((Y ^ 4).trace).re| ≤ (frobNormSq Y) ^ 2 := by
      have hY2_herm : (Y ^ 2)ᴴ = Y ^ 2 := by
        rw [sq, Matrix.conjTranspose_mul, hY_skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      have heq : ((Y ^ 4).trace).re = frobNormSq (Y ^ 2) := by
        unfold frobNormSq frobInner
        rw [hY2_herm, show Y ^ 2 * Y ^ 2 = Y ^ 4 by rw [← pow_add]]
      rw [heq, abs_of_nonneg (frobNormSq_nonneg_30p _), sq, sq]
      exact frobNormSq_mul_le_30p Y Y
    have hη_sq : η₀ ^ 2 ≤ 1 / (2 * (1 + C_ch)) := by
      have h1 : η₀ ≤ 1 / Real.sqrt (2 * (1 + C_ch)) := min_le_right _ _
      have h2 := pow_le_pow_left₀ hη₀_pos.le h1 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h2
    have hY2_le : frobNormSq Y ≤ 1 / (2 * (1 + C_ch)) := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hY_le_η 2
      rw [Real.sq_sqrt (frobNormSq_nonneg_30p Y)] at h1
      exact h1.trans hη_sq
    have hY6 : (Real.sqrt (frobNormSq Y)) ^ 6 = (frobNormSq Y) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (frobNormSq_nonneg_30p Y)]
    rw [hY6] at hch
    have hnorm_symm : frobNormSq (1 - NormedSpace.exp Y) = frobNormSq (M.ρ gstar - 1) := by
      rw [hY_exp, ← frobNormSq_neg_30p (NormedSpace.exp Y - 1), neg_sub]
    rw [hnorm_symm] at hch
    have hlow : (1 / 2 : ℝ) * frobNormSq Y ≤ frobNormSq (M.ρ gstar - 1) := by
      have h1 := (abs_le.mp hch).1
      have hY_nn : 0 ≤ frobNormSq Y := frobNormSq_nonneg_30p Y
      have htr_le : (1 / 12 : ℝ) * ((Y ^ 4).trace).re ≤ (1 / 12 : ℝ) * (frobNormSq Y) ^ 2 :=
        mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans htr4) (by norm_num)
      have hY3_le : (frobNormSq Y) ^ 3 ≤ (frobNormSq Y) ^ 2 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hYsq1])
      have hcomb : (1 / 12 : ℝ) * (frobNormSq Y) ^ 2 + C_ch * (frobNormSq Y) ^ 3 ≤
          (1 + C_ch) * (frobNormSq Y) ^ 2 := by
        have hC := mul_le_mul_of_nonneg_left hY3_le hCch_nn
        nlinarith only [hC, sq_nonneg (frobNormSq Y)]
      have hhalf : (1 + C_ch) * (frobNormSq Y) ^ 2 ≤ (1 / 2 : ℝ) * frobNormSq Y := by
        rw [sq, ← mul_assoc]
        have hcoeff : (1 + C_ch) * frobNormSq Y ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left hY2_le (by linarith only [hCch_nn] : 0 ≤ 1 + C_ch)
          have heq : (1 + C_ch) * (1 / (2 * (1 + C_ch))) = 1 / 2 := by
            field_simp [(by linarith only [hCch_nn] : (1 + C_ch) ≠ 0)]
          linarith only [this, heq]
        exact mul_le_mul_of_nonneg_right hcoeff hY_nn
      linarith only [h1, htr_le, hcomb, hhalf]
    have hsqrt_low : Real.sqrt (frobNormSq Y) ≤ 2 * Real.sqrt (frobNormSq (M.ρ gstar - 1)) := by
      have hsq : frobNormSq Y ≤ (2 * Real.sqrt (frobNormSq (M.ρ gstar - 1))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg_30p _)]; linarith only [hlow, frobNormSq_nonneg_30p (M.ρ gstar - 1)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    dsimp only [C₁]; linarith only [hsqrt_low, hgstar_sub1]
  -- Step 4: Exact 4th-order expansion of `A * exp(-Y) - 1` around `X̄ = ∑ b_p X_p` with `Δ = Y - X̄`!
  let Xbar : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • X p
  let S₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (X p) ^ 2
  let S₃ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    ((1 / 6 : ℝ) : ℂ) • ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (X p) ^ 3
  let E_A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := A - (1 + Xbar + S₂ + S₃)
  let expNegY : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := NormedSpace.exp (-Y)
  let E_Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    expNegY - (1 - Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3)
  let Δ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := Y - Xbar
  have hXbar_span : Xbar ∈ Submodule.span ℝ (Set.range T) := by
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [← real_smul_eq_complex_smul_30p]; exact Submodule.smul_mem _ _ (hX_span p)
  have hΔ_span : Δ ∈ Submodule.span ℝ (Set.range T) := Submodule.sub_mem _ hY_span hXbar_span
  have hXbar_skew : Xbarᴴ = -Xbar := span_skew_30p T hskew hXbar_span
  have hΔ_skew : Δᴴ = -Δ := span_skew_30p T hskew hΔ_span
  have hXbar_norm : Real.sqrt (frobNormSq Xbar) ≤ R := by
    calc Real.sqrt (frobNormSq Xbar)
        ≤ ∑ p : Fin L × Fin L, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • X p)) :=
          frobNorm_sum_le_30p _ _
      _ ≤ ∑ p : Fin L × Fin L, spec.b_wt p * R := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (spec.hb_nonneg p)]
          exact mul_le_mul_of_nonneg_left (hX_sqrt p) (spec.hb_nonneg p)
      _ = R := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
  have hS2_norm : Real.sqrt (frobNormSq S₂) ≤ (1 / 2 : ℝ) * R ^ 2 := by
    dsimp only [S₂]
    rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc Real.sqrt (frobNormSq (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (X p) ^ 2))
        ≤ ∑ p : Fin L × Fin L, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • (X p) ^ 2)) :=
          frobNorm_sum_le_30p _ _
      _ ≤ ∑ p : Fin L × Fin L, spec.b_wt p * R ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (spec.hb_nonneg p), sq]
          exact mul_le_mul_of_nonneg_left
            ((frobNorm_mul_le_30p (X p) (X p)).trans
              (by rw [sq]; exact mul_le_mul (hX_sqrt p) (hX_sqrt p) (Real.sqrt_nonneg _) hR_nn))
            (spec.hb_nonneg p)
      _ = R ^ 2 := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
  have hS3_norm : Real.sqrt (frobNormSq S₃) ≤ (1 / 6 : ℝ) * R ^ 3 := by
    dsimp only [S₃]
    rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc Real.sqrt (frobNormSq (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (X p) ^ 3))
        ≤ ∑ p : Fin L × Fin L, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • (X p) ^ 3)) :=
          frobNorm_sum_le_30p _ _
      _ ≤ ∑ p : Fin L × Fin L, spec.b_wt p * R ^ 3 := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (spec.hb_nonneg p),
              pow_succ, sq]
          have hm := (frobNorm_mul_le_30p (X p * X p) (X p)).trans
            (mul_le_mul_of_nonneg_right (frobNorm_mul_le_30p (X p) (X p)) (Real.sqrt_nonneg _))
          have h3 : Real.sqrt (frobNormSq (X p)) * Real.sqrt (frobNormSq (X p)) *
              Real.sqrt (frobNormSq (X p)) ≤ R ^ 3 := by
            rw [pow_succ, sq]
            exact mul_le_mul (mul_le_mul (hX_sqrt p) (hX_sqrt p) (Real.sqrt_nonneg _) hR_nn)
              (hX_sqrt p) (Real.sqrt_nonneg _) (mul_nonneg hR_nn hR_nn)
          exact mul_le_mul_of_nonneg_left (hm.trans h3) (spec.hb_nonneg p)
      _ = R ^ 3 := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
  have hEA_norm : Real.sqrt (frobNormSq E_A) ≤ C_e4 * R ^ 4 := by
    have hrew : E_A = ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
        (NormedSpace.exp (X p) - (1 + X p + ((1 / 2 : ℝ) : ℂ) • (X p) ^ 2 +
          ((1 / 6 : ℝ) : ℂ) • (X p) ^ 3)) := by
      dsimp only [E_A, A, Xbar, S₂, S₃]; unfold blockMatrixMean
      have h1 : (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) =
          ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) := by
        rw [← Finset.sum_smul, ← Complex.ofReal_sum, spec.hb_sum, Complex.ofReal_one, one_smul]
      rw [Finset.smul_sum, Finset.smul_sum]
      conv_lhs => arg 2; arg 1; arg 1; arg 1; rw [h1]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, smul_add, smul_sub, smul_smul,
        mul_comm _ ((1 / 2 : ℝ) : ℂ), mul_comm _ ((1 / 6 : ℝ) : ℂ)]
      refine Finset.sum_congr rfl fun p _ => by rw [hU_exp p]
    rw [hrew]
    calc Real.sqrt (frobNormSq (∑ p : Fin L × Fin L, _))
        ≤ ∑ p : Fin L × Fin L, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • _)) :=
          frobNorm_sum_le_30p _ _
      _ ≤ ∑ p : Fin L × Fin L, spec.b_wt p * (C_e4 * R ^ 4) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (spec.hb_nonneg p)]
          have hxp1 : Real.sqrt (frobNormSq (X p)) ≤ 1 := (hX_sqrt p).trans hR_le1
          exact mul_le_mul_of_nonneg_left
            ((exp_sub_poly3_frob_le_30p (X p) hxp1).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hX_sqrt p) 4) hCe4_nn))
            (spec.hb_nonneg p)
      _ = C_e4 * R ^ 4 := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
  have hEY_norm : Real.sqrt (frobNormSq E_Y) ≤ C_e4 * (C₁ * R) ^ 4 := by
    have hneg_norm : Real.sqrt (frobNormSq (-Y)) ≤ 1 := by rwa [frobNormSq_neg_30p]
    have h := exp_sub_poly3_frob_le_30p (-Y) hneg_norm
    have hpoly_eq : (1 + -Y + ((1 / 2 : ℝ) : ℂ) • (-Y) ^ 2 + ((1 / 6 : ℝ) : ℂ) • (-Y) ^ 3) =
        (1 - Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) := by
      rw [neg_sq, show (-Y) ^ 3 = -(Y ^ 3) by rw [pow_succ, pow_succ, pow_one]; noncomm_ring,
        smul_neg]; abel
    rw [hpoly_eq, frobNormSq_neg_30p] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hY_lin 4) hCe4_nn)
  -- Exact identity `(M.ρ gstar)ᴴ = NormedSpace.exp (-Y)` via `exp_conjTranspose_30p`!
  have hct_expY : (M.ρ gstar)ᴴ = expNegY := by
    rw [hY_exp, exp_conjTranspose_30p, hY_skew]
  -- Exact normal-tangent orthogonality `frobInner (A * expNegY - 1) (T a) = 0` for all `a`!
  have horth_Ta : ∀ a : Fin M.dim, frobInner (A * expNegY - 1) (T a) = 0 := fun a => by
    rw [← hct_expY]
    exact (tubeProj_normal_orthogonal M spec A htube (T a) (hexp a)).2
  have horth_Δ : frobInner (A * expNegY - 1) Δ = 0 :=
    span_frobInner_zero_of_basis_30p T _ horth_Ta hΔ_span
  -- Exact algebraic decomposition of `A * expNegY - 1`:
  let H_quad : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    (S₂ - ((1 / 2 : ℝ) : ℂ) • Xbar ^ 2) + ((1 / 2 : ℝ) : ℂ) • Δ ^ 2
  let K_comm : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    ((-(1 / 2 : ℝ) : ℝ) : ℂ) • matAd Xbar Δ
  let P₃ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := blockProjCubicRaw spec.b_wt X
  let D₃ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    -S₂ * Δ + ((1 / 2 : ℝ) : ℂ) • (Xbar * (Xbar * Δ + Δ * Xbar + Δ ^ 2)) -
    ((1 / 6 : ℝ) : ℂ) • (Xbar ^ 2 * Δ + Xbar * Δ * Xbar + Δ * Xbar ^ 2 +
      Xbar * Δ ^ 2 + Δ * Xbar * Δ + Δ ^ 2 * Xbar + Δ ^ 3)
  let E₄ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    -((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3) +
    S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) +
    S₃ * (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) +
    E_A * expNegY + A * E_Y - E_A * E_Y
  have hdecomp : A * expNegY - 1 = -Δ + H_quad + K_comm + P₃ + D₃ + E₄ :=
    block_exp_decomp_30p A Xbar S₂ S₃ E_A expNegY Y E_Y
      (by dsimp only [E_A]; abel) (by dsimp only [E_Y]; abel)
  -- Orthogonality of `H_quad` (Hermitian!) to ALL `T a` and to `Δ`, and of `K_comm` to `Δ`!
  have hHquad_herm : H_quadᴴ = H_quad := by
    have hS2_herm : S₂ᴴ = S₂ := by
      dsimp only [S₂]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_sum_30p]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, sq,
        Matrix.conjTranspose_mul, hX_skew p, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hXb2_herm : (Xbar ^ 2)ᴴ = Xbar ^ 2 := by
      rw [sq, Matrix.conjTranspose_mul, hXbar_skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hΔ2_herm : (Δ ^ 2)ᴴ = Δ ^ 2 := by
      rw [sq, Matrix.conjTranspose_mul, hΔ_skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    dsimp only [H_quad]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hS2_herm, hXb2_herm, hΔ2_herm]
  have hHquad_Ta : ∀ a : Fin M.dim, frobInner H_quad (T a) = 0 := fun a =>
    frobInner_herm_skew_zero_30p H_quad (T a) hHquad_herm (hskew a)
  have hHquad_Δ : frobInner H_quad Δ = 0 :=
    frobInner_herm_skew_zero_30p H_quad Δ hHquad_herm hΔ_skew
  have hKcomm_Δ : frobInner K_comm Δ = 0 := by
    dsimp only [K_comm]
    rw [frobInner_smul_left_30p]
    have hsk := frobInner_matAd_skew Xbar Δ Δ hXbar_skew
    have h0 : frobInner (matAd Xbar Δ) Δ = 0 := by linarith only [hsk, frobInner_comm_30p Δ (matAd Xbar Δ)]
    rw [h0, mul_zero]
  -- Norm bounds on `P₃`, `D₃`, `E₄`!
  have hP3_norm : Real.sqrt (frobNormSq P₃) ≤ C_P3 * R ^ 3 := by
    dsimp only [P₃, blockProjCubicRaw, C_P3]
    have h1 := frobNorm_add_le_30p (S₃ - S₂ * Xbar) (((1 / 3 : ℝ) : ℂ) • Xbar ^ 3)
    have h2 := frobNorm_sub_le_30p S₃ (S₂ * Xbar)
    have h3 : Real.sqrt (frobNormSq (S₂ * Xbar)) ≤ (1 / 2 : ℝ) * R ^ 3 := by
      calc Real.sqrt (frobNormSq (S₂ * Xbar))
          ≤ Real.sqrt (frobNormSq S₂) * Real.sqrt (frobNormSq Xbar) := frobNorm_mul_le_30p S₂ Xbar
        _ ≤ ((1 / 2 : ℝ) * R ^ 2) * R := mul_le_mul hS2_norm hXbar_norm (Real.sqrt_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * R ^ 3 := by ring
    have h4 : Real.sqrt (frobNormSq (((1 / 3 : ℝ) : ℂ) • Xbar ^ 3)) ≤ (1 / 3 : ℝ) * R ^ 3 := by
      rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), pow_succ, sq]
      have hm := (frobNorm_mul_le_30p (Xbar * Xbar) Xbar).trans
        (mul_le_mul_of_nonneg_right (frobNorm_mul_le_30p Xbar Xbar) (Real.sqrt_nonneg _))
      have hb : Real.sqrt (frobNormSq Xbar) * Real.sqrt (frobNormSq Xbar) *
          Real.sqrt (frobNormSq Xbar) ≤ R ^ 3 := by
        rw [pow_succ, sq]
        exact mul_le_mul (mul_le_mul hXbar_norm hXbar_norm (Real.sqrt_nonneg _) hR_nn)
          hXbar_norm (Real.sqrt_nonneg _) (mul_nonneg hR_nn hR_nn)
      exact mul_le_mul_of_nonneg_left (hm.trans hb) (by norm_num)
    linarith only [h1, h2, hS3_norm, h3, h4]
  have hΔ_crude : Real.sqrt (frobNormSq Δ) ≤ 2 * C₁ * R := by
    have h := frobNorm_sub_le_30p Y Xbar
    nlinarith only [h, hY_lin, hXbar_norm, hC1_ge1, hR_nn]
  have hD3_norm : Real.sqrt (frobNormSq D₃) ≤ C_D3 * R ^ 2 * Real.sqrt (frobNormSq Δ) :=
    block_D3_norm_le_30p Xbar S₂ Δ hR_nn hC1_ge1 hXbar_norm hS2_norm hΔ_crude
  have hE4_norm : Real.sqrt (frobNormSq E₄) ≤ C_E4 * R ^ 4 := by
    have hY_le_half : C₁ * R ≤ 1 / 2 := by
      have hR_C1 : R ≤ 1 / (2 * C₁) := le_trans hR_le (le_trans (min_le_left _ _) (min_le_right _ _))
      have := mul_le_mul_of_nonneg_left hR_C1 (by linarith only [hC1_ge1] : (0 : ℝ) ≤ C₁)
      have heq : C₁ * (1 / (2 * C₁)) = 1 / 2 := by field_simp [(by linarith only [hC1_ge1] : C₁ ≠ 0)]
      linarith only [this, heq]
    have hY2_le : Real.sqrt (frobNormSq (Y ^ 2)) ≤ (C₁ * R) ^ 2 := by
      rw [sq]; exact (frobNorm_mul_le_30p Y Y).trans
        (by rw [sq]; exact mul_le_mul hY_lin hY_lin (Real.sqrt_nonneg _) (by positivity))
    have hY3_le : Real.sqrt (frobNormSq (Y ^ 3)) ≤ (C₁ * R) ^ 3 := by
      rw [pow_succ, sq]
      have hm := (frobNorm_mul_le_30p (Y * Y) Y).trans
        (mul_le_mul_of_nonneg_right (frobNorm_mul_le_30p Y Y) (Real.sqrt_nonneg _))
      exact hm.trans (by
        rw [pow_succ, sq]
        exact mul_le_mul (mul_le_mul hY_lin hY_lin (Real.sqrt_nonneg _) (by positivity))
          hY_lin (Real.sqrt_nonneg _) (by positivity))
    have ht1 : Real.sqrt (frobNormSq (S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3))) ≤
        C₁ ^ 2 * R ^ 4 := by
      have h1 := frobNorm_mul_le_30p S₂ (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3)
      have h2 := frobNorm_sub_le_30p (((1 / 2 : ℝ) : ℂ) • Y ^ 2) (((1 / 6 : ℝ) : ℂ) • Y ^ 3)
      rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
          frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at h2
      have hY3_2 : (C₁ * R) ^ 3 ≤ (C₁ * R) ^ 2 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hY_le_half])
      have h2' : Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3)) ≤
          (C₁ * R) ^ 2 := by linarith only [h2, hY2_le, hY3_le, hY3_2, sq_nonneg (C₁ * R)]
      calc _ ≤ ((1 / 2 : ℝ) * R ^ 2) * (C₁ * R) ^ 2 :=
            h1.trans (mul_le_mul hS2_norm h2' (Real.sqrt_nonneg _) (by positivity))
        _ = (1 / 2 : ℝ) * C₁ ^ 2 * R ^ 4 := by ring
        _ ≤ C₁ ^ 2 * R ^ 4 := by nlinarith only [sq_nonneg C₁, pow_nonneg hR_nn 4]
    have ht2 : Real.sqrt (frobNormSq (S₃ * (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3))) ≤
        C₁ * R ^ 4 := by
      have h1 := frobNorm_mul_le_30p S₃ (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3)
      have ha := frobNorm_sub_le_30p (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2) (((1 / 6 : ℝ) : ℂ) • Y ^ 3)
      have hb := frobNorm_add_le_30p (-Y) (((1 / 2 : ℝ) : ℂ) • Y ^ 2)
      rw [frobNormSq_neg_30p, frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at hb
      rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at ha
      have hY2_1 : (C₁ * R) ^ 2 ≤ C₁ * R := by
        rw [sq]; exact mul_le_of_le_one_right (by positivity) (by linarith only [hY_le_half])
      have hY3_1 : (C₁ * R) ^ 3 ≤ C₁ * R := by
        rw [pow_succ]; exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hY_le_half])).trans hY2_1
      have hC1R_nn : 0 ≤ C₁ * R := mul_nonneg (by linarith only [hC1_ge1]) hR_nn
      have hfac : Real.sqrt (frobNormSq (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3)) ≤
          2 * C₁ * R := by linarith only [ha, hb, hY_lin, hY2_le, hY3_le, hY2_1, hY3_1, hC1R_nn]
      calc _ ≤ ((1 / 6 : ℝ) * R ^ 3) * (2 * C₁ * R) :=
            h1.trans (mul_le_mul hS3_norm hfac (Real.sqrt_nonneg _) (by positivity))
        _ = (1 / 3 : ℝ) * C₁ * R ^ 4 := by ring
        _ ≤ C₁ * R ^ 4 := by
            have h31 : (1 / 3 : ℝ) ≤ 1 := by norm_num
            have hnn : 0 ≤ C₁ * R ^ 4 := mul_nonneg (by linarith only [hC1_ge1]) (pow_nonneg hR_nn 4)
            calc (1 / 3 : ℝ) * C₁ * R ^ 4 = (1 / 3 : ℝ) * (C₁ * R ^ 4) := by ring
              _ ≤ 1 * (C₁ * R ^ 4) := mul_le_mul_of_nonneg_right h31 hnn
              _ = C₁ * R ^ 4 := one_mul _
    have ht0 : Real.sqrt (frobNormSq (-((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3))) ≤ C₁ ^ 3 * R ^ 4 := by
      rw [neg_smul, frobNormSq_neg_30p, frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by norm_num)]
      have hm := (frobNorm_mul_le_30p Xbar (Y ^ 3)).trans
        (mul_le_mul hXbar_norm hY3_le (Real.sqrt_nonneg _) hR_nn)
      calc (1 / 6 : ℝ) * Real.sqrt (frobNormSq (Xbar * Y ^ 3))
          ≤ (1 / 6 : ℝ) * (R * (C₁ * R) ^ 3) := mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = (1 / 6 : ℝ) * (C₁ ^ 3 * R ^ 4) := by ring
        _ ≤ 1 * (C₁ ^ 3 * R ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = C₁ ^ 3 * R ^ 4 := one_mul _
    -- `‖E_A * expNegY‖_HS = ‖E_A * (M.ρ gstar)ᴴ‖_HS = ‖E_A‖_HS ≤ C_e4 * R^4` (unitary invariance!)
    have ht3 : Real.sqrt (frobNormSq (E_A * expNegY)) ≤ C_e4 * R ^ 4 := by
      have hunit : frobNormSq (E_A * expNegY) = frobNormSq E_A := by
        rw [← hct_expY]
        unfold frobNormSq frobInner
        have hstep : (E_A * (M.ρ gstar)ᴴ)ᴴ * (E_A * (M.ρ gstar)ᴴ) =
            M.ρ gstar * (E_Aᴴ * E_A) * (M.ρ gstar)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.mul_assoc]
        rw [hstep, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          M.ρ_unitary gstar, Matrix.one_mul]
      rw [hunit]; exact hEA_norm
    -- `M.ρ (U p)` is unitary, so `frobNormSq (M.ρ (U p) * E_Y) = frobNormSq E_Y`!
    have ht4 : Real.sqrt (frobNormSq (A * E_Y)) ≤ C_e4 * C₁ ^ 4 * R ^ 4 := by
      have hA_mul : A * E_Y = ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (M.ρ (U p) * E_Y) := by
        dsimp only [A]; unfold blockMatrixMean
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by rw [Matrix.smul_mul]
      rw [hA_mul]
      calc Real.sqrt (frobNormSq (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (M.ρ (U p) * E_Y)))
          ≤ ∑ p : Fin L × Fin L, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • (M.ρ (U p) * E_Y))) :=
            frobNorm_sum_le_30p _ _
        _ = ∑ p : Fin L × Fin L, spec.b_wt p * Real.sqrt (frobNormSq E_Y) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (spec.hb_nonneg p)]
            congr 2
            unfold frobNormSq frobInner
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M.ρ (U p))ᴴ,
              M.ρ_unitary (U p), Matrix.one_mul]
        _ = Real.sqrt (frobNormSq E_Y) := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
        _ ≤ C_e4 * (C₁ * R) ^ 4 := hEY_norm
        _ = C_e4 * C₁ ^ 4 * R ^ 4 := by ring
    have ht5 : Real.sqrt (frobNormSq (E_A * E_Y)) ≤ C_e4 ^ 2 * C₁ ^ 4 * R ^ 4 := by
      have hR4_le1 : R ^ 4 ≤ 1 := pow_le_one₀ hR_nn hR_le1
      calc Real.sqrt (frobNormSq (E_A * E_Y))
          ≤ Real.sqrt (frobNormSq E_A) * Real.sqrt (frobNormSq E_Y) := frobNorm_mul_le_30p E_A E_Y
        _ ≤ (C_e4 * R ^ 4) * (C_e4 * (C₁ * R) ^ 4) :=
            mul_le_mul hEA_norm hEY_norm (Real.sqrt_nonneg _) (by positivity)
        _ = (C_e4 ^ 2 * C₁ ^ 4 * R ^ 4) * R ^ 4 := by ring
        _ ≤ C_e4 ^ 2 * C₁ ^ 4 * R ^ 4 := mul_le_of_le_one_right (by positivity) hR4_le1
    dsimp only [E₄]
    have h0 := frobNorm_sub_le_30p
      (-((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3) +
       S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) +
       S₃ * (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) + E_A * expNegY + A * E_Y)
      (E_A * E_Y)
    have ha := frobNorm_add_le_30p
      (-((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3) +
       S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) +
       S₃ * (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) + E_A * expNegY)
      (A * E_Y)
    have hb := frobNorm_add_le_30p
      (-((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3) +
       S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3) +
       S₃ * (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3))
      (E_A * expNegY)
    have hc := frobNorm_add_le_30p
      (-((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3) +
       S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3))
      (S₃ * (-Y + ((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3))
    have hd := frobNorm_add_le_30p
      (-((1 / 6 : ℝ) : ℂ) • (Xbar * Y ^ 3))
      (S₂ * (((1 / 2 : ℝ) : ℂ) • Y ^ 2 - ((1 / 6 : ℝ) : ℂ) • Y ^ 3))
    have hC_ge : C₁ ^ 3 + C₁ ^ 2 + C₁ + C_e4 + C_e4 * C₁ ^ 4 + C_e4 ^ 2 * C₁ ^ 4 ≤ C_E4 := by
      dsimp only [C_E4]
      have hC1_nn : 0 ≤ C₁ := by linarith only [hC1_ge1]
      have h1 : C₁ ^ 2 ≤ C₁ ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hC1_ge1
      have h2 : C₁ ≤ C₁ ^ 3 := (by rw [sq]; exact le_mul_of_one_le_right hC1_nn hC1_ge1 : C₁ ≤ C₁ ^ 2).trans h1
      have h3 : C₁ ^ 3 ≤ C₁ ^ 4 := by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hC1_nn 3) hC1_ge1
      have h4 : 0 ≤ C_e4 * C₁ ^ 4 := mul_nonneg hCe4_nn (pow_nonneg hC1_nn 4)
      linarith only [h1, h2, h3, h4, hCe4_nn]
    have hmul := mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hR_nn 4)
    calc Real.sqrt (frobNormSq _)
        ≤ (C₁ ^ 3 + C₁ ^ 2 + C₁ + C_e4 + C_e4 * C₁ ^ 4 + C_e4 ^ 2 * C₁ ^ 4) * R ^ 4 := by
          have hsum := h0.trans (add_le_add (ha.trans (add_le_add (hb.trans (add_le_add
            (hc.trans (add_le_add (hd.trans (add_le_add ht0 ht1)) ht2)) ht3)) ht4)) ht5)
          linarith only [hsum]
      _ ≤ C_E4 * R ^ 4 := hmul
  -- Step 5: Deduce `‖Δ‖_HS ≤ C₃ * R^3` from `frobInner (A * expNegY - 1) Δ = 0`!
  have hΔ_cubic : Real.sqrt (frobNormSq Δ) ≤ C₃ * R ^ 3 := by
    have heq0 : frobNormSq Δ = frobInner (P₃ + D₃ + E₄) Δ := by
      have h := horth_Δ
      rw [hdecomp, frobInner_add_left_30p, frobInner_add_left_30p, frobInner_add_left_30p,
        frobInner_add_left_30p, frobInner_add_left_30p, frobInner_neg_left_30p,
        hHquad_Δ, hKcomm_Δ, add_zero, add_zero] at h
      rw [frobInner_add_left_30p, frobInner_add_left_30p]
      unfold frobNormSq
      linarith only [h]
    have hcs : frobNormSq Δ ≤
        (C_P3 * R ^ 3 + C_D3 * R ^ 2 * Real.sqrt (frobNormSq Δ) + C_E4 * R ^ 4) *
          Real.sqrt (frobNormSq Δ) := by
      conv_lhs => rw [heq0]
      have h1 := (le_abs_self (frobInner (P₃ + D₃ + E₄) Δ)).trans (frobInner_abs_le_30p (P₃ + D₃ + E₄) Δ)
      have h2 := (frobNorm_add_le_30p (P₃ + D₃) E₄).trans
        (add_le_add (frobNorm_add_le_30p P₃ D₃) le_rfl)
      have h3 : Real.sqrt (frobNormSq (P₃ + D₃ + E₄)) ≤
          C_P3 * R ^ 3 + C_D3 * R ^ 2 * Real.sqrt (frobNormSq Δ) + C_E4 * R ^ 4 := by
        linarith only [h2, hP3_norm, hD3_norm, hE4_norm]
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
    have hdiv : Real.sqrt (frobNormSq Δ) ≤
        C_P3 * R ^ 3 + C_D3 * R ^ 2 * Real.sqrt (frobNormSq Δ) + C_E4 * R ^ 4 := by
      by_cases h0 : Real.sqrt (frobNormSq Δ) = 0
      · rw [h0]; positivity
      · have hpos : 0 < Real.sqrt (frobNormSq Δ) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        have hsq : Real.sqrt (frobNormSq Δ) * Real.sqrt (frobNormSq Δ) ≤
            (C_P3 * R ^ 3 + C_D3 * R ^ 2 * Real.sqrt (frobNormSq Δ) + C_E4 * R ^ 4) *
              Real.sqrt (frobNormSq Δ) := by
          rwa [Real.mul_self_sqrt (frobNormSq_nonneg_30p Δ)]
        exact le_of_mul_le_mul_right hsq hpos
    have hCD3_half : C_D3 * R ^ 2 ≤ 1 / 2 := by
      have hR_D3 : R ≤ 1 / Real.sqrt (2 * C_D3 + 1) :=
        hR_le.trans (le_trans (min_le_right _ _) (min_le_right _ _))
      have hR2 : R ^ 2 ≤ 1 / (2 * C_D3 + 1) := by
        have h1 := pow_le_pow_left₀ hR_nn hR_D3 2
        rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
      have h1 := mul_le_mul_of_nonneg_left hR2 (by positivity : 0 ≤ C_D3)
      have h2 : C_D3 * (1 / (2 * C_D3 + 1)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith only [show 0 ≤ C_D3 by positivity]
      exact h1.trans h2
    have hterm : C_D3 * R ^ 2 * Real.sqrt (frobNormSq Δ) ≤ (1 / 2 : ℝ) * Real.sqrt (frobNormSq Δ) :=
      mul_le_mul_of_nonneg_right hCD3_half (Real.sqrt_nonneg _)
    have hR4 : C_E4 * R ^ 4 ≤ C_E4 * R₀ * R ^ 3 := by
      rw [show R ^ 4 = R * R ^ 3 by ring]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR_le (pow_nonneg hR_nn 3))
        (by positivity : 0 ≤ C_E4)
      linarith only [this]
    dsimp only [C₃]
    linarith only [hdiv, hterm, hR4]
  -- Step 6: Plug `‖Δ‖_HS ≤ C₃ * R³` back into `frobInner (A * expNegY - 1) (T a) = 0` for all `a`!
  let Y₃ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := blockProjCubicLie T spec.b_wt X
  have hY3_span : Y₃ ∈ Submodule.span ℝ (Set.range T) := by
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← real_smul_eq_complex_smul_30p]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hcoord_diff : ∀ a : Fin M.dim, |frobInner (Δ - Y₃) (T a)| ≤ C_a * R ^ 4 := by
    intro a
    have hY3_a : frobInner Y₃ (T a) = frobInner P₃ (T a) := by
      have hsum_in : ∀ (s : Finset (Fin M.dim)) (f : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          frobInner (∑ b ∈ s, f b) (T a) = ∑ b ∈ s, frobInner (f b) (T a) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [frobInner]
        | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, frobInner_add_left_30p, ih]
      dsimp only [Y₃, blockProjCubicLie, P₃]
      rw [hsum_in]
      simp only [frobInner_smul_left_30p, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have heq_a : frobInner (Δ - Y₃) (T a) = frobInner (K_comm + D₃ + E₄) (T a) := by
      have h := horth_Ta a
      rw [hdecomp, frobInner_add_left_30p, frobInner_add_left_30p, frobInner_add_left_30p,
        frobInner_add_left_30p, frobInner_add_left_30p, frobInner_neg_left_30p,
        hHquad_Ta a, add_zero] at h
      rw [frobInner_sub_left_30p, hY3_a, frobInner_add_left_30p, frobInner_add_left_30p]
      linarith only [h]
    rw [heq_a]
    have hTa_norm : Real.sqrt (frobNormSq (T a)) = 1 := by
      unfold frobNormSq; simp [horth a a]
    have hcs := frobInner_abs_le_30p (K_comm + D₃ + E₄) (T a)
    rw [hTa_norm, mul_one] at hcs
    have hK_norm : Real.sqrt (frobNormSq K_comm) ≤ C₃ * R ^ 4 := by
      dsimp only [K_comm, matAd]
      rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := frobNorm_sub_le_30p (Xbar * Δ) (Δ * Xbar)
      have h2 := (frobNorm_mul_le_30p Xbar Δ).trans
        (mul_le_mul hXbar_norm hΔ_cubic (Real.sqrt_nonneg _) hR_nn)
      have h3 := (frobNorm_mul_le_30p Δ Xbar).trans
        (mul_le_mul hΔ_cubic hXbar_norm (Real.sqrt_nonneg _) (by positivity))
      calc (1 / 2 : ℝ) * Real.sqrt (frobNormSq (Xbar * Δ - Δ * Xbar))
          ≤ (1 / 2 : ℝ) * (R * (C₃ * R ^ 3) + (C₃ * R ^ 3) * R) := by linarith only [h1, h2, h3]
        _ = C₃ * R ^ 4 := by ring
    have hD3_4 : Real.sqrt (frobNormSq D₃) ≤ C_D3 * C₃ * R ^ 4 := by
      have h1 := hD3_norm.trans (mul_le_mul_of_nonneg_left hΔ_cubic (by positivity))
      have hR54 : R ^ 2 * (C₃ * R ^ 3) ≤ C₃ * R ^ 4 := by
        rw [show R ^ 2 * (C₃ * R ^ 3) = (C₃ * R ^ 4) * R by ring]
        exact mul_le_of_le_one_right (by positivity) hR_le1
      have h2 : C_D3 * R ^ 2 * (C₃ * R ^ 3) = C_D3 * (R ^ 2 * (C₃ * R ^ 3)) := by ring
      have h3 := mul_le_mul_of_nonneg_left hR54 (by positivity : 0 ≤ C_D3)
      calc Real.sqrt (frobNormSq D₃)
          ≤ C_D3 * R ^ 2 * (C₃ * R ^ 3) := h1
        _ = C_D3 * (R ^ 2 * (C₃ * R ^ 3)) := h2
        _ ≤ C_D3 * (C₃ * R ^ 4) := h3
        _ = C_D3 * C₃ * R ^ 4 := by ring
    have htri := (frobNorm_add_le_30p (K_comm + D₃) E₄).trans
      (add_le_add (frobNorm_add_le_30p K_comm D₃) le_rfl)
    calc |frobInner (K_comm + D₃ + E₄) (T a)|
        ≤ Real.sqrt (frobNormSq (K_comm + D₃ + E₄)) := hcs
      _ ≤ Real.sqrt (frobNormSq K_comm) + Real.sqrt (frobNormSq D₃) + Real.sqrt (frobNormSq E₄) := htri
      _ ≤ C₃ * R ^ 4 + C_D3 * C₃ * R ^ 4 + C_E4 * R ^ 4 :=
          add_le_add (add_le_add hK_norm hD3_4) hE4_norm
      _ = C_a * R ^ 4 := by dsimp only [C_a]; ring
  have hY_cubic : Real.sqrt (frobNormSq (Y - (Xbar + Y₃))) ≤ C₄ * R ^ 4 := by
    have heq : Y - (Xbar + Y₃) = Δ - Y₃ := by dsimp only [Δ]; abel
    rw [heq]
    have hparseval := (span_expand_and_parseval_30p T horth (Submodule.sub_mem _ hΔ_span hY3_span)).2
    have hsq : frobNormSq (Δ - Y₃) ≤ (C₄ * R ^ 4) ^ 2 := by
      rw [hparseval]
      calc (∑ a : Fin M.dim, (frobInner (Δ - Y₃) (T a)) ^ 2)
          ≤ ∑ _a : Fin M.dim, (C_a * R ^ 4) ^ 2 :=
            Finset.sum_le_sum fun a _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff a) 2
        _ = (M.dim : ℝ) * (C_a * R ^ 4) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (C₄ * R ^ 4) ^ 2 := by
            dsimp only [C₄]
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M.dim), mul_assoc]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg hC4_nn (pow_nonneg hR_nn 4)))
  exact ⟨htube, Y, hY_span, hY_exp, hY_lin, hΔ_cubic, hY_cubic⟩

/-! ### 3. Exact Uniform-Ball 4th-Order Expansion of the Physical Projected Observation Chord -/

/-- Exact homogeneous quartic observation-action polynomial for the true nearest-point projected
kernel (`v1.tex:1170–1185, 1441–1456`):
`Q₄^{\mathrm{obs}}(V, X) = -2 frobInner (V - X̄) (P₃ X) - (1/12)(‖[V, X̄]‖_HS² + Re Tr((V - X̄)⁴))`.
Notice `V - X̄ ∈ 𝔤`, so `frobInner (V - X̄) (Y₃ X) = frobInner (V - X̄) (P₃ X)` identically! -/
noncomputable def obsChordQuarticPoly {N L : ℕ} (b_wt : (Fin L × Fin L) → ℝ)
    (V : Matrix (Fin N) (Fin N) ℂ)
    (X : (Fin L × Fin L) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let Xbar := ∑ p : Fin L × Fin L, (b_wt p : ℂ) • X p
  (-(2 : ℝ)) * frobInner (V - Xbar) (blockProjCubicRaw b_wt X) -
    (1 / 12 : ℝ) * (frobNormSq (matAd V Xbar) + (((V - Xbar) ^ 4).trace).re)

/-- **Exact Uniform-Ball 4th-Order Expansion of the Physical Projected Observation Chord**
`M.chordDist v (spec.proj (blockMatrixMean M spec U)) ^ 2`:
for ALL `V, X p ∈ span ℝ (range T)` with `‖V‖_HS ≤ R`, `‖X p‖_HS ≤ R`, `R ≤ R₀`,
`M.ρ v = exp V`, `M.ρ (U p) = exp (X p)`:
- `inObsTube M spec U` holds strictly (zero fallback branch!), AND
- `|M.chordDist v (spec.proj (blockMatrixMean M spec U)) ^ 2 - (‖V - X̄‖_HS² + obsChordQuarticPoly spec.b_wt V X)| ≤ C₅ * R ^ 5`!
Leading quadratic term is EXACTLY `‖V - Q X‖_HS²`, cubic term is IDENTICALLY `0`, quartic term
is the exact homogeneous degree-4 polynomial `obsChordQuarticPoly`, and remainder is `O(R⁵)`! -/
public theorem physicalObsChord_taylor4_uniform_ball (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T)) :
    ∃ (R₀ C₅ : ℝ), 0 < R₀ ∧ 0 ≤ C₅ ∧
      ∀ (R : ℝ), 0 ≤ R → R ≤ R₀ →
      ∀ (V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (v : M.G)
        (X : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (U : (Fin L × Fin L) → M.G),
        V ∈ Submodule.span ℝ (Set.range T) →
        frobNormSq V ≤ R ^ 2 →
        M.ρ v = NormedSpace.exp V →
        (∀ p, X p ∈ Submodule.span ℝ (Set.range T)) →
        (∀ p, frobNormSq (X p) ≤ R ^ 2) →
        (∀ p, M.ρ (U p) = NormedSpace.exp (X p)) →
        inObsTube M spec U ∧
        |M.chordDist v (spec.proj (blockMatrixMean M spec U)) ^ 2 -
          (frobNormSq (V - ∑ p, (spec.b_wt p : ℂ) • X p) +
            obsChordQuarticPoly spec.b_wt V X)| ≤ C₅ * R ^ 5 := by
  obtain ⟨R₁, C₁, C₃, C₄, hR₁_pos, hC₁_nn, hC₃_nn, hC₄_nn, hproj3⟩ :=
    tubeProj_tangent_taylor3_uniform_ball M spec T hskew horth hexp hspan
  let R_max : ℝ := max 1 (C₁ * R₁ + 1)
  obtain ⟨C_ch, hCch_nn, hchord⟩ :=
    exp_chord_fourth_order_uniform_ball (N := M.repDim) R_max (by positivity)
  let R₀ : ℝ := min R₁ 1
  have hR₀_pos : 0 < R₀ := lt_min hR₁_pos zero_lt_one
  let C₅ : ℝ :=
    C_ch * (1 + C₁) ^ 6 + 4 * C₄ + C₃ ^ 2 +
    (1 / 12 : ℝ) * (8 * C₃ * (2 + C₃) + 4 * C₃ * (2 + C₃) ^ 3)
  refine ⟨R₀, C₅, hR₀_pos, by positivity, fun R hR_nn hR_le V v X U hV_span hV_norm hv_exp
    hX_span hX_norm hU_exp => ?_⟩
  have hR_le1 : R ≤ 1 := hR_le.trans (min_le_right _ _)
  have hR_leR1 : R ≤ R₁ := hR_le.trans (min_le_left _ _)
  obtain ⟨htube, Y, hY_span, hY_exp, hY_lin, hΔ_cub, hY_cub⟩ :=
    hproj3 R hR_nn hR_leR1 X U hX_span hX_norm hU_exp
  refine ⟨htube, ?_⟩
  let Xbar : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • X p
  let Y₃ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := blockProjCubicLie T spec.b_wt X
  let Δ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := Y - Xbar
  let E_Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := Y - (Xbar + Y₃)
  have hV_sqrt : Real.sqrt (frobNormSq V) ≤ R :=
    (Real.sqrt_le_sqrt hV_norm).trans_eq (Real.sqrt_sq hR_nn)
  have hXbar_span : Xbar ∈ Submodule.span ℝ (Set.range T) := by
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [← real_smul_eq_complex_smul_30p]; exact Submodule.smul_mem _ _ (hX_span p)
  have hXbar_sqrt : Real.sqrt (frobNormSq Xbar) ≤ R := by
    calc Real.sqrt (frobNormSq Xbar)
        ≤ ∑ p : Fin L × Fin L, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • X p)) :=
          frobNorm_sum_le_30p _ _
      _ ≤ ∑ p : Fin L × Fin L, spec.b_wt p * R := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [frobNormSq_smul_30p, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (spec.hb_nonneg p)]
          exact mul_le_mul_of_nonneg_left
            ((Real.sqrt_le_sqrt (hX_norm p)).trans_eq (Real.sqrt_sq hR_nn)) (spec.hb_nonneg p)
      _ = R := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
  have hV_skew : Vᴴ = -V := span_skew_30p T hskew hV_span
  have hY_skew : Yᴴ = -Y := span_skew_30p T hskew hY_span
  have hV_Rmax : frobNormSq V ≤ R_max ^ 2 :=
    hV_norm.trans (pow_le_pow_left₀ hR_nn (hR_le1.trans (le_max_left _ _)) 2)
  have hY_Rmax : frobNormSq Y ≤ R_max ^ 2 := by
    have h1 : Real.sqrt (frobNormSq Y) ≤ R_max :=
      hY_lin.trans ((mul_le_mul_of_nonneg_left hR_leR1 hC₁_nn).trans (by dsimp only [R_max]; linarith [le_max_right (1 : ℝ) (C₁ * R₁ + 1)]))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (frobNormSq_nonneg_30p Y)] at h2
  -- Step 1: Apply `exp_chord_fourth_order_uniform_ball` to `(Y, V)`!
  have hchord_YV := hchord Y V hY_skew hV_skew hY_Rmax hV_Rmax
  have hdist_eq : M.chordDist v (spec.proj (blockMatrixMean M spec U)) ^ 2 =
      frobNormSq (NormedSpace.exp Y - NormedSpace.exp V) := by
    unfold PCMGroupRep.chordDist
    rw [Real.sq_sqrt (frobNormSq_nonneg_30p _), hv_exp, hY_exp,
      ← frobNormSq_neg_30p (NormedSpace.exp Y - NormedSpace.exp V), neg_sub]
  rw [hdist_eq]
  -- Note: `frobNormSq (matAd Y V) = frobNormSq (matAd V Y)` (`matAd Y V = -matAd V Y`)
  have hmatAd_symm : frobNormSq (matAd Y V) = frobNormSq (matAd V Y) := by
    have hneg : matAd Y V = -matAd V Y := by unfold matAd; abel
    rw [hneg, frobNormSq_neg_30p]
  rw [hmatAd_symm] at hchord_YV
  have hrem_ch : C_ch * (Real.sqrt (frobNormSq Y) + Real.sqrt (frobNormSq V)) ^ 6 ≤
      C_ch * (1 + C₁) ^ 6 * R ^ 5 := by
    have hsum : Real.sqrt (frobNormSq Y) + Real.sqrt (frobNormSq V) ≤ (1 + C₁) * R := by
      linarith only [hY_lin, hV_sqrt]
    have h6 : (Real.sqrt (frobNormSq Y) + Real.sqrt (frobNormSq V)) ^ 6 ≤ (1 + C₁) ^ 6 * R ^ 6 := by
      calc _ ≤ ((1 + C₁) * R) ^ 6 := pow_le_pow_left₀ (by positivity) hsum 6
        _ = (1 + C₁) ^ 6 * R ^ 6 := by rw [mul_pow]
    have hR65 : R ^ 6 ≤ R ^ 5 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hR_nn 5) hR_le1
    calc C_ch * (Real.sqrt (frobNormSq Y) + Real.sqrt (frobNormSq V)) ^ 6
        ≤ C_ch * ((1 + C₁) ^ 6 * R ^ 6) := mul_le_mul_of_nonneg_left h6 hCch_nn
      _ ≤ C_ch * ((1 + C₁) ^ 6 * R ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR65 (by positivity)) hCch_nn
      _ = C_ch * (1 + C₁) ^ 6 * R ^ 5 := by ring
  -- Step 2: Expand `frobNormSq (V - Y)` using `V - Y = (V - Xbar) - Δ` and `Δ = Y₃ + E_Y`!
  have hinner_Y3_eq : frobInner (V - Xbar) Y₃ = frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X) := by
    have hexp_VX := (span_expand_and_parseval_30p T horth (Submodule.sub_mem _ hV_span hXbar_span)).1
    have hsum_r : ∀ (s : Finset (Fin M.dim)) (f : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (W : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        frobInner W (∑ a ∈ s, f a) = ∑ a ∈ s, frobInner W (f a) := by
      intro s f W; classical
      induction s using Finset.induction_on with
      | empty => simp [frobInner]
      | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, frobInner_add_right_30p, ih]
    conv_lhs => dsimp only [Y₃, blockProjCubicLie]; rw [hsum_r]
    conv_rhs => rw [hexp_VX]; rw [frobInner_comm_30p, hsum_r]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_smul_right_30p, frobInner_smul_right_30p, frobInner_comm_30p (blockProjCubicRaw spec.b_wt X)]
    ring
  have hquad_diff : |frobNormSq (V - Y) - (frobNormSq (V - Xbar) -
        2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X))| ≤
      (4 * C₄ + C₃ ^ 2) * R ^ 5 := by
    have hVY : V - Y = (V - Xbar) - Δ := by dsimp only [Δ]; abel
    have hΔ_eq : Δ = Y₃ + E_Y := by dsimp only [Δ, E_Y]; abel
    have hinner_Δ : frobInner (V - Xbar) Δ =
        frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X) + frobInner (V - Xbar) E_Y := by
      rw [hΔ_eq, frobInner_add_right_30p, hinner_Y3_eq]
    have hrew : (frobNormSq (V - Xbar) - 2 * (frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X) +
          frobInner (V - Xbar) E_Y) + frobNormSq Δ) -
        (frobNormSq (V - Xbar) - 2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X)) =
        -2 * frobInner (V - Xbar) E_Y + frobNormSq Δ := by ring
    rw [hVY, frobNormSq_sub_30p, hinner_Δ, hrew]
    have h1 := abs_add_le (-2 * frobInner (V - Xbar) E_Y) (frobNormSq Δ)
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (frobNormSq_nonneg_30p Δ)] at h1
    have hVX_norm : Real.sqrt (frobNormSq (V - Xbar)) ≤ 2 * R := by
      have := frobNorm_sub_le_30p V Xbar; linarith only [this, hV_sqrt, hXbar_sqrt]
    have h2 : 2 * |frobInner (V - Xbar) E_Y| ≤ 4 * C₄ * R ^ 5 := by
      have hcs := (frobInner_abs_le_30p (V - Xbar) E_Y).trans
        (mul_le_mul hVX_norm hY_cub (Real.sqrt_nonneg _) (by positivity))
      linarith only [hcs]
    have h3 : frobNormSq Δ ≤ C₃ ^ 2 * R ^ 5 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hΔ_cub 2
      rw [Real.sq_sqrt (frobNormSq_nonneg_30p Δ), mul_pow, show (R ^ 3) ^ 2 = R ^ 6 by ring] at hsq
      have hR65 : R ^ 6 ≤ R ^ 5 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hR_nn 5) hR_le1
      exact hsq.trans (mul_le_mul_of_nonneg_left hR65 (sq_nonneg C₃))
    linarith only [h1, h2, h3]
  -- Step 3: Compare quartic commutator & trace terms at `Y` vs `Xbar` (using `‖Y - Xbar‖ ≤ C₃ * R^3`!)
  have hcomm_diff : |frobNormSq (matAd V Y) - frobNormSq (matAd V Xbar)| ≤
      8 * C₃ * (2 + C₃) * R ^ 5 := by
    have hrew : matAd V Y = matAd V Xbar + matAd V Δ := by
      dsimp only [matAd, Δ]; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hrew, frobNormSq_add_30p,
      show frobNormSq (matAd V Xbar) + 2 * frobInner (matAd V Xbar) (matAd V Δ) +
          frobNormSq (matAd V Δ) - frobNormSq (matAd V Xbar) =
        2 * frobInner (matAd V Xbar) (matAd V Δ) + frobNormSq (matAd V Δ) by ring]
    have h1 := abs_add_le (2 * frobInner (matAd V Xbar) (matAd V Δ)) (frobNormSq (matAd V Δ))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (frobNormSq_nonneg_30p _)] at h1
    have hVX_comm : Real.sqrt (frobNormSq (matAd V Xbar)) ≤ 2 * R ^ 2 := by
      dsimp only [matAd]
      have ha := frobNorm_sub_le_30p (V * Xbar) (Xbar * V)
      have hb := (frobNorm_mul_le_30p V Xbar).trans (mul_le_mul hV_sqrt hXbar_sqrt (Real.sqrt_nonneg _) hR_nn)
      have hc := (frobNorm_mul_le_30p Xbar V).trans (mul_le_mul hXbar_sqrt hV_sqrt (Real.sqrt_nonneg _) hR_nn)
      linarith only [ha, hb, hc, sq R]
    have hVΔ_comm : Real.sqrt (frobNormSq (matAd V Δ)) ≤ 2 * C₃ * R ^ 4 := by
      dsimp only [matAd]
      have ha := frobNorm_sub_le_30p (V * Δ) (Δ * V)
      have hb := (frobNorm_mul_le_30p V Δ).trans (mul_le_mul hV_sqrt hΔ_cub (Real.sqrt_nonneg _) hR_nn)
      have hc := (frobNorm_mul_le_30p Δ V).trans (mul_le_mul hΔ_cub hV_sqrt (Real.sqrt_nonneg _) (by positivity))
      linarith only [ha, hb, hc, show R * (C₃ * R ^ 3) = C₃ * R ^ 4 by ring]
    have hterm1 : 2 * |frobInner (matAd V Xbar) (matAd V Δ)| ≤ 8 * C₃ * R ^ 5 := by
      have hcs := (frobInner_abs_le_30p (matAd V Xbar) (matAd V Δ)).trans
        (mul_le_mul hVX_comm hVΔ_comm (Real.sqrt_nonneg _) (by positivity))
      have hR65 : R ^ 6 ≤ R ^ 5 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hR_nn 5) hR_le1
      calc 2 * |frobInner (matAd V Xbar) (matAd V Δ)|
          ≤ 2 * (2 * R ^ 2 * (2 * C₃ * R ^ 4)) := by linarith only [hcs]
        _ = 8 * C₃ * R ^ 6 := by ring
        _ ≤ 8 * C₃ * R ^ 5 := mul_le_mul_of_nonneg_left hR65 (by positivity)
    have hterm2 : frobNormSq (matAd V Δ) ≤ 4 * C₃ ^ 2 * R ^ 5 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hVΔ_comm 2
      rw [Real.sq_sqrt (frobNormSq_nonneg_30p _), show (2 * C₃ * R ^ 4) ^ 2 = 4 * C₃ ^ 2 * R ^ 8 by ring] at hsq
      have hR85 : R ^ 8 ≤ R ^ 5 := by
        have : R ^ 3 ≤ 1 := pow_le_one₀ hR_nn hR_le1
        rw [show R ^ 8 = R ^ 5 * R ^ 3 by ring]
        exact mul_le_of_le_one_right (pow_nonneg hR_nn 5) this
      exact hsq.trans (mul_le_mul_of_nonneg_left hR85 (by positivity))
    have hcoeff : 8 * C₃ + 4 * C₃ ^ 2 ≤ 8 * C₃ * (2 + C₃) := by nlinarith only [hC₃_nn]
    have hfin := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hR_nn 5)
    linarith only [h1, hterm1, hterm2, hfin]
  have htr4_diff : |(((V - Y) ^ 4).trace).re - (((V - Xbar) ^ 4).trace).re| ≤
      4 * C₃ * (2 + C₃) ^ 3 * R ^ 5 := by
    let A := V - Y
    let B := V - Xbar
    have hA_skew : Aᴴ = -A := by dsimp only [A]; rw [Matrix.conjTranspose_sub, hV_skew, hY_skew]; abel
    have hB_skew : Bᴴ = -B := by
      dsimp only [B]; rw [Matrix.conjTranspose_sub, hV_skew, span_skew_30p T hskew hXbar_span]; abel
    have hA2_herm : (A ^ 2)ᴴ = A ^ 2 := by
      rw [sq, Matrix.conjTranspose_mul, hA_skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hB2_herm : (B ^ 2)ᴴ = B ^ 2 := by
      rw [sq, Matrix.conjTranspose_mul, hB_skew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have htrA : ((A ^ 4).trace).re = frobNormSq (A ^ 2) := by
      unfold frobNormSq frobInner; rw [hA2_herm, show A ^ 2 * A ^ 2 = A ^ 4 by rw [← pow_add]]
    have htrB : ((B ^ 4).trace).re = frobNormSq (B ^ 2) := by
      unfold frobNormSq frobInner; rw [hB2_herm, show B ^ 2 * B ^ 2 = B ^ 4 by rw [← pow_add]]
    rw [htrA, htrB]
    have hBA : A - B = -Δ := by dsimp only [A, B, Δ]; abel
    have hB_norm : Real.sqrt (frobNormSq B) ≤ 2 * R := by
      have := frobNorm_sub_le_30p V Xbar; linarith only [this, hV_sqrt, hXbar_sqrt]
    have hA_norm : Real.sqrt (frobNormSq A) ≤ (2 + C₃) * R := by
      have h1 : A = B - Δ := by dsimp only [A, B, Δ]; abel
      rw [h1]
      have h2 := frobNorm_sub_le_30p B Δ
      have hΔ1 : C₃ * R ^ 3 ≤ C₃ * R := by
        have : R ^ 2 ≤ 1 := pow_le_one₀ hR_nn hR_le1
        rw [show C₃ * R ^ 3 = (C₃ * R) * R ^ 2 by ring]
        exact mul_le_of_le_one_right (by positivity) this
      linarith only [h2, hB_norm, hΔ_cub, hΔ1]
    have hA2_sub_B2 : Real.sqrt (frobNormSq (A ^ 2 - B ^ 2)) ≤ 2 * (2 + C₃) * C₃ * R ^ 4 := by
      have hrew : A ^ 2 - B ^ 2 = (A - B) * A + B * (A - B) := sq_sub_sq_noncomm_30p A B
      rw [hrew, hBA]
      have h1 := frobNorm_add_le_30p (-Δ * A) (B * -Δ)
      have h1a : Real.sqrt (frobNormSq (-Δ * A)) = Real.sqrt (frobNormSq (Δ * A)) := by
        rw [Matrix.neg_mul, frobNormSq_neg_30p]
      have h1b : Real.sqrt (frobNormSq (B * -Δ)) = Real.sqrt (frobNormSq (B * Δ)) := by
        rw [Matrix.mul_neg, frobNormSq_neg_30p]
      rw [h1a, h1b] at h1
      have h2 := (frobNorm_mul_le_30p Δ A).trans (mul_le_mul hΔ_cub hA_norm (Real.sqrt_nonneg _) (by positivity))
      have h3 := (frobNorm_mul_le_30p B Δ).trans (mul_le_mul hB_norm hΔ_cub (Real.sqrt_nonneg _) (by positivity))
      have hB_le : 2 * R ≤ (2 + C₃) * R := by nlinarith only [hC₃_nn, hR_nn]
      have h3' : 2 * R * (C₃ * R ^ 3) ≤ (2 + C₃) * R * (C₃ * R ^ 3) :=
        mul_le_mul_of_nonneg_right hB_le (by positivity)
      have hsum : Real.sqrt (frobNormSq (-Δ * A + B * -Δ)) ≤
          C₃ * R ^ 3 * ((2 + C₃) * R) + (2 + C₃) * R * (C₃ * R ^ 3) := by
        have h3tot := h3.trans h3'
        exact h1.trans (add_le_add h2 h3tot)
      calc Real.sqrt (frobNormSq (-Δ * A + B * -Δ))
          ≤ C₃ * R ^ 3 * ((2 + C₃) * R) + (2 + C₃) * R * (C₃ * R ^ 3) := hsum
        _ = 2 * (2 + C₃) * C₃ * R ^ 4 := by ring
    have hA2_add_B2 : Real.sqrt (frobNormSq (A ^ 2 + B ^ 2)) ≤ 2 * (2 + C₃) ^ 2 * R ^ 2 := by
      have h1 := frobNorm_add_le_30p (A ^ 2) (B ^ 2)
      have h2 : Real.sqrt (frobNormSq (A ^ 2)) ≤ (2 + C₃) ^ 2 * R ^ 2 := by
        rw [sq]; exact (frobNorm_mul_le_30p A A).trans
          (by calc _ ≤ ((2 + C₃) * R) * ((2 + C₃) * R) := mul_le_mul hA_norm hA_norm (Real.sqrt_nonneg _) (by positivity)
            _ = (2 + C₃) ^ 2 * R ^ 2 := by ring)
      have h3 : Real.sqrt (frobNormSq (B ^ 2)) ≤ (2 + C₃) ^ 2 * R ^ 2 := by
        have hB' : Real.sqrt (frobNormSq B) ≤ (2 + C₃) * R := by nlinarith only [hB_norm, hC₃_nn, hR_nn]
        rw [sq]; exact (frobNorm_mul_le_30p B B).trans
          (by calc _ ≤ ((2 + C₃) * R) * ((2 + C₃) * R) := mul_le_mul hB' hB' (Real.sqrt_nonneg _) (by positivity)
            _ = (2 + C₃) ^ 2 * R ^ 2 := by ring)
      linarith only [h1, h2, h3]
    have hdiff_id : frobNormSq (A ^ 2) - frobNormSq (B ^ 2) =
        frobInner (A ^ 2 - B ^ 2) (A ^ 2 + B ^ 2) := by
      rw [frobInner_sub_left_30p, frobInner_add_right_30p, frobInner_add_right_30p,
        frobInner_comm_30p (B ^ 2) (A ^ 2)]
      unfold frobNormSq; ring
    rw [hdiff_id]
    have hcs := (frobInner_abs_le_30p (A ^ 2 - B ^ 2) (A ^ 2 + B ^ 2)).trans
      (mul_le_mul hA2_sub_B2 hA2_add_B2 (Real.sqrt_nonneg _) (by positivity))
    have hR65 : R ^ 6 ≤ R ^ 5 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hR_nn 5) hR_le1
    calc |frobInner (A ^ 2 - B ^ 2) (A ^ 2 + B ^ 2)|
        ≤ 2 * (2 + C₃) * C₃ * R ^ 4 * (2 * (2 + C₃) ^ 2 * R ^ 2) := hcs
      _ = 4 * C₃ * (2 + C₃) ^ 3 * R ^ 6 := by ring
      _ ≤ 4 * C₃ * (2 + C₃) ^ 3 * R ^ 5 := mul_le_mul_of_nonneg_left hR65 (by positivity)
  -- Step 4: Final triangle inequality assembly!
  dsimp only [obsChordQuarticPoly, C₅]
  have htri1 := abs_sub_le
    (frobNormSq (NormedSpace.exp Y - NormedSpace.exp V))
    (frobNormSq (V - Y) - (1 / 12 : ℝ) * (frobNormSq (matAd V Y) + (((V - Y) ^ 4).trace).re))
    (frobNormSq (V - Xbar) + (-2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X) -
      (1 / 12 : ℝ) * (frobNormSq (matAd V Xbar) + (((V - Xbar) ^ 4).trace).re)))
  have hmid : |(frobNormSq (V - Y) - (1 / 12 : ℝ) * (frobNormSq (matAd V Y) + (((V - Y) ^ 4).trace).re)) -
        (frobNormSq (V - Xbar) + (-2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X) -
          (1 / 12 : ℝ) * (frobNormSq (matAd V Xbar) + (((V - Xbar) ^ 4).trace).re)))| ≤
      (4 * C₄ + C₃ ^ 2 + (1 / 12 : ℝ) * (8 * C₃ * (2 + C₃) + 4 * C₃ * (2 + C₃) ^ 3)) * R ^ 5 := by
    rw [show (frobNormSq (V - Y) - (1 / 12 : ℝ) * (frobNormSq (matAd V Y) + (((V - Y) ^ 4).trace).re)) -
        (frobNormSq (V - Xbar) + (-2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X) -
          (1 / 12 : ℝ) * (frobNormSq (matAd V Xbar) + (((V - Xbar) ^ 4).trace).re))) =
        (frobNormSq (V - Y) - (frobNormSq (V - Xbar) - 2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X))) -
        (1 / 12 : ℝ) * ((frobNormSq (matAd V Y) - frobNormSq (matAd V Xbar)) +
          ((((V - Y) ^ 4).trace).re - (((V - Xbar) ^ 4).trace).re)) by ring]
    have ha := abs_sub
      (frobNormSq (V - Y) - (frobNormSq (V - Xbar) - 2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X)))
      ((1 / 12 : ℝ) * ((frobNormSq (matAd V Y) - frobNormSq (matAd V Xbar)) +
        ((((V - Y) ^ 4).trace).re - (((V - Xbar) ^ 4).trace).re)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)] at ha
    have hb := abs_add_le
      (frobNormSq (matAd V Y) - frobNormSq (matAd V Xbar))
      ((((V - Y) ^ 4).trace).re - (((V - Xbar) ^ 4).trace).re)
    linarith only [ha, hb, hquad_diff, hcomm_diff, htr4_diff]
  calc |frobNormSq (NormedSpace.exp Y - NormedSpace.exp V) -
          (frobNormSq (V - Xbar) + (-2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X) -
            (1 / 12 : ℝ) * (frobNormSq (matAd V Xbar) + (((V - Xbar) ^ 4).trace).re)))|
      ≤ |frobNormSq (NormedSpace.exp Y - NormedSpace.exp V) -
          (frobNormSq (V - Y) - (1 / 12 : ℝ) * (frobNormSq (matAd V Y) + (((V - Y) ^ 4).trace).re))| +
        |(frobNormSq (V - Y) - (1 / 12 : ℝ) * (frobNormSq (matAd V Y) + (((V - Y) ^ 4).trace).re)) -
          (frobNormSq (V - Xbar) + (-2 * frobInner (V - Xbar) (blockProjCubicRaw spec.b_wt X) -
            (1 / 12 : ℝ) * (frobNormSq (matAd V Xbar) + (((V - Xbar) ^ 4).trace).re)))| := htri1
    _ ≤ C_ch * (1 + C₁) ^ 6 * R ^ 5 +
        (4 * C₄ + C₃ ^ 2 + (1 / 12 : ℝ) * (8 * C₃ * (2 + C₃) + 4 * C₃ * (2 + C₃) ^ 3)) * R ^ 5 :=
        add_le_add (hchord_YV.trans hrem_ch) hmid
    _ = (C_ch * (1 + C₁) ^ 6 + 4 * C₄ + C₃ ^ 2 +
        (1 / 12 : ℝ) * (8 * C₃ * (2 + C₃) + 4 * C₃ * (2 + C₃) ^ 3)) * R ^ 5 := by ring

/-! ### 4. Multi-Layer True Projected Local Action Taylor-4 Expansion (`v1.tex:1441–1460`) -/

/-- Exact `(s + 1)`-layer full-sum Gaussian quadratic form `Q_{m, s}(X)` matching
`multiLayerTrueObsAction` (both microscopic `torusSqChordEnergy` and `oneLayerTrueObsAction`
carry the full unhalved sum; the common `1 / 2` enters in the Boltzmann exponent):
microscopic full squared-gradient sum `∑_e ‖X_{s, x+e} - X_{s, x}‖_HS²` PLUS `s` layers of
quadratic block-observation sum `∑_{r < s} ∑_Y ‖X_{r, Y} - (Q X_{r+1})_Y‖_HS²`! -/
noncomputable def multiLayerQuadForm (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  (∑ x : TorusSite (torusDim m L (Fin.last s).val),
      (frobNormSq (X (Fin.last s) (x + stepX _) - X (Fin.last s) x) +
       frobNormSq (X (Fin.last s) (x + stepY _) - X (Fin.last s) x))) +
    ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
      frobNormSq (X r.castSucc Y -
        ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
          X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                    ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val))))

/-- Exact `(s + 1)`-layer full-sum homogeneous quartic perturbation polynomial `V_{4, m, s}(X)`
matching `multiLayerTrueObsAction` (`-(1/12)` on the full microscopic bond sum + `obsChordQuarticPoly`
on all `s` coarse-graining layers)! -/
noncomputable def multiLayerQuarticPoly (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ)
    (X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  -(1 / 12 : ℝ) * (∑ x : TorusSite (torusDim m L (Fin.last s).val),
      ((frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
        (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re) +
       (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
        (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re))) +
    ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
      obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
        (fun p => X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                            ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val))))

/-- **Multi-Layer True Projected Local Action Taylor-4 Expansion (`v1.tex:1441–1460`):**
on ANY `(s + 1)`-layer torus stack `cfg : MultiLayerTorusConfig M m L s` inside the Cartan chart
`M.ρ (cfg r x) = exp (X r x)` with `‖X r x‖_HS ≤ R ≤ R₀`:
1. EVERY block at EVERY layer `r : Fin s` lies strictly inside `inObsTube M spec` (so `multiLayerTrueObsAction`
   is completely INDEPENDENT of fallback `tags`!);
2. `|multiLayerTrueObsAction M spec m s tags cfg - (multiLayerQuadForm M spec m s X + multiLayerQuarticPoly M spec m s X)| ≤ C_tot * R ^ 5`
   uniformly in `R ∈ [0, R₀]` and ALL fallback tags `tags`! -/
public theorem multilayer_true_projected_local_action_taylor4
    (M : PCMGroupRep) {L : ℕ} [NeZero L] (spec : GroupObsSpec M L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (m : ℕ) [NeZero m] (s : ℕ) :
    ∃ (R₀ C_tot : ℝ), 0 < R₀ ∧ 0 ≤ C_tot ∧
      ∀ (R : ℝ), 0 ≤ R → R ≤ R₀ →
      ∀ (X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
          Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (cfg : MultiLayerTorusConfig M m L s)
        (tags : ∀ r : Fin s, TorusSite (torusDim m L r.castSucc.val) → Fin L × Fin L),
        (∀ r x, X r x ∈ Submodule.span ℝ (Set.range T)) →
        (∀ r x, frobNormSq (X r x) ≤ R ^ 2) →
        (∀ r x, M.ρ (cfg r x) = NormedSpace.exp (X r x)) →
        (∀ (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)),
          inObsTube M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L
            (torusDim m L r.succ.val) Y (cfg r.succ))) ∧
        |multiLayerTrueObsAction M spec m s tags cfg -
          (multiLayerQuadForm M spec m s X + multiLayerQuarticPoly M spec m s X)| ≤
          C_tot * R ^ 5 := by
  obtain ⟨R₁, C₅, hR₁_pos, hC₅_nn, hobs4⟩ :=
    physicalObsChord_taylor4_uniform_ball M spec T hskew horth hexp hspan
  obtain ⟨C_ch, hCch_nn, hchord⟩ :=
    exp_chord_fourth_order_uniform_ball (N := M.repDim) 1 zero_le_one
  let R₀ : ℝ := min R₁ 1
  have hR₀_pos : 0 < R₀ := lt_min hR₁_pos zero_lt_one
  let n_top : ℕ := (torusDim m L (Fin.last s).val) ^ 2
  let n_obs : ℕ := ∑ r : Fin s, (torusDim m L r.castSucc.val) ^ 2
  let C_tot : ℝ := (n_top : ℝ) * (128 * C_ch) + (n_obs : ℝ) * C₅
  refine ⟨R₀, C_tot, hR₀_pos, by positivity, fun R hR_nn hR_le X cfg tags hX_span hX_norm hcfg_exp => ?_⟩
  have hR_le1 : R ≤ 1 := hR_le.trans (min_le_right _ _)
  have hR_leR1 : R ≤ R₁ := hR_le.trans (min_le_left _ _)
  have hobs_all : ∀ (r : Fin s) (Y : TorusSite (torusDim m L r.castSucc.val)),
      inObsTube M spec (readTorusBlockGen (torusDim m L r.castSucc.val) L
          (torusDim m L r.succ.val) Y (cfg r.succ)) ∧
      |M.chordDist (cfg r.castSucc Y)
          (spec.proj (blockMatrixMean M spec
            (readTorusBlockGen (torusDim m L r.castSucc.val) L
              (torusDim m L r.succ.val) Y (cfg r.succ)))) ^ 2 -
        (frobNormSq (X r.castSucc Y - ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
          X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                    ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val)))) +
         obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
          (fun p => X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                              ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val)))))| ≤
        C₅ * R ^ 5 := fun r Y =>
    hobs4 R hR_nn hR_leR1 (X r.castSucc Y) (cfg r.castSucc Y)
      (fun p => X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                          ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val))))
      (readTorusBlockGen (torusDim m L r.castSucc.val) L (torusDim m L r.succ.val) Y (cfg r.succ))
      (hX_span r.castSucc Y) (hX_norm r.castSucc Y) (hcfg_exp r.castSucc Y)
      (fun p => hX_span r.succ _) (fun p => hX_norm r.succ _) (fun p => hcfg_exp r.succ _)
  refine ⟨fun r Y => (hobs_all r Y).1, ?_⟩
  -- Microscopic bond expansion via `exp_chord_fourth_order_uniform_ball`
  have hbond_err : ∀ (x st : TorusSite (torusDim m L (Fin.last s).val)),
      |torusEdgeChord M (cfg (Fin.last s)) x st ^ 2 -
        (frobNormSq (X (Fin.last s) (x + st) - X (Fin.last s) x) -
          (1 / 12 : ℝ) * (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + st))) +
            (((X (Fin.last s) (x + st) - X (Fin.last s) x) ^ 4).trace).re))| ≤
        64 * C_ch * R ^ 5 := by
    intro x st
    have h1 := hchord (X (Fin.last s) x) (X (Fin.last s) (x + st))
      (span_skew_30p T hskew (hX_span (Fin.last s) x))
      (span_skew_30p T hskew (hX_span (Fin.last s) (x + st)))
      ((hX_norm (Fin.last s) x).trans (pow_le_pow_left₀ hR_nn hR_le1 2))
      ((hX_norm (Fin.last s) (x + st)).trans (pow_le_pow_left₀ hR_nn hR_le1 2))
    have heq : torusEdgeChord M (cfg (Fin.last s)) x st ^ 2 =
        frobNormSq (NormedSpace.exp (X (Fin.last s) x) - NormedSpace.exp (X (Fin.last s) (x + st))) := by
      unfold torusEdgeChord PCMGroupRep.chordDist
      rw [Real.sq_sqrt (frobNormSq_nonneg_30p _), hcfg_exp, hcfg_exp]
    rw [heq]
    have hsum_le : Real.sqrt (frobNormSq (X (Fin.last s) x)) +
        Real.sqrt (frobNormSq (X (Fin.last s) (x + st))) ≤ 2 * R := by
      have ha := (Real.sqrt_le_sqrt (hX_norm (Fin.last s) x)).trans_eq (Real.sqrt_sq hR_nn)
      have hb := (Real.sqrt_le_sqrt (hX_norm (Fin.last s) (x + st))).trans_eq (Real.sqrt_sq hR_nn)
      linarith only [ha, hb]
    have hR65 : R ^ 6 ≤ R ^ 5 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hR_nn 5) hR_le1
    have h6 : C_ch * (Real.sqrt (frobNormSq (X (Fin.last s) x)) +
        Real.sqrt (frobNormSq (X (Fin.last s) (x + st)))) ^ 6 ≤ 64 * C_ch * R ^ 5 := by
      calc _ ≤ C_ch * (2 * R) ^ 6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_le 6) hCch_nn
        _ = 64 * C_ch * R ^ 6 := by ring
        _ ≤ 64 * C_ch * R ^ 5 := mul_le_mul_of_nonneg_left hR65 (by positivity)
    exact h1.trans h6
  -- Sum microscopic bond errors (full sum: 2 bonds per site * 64 C_ch = 128 C_ch per site!)
  let micro_q : ℝ := ∑ x : TorusSite (torusDim m L (Fin.last s).val),
      (frobNormSq (X (Fin.last s) (x + stepX _) - X (Fin.last s) x) +
       frobNormSq (X (Fin.last s) (x + stepY _) - X (Fin.last s) x))
  let micro_4 : ℝ := -(1 / 12 : ℝ) * (∑ x : TorusSite (torusDim m L (Fin.last s).val),
      ((frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
        (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re) +
       (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
        (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re)))
  have hmicro_err : |torusSqChordEnergy M (cfg (Fin.last s)) - (micro_q + micro_4)| ≤
      (n_top : ℝ) * (128 * C_ch) * R ^ 5 := by
    have hrew : torusSqChordEnergy M (cfg (Fin.last s)) - (micro_q + micro_4) =
        ∑ x : TorusSite (torusDim m L (Fin.last s).val),
          ((torusEdgeChord M (cfg (Fin.last s)) x (stepX _) ^ 2 -
            (frobNormSq (X (Fin.last s) (x + stepX _) - X (Fin.last s) x) -
              (1 / 12 : ℝ) * (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
                (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re))) +
           (torusEdgeChord M (cfg (Fin.last s)) x (stepY _) ^ 2 -
            (frobNormSq (X (Fin.last s) (x + stepY _) - X (Fin.last s) x) -
              (1 / 12 : ℝ) * (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
                (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re)))) := by
      unfold torusSqChordEnergy; dsimp only [micro_q, micro_4]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hrew]
    have hsum_le : |∑ x : TorusSite (torusDim m L (Fin.last s).val),
          ((torusEdgeChord M (cfg (Fin.last s)) x (stepX _) ^ 2 -
            (frobNormSq (X (Fin.last s) (x + stepX _) - X (Fin.last s) x) -
              (1 / 12 : ℝ) * (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepX _))) +
                (((X (Fin.last s) (x + stepX _) - X (Fin.last s) x) ^ 4).trace).re))) +
           (torusEdgeChord M (cfg (Fin.last s)) x (stepY _) ^ 2 -
            (frobNormSq (X (Fin.last s) (x + stepY _) - X (Fin.last s) x) -
              (1 / 12 : ℝ) * (frobNormSq (matAd (X (Fin.last s) x) (X (Fin.last s) (x + stepY _))) +
                (((X (Fin.last s) (x + stepY _) - X (Fin.last s) x) ^ 4).trace).re))))| ≤
        ∑ _x : TorusSite (torusDim m L (Fin.last s).val), (128 * C_ch * R ^ 5) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
        (abs_add_le _ _).trans (by linarith only [hbond_err x (stepX _), hbond_err x (stepY _)]))
    have hcard : (Finset.univ : Finset (TorusSite (torusDim m L (Fin.last s).val))).card = n_top := by
      simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, sq, n_top]
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_le
    linarith only [hsum_le]
  -- Sum observation errors across all `s` layers (using `inObsTube` so `if` takes the true projection branch!)
  let obs_raw : ℝ := ∑ r : Fin s, oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
      (torusDim m L r.succ.val) (tags r) (cfg r.succ) (cfg r.castSucc)
  let obs_q : ℝ := ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
      frobNormSq (X r.castSucc Y - ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
        X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                  ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val))))
  let obs_4 : ℝ := ∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
      obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
        (fun p => X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                            ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val))))
  have hobs_sum_err : |obs_raw - (obs_q + obs_4)| ≤ (n_obs : ℝ) * C₅ * R ^ 5 := by
    dsimp only [obs_raw, obs_q, obs_4]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    calc |∑ r : Fin s, _|
        ≤ ∑ r : Fin s, |oneLayerTrueObsAction M spec (torusDim m L r.castSucc.val)
            (torusDim m L r.succ.val) (tags r) (cfg r.succ) (cfg r.castSucc) -
            ((∑ Y : TorusSite (torusDim m L r.castSucc.val), _) +
             (∑ Y : TorusSite (torusDim m L r.castSucc.val), _))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin s, ((torusDim m L r.castSucc.val ^ 2 : ℕ) : ℝ) * (C₅ * R ^ 5) := by
          refine Finset.sum_le_sum fun r _ => ?_
          unfold oneLayerTrueObsAction
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          have hcard : (Finset.univ : Finset (TorusSite (torusDim m L r.castSucc.val))).card =
              torusDim m L r.castSucc.val ^ 2 := by
            simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
          have hterm_le : ∀ Y : TorusSite (torusDim m L r.castSucc.val),
              |(letI : DecidablePred (inObsTube M spec) := Classical.decPred _
                let blk := readTorusBlockGen (torusDim m L r.castSucc.val) L
                    (torusDim m L r.succ.val) Y (cfg r.succ)
                let target := if inObsTube M spec blk then spec.proj (blockMatrixMean M spec blk)
                  else blk (tags r Y)
                M.chordDist (cfg r.castSucc Y) target ^ 2) -
               (frobNormSq (X r.castSucc Y - ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
                  X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                            ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val)))) +
                obsChordQuarticPoly spec.b_wt (X r.castSucc Y)
                  (fun p => X r.succ (((Y.1.val * L + p.1.val : ℕ) : ZMod (torusDim m L r.succ.val)),
                                      ((Y.2.val * L + p.2.val : ℕ) : ZMod (torusDim m L r.succ.val)))))| ≤
              C₅ * R ^ 5 := fun Y => by
            have ht := (hobs_all r Y).1
            simpa only [ht, ↓reduceIte] using (hobs_all r Y).2
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun Y _ => hterm_le Y).trans_eq
              (by rw [Finset.sum_const, hcard, nsmul_eq_mul]))
      _ = (n_obs : ℝ) * C₅ * R ^ 5 := by
          rw [← Finset.sum_mul]
          dsimp only [n_obs]
          push_cast; ring
  have htot_eq : multiLayerTrueObsAction M spec m s tags cfg -
        (multiLayerQuadForm M spec m s X + multiLayerQuarticPoly M spec m s X) =
      (torusSqChordEnergy M (cfg (Fin.last s)) - (micro_q + micro_4)) +
        (obs_raw - (obs_q + obs_4)) := by
    unfold multiLayerTrueObsAction multiLayerQuadForm multiLayerQuarticPoly
    dsimp only [micro_q, micro_4, obs_raw, obs_q, obs_4]
    ring
  rw [htot_eq]
  calc |(torusSqChordEnergy M (cfg (Fin.last s)) - (micro_q + micro_4)) + (obs_raw - (obs_q + obs_4))|
      ≤ |torusSqChordEnergy M (cfg (Fin.last s)) - (micro_q + micro_4)| +
          |obs_raw - (obs_q + obs_4)| := abs_add_le _ _
    _ ≤ (n_top : ℝ) * (128 * C_ch) * R ^ 5 + (n_obs : ℝ) * C₅ * R ^ 5 :=
        add_le_add hmicro_err hobs_sum_err
    _ = C_tot * R ^ 5 := by dsimp only [C_tot]; ring

end PCMMassGap
