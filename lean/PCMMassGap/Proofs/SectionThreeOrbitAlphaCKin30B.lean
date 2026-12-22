-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the kinetic energy through order four

`K_h` has row sums zero, so the kinetic energy is `-(1/4) ∑ K |q_x - q_y|²` and the expansion of the chord applies.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Kernels with row sums zero -/

section Kernel

variable {N : ℕ} {ι : Type*} [Fintype ι] {K : ι → ι → ℝ}

/-- The quartic form of a kinetic energy with the kernel `K`. -/
noncomputable def alcE4 (K : ι → ι → ℝ) (X : ι → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ i, frobInner (X i ^ 2) (∑ j, (K i j : ℂ) • X j ^ 2)) / 8 +
    (∑ i, frobInner (∑ j, (K i j : ℂ) • X j) (X i ^ 3)) / 6

/-- A bilinear form with row sums zero depends only on differences. -/
lemma alc_polar (hs : ∀ i j, K i j = K j i) (h0 : ∀ i, ∑ j, K i j = 0) (F G : ι → Matrix (Fin N) (Fin N) ℂ) :
    ∑ i, ∑ j, K i j * frobInner (F i) (G j) =
      -(1 / 2) * ∑ i, ∑ j, K i j * frobInner (F i - F j) (G i - G j) := by
  have h1 : ∑ i, ∑ j, K i j * frobInner (F i) (G i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, h0, zero_mul]
  have h2 : ∑ i, ∑ j, K i j * frobInner (F j) (G j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, (Finset.sum_congr rfl fun i _ => hs i j : ∑ i, K i j = ∑ i, K j i), h0, zero_mul]
  have h3 : ∑ i, ∑ j, K i j * frobInner (F j) (G i) = ∑ i, ∑ j, K i j * frobInner (F i) (G j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hs i j]
  have h4 : ∀ i j, K i j * frobInner (F i - F j) (G i - G j) = K i j * frobInner (F i) (G i) -
      K i j * frobInner (F i) (G j) - K i j * frobInner (F j) (G i) + K i j * frobInner (F j) (G j) := fun i j => by
    rw [frobInner_sub_right_oc, frobInner_comm_oc _ (G i), frobInner_comm_oc _ (G j), frobInner_sub_right_oc,
      frobInner_sub_right_oc, frobInner_comm_oc (G i), frobInner_comm_oc (G i), frobInner_comm_oc (G j),
      frobInner_comm_oc (G j)]
    ring
  simp_rw [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  ring

lemma alc_E4_eq (hs : ∀ i j, K i j = K j i) (h0 : ∀ i, ∑ j, K i j = 0) {X : ι → Matrix (Fin N) (Fin N) ℂ}
    (hX : ∀ i, (X i)ᴴ = -X i) :
    alcE4 K X = (1 / 48) * ∑ i, ∑ j, K i j *
      (frobNormSq (matAd (X i) (X j)) + (((X i - X j) ^ 4).trace).re) := by
  have h1 : ∑ i, frobInner (X i ^ 2) (∑ j, (K i j : ℂ) • X j ^ 2) =
      ∑ i, ∑ j, K i j * frobInner (X i ^ 2) (X j ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobInner_sum_right_oc]
    exact Finset.sum_congr rfl fun j _ => frobInner_smul_right_oc _ _ _
  have h2 : ∑ i, frobInner (∑ j, (K i j : ℂ) • X j) (X i ^ 3) =
      ∑ i, ∑ j, K i j * frobInner (X i) (X j ^ 3) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobInner_sum_left_oc]
    exact Finset.sum_congr rfl fun j _ => by rw [frobInner_smul_left_oc, hs i j]
  unfold alcE4
  rw [h1, h2, alc_polar hs h0 (fun i => X i ^ 2) (fun i => X i ^ 2), alc_polar hs h0 X (fun i => X i ^ 3)]
  have h3 : ∀ i j, K i j * (frobNormSq (matAd (X i) (X j)) + (((X i - X j) ^ 4).trace).re) =
      -3 * (K i j * frobInner (X i ^ 2 - X j ^ 2) (X i ^ 2 - X j ^ 2)) -
        4 * (K i j * frobInner (X i - X j) (X i ^ 3 - X j ^ 3)) := fun i j => by
    have h4 := chord_quartic_eq_matrix_square_cubic (X i) (X j) (hX i) (hX j)
    have h5 : frobNormSq (matAd (X i) (X j)) + (((X i - X j) ^ 4).trace).re =
        -3 * frobNormSq (X i ^ 2 - X j ^ 2) - 4 * frobInner (X i - X j) (X i ^ 3 - X j ^ 3) := by linarith
    rw [h5]; unfold frobNormSq; ring
  simp_rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Kernel

/-! ### 2. Sizes -/

section Size

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

lemma alc_colMat (v : Fin M.dim → ℝ) : colMat T v = lieElt T v := rfl

lemma alc_colMat_smul (g : ℝ) (v : Fin M.dim → ℝ) : colMat T (fun a => g * v a) = (g : ℂ) • colMat T v := by
  unfold colMat
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul, mul_smul]

lemma alc_colMat_skew (hT : IsLieFrame M T) (v : Fin M.dim → ℝ) : (colMat T v)ᴴ = -colMat T v := by
  unfold colMat
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hT.skew a, smul_neg]

lemma alc_colMat_inner (hT : IsLieFrame M T) (u v : Fin M.dim → ℝ) :
    frobInner (colMat T u) (colMat T v) = ∑ a, u a * v a := by
  conv_lhs => unfold colMat
  rw [frobInner_sum_left_oc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_smul_left_oc]
  congr 1
  exact frobInner_lieElt hT.orth a v

lemma alc_size (hT : IsLieFrame M T) {v : Fin M.dim → ℝ} {R : ℝ} (hv : ‖v‖ ≤ R) :
    frobNormSq (colMat T v) ≤ ((M.dim + 1) * R) ^ 2 := by
  rw [alc_colMat, frobNormSq_lieElt hT.orth]
  have hd : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  calc ∑ a, v a ^ 2 ≤ ∑ _a : Fin M.dim, R ^ 2 := Finset.sum_le_sum fun a _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm v a).trans hv) 2
    _ = M.dim * R ^ 2 := by simp
    _ ≤ ((M.dim + 1) * R) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg R)

end Size

/-! ### 3. The kinetic energy -/

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L}

/-- **The kinetic energy through order four.** -/
theorem alc_kin (hT : IsLieFrame M T) (hL : 6 ≤ L) (h n : ℕ) [NeZero n] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : TorusSite n → Fin M.dim → ℝ, ‖ξ‖ ≤ 1 →
      |alpKin fam h n (cfgOf T ξ) - (1 / 2) * ∑ a, ∑ x, ∑ y, torusK fam h n x y * (ξ x a * ξ y a) -
        alcE4 (torusK fam h n) (fun x => colMat T (ξ x))| ≤ C * ‖ξ‖ ^ 6 := by
  obtain ⟨C0, hC0, hch⟩ := exp_chord_fourth_order_uniform_ball (N := M.repDim) (M.dim + 1 : ℝ) (by positivity)
  have hs := torusK_symm hL fam h n
  have h0 := torusK_row_sum_zero hL fam h n
  refine ⟨(1 / 4) * ∑ x, ∑ y, |torusK fam h n x y| * (C0 * (2 * (M.dim + 1)) ^ 6), by positivity, fun ξ hξ => ?_⟩
  have hsk : ∀ x, (colMat T (ξ x))ᴴ = -colMat T (ξ x) := fun x => alc_colMat_skew hT _
  have hsz : ∀ x, frobNormSq (colMat T (ξ x)) ≤ ((M.dim + 1) * ‖ξ‖) ^ 2 := fun x =>
    alc_size hT (norm_le_pi_norm ξ x)
  have hd : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hsz1 : ∀ x, frobNormSq (colMat T (ξ x)) ≤ (M.dim + 1 : ℝ) ^ 2 := fun x =>
    (hsz x).trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) hξ) 2)
  have h1 : alpKin fam h n (cfgOf T ξ) = -(1 / 4) * ∑ x, ∑ y, torusK fam h n x y *
      frobNormSq (NormedSpace.exp (colMat T (ξ x)) - NormedSpace.exp (colMat T (ξ y))) := by
    unfold alpKin
    rw [alc_polar hs h0 (fun x => M.ρ (cfgOf T ξ x)) (fun x => M.ρ (cfgOf T ξ x))]
    have h2 : ∀ x, M.ρ (cfgOf T ξ x) = NormedSpace.exp (colMat T (ξ x)) := fun x => hT.rho_expG (ξ x)
    simp_rw [h2]
    unfold frobNormSq
    ring
  have h3 : ∑ a, ∑ x, ∑ y, torusK fam h n x y * (ξ x a * ξ y a) = -(1 / 2) * ∑ x, ∑ y, torusK fam h n x y *
      frobNormSq (colMat T (ξ x) - colMat T (ξ y)) := by
    have h4 := alc_polar hs h0 (fun x => colMat T (ξ x)) (fun x => colMat T (ξ x))
    refine Eq.trans ?_ h4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [alc_colMat_inner hT, Finset.mul_sum]
  rw [h1, h3, alc_E4_eq hs h0 hsk]
  have h5 : -(1 / 4) * ∑ x, ∑ y, torusK fam h n x y *
        frobNormSq (NormedSpace.exp (colMat T (ξ x)) - NormedSpace.exp (colMat T (ξ y))) -
      1 / 2 * (-(1 / 2) * ∑ x, ∑ y, torusK fam h n x y * frobNormSq (colMat T (ξ x) - colMat T (ξ y))) -
      1 / 48 * ∑ x, ∑ y, torusK fam h n x y * (frobNormSq (matAd (colMat T (ξ x)) (colMat T (ξ y))) +
        (((colMat T (ξ x) - colMat T (ξ y)) ^ 4).trace).re) =
      -(1 / 4) * ∑ x, ∑ y, torusK fam h n x y *
        (frobNormSq (NormedSpace.exp (colMat T (ξ x)) - NormedSpace.exp (colMat T (ξ y))) -
          (frobNormSq (colMat T (ξ y) - colMat T (ξ x)) - (1 / 12) *
            (frobNormSq (matAd (colMat T (ξ x)) (colMat T (ξ y))) +
              (((colMat T (ξ y) - colMat T (ξ x)) ^ 4).trace).re))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have h6 : colMat T (ξ y) - colMat T (ξ x) = -(colMat T (ξ x) - colMat T (ξ y)) := by abel
    rw [h6, frobNormSq_neg_oc, Even.neg_pow (by decide)]
    ring
  rw [h5, abs_mul, show |(-(1 / 4) : ℝ)| = 1 / 4 by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (hch _ _ (hsk x) (hsk y) (hsz1 x) (hsz1 y)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have h7 : ∀ x, Real.sqrt (frobNormSq (colMat T (ξ x))) ≤ (M.dim + 1) * ‖ξ‖ := fun x =>
    (Real.sqrt_le_sqrt (hsz x)).trans_eq (Real.sqrt_sq (by positivity))
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ((add_le_add (h7 x) (h7 y)).trans (le_of_eq (by ring))) 6

end PCMMassGap
