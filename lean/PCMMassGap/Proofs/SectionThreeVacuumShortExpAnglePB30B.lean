-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexMat30B
import Mathlib

/-!
# Section 3, the vacuum part: pairs of values that are close, for the predicted angles

`VacuPB A K x y`: both values are at most `K`, and their distance is at most `K / A`. `VacuKB` is the same relation for
kernels in `ℓ¹`. The relation is stable under kernel sums and bilinear maps.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Classical Filter

/-- Two values of size `K` at distance `K / A`. -/
structure VacuPB {F : Type*} [NormedAddCommGroup F] (A K : ℝ) (x y : F) : Prop where
  left : ‖x‖ ≤ K
  right : ‖y‖ ≤ K
  dist : A * ‖x - y‖ ≤ K

/-- Two kernels of `ℓ¹` size `a` at distance `a / A`. -/
structure VacuKB {ι : Type*} [Fintype ι] (A a : ℝ) (k k' : ι → ℝ) : Prop where
  left : ∑ i, |k i| ≤ a
  right : ∑ i, |k' i| ≤ a
  dist : A * ∑ i, |k i - k' i| ≤ a

section Rules

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {A K K' : ℝ} {x y : F}

lemma VacuPB.nonneg (h : VacuPB A K x y) : 0 ≤ K := (norm_nonneg _).trans h.left

lemma VacuPB.mono (h : VacuPB A K x y) (hK : K ≤ K') : VacuPB A K' x y := ⟨h.left.trans hK, h.right.trans hK, h.dist.trans hK⟩

lemma VacuPB.const (hx : ‖x‖ ≤ K) : VacuPB A K x x := ⟨hx, hx, by
  rw [sub_self, norm_zero, mul_zero]; exact (norm_nonneg _).trans hx⟩

lemma VacuPB.add (hA : 0 ≤ A) {x' y' : F} (h : VacuPB A K x y) (h' : VacuPB A K' x' y') : VacuPB A (K + K') (x + x') (y + y') := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.left h'.left), (norm_add_le _ _).trans (add_le_add h.right h'.right), ?_⟩
  have h1 : x + x' - (y + y') = (x - y) + (x' - y') := by abel
  rw [h1]
  calc _ ≤ A * (‖x - y‖ + ‖x' - y'‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hA
    _ = A * ‖x - y‖ + A * ‖x' - y'‖ := mul_add _ _ _
    _ ≤ _ := add_le_add h.dist h'.dist

lemma VacuPB.neg (h : VacuPB A K x y) : VacuPB A K (-x) (-y) :=
  ⟨by rw [norm_neg]; exact h.left, by rw [norm_neg]; exact h.right, by
    rw [show -x - -y = -(x - y) by abel, norm_neg]; exact h.dist⟩

lemma VacuPB.sub (hA : 0 ≤ A) {x' y' : F} (h : VacuPB A K x y) (h' : VacuPB A K' x' y') : VacuPB A (K + K') (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add hA h'.neg

lemma VacuPB.smul (hA : 0 ≤ A) (h : VacuPB A K x y) (c : ℝ) : VacuPB A (|c| * K) (c • x) (c • y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h.left (abs_nonneg c)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h.right (abs_nonneg c)
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc A * (|c| * ‖x - y‖) = |c| * (A * ‖x - y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.dist (abs_nonneg c)

/-- Sums against kernels that are close. -/
lemma VacuPB.ker (hA : 0 ≤ A) {ι : Type*} [Fintype ι] {k k' : ι → ℝ} {a : ℝ} (hk : VacuKB A a k k') {f g : ι → F}
    (h : ∀ i, VacuPB A K (f i) (g i)) (hK : 0 ≤ K) : VacuPB A (2 * a * K) (∑ i, k i • f i) (∑ i, k' i • g i) := by
  have ha : 0 ≤ a := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hk.left
  have h0 : ∀ (k : ι → ℝ) (f : ι → F), ∑ i, |k i| ≤ a → (∀ i, ‖f i‖ ≤ K) → ‖∑ i, k i • f i‖ ≤ a * K := fun k f h1 h2 => by
    calc _ ≤ ∑ i, |k i| * K := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (h2 i) (abs_nonneg _))
      _ = (∑ i, |k i|) * K := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hK
  have haK : 0 ≤ a * K := mul_nonneg ha hK
  refine ⟨(h0 k f hk.left fun i => (h i).left).trans (by linarith), (h0 k' g hk.right fun i => (h i).right).trans
    (by linarith), ?_⟩
  have h1 : ∑ i, k i • f i - ∑ i, k' i • g i = ∑ i, ((k i - k' i) • f i + k' i • (f i - g i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, smul_sub]; abel
  rw [h1]
  calc A * ‖∑ i, ((k i - k' i) • f i + k' i • (f i - g i))‖
      ≤ A * ∑ i, (|k i - k' i| * K + |k' i| * ‖f i - g i‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) hA
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (h i).left (abs_nonneg _)) _
    _ = (A * ∑ i, |k i - k' i|) * K + ∑ i, |k' i| * (A * ‖f i - g i‖) := by
        rw [Finset.sum_add_distrib, mul_add, ← Finset.sum_mul, Finset.mul_sum (s := Finset.univ), mul_assoc]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ a * K + ∑ i, |k' i| * K := add_le_add (mul_le_mul_of_nonneg_right hk.dist hK)
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).dist (abs_nonneg _))
    _ ≤ a * K + a * K := by
        rw [← Finset.sum_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_right hk.right hK) _
    _ = _ := by ring

/-- Bilinear maps. -/
lemma VacuPB.bil (hA : 0 ≤ A) (B : F →ₗ[ℝ] G →ₗ[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ u v, ‖B u v‖ ≤ C * (‖u‖ * ‖v‖)) {u v : G}
    (h : VacuPB A K x y) (h' : VacuPB A K' u v) : VacuPB A (2 * C * (K * K')) (B x u) (B y v) := by
  have hK := h.nonneg
  have hK' := h'.nonneg
  have h0 : ∀ a b, ‖a‖ ≤ K → ‖b‖ ≤ K' → ‖B a b‖ ≤ C * (K * K') := fun a b h1 h2 => (hB a b).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) hK) hC)
  have hp : 0 ≤ C * (K * K') := by positivity
  refine ⟨(h0 _ _ h.left h'.left).trans (by linarith), (h0 _ _ h.right h'.right).trans (by linarith), ?_⟩
  have h1 : B x u - B y v = B (x - y) u + B y (u - v) := by
    rw [map_sub, LinearMap.sub_apply, map_sub]; abel
  rw [h1]
  calc A * ‖B (x - y) u + B y (u - v)‖ ≤ A * (C * (‖x - y‖ * K') + C * (K * ‖u - v‖)) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hA
        · exact (hB _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h'.left (norm_nonneg _)) hC)
        · exact (hB _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.right (norm_nonneg _)) hC)
    _ = C * ((A * ‖x - y‖) * K' + K * (A * ‖u - v‖)) := by ring
    _ ≤ C * (K * K' + K * K') := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h.dist hK')
        (mul_le_mul_of_nonneg_left h'.dist hK)) hC
    _ = _ := by ring

lemma VacuPB.pi {ι : Type*} [Fintype ι] {f g : ι → F} (hK : 0 ≤ K) (hA : 0 < A) (h : ∀ i, VacuPB A K (f i) (g i)) : VacuPB A K f g := by
  refine ⟨(pi_norm_le_iff_of_nonneg hK).mpr fun i => (h i).left, (pi_norm_le_iff_of_nonneg hK).mpr fun i => (h i).right, ?_⟩
  rw [mul_comm, ← le_div_iff₀ hA]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [le_div_iff₀ hA, mul_comm]; exact (h i).dist

end Rules

/-- A bilinear map on finite-dimensional spaces is bounded. -/
lemma vacu_bil_bound {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (B : F →ₗ[ℝ] G →ₗ[ℝ] H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y, ‖B x y‖ ≤ C * (‖x‖ * ‖y‖) := by
  let B' : F →L[ℝ] G →L[ℝ] H :=
    LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := G) (F' := H)).toLinearMap ∘ₗ B)
  have h0 : 0 ≤ ‖B'‖ := norm_nonneg B'
  refine ⟨1 + ‖B'‖, by linarith, fun x y => ?_⟩
  have h1 : ‖B x y‖ ≤ ‖B'‖ * ‖x‖ * ‖y‖ := B'.le_opNorm₂ x y
  have h2 : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  nlinarith

section Mat

open scoped Matrix.Norms.Operator

variable {A K K' : ℝ}

lemma VacuPB.mat_mul (hA : 0 ≤ A) {N : ℕ} {X X' Y Y' : EMat N} (h : VacuPB A K X X') (h' : VacuPB A K' Y Y') :
    VacuPB A (2 * (K * K')) (X * Y) (X' * Y') := by
  have h1 := VacuPB.bil hA (LinearMap.mul ℝ (EMat N)) zero_le_one (fun u v => by
    rw [one_mul]; exact norm_mul_le u v) h h'
  rwa [mul_one] at h1

/-- The Frobenius product is bounded. -/
lemma vacu_frob_bound (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ X Y : EMat N, |frobInner X Y| ≤ C * (‖X‖ * ‖Y‖) := by
  obtain ⟨C, hC, h⟩ := vacu_bil_bound (frobB N)
  refine ⟨C, hC, fun X Y => ?_⟩
  have h1 := h X Y
  rwa [Real.norm_eq_abs] at h1

lemma VacuPB.frob (hA : 0 ≤ A) {N : ℕ} {C : ℝ} (hC : 0 ≤ C) (hB : ∀ X Y : EMat N, |frobInner X Y| ≤ C * (‖X‖ * ‖Y‖))
    {X X' Y Y' : EMat N} (h : VacuPB A K X X') (h' : VacuPB A K' Y Y') :
    VacuPB A (2 * C * (K * K')) (frobInner X Y) (frobInner X' Y') :=
  VacuPB.bil hA (frobB N) hC (fun u v => by rw [Real.norm_eq_abs]; exact hB u v) h h'

/-- Complex multiples by real numbers. -/
lemma VacuPB.ker_mat (hA : 0 ≤ A) {N : ℕ} {ι : Type*} [Fintype ι] {k k' : ι → ℝ} {a : ℝ} (hk : VacuKB A a k k')
    {f g : ι → EMat N} (h : ∀ i, VacuPB A K (f i) (g i)) (hK : 0 ≤ K) :
    VacuPB A (2 * a * K) (∑ i, (k i : ℂ) • f i) (∑ i, (k' i : ℂ) • g i) := by
  simp only [real_smul_mat]
  exact VacuPB.ker hA hk h hK

lemma VacuPB.smul_mat (hA : 0 ≤ A) {N : ℕ} {X Y : EMat N} (h : VacuPB A K X Y) (c : ℝ) :
    VacuPB A (|c| * K) ((c : ℂ) • X) ((c : ℂ) • Y) := by
  simp only [real_smul_mat]; exact h.smul hA c

end Mat

end PCMMassGap
