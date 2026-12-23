-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexMat30B
public import PCMMassGap.Proofs.SectionThreeOrbitProj30B
import Mathlib

/-!
# Section 3, the vacuum part: pairs of values that are close

`PB A K x y`: both values are at most `K`, and their distance is at most `K / A`. With `A = exp(c R)` this is the relation
between an object of the model with cut kernels and the same object of the model with complete kernels. The relation is
stable under sums against kernels that are close in `ℓ¹`, under bilinear maps, and under Lipschitz functions.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Classical Filter

/-- Two values of size `K` at distance `K / A`. -/
structure PB {F : Type*} [NormedAddCommGroup F] (A K : ℝ) (x y : F) : Prop where
  left : ‖x‖ ≤ K
  right : ‖y‖ ≤ K
  dist : A * ‖x - y‖ ≤ K

/-- Two kernels of `ℓ¹` size `a` at distance `a / A`. -/
structure KB {ι : Type*} [Fintype ι] (A a : ℝ) (k k' : ι → ℝ) : Prop where
  left : ∑ i, |k i| ≤ a
  right : ∑ i, |k' i| ≤ a
  dist : A * ∑ i, |k i - k' i| ≤ a

section Rules

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {A K K' : ℝ} {x y : F}

lemma PB.nonneg (h : PB A K x y) : 0 ≤ K := (norm_nonneg _).trans h.left

lemma PB.mono (h : PB A K x y) (hK : K ≤ K') : PB A K' x y := ⟨h.left.trans hK, h.right.trans hK, h.dist.trans hK⟩

lemma PB.const (hx : ‖x‖ ≤ K) : PB A K x x := ⟨hx, hx, by
  rw [sub_self, norm_zero, mul_zero]; exact (norm_nonneg _).trans hx⟩

lemma PB.add (hA : 0 ≤ A) {x' y' : F} (h : PB A K x y) (h' : PB A K' x' y') : PB A (K + K') (x + x') (y + y') := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.left h'.left), (norm_add_le _ _).trans (add_le_add h.right h'.right), ?_⟩
  have h1 : x + x' - (y + y') = (x - y) + (x' - y') := by abel
  rw [h1]
  calc _ ≤ A * (‖x - y‖ + ‖x' - y'‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hA
    _ = A * ‖x - y‖ + A * ‖x' - y'‖ := mul_add _ _ _
    _ ≤ _ := add_le_add h.dist h'.dist

lemma PB.neg (h : PB A K x y) : PB A K (-x) (-y) :=
  ⟨by rw [norm_neg]; exact h.left, by rw [norm_neg]; exact h.right, by
    rw [show -x - -y = -(x - y) by abel, norm_neg]; exact h.dist⟩

lemma PB.sub (hA : 0 ≤ A) {x' y' : F} (h : PB A K x y) (h' : PB A K' x' y') : PB A (K + K') (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add hA h'.neg

lemma PB.smul (hA : 0 ≤ A) (h : PB A K x y) (c : ℝ) : PB A (|c| * K) (c • x) (c • y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h.left (abs_nonneg c)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h.right (abs_nonneg c)
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc A * (|c| * ‖x - y‖) = |c| * (A * ‖x - y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.dist (abs_nonneg c)

lemma PB.zero (hK : 0 ≤ K) : PB A K (0 : F) 0 := PB.const (by rwa [norm_zero])

lemma PB.sum (hA : 0 ≤ A) {ι : Type*} (S : Finset ι) {f g : ι → F} {k : ι → ℝ} (h : ∀ i ∈ S, PB A (k i) (f i) (g i)) :
    PB A (∑ i ∈ S, k i) (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simpa using PB.zero (A := A) (F := F) le_rfl
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hA (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Sums against kernels that are close. -/
lemma PB.ker (hA : 0 ≤ A) {ι : Type*} [Fintype ι] {k k' : ι → ℝ} {a : ℝ} (hk : KB A a k k') {f g : ι → F}
    (h : ∀ i, PB A K (f i) (g i)) (hK : 0 ≤ K) : PB A (2 * a * K) (∑ i, k i • f i) (∑ i, k' i • g i) := by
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
lemma PB.bil (hA : 0 ≤ A) (B : F →ₗ[ℝ] G →ₗ[ℝ] H) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ u v, ‖B u v‖ ≤ C * (‖u‖ * ‖v‖)) {u v : G}
    (h : PB A K x y) (h' : PB A K' u v) : PB A (2 * C * (K * K')) (B x u) (B y v) := by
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

lemma PB.mul (hA : 0 ≤ A) {a b a' b' : ℝ} (h : PB A K a b) (h' : PB A K' a' b') : PB A (2 * (K * K')) (a * a') (b * b') := by
  have h1 := PB.bil hA (LinearMap.mul ℝ ℝ) zero_le_one (fun u v => by
    rw [one_mul]; exact norm_mul_le u v) h h'
  rwa [mul_one] at h1

/-- Functions that are Lipschitz near zero. -/
lemma PB.lip (hA : 0 ≤ A) {f : F → G} {r C : ℝ} (hC : 0 ≤ C) (hf : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖f u - f v‖ ≤ C * ‖u - v‖)
    (h0 : f 0 = 0) (h : PB A K x y) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : PB A (C * K) (f x) (f y) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have h1 : ∀ u, ‖u‖ ≤ r → ‖u‖ ≤ K → ‖f u‖ ≤ C * K := fun u hu hK => by
    have h2 := hf u 0 hu (by rwa [norm_zero])
    rw [h0, sub_zero, sub_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hK hC)
  refine ⟨h1 x hx h.left, h1 y hy h.right, ?_⟩
  calc A * ‖f x - f y‖ ≤ A * (C * ‖x - y‖) := mul_le_mul_of_nonneg_left (hf x y hx hy) hA
    _ = C * (A * ‖x - y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.dist hC

lemma PB.prodMk {u v : G} (h : PB A K x y) (h' : PB A K u v) : PB A K (x, u) (y, v) := by
  refine ⟨max_le h.left h'.left, max_le h.right h'.right, ?_⟩
  change A * max ‖x - y‖ ‖u - v‖ ≤ K
  rcases le_total ‖x - y‖ ‖u - v‖ with h1 | h1
  · rw [max_eq_right h1]; exact h'.dist
  · rw [max_eq_left h1]; exact h.dist

lemma PB.pi {ι : Type*} [Fintype ι] {f g : ι → F} (hK : 0 ≤ K) (hA : 0 < A) (h : ∀ i, PB A K (f i) (g i)) : PB A K f g := by
  refine ⟨(pi_norm_le_iff_of_nonneg hK).mpr fun i => (h i).left, (pi_norm_le_iff_of_nonneg hK).mpr fun i => (h i).right, ?_⟩
  rw [mul_comm, ← le_div_iff₀ hA]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [le_div_iff₀ hA, mul_comm]; exact (h i).dist

lemma PB.coord (hA : 0 ≤ A) {ι : Type*} [Fintype ι] {f g : ι → F} (h : PB A K f g) (i : ι) : PB A K (f i) (g i) :=
  ⟨(norm_le_pi_norm f i).trans h.left, (norm_le_pi_norm g i).trans h.right,
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (f - g) i) hA).trans h.dist⟩

/-- The distance of the two values. -/
lemma PB.abs_sub {a b : ℝ} (hA : 0 < A) (h : PB A K a b) : |a - b| ≤ K / A := by
  rw [le_div_iff₀ hA, mul_comm, ← Real.norm_eq_abs]; exact h.dist

/-- Convergent sums. -/
lemma PB.tsum (hA : 0 ≤ A) {ι : Type*} {c c' : ι → ℝ} {a : ℝ} (hc : Summable fun i => |c i|) (hc' : Summable fun i => |c' i|)
    (h1 : ∑' i, |c i| ≤ a) (h2 : ∑' i, |c' i| ≤ a) (h3 : A * ∑' i, |c i - c' i| ≤ a) {f g : ι → ℝ}
    (h : ∀ i, PB A K (f i) (g i)) (hK : 0 ≤ K) : PB A (2 * a * K) (∑' i, c i * f i) (∑' i, c' i * g i) := by
  have ha : 0 ≤ a := (tsum_nonneg fun _ => abs_nonneg _).trans h1
  have hd : Summable fun i => |c i - c' i| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun i => _root_.abs_sub (c i) (c' i)) (hc.add hc')
  have hs : ∀ (c : ι → ℝ) (f : ι → ℝ) (K : ℝ), Summable (fun i => |c i|) → (∀ i, ‖f i‖ ≤ K) →
      Summable (fun i => c i * f i) ∧ ‖∑' i, c i * f i‖ ≤ (∑' i, |c i|) * K := fun c f K hc hf => by
    have hb : ∀ i, ‖c i * f i‖ ≤ |c i| * K := fun i => by
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
    refine ⟨Summable.of_norm_bounded (hc.mul_right K) hb, ?_⟩
    rw [← tsum_mul_right]
    exact tsum_of_norm_bounded (hc.mul_right K).hasSum hb
  obtain ⟨s1, b1⟩ := hs c f K hc fun i => (h i).left
  obtain ⟨s2, b2⟩ := hs c' g K hc' fun i => (h i).right
  have haK : 0 ≤ a * K := mul_nonneg ha hK
  refine ⟨b1.trans ((mul_le_mul_of_nonneg_right h1 hK).trans (by linarith)),
    b2.trans ((mul_le_mul_of_nonneg_right h2 hK).trans (by linarith)), ?_⟩
  obtain ⟨s3, b3⟩ := hs (fun i => c i - c' i) f K hd fun i => (h i).left
  rcases eq_or_lt_of_le hA with hA0 | hA0
  · rw [← hA0, zero_mul]; linarith
  obtain ⟨s4, b4⟩ := hs c' (fun i => f i - g i) (K / A) hc' fun i => by
    rw [le_div_iff₀ hA0, mul_comm]; exact (h i).dist
  have h4 : ∑' i, c i * f i - ∑' i, c' i * g i = ∑' i, (c i - c' i) * f i + ∑' i, c' i * (f i - g i) := by
    rw [← s1.tsum_sub s2, ← s3.tsum_add s4]
    exact tsum_congr fun i => by ring
  rw [h4]
  calc A * ‖∑' i, (c i - c' i) * f i + ∑' i, c' i * (f i - g i)‖
      ≤ A * ((∑' i, |c i - c' i|) * K + (∑' i, |c' i|) * (K / A)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b3 b4)) hA
    _ = (A * ∑' i, |c i - c' i|) * K + (∑' i, |c' i|) * K := by field_simp
    _ ≤ a * K + a * K := add_le_add (mul_le_mul_of_nonneg_right h3 hK) (mul_le_mul_of_nonneg_right h2 hK)
    _ = _ := by ring

/-- Products of at most `n` factors. -/
lemma PB.prod (hA : 0 ≤ A) {ι : Type*} (S : Finset ι) {f g : ι → ℝ} (hK : 1 ≤ K) (h : ∀ i ∈ S, PB A K (f i) (g i)) :
    PB A ((2 * K) ^ S.card) (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simpa using PB.const (A := A) (x := (1 : ℝ)) (K := 1) (by simp)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ((h a (Finset.mem_insert_self _ _)).mul hA (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).mono (le_of_eq ?_)
    rw [pow_succ]; ring

end Rules

/-- A bilinear map on finite-dimensional spaces is bounded. -/
lemma vacx_bil_bound {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (B : F →ₗ[ℝ] G →ₗ[ℝ] H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y, ‖B x y‖ ≤ C * (‖x‖ * ‖y‖) := by
  let B' : F →L[ℝ] G →L[ℝ] H :=
    LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := G) (F' := H)).toLinearMap ∘ₗ B)
  have h0 : 0 ≤ ‖B'‖ := norm_nonneg B'
  refine ⟨1 + ‖B'‖, by linarith, fun x y => ?_⟩
  have h1 : ‖B x y‖ ≤ ‖B'‖ * ‖x‖ * ‖y‖ := B'.le_opNorm₂ x y
  have h2 : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  nlinarith

/-- A function with derivatives near zero is Lipschitz there. -/
lemma vacx_exists_lip {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ContDiffAt ℝ 1 f 0) : ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖f u - f v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨C, t, ht, hC⟩ := hf.exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨ε / 2, 1 + C, by positivity, le_add_of_nonneg_right C.2, fun u v hu hv => ?_⟩
  have hmem : ∀ u : F, ‖u‖ ≤ ε / 2 → u ∈ t := fun u hu => hεt (mem_ball_zero_iff.mpr (by linarith))
  have h1 := hC.dist_le_mul u (hmem u hu) v (hmem v hv)
  rw [dist_eq_norm, dist_eq_norm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith

/-! ### Matrices -/

section Mat

open scoped Matrix.Norms.Operator

variable {A K K' : ℝ}

lemma PB.mat_mul (hA : 0 ≤ A) {N : ℕ} {X X' Y Y' : EMat N} (h : PB A K X X') (h' : PB A K' Y Y') :
    PB A (2 * (K * K')) (X * Y) (X' * Y') := by
  have h1 := PB.bil hA (LinearMap.mul ℝ (EMat N)) zero_le_one (fun u v => by
    rw [one_mul]; exact norm_mul_le u v) h h'
  rwa [mul_one] at h1

/-- The Frobenius product is bounded. -/
lemma vacx_frob_bound (N : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ X Y : EMat N, |frobInner X Y| ≤ C * (‖X‖ * ‖Y‖) := by
  obtain ⟨C, hC, h⟩ := vacx_bil_bound (frobB N)
  refine ⟨C, hC, fun X Y => ?_⟩
  have h1 := h X Y
  rwa [Real.norm_eq_abs] at h1

lemma PB.frob (hA : 0 ≤ A) {N : ℕ} {C : ℝ} (hC : 0 ≤ C) (hB : ∀ X Y : EMat N, |frobInner X Y| ≤ C * (‖X‖ * ‖Y‖))
    {X X' Y Y' : EMat N} (h : PB A K X X') (h' : PB A K' Y Y') :
    PB A (2 * C * (K * K')) (frobInner X Y) (frobInner X' Y') :=
  PB.bil hA (frobB N) hC (fun u v => by rw [Real.norm_eq_abs]; exact hB u v) h h'

/-- Complex multiples by real numbers. -/
lemma PB.ker_mat (hA : 0 ≤ A) {N : ℕ} {ι : Type*} [Fintype ι] {k k' : ι → ℝ} {a : ℝ} (hk : KB A a k k')
    {f g : ι → EMat N} (h : ∀ i, PB A K (f i) (g i)) (hK : 0 ≤ K) :
    PB A (2 * a * K) (∑ i, (k i : ℂ) • f i) (∑ i, (k' i : ℂ) • g i) := by
  simp only [real_smul_mat]
  exact PB.ker hA hk h hK

lemma PB.smul_mat (hA : 0 ≤ A) {N : ℕ} {X Y : EMat N} (h : PB A K X Y) (c : ℝ) :
    PB A (|c| * K) ((c : ℂ) • X) ((c : ℂ) • Y) := by
  simp only [real_smul_mat]; exact h.smul hA c

/-- The projection near the identity is Lipschitz. -/
theorem vacx_proj_lip {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    {L : ℕ} (spec : GroupObsSpec M L) : ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ X Y : EMat M.repDim, ‖X - 1‖ ≤ r → ‖Y - 1‖ ≤ r →
      ‖M.ρ (spec.proj X) - M.ρ (spec.proj Y)‖ ≤ C * ‖X - Y‖ := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_proj_chart M hT spec
  -- coordinates of a matrix as a linear map
  let κ : EMat M.repDim →ₗ[ℝ] (MatIdx M.repDim → ℝ) :=
    { toFun := matCoord
      map_add' := fun X Y => by
        funext k
        change matCoord (X + Y) k = matCoord X k + matCoord Y k
        unfold matCoord
        split_ifs
        · exact Complex.add_im _ _
        · exact Complex.add_re _ _
      map_smul' := fun c X => by
        funext k
        change matCoord (c • X) k = c * matCoord X k
        unfold matCoord
        split_ifs
        · exact Complex.smul_im c _
        · exact Complex.smul_re c _ }
  let κL := LinearMap.toContinuousLinearMap κ
  have hκ0 : κL 0 = 0 := map_zero κL
  have h4 : ContDiffAt ℝ 1 (fun X : EMat M.repDim => expMat T (ψ (κL X))) 0 := by
    have e1 : ContDiffAt ℝ 1 ψ (κL 0) := by rw [hκ0]; exact h1.of_le (by simp)
    have e2 : ContDiffAt ℝ 1 (fun X : EMat M.repDim => ψ (κL X)) 0 := e1.comp 0 κL.contDiff.contDiffAt
    exact (expMat_contDiff8.of_le (by norm_num)).contDiffAt.comp 0 e2
  obtain ⟨r, C, hr, hC, hlip⟩ := vacx_exists_lip h4
  have h5 : ∀ᶠ X in 𝓝 (0 : EMat M.repDim), M.ρ (spec.proj (1 + X)) = expMat T (ψ (κL X)) := by
    have e1 : Tendsto κL (𝓝 0) (𝓝 0) := by have := κL.continuous.tendsto 0; rwa [hκ0] at this
    filter_upwards [e1.eventually h3] with X hX
    have e2 : matOf (κL X) = X := matOf_matCoord X
    rw [← hX.1, e2]
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff_ball.mp h5
  refine ⟨min r (ε / 2), C, lt_min hr (by positivity), hC, fun X Y hX hY => ?_⟩
  have h6 : ∀ X : EMat M.repDim, ‖X - 1‖ ≤ min r (ε / 2) → M.ρ (spec.proj X) = expMat T (ψ (κL (X - 1))) := fun X hX => by
    have e1 := hεt (X - 1) (mem_ball_zero_iff.mpr (by
      have := hX.trans (min_le_right _ _); linarith))
    rwa [add_sub_cancel] at e1
  rw [h6 X hX, h6 Y hY]
  have h7 := hlip (X - 1) (Y - 1) (hX.trans (min_le_left _ _)) (hY.trans (min_le_left _ _))
  rwa [sub_sub_sub_cancel_right] at h7

end Mat

end PCMMassGap
