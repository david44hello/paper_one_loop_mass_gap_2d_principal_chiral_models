-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaEGauss30B
import all PCMMassGap.Proofs.PhysicalOrder2FullClosure30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the old lists in the mean

* `ale_quart_mean`: the mean of the old quartic list at `W + Z` is its value at `W`, plus one contraction `aleContr`,
  plus a constant.
* `ale_contr_trace`: the trace of the contraction over the colors.
* `ale_quart_subst`: the value at `P_h Y` is the value of the substituted list at `Y`.
* `ale_two_mean`: the mean of the old packets.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L}

/-! ### 1. Definitions -/

/-- The color tensor of the quartic lists. -/
noncomputable def aleS (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (a : Fin 4 → Fin M.dim) : ℝ :=
  symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3))

/-- The increments of a field at the four legs. -/
def aleInc {d N : ℕ} (X : TorusSite N → Fin d → ℝ) (O : TorusSite N) (r : Fin 4 → TorusSite N) (a : Fin 4 → Fin d)
    (k : Fin 4) : ℝ := X (O + r k) (a k) - X O (a k)

/-- Two legs at the field `A`, the other two contracted with `D`. -/
def aleSix (A : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ) : ℝ :=
  A 0 * A 1 * D 2 3 + A 2 * A 3 * D 0 1 + A 0 * A 2 * D 1 3 + A 1 * A 3 * D 0 2 + A 0 * A 3 * D 1 2 + A 1 * A 2 * D 0 3

/-- The covariance of two increments of the fluctuation. -/
noncomputable def aleD (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (O x y : TorusSite (n * L)) : ℝ :=
  torusC fam h n (O + x) (O + y) - torusC fam h n O (O + y) - torusC fam h n (O + x) O + torusC fam h n O O

/-- One contraction of the quartic list `c` at the field `W`. -/
noncomputable def aleContr {σ : ℝ} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n] (c : FullPathCoeffSpace 4 σ)
    (W : TorusSite (n * L) → Fin M.dim → ℝ) : ℝ :=
  ∑ O : TorusSite (n * L), ∑' r : Fin 4 → LatticeSite, c.coeff r * ∑ a : Fin 4 → Fin M.dim, aleS T a *
    aleSix (aleInc W O (fun k => projTorus (n * L) (r k)) a)
      (fun k l => if a k = a l then aleD fam h n O (projTorus (n * L) (r k)) (projTorus (n * L) (r l)) else 0)

/-! ### 2. The mean -/

/-- The value of a lifted list, with the sum over the colors inside. -/
lemma ale_quart_eq {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) [NeZero N] (c : FullPathCoeffSpace 4 σ) (X : TorusSite N → Fin M.dim → ℝ) :
    evalTorusQuart N (liftColorQuart T c) X = ∑ O : TorusSite N, ∑' r : Fin 4 → LatticeSite,
      c.coeff r * ∑ a : Fin 4 → Fin M.dim, aleS T a * ∏ k, aleInc X O (fun k => projTorus N (r k)) a k := by
  classical
  have hc := fullPath4_abs_summable_sfq hσ c
  unfold evalTorusQuart
  refine Finset.sum_congr rfl fun O _ => ?_
  have h1 : ∀ a : Fin 4 → Fin M.dim, Summable fun r : Fin 4 → LatticeSite =>
      (liftColorQuart T c a).coeff r * ∏ k, (X (O + projTorus N (r k)) (a k) - X O (a k)) := fun a =>
    ((ale_fiber_summable hc (fun (r : Fin 4 → LatticeSite) k => projTorus N (r k))
      fun x => aleS T a * ∏ k, aleInc X O x a k)).congr fun r => by
        change _ = aleS T a * c.coeff r * ∏ k, aleInc X O (fun k => projTorus N (r k)) a k
        ring
  rw [← Summable.tsum_finsetSum fun a _ => h1 a]
  refine tsum_congr fun r => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change aleS T a * c.coeff r * ∏ k, aleInc X O (fun k => projTorus N (r k)) a k = _
  ring

/-- The even part of a product of four shifted factors. -/
lemma ale_even_prod (A B : Fin 4 → ℝ) :
    ∏ k, (A k + B k) + ∏ k, (A k + -B k) = 2 * (∏ k, A k + aleSix A (fun k l => B k * B l) + ∏ k, B k) := by
  unfold aleSix
  simp only [Fin.prod_univ_four]
  ring

section Mean

variable {n h : ℕ} [NeZero n] {N : ℕ} (e : TorusSite (n * L) × Fin M.dim ≃ Fin N)

omit [NeZero L] [NeZero n] in
lemma aleInc_growth (O : TorusSite (n * L)) (r : Fin 4 → TorusSite (n * L)) (a : Fin 4 → Fin M.dim) (k : Fin 4) :
    PolyGrowth 1 (fun z => aleInc (aleZ n e z) O r a k) := (aleZ_growth e _ _).sub (aleZ_growth e _ _)

lemma ale_inc_second (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (O : TorusSite (n * L)) (r : Fin 4 → TorusSite (n * L)) (a : Fin 4 → Fin M.dim) (k l : Fin 4) :
    HasE (aleMu fam h n e) (fun z => aleInc (aleZ n e z) O r a k * aleInc (aleZ n e z) O r a l)
      (if a k = a l then aleD fam h n O (r k) (r l) else 0) := by
  have h2 := fun x y => ale_second (fam := fam) h e hL hhist x y (a k) (a l)
  refine ((((h2 (O + r k) (O + r l)).sub (h2 O (O + r l))).sub (h2 (O + r k) O)).add (h2 O O)).congr (fun z => ?_) ?_
  · unfold aleInc; ring
  · unfold aleD; split_ifs <;> ring

/-- The mean of one product of four legs. -/
lemma ale_prod_mean (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (W : TorusSite (n * L) → Fin M.dim → ℝ) (O : TorusSite (n * L)) (r : Fin 4 → TorusSite (n * L)) (a : Fin 4 → Fin M.dim) :
    HasE (aleMu fam h n e) (fun z => ∏ k, aleInc (fun x b => W x b + aleZ n e z x b) O r a k)
      (∏ k, aleInc W O r a k + aleSix (aleInc W O r a) (fun k l => if a k = a l then aleD fam h n O (r k) (r l) else 0) +
        ∫ z, ∏ k, aleInc (aleZ n e z) O r a k ∂(aleMu fam h n e)) := by
  have hprob := ale_prob (fam := fam) (n := n) h e hL hhist
  have hg := fun k => aleInc_growth e O r a k
  have hadd : ∀ z k, aleInc (fun x b => W x b + aleZ n e z x b) O r a k = aleInc W O r a k + aleInc (aleZ n e z) O r a k :=
    fun z k => by unfold aleInc; ring
  have hquad : HasE (aleMu fam h n e) (fun z => ∏ k, aleInc (aleZ n e z) O r a k)
      (∫ z, ∏ k, aleInc (aleZ n e z) O r a k ∂(aleMu fam h n e)) := by
    refine ⟨ale_integrable h e hL hhist ?_, rfl⟩
    simp only [Fin.prod_univ_four]
    exact (((hg 0).mul (hg 1)).mul (hg 2)).mul (hg 3)
  have hconst : ∀ v : ℝ, HasE (aleMu fam h n e) (fun _ => v) v := fun v => ⟨integrable_const v, by simp⟩
  have h2 := fun k l => ale_inc_second (h := h) e hL hhist O r a k l
  refine ale_even ?_ (((hconst (∏ k, aleInc W O r a k)).add (?_ : HasE _ (fun z => aleSix (aleInc W O r a)
    fun k l => aleInc (aleZ n e z) O r a k * aleInc (aleZ n e z) O r a l) _)).add hquad) fun z => ?_
  · refine ale_integrable h e hL hhist ?_
    simp only [hadd, Fin.prod_univ_four]
    have hf := fun k => (PolyGrowth.const 1 (aleInc W O r a k)).add (hg k)
    exact (((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)
  · unfold aleSix
    exact (((((((h2 2 3).const_mul _).add ((h2 0 1).const_mul _)).add ((h2 1 3).const_mul _)).add
      ((h2 0 2).const_mul _)).add ((h2 1 2).const_mul _)).add ((h2 0 3).const_mul _))
  · have hneg : ∀ k, aleInc (aleZ n e (-z)) O r a k = -aleInc (aleZ n e z) O r a k := fun k => by
      unfold aleInc; simp only [aleZ_neg]; ring
    simp only [hadd, hneg]
    exact ale_even_prod _ _

/-- **The mean of a quartic list** at the field `W + Z`. -/
theorem ale_quart_mean {σ : ℝ} (hσ : 0 ≤ σ) (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (c : FullPathCoeffSpace 4 σ) : ∃ c₀ : ℝ, ∀ W : TorusSite (n * L) → Fin M.dim → ℝ,
    HasE (aleMu fam h n e) (fun z => evalTorusQuart (n * L) (liftColorQuart T c) fun x b => W x b + aleZ n e z x b)
      (c₀ + aleContr T fam h n c W + evalTorusQuart (n * L) (liftColorQuart T c) W) := by
  classical
  have hc := fullPath4_abs_summable_sfq hσ c
  refine ⟨∑ O : TorusSite (n * L), ∑' r : Fin 4 → LatticeSite, c.coeff r * ∑ a : Fin 4 → Fin M.dim, aleS T a *
    ∫ z, ∏ k, aleInc (aleZ n e z) O (fun k => projTorus (n * L) (r k)) a k ∂(aleMu fam h n e), fun W => ?_⟩
  have h1 : ∀ O : TorusSite (n * L), HasE (aleMu fam h n e) (fun z => ∑' r : Fin 4 → LatticeSite, c.coeff r *
      ∑ a : Fin 4 → Fin M.dim, aleS T a * ∏ k, aleInc (fun x b => W x b + aleZ n e z x b) O
        (fun k => projTorus (n * L) (r k)) a k) _ := fun O =>
    ale_fiber_hasE hc (fun (r : Fin 4 → LatticeSite) k => projTorus (n * L) (r k))
      (g := fun x z => ∑ a : Fin 4 → Fin M.dim, aleS T a * ∏ k, aleInc (fun x b => W x b + aleZ n e z x b) O x a k)
      fun x => HasE.sum Finset.univ fun a _ => (ale_prod_mean (h := h) e hL hhist W O x a).const_mul (aleS T a)
  refine (HasE.sum Finset.univ fun O _ => h1 O).congr (fun z => ale_quart_eq hσ _ c _) ?_
  rw [ale_quart_eq hσ]
  unfold aleContr
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun O _ => ?_
  have hs := fun g => ale_fiber_summable hc (fun (r : Fin 4 → LatticeSite) k => projTorus (n * L) (r k)) g
  rw [← (hs fun x => ∑ a, aleS T a * ∫ z, ∏ k, aleInc (aleZ n e z) O x a k ∂(aleMu fam h n e)).tsum_add
    (hs fun x => ∑ a, aleS T a * aleSix (aleInc W O x a) fun k l => if a k = a l then aleD fam h n O (x k) (x l) else 0),
    ← ((hs fun x => ∑ a, aleS T a * ∫ z, ∏ k, aleInc (aleZ n e z) O x a k ∂(aleMu fam h n e)).add
    (hs fun x => ∑ a, aleS T a * aleSix (aleInc W O x a) fun k l => if a k = a l then aleD fam h n O (x k) (x l) else 0)).tsum_add
    (hs fun x => ∑ a, aleS T a * ∏ k, aleInc W O x a k)]
  refine tsum_congr fun r => ?_
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

omit [NeZero L] in
/-- The parallelogram identity for the compensated packets. -/
lemma ale_comp_even {σ : ℝ} (hσ : 0 ≤ σ) (K : ℕ) [NeZero K] (c : FullQuadCoeffSpace σ) (v w : TorusSite K → ℝ) :
    evalTorusQuadComp K c (fun x => v x + w x) + evalTorusQuadComp K c (fun x => v x + -w x) =
      2 * (evalTorusQuadComp K c w + evalTorusQuadComp K c v) := by
  have hs : ∀ (u : TorusSite K → ℝ) (O : TorusSite K), Summable (fun rs : LatticeSite × LatticeSite =>
      c.coeff rs * torusSquareAvgQuadPacket K u O rs.1 rs.2) := fun u O =>
    Summable.of_norm_bounded
      (c.summable.mul_left ((4 * (1 + (pathWeight σ 3)⁻¹)) * (∑ o : TorusSite K, |u o|) ^ 2)) fun rs => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (torusSquareAvgQuadPacket_abs_le_sfq hσ K u O rs)
          (abs_nonneg _)).trans_eq (by ring)
  unfold evalTorusQuadComp
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [← (hs _ O).tsum_add (hs _ O), ← (hs _ O).tsum_add (hs _ O), ← tsum_mul_left]
  refine tsum_congr fun rs => ?_
  have h1 : torusSquareAvgQuadPacket K (fun x => v x + w x) O rs.1 rs.2 +
      torusSquareAvgQuadPacket K (fun x => v x + -w x) O rs.1 rs.2 =
      2 * (torusSquareAvgQuadPacket K w O rs.1 rs.2 + torusSquareAvgQuadPacket K v O rs.1 rs.2) := by
    unfold torusSquareAvgQuadPacket
    have e1 : ∑ g : Fin 8, (v (O + projTorus K (squareSym g rs.1)) + w (O + projTorus K (squareSym g rs.1)) - (v O + w O)) *
          (v (O + projTorus K (squareSym g rs.2)) + w (O + projTorus K (squareSym g rs.2)) - (v O + w O)) +
        ∑ g : Fin 8, (v (O + projTorus K (squareSym g rs.1)) + -w (O + projTorus K (squareSym g rs.1)) - (v O + -w O)) *
          (v (O + projTorus K (squareSym g rs.2)) + -w (O + projTorus K (squareSym g rs.2)) - (v O + -w O)) =
        2 * (∑ g : Fin 8, (w (O + projTorus K (squareSym g rs.1)) - w O) * (w (O + projTorus K (squareSym g rs.2)) - w O) +
          ∑ g : Fin 8, (v (O + projTorus K (squareSym g rs.1)) - v O) * (v (O + projTorus K (squareSym g rs.2)) - v O)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    have e2 : ∑ u ∈ unitSteps2D, (v (O + projTorus K u) + w (O + projTorus K u) - (v O + w O)) ^ 2 +
        ∑ u ∈ unitSteps2D, (v (O + projTorus K u) + -w (O + projTorus K u) - (v O + -w O)) ^ 2 =
        2 * (∑ u ∈ unitSteps2D, (w (O + projTorus K u) - w O) ^ 2 + ∑ u ∈ unitSteps2D, (v (O + projTorus K u) - v O) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    linear_combination (1 / 8 : ℝ) * e1 - ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * (1 / 4 : ℝ) * e2
  linear_combination c.coeff rs * h1

/-- The old packets at `W + Z`: the value at `W` plus a constant. -/
theorem ale_two_mean {σ : ℝ} (hσ : 0 ≤ σ) (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (c : FullQuadCoeffSpace σ) : ∃ c₀ : ℝ, ∀ W : TorusSite (n * L) → Fin M.dim → ℝ,
    HasE (aleMu fam h n e) (fun z => ∑ a, evalTorusQuadComp (n * L) c fun x => W x a + aleZ n e z x a)
      (c₀ + ∑ a, evalTorusQuadComp (n * L) c fun x => W x a) := by
  have hprob := ale_prob (fam := fam) (n := n) h e hL hhist
  have hconst : ∀ v : ℝ, HasE (aleMu fam h n e) (fun _ => v) v := fun v => ⟨integrable_const v, by simp⟩
  have hint : ∀ (w : TorusSite (n * L) → ℝ) (a : Fin M.dim),
      Integrable (fun z => evalTorusQuadComp (n * L) c fun x => w x + aleZ n e z x a) (aleMu fam h n e) := fun w a => by
    have hg : ∀ x, PolyGrowth 1 (fun z => w x + aleZ n e z x a) := fun x => (PolyGrowth.const 1 (w x)).add (aleZ_growth e x a)
    have hdom : Integrable (fun z => (4 * (1 + (pathWeight σ 3)⁻¹) * ((n * L : ℕ) : ℝ) ^ 4) *
        (∑ x, (w x + aleZ n e z x a) ^ 2) * weightedL1Norm c) (aleMu fam h n e) :=
      ((integrable_finsetSum _ fun x _ => ale_integrable h e hL hhist (by
        simpa only [pow_two] using ((hg x).mul (hg x)).mono (by norm_num : 1 + 1 ≤ 4))).const_mul _).mul_const _
    exact hdom.mono' (evalTorusQuadComp_aestronglyMeasurable_sfq hσ (n * L) c _ fun x => (hg x).1.measurable)
      (Filter.Eventually.of_forall fun z => evalTorusQuadComp_abs_le_sfq hσ (n * L) c _)
  refine ⟨∑ a, ∫ z, evalTorusQuadComp (n * L) c (fun x => aleZ n e z x a) ∂(aleMu fam h n e), fun W => ?_⟩
  rw [← Finset.sum_add_distrib]
  refine HasE.sum Finset.univ fun a _ => ?_
  have hz : HasE (aleMu fam h n e) (fun z => evalTorusQuadComp (n * L) c fun x => aleZ n e z x a) _ :=
    ⟨by simpa using hint (fun _ => 0) a, rfl⟩
  exact ale_even (hint (fun x => W x a) a) (hz.add (hconst (evalTorusQuadComp (n * L) c fun x => W x a)))
    fun z => ale_comp_even hσ (n * L) c (fun x => W x a) fun x => aleZ n e z x a

end Mean

/-! ### 3. Homogeneity and substitution -/

lemma ale_contr_smul {σ : ℝ} (h n : ℕ) [NeZero n] (c : FullPathCoeffSpace 4 σ) (t : ℝ)
    (W : TorusSite (n * L) → Fin M.dim → ℝ) :
    aleContr T fam h n c (fun x a => t * W x a) = t ^ 2 * aleContr T fam h n c W := by
  unfold aleContr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun r => ?_
  have h1 : ∀ (a : Fin 4 → Fin M.dim) (D : Fin 4 → Fin 4 → ℝ),
      aleS T a * aleSix (aleInc (fun x a => t * W x a) O (fun k => projTorus (n * L) (r k)) a) D =
        t ^ 2 * (aleS T a * aleSix (aleInc W O (fun k => projTorus (n * L) (r k)) a) D) := fun a D => by
    unfold aleSix aleInc
    ring
  simp only [h1, ← Finset.mul_sum]
  ring

lemma ale_comp_smul {σ : ℝ} (N : ℕ) [NeZero N] (c : FullQuadCoeffSpace σ) (t : ℝ) (v : TorusSite N → ℝ) :
    evalTorusQuadComp N c (fun x => t * v x) = t ^ 2 * evalTorusQuadComp N c v := by
  unfold evalTorusQuadComp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun rs => ?_
  have h1 : torusSquareAvgQuadPacket N (fun x => t * v x) O rs.1 rs.2 = t ^ 2 * torusSquareAvgQuadPacket N v O rs.1 rs.2 := by
    have e1 : ∀ x y : TorusSite N, (t * v x - t * v O) * (t * v y - t * v O) = t ^ 2 * ((v x - v O) * (v y - v O)) :=
      fun x y => by ring
    have e2 : ∀ x : TorusSite N, (t * v x - t * v O) ^ 2 = t ^ 2 * (v x - v O) ^ 2 := fun x => by ring
    unfold torusSquareAvgQuadPacket
    simp only [e1, e2, ← Finset.mul_sum]
    ring
  rw [h1]; ring

/-- The value at the interpolated field is the value of the substituted list. -/
lemma ale_quart_subst (hL : 6 ≤ L) (h n : ℕ) [NeZero n] (c : FullPathCoeffSpace 4 (fam.m_op / 4))
    (hcoeff : ∀ u, (fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c)).coeff u =
      fullHigherSubstCoeff L 4 (fam.P h) (0, 0) (fun _ => c) u) (Y : TorusSite n → Fin M.dim → ℝ) :
    evalTorusQuart (n * L) (liftColorQuart T c) (alpPred fam h n Y) =
      evalTorusQuart n (liftColorQuart T (fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c))) Y := by
  have hσ4 : 0 ≤ fam.m_op / 4 := by linarith [fam.hm_op]
  have h1 := evalTorusQuart_subst_eq_gen hL fam h n hσ4 (liftColorQuart T c)
    (fun a u => (fullHigherSubstOp_weightedL1Smul_coeff_pfc (fam.P h) c hcoeff _ u).1) Y
  refine h1.trans ?_
  unfold evalTorusQuart
  refine Finset.sum_congr rfl fun O _ => Finset.sum_congr rfl fun a _ => tsum_congr fun u => ?_
  congr 1
  have h2 := fullHigherSubstOp_weightedL1Smul_coeff_pfc (fam.P h) c hcoeff
    (symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3))) u
  exact h2.1.trans h2.2

end PCMMassGap
