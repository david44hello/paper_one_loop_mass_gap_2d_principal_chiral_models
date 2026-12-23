-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpCut30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolCum30B
import Mathlib

/-!
# Section 3, the vacuum part: moments of the weighted size of the fluctuation

* `vacr_moment`: even moments of one coordinate of a centered Gaussian vector.
* `vacr_phi_int`: moments of `2 + √(zQ)`, uniform in the period, the anchor and the covariance.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

/-! ### 1. Moments -/

/-- Even moments of one coordinate of a centered Gaussian vector. -/
lemma vacr_moment (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ},
    S.PosSemidef → ∀ {K : ℝ}, 0 ≤ K → (∀ i, S i i ≤ K) → ∀ i : ι,
      Integrable (fun Z : EuclideanSpace ℝ ι => Z i ^ (2 * n)) (multivariateGaussian 0 S) ∧
        ∫ Z : EuclideanSpace ℝ ι, Z i ^ (2 * n) ∂(multivariateGaussian 0 S) ≤ K ^ n * D := by
  have hint : ∀ v : NNReal, Integrable (fun x : ℝ => x ^ (2 * n)) (gaussianReal 0 v) := fun v => by
    have h1 := (memLp_id_gaussianReal (μ := 0) (v := v) ((2 * n : ℕ) : NNReal)).integrable_norm_pow'
    refine (h1.congr (Eventually.of_forall fun x => ?_))
    simp only [id, Real.norm_eq_abs]
    rw [pow_mul, pow_mul, sq_abs]
  have hnn : ∀ x : ℝ, 0 ≤ x ^ (2 * n) := fun x => by rw [pow_mul]; positivity
  refine ⟨∫ x, x ^ (2 * n) ∂(gaussianReal 0 1), integral_nonneg hnn, fun {ι _ _ S} hS {K} hK hSK i => ?_⟩
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ ι) i = 0 := rfl
  rw [h0] at hmp
  set v : NNReal := (S i i).toNNReal with hv
  have hm : AEStronglyMeasurable (fun x : ℝ => x ^ (2 * n)) (gaussianReal 0 v) := (hint v).aestronglyMeasurable
  refine ⟨hmp.integrable_comp_of_integrable (hint v), ?_⟩
  have h1 : ∫ Z : EuclideanSpace ℝ ι, Z i ^ (2 * n) ∂(multivariateGaussian 0 S) =
      ∫ x, x ^ (2 * n) ∂(gaussianReal 0 v) := by
    rw [← hmp.map_eq] at hm ⊢
    exact (integral_map hmp.measurable.aemeasurable hm).symm
  have h2 : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => Real.sqrt v * x) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp
  have h3 : ∫ x, x ^ (2 * n) ∂(gaussianReal 0 v) = (v : ℝ) ^ n * ∫ x, x ^ (2 * n) ∂(gaussianReal 0 1) := by
    rw [h2, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [mul_pow, pow_mul, Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [h1, h3]
  have h4 : (v : ℝ) ≤ K := (Real.coe_toNNReal' (S i i)).le.trans (max_le (hSK i) hK)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (NNReal.coe_nonneg v) h4 n) (integral_nonneg hnn)

/-- Powers of a weighted sum. -/
lemma vacr_jensen {ι : Type} (s : Finset ι) {w z : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i) (n : ℕ) :
    (∑ i ∈ s, w i * z i) ^ (n + 1) ≤ (∑ i ∈ s, w i) ^ n * ∑ i ∈ s, w i * z i ^ (n + 1) := by
  have hW0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i _ => hw i
  have hr : 0 ≤ ∑ i ∈ s, w i * z i ^ (n + 1) := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (hz i) _)
  rcases hW0.eq_or_lt with h | h
  · have h1 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp h.symm
    rw [Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_mul], zero_pow (Nat.succ_ne_zero n)]
    exact mul_nonneg (pow_nonneg hW0 _) hr
  · set W := ∑ i ∈ s, w i with hW
    have h1 := Real.pow_arith_mean_le_arith_mean_pow s (fun i => w i / W) z (fun i _ => div_nonneg (hw i) h.le)
      (by rw [← Finset.sum_div, ← hW, div_self h.ne']) (fun i _ => hz i) (n + 1)
    have h2 : ∑ i ∈ s, w i / W * z i = (∑ i ∈ s, w i * z i) / W := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i ∈ s, w i / W * z i ^ (n + 1) = (∑ i ∈ s, w i * z i ^ (n + 1)) / W := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, h3, div_pow, div_le_iff₀ (pow_pos h _)] at h1
    refine h1.trans (le_of_eq ?_)
    rw [pow_succ]; field_simp

section Phi

variable {M : PCMGroupRep} {L : ℕ} [NeZero L]

/-- The weighted size of the fluctuation, seen from an anchor. -/
noncomputable def vacr_phi {m : ℕ} [NeZero m] (ε : ℝ) (O : TorusSite m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ := 2 + Real.sqrt (zQ (L := L) ε Z O)

lemma vacr_two_le_phi {m : ℕ} [NeZero m] (ε : ℝ) (O : TorusSite m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : 2 ≤ vacr_phi (L := L) ε O Z :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

lemma vacr_phi_meas {m : ℕ} [NeZero m] (ε : ℝ) (O : TorusSite m) :
    Measurable (vacr_phi (M := M) (L := L) ε O) := by
  unfold vacr_phi zQ
  refine measurable_const.add (Finset.measurable_fun_sum _ fun p _ => Measurable.mul_const ?_ _).sqrt
  exact ((measurable_pi_apply p).comp (PiLp.continuous_ofLp 2 _).measurable).pow_const 2

/-- **Moments of the weighted size**, uniform in the period, the anchor and the covariance. -/
lemma vacr_phi_int {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 0 ≤ K) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (m : ℕ) [NeZero m] (O : TorusSite m)
    {S : Matrix (TorusSite (m * L) × Fin M.dim) (TorusSite (m * L) × Fin M.dim) ℝ}, S.PosSemidef → (∀ i, S i i ≤ K) →
      Integrable (fun Z => (vacr_phi (L := L) ε O Z ^ 6) ^ 8) (multivariateGaussian 0 S) ∧
        ∫ Z, (vacr_phi (L := L) ε O Z ^ 6) ^ 8 ∂(multivariateGaussian 0 S) ≤ D := by
  obtain ⟨D₀, hD₀, hmom⟩ := vacr_moment 24
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hc : 0 < 2 * ε / L := by positivity
  set W : ℝ := envqS (2 * ε / L) * M.dim with hW
  have hW0 : 0 ≤ W := mul_nonneg (envq_S_pos hc).le (Nat.cast_nonneg _)
  refine ⟨2 ^ 23 * (8 ^ 24 + 2 ^ 24 * (W ^ 23 * (W * (K ^ 24 * D₀)))), by positivity, fun m _ O S hS hSK => ?_⟩
  set o : TorusSite (m * L) := projTorus (m * L) (latScale L (cen O)) with ho
  let w : TorusSite (m * L) × Fin M.dim → ℝ := fun p => Real.exp (-(2 * ε / L) * torusL1Dist (m * L) p.1 o)
  have hw0 : ∀ p, 0 ≤ w p := fun p => (Real.exp_pos _).le
  have hwW : ∑ p, w p ≤ W := by
    rw [Fintype.sum_prod_type]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, mul_comm, hW]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (envq_exp_sum (m * L) hc o)
    rw [torusL1Dist_symm]
  have hwS : 0 ≤ ∑ p, w p := Finset.sum_nonneg fun p _ => hw0 p
  have hpt : ∀ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim), (vacr_phi (L := L) ε O Z ^ 6) ^ 8 ≤
      2 ^ 23 * (8 ^ 24 + 2 ^ 24 * (W ^ 23 * ∑ p, w p * Z p ^ (2 * 24))) := fun Z => by
    set q := zQ (L := L) ε Z O with hq
    have hq0 : 0 ≤ q := zQ_nonneg Z O
    have h1 : (2 + Real.sqrt q) ^ 2 ≤ 8 + 2 * q := by
      have h2 := Real.sq_sqrt hq0
      nlinarith [sq_nonneg (Real.sqrt q - 2)]
    have h2 : q ^ 24 ≤ W ^ 23 * ∑ p, w p * Z p ^ (2 * 24) := by
      have h3 : q = ∑ p, w p * Z p ^ 2 := by
        rw [hq]; unfold zQ; exact Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [h3]
      refine (vacr_jensen Finset.univ hw0 (fun p => sq_nonneg (Z p)) 23).trans ?_
      have h4 : ∑ p, w p * (Z p ^ 2) ^ (23 + 1) = ∑ p, w p * Z p ^ (2 * 24) :=
        Finset.sum_congr rfl fun p _ => by rw [← pow_mul]
      rw [h4]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hwS hwW 23) (Finset.sum_nonneg fun p _ => ?_)
      exact mul_nonneg (hw0 p) (by rw [pow_mul]; positivity)
    calc (vacr_phi (L := L) ε O Z ^ 6) ^ 8 = ((2 + Real.sqrt q) ^ 2) ^ 24 := by unfold vacr_phi; ring
      _ ≤ (8 + 2 * q) ^ 24 := pow_le_pow_left₀ (sq_nonneg _) h1 24
      _ ≤ 2 ^ 23 * (8 ^ 24 + (2 * q) ^ 24) := add_pow_le (by norm_num) (by positivity) 24
      _ = 2 ^ 23 * (8 ^ 24 + 2 ^ 24 * q ^ 24) := by rw [mul_pow]
      _ ≤ _ := by gcongr
  have hi : ∀ p, Integrable (fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) => w p * Z p ^ (2 * 24))
      (multivariateGaussian 0 S) := fun p => (hmom hS hK hSK p).1.const_mul _
  have hsum : Integrable (fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) => ∑ p, w p * Z p ^ (2 * 24))
      (multivariateGaussian 0 S) := integrable_finsetSum _ fun p _ => hi p
  have hsum' : Integrable (fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
      2 ^ 24 * (W ^ 23 * ∑ p, w p * Z p ^ (2 * 24))) (multivariateGaussian 0 S) := (hsum.const_mul _).const_mul _
  have hbig : Integrable (fun Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
      2 ^ 23 * (8 ^ 24 + 2 ^ 24 * (W ^ 23 * ∑ p, w p * Z p ^ (2 * 24)))) (multivariateGaussian 0 S) :=
    ((integrable_const _).add hsum').const_mul _
  have hφ : Integrable (fun Z => (vacr_phi (L := L) ε O Z ^ 6) ^ 8) (multivariateGaussian 0 S) :=
    hbig.mono' (((vacr_phi_meas ε O).pow_const 6).pow_const 8).aestronglyMeasurable
      (Eventually.of_forall fun Z => by
        rw [Real.norm_of_nonneg (pow_nonneg (pow_nonneg (by linarith [vacr_two_le_phi (L := L) ε O Z]) _) _)]
        exact hpt Z)
  refine ⟨hφ, (integral_mono hφ hbig hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) hsum', integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun p _ => hi p]
  have h5 : ∑ p, ∫ Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim), w p * Z p ^ (2 * 24)
      ∂(multivariateGaussian 0 S) ≤ W * (K ^ 24 * D₀) := by
    refine (Finset.sum_le_sum fun p _ => ?_).trans ((le_of_eq (Finset.sum_mul _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hwW (by positivity)))
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hmom hS hK hSK p).2 (hw0 p)
  gcongr

end Phi

end PCMMassGap
