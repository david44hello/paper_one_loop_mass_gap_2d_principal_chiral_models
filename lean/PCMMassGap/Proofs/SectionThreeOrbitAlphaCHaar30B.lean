-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the Haar density through order two

A smooth function that is of order `K + 1` on every ray through zero is of order `K + 1` near zero. With this the
logarithm of the Haar density is `(c_G / 24) |ξ|²` up to the third order.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory

/-! ### 1. Smooth functions on rays -/

/-- The low coefficients of a polynomial of high order at zero vanish. -/
lemma alc_coeff_zero {K : ℕ} {P : Polynomial ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (h : ∀ t, |t| ≤ r → |P.eval t| ≤ C * |t| ^ (K + 1)) : ∀ k ≤ K, P.coeff k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.mpr fun j hj => ih j hj (hj.le.trans hk)
    have h1 : P.coeff k = Q.eval 0 := by
      rw [hQ, ← Polynomial.coeff_zero_eq_eval_zero]
      have := Polynomial.coeff_X_pow_mul Q k 0
      rwa [zero_add] at this
    have h2 : Filter.Tendsto (fun t => Q.eval t) (𝓝[≠] (0 : ℝ)) (𝓝 (Q.eval 0)) :=
      (Q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : Filter.Tendsto (fun t => Q.eval t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h4 : Filter.Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have h5 : Continuous fun t : ℝ => C * |t| := by fun_prop
        have h6 := h5.tendsto 0
        simp only [abs_zero, mul_zero] at h6
        exact h6.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h4
      have h6 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < min r 1 ∧ t ≠ 0 := by
        refine Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds ?_) self_mem_nhdsWithin
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hr one_pos)] with t ht
        simpa [Real.dist_eq] using ht
      filter_upwards [h6] with t ht
      have h7 := h t (ht.1.le.trans (min_le_left _ _))
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, abs_mul, abs_pow] at h7
      have h8 : 0 < |t| ^ k := pow_pos (abs_pos.mpr ht.2) _
      have h9 : |t| ^ (K + 1) ≤ |t| ^ (k + 1) :=
        pow_le_pow_of_le_one (abs_nonneg _) (ht.1.le.trans (min_le_right _ _)) (by omega)
      have h10 : |t| ^ k * |Q.eval t| ≤ |t| ^ k * (C * |t|) := by
        refine h7.trans ((mul_le_mul_of_nonneg_left h9 hC).trans (le_of_eq ?_))
        rw [pow_succ]; ring
      rw [Real.norm_eq_abs]
      exact le_of_mul_le_mul_left h10 h8
    rw [h1]
    exact tendsto_nhds_unique h2 h3

/-- **From rays to a ball.** -/
lemma alc_ray {κ : Type} [Fintype κ] {K : ℕ} {G : (κ → ℝ) → ℝ} (hG : HasPoly K G)
    (h : ∀ ξ : κ → ℝ, ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ t : ℝ, |t| ≤ r → |G (t • ξ)| ≤ C * |t| ^ (K + 1)) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ ξ : κ → ℝ, ‖ξ‖ ≤ r → |G ξ| ≤ C * ‖ξ‖ ^ (K + 1) := by
  classical
  obtain ⟨p, C, r₀, hC, hr₀, hp⟩ := hG
  let P : (κ → ℝ) → Polynomial ℝ := fun ξ =>
    ∑ m ∈ p.support, Polynomial.C (p.coeff m * ∏ i, ξ i ^ m i) * Polynomial.X ^ (∑ i, m i)
  have hP : ∀ (ξ : κ → ℝ) (t : ℝ), (P ξ).eval t = MvPolynomial.eval (t • ξ) p := fun ξ t => by
    simp only [P]
    rw [Polynomial.eval_finsetSum, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Pi.smul_apply,
      smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have hlow : ∀ ξ : κ → ℝ, ∀ k ≤ K, (P ξ).coeff k = 0 := fun ξ => by
    obtain ⟨C', r', hC', hr', h'⟩ := h ξ
    have hn : 0 < ‖ξ‖ + 1 := by positivity
    refine alc_coeff_zero (C := C' + C * (‖ξ‖ + 1) ^ (K + 1)) (r := min r' (r₀ / (‖ξ‖ + 1))) (by positivity)
      (lt_min hr' (div_pos hr₀ hn)) fun t ht => ?_
    have h1 := h' t (ht.trans (min_le_left _ _))
    have h2 : |t| * (‖ξ‖ + 1) ≤ r₀ := (le_div_iff₀ hn).mp (ht.trans (min_le_right _ _))
    have h3 := hp (t • ξ) (|t| * (‖ξ‖ + 1)) (by positivity) h2 fun i => by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := norm_le_pi_norm ξ i
      rw [Real.norm_eq_abs] at this
      linarith
    rw [hP]
    have h4 : MvPolynomial.eval (t • ξ) p = G (t • ξ) - (G (t • ξ) - MvPolynomial.eval (t • ξ) p) := by ring
    rw [h4]
    refine (abs_sub _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
    rw [mul_pow]; ring
  have hpoly : ∀ ξ : κ → ℝ, ‖ξ‖ ≤ 1 →
      |MvPolynomial.eval ξ p| ≤ (∑ m ∈ p.support, |p.coeff m|) * ‖ξ‖ ^ (K + 1) := fun ξ hξ => by
    have h1 : ∑ m ∈ p.support, (if (∑ i, m i) < K + 1 then p.coeff m * ∏ i, ξ i ^ m i else 0) = 0 := by
      have h2 : ∑ k ∈ Finset.range (K + 1), (P ξ).coeff k = 0 :=
        Finset.sum_eq_zero fun k hk => hlow ξ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      refine Eq.trans ?_ h2
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_range]
    have h3 : MvPolynomial.eval ξ p =
        ∑ m ∈ p.support, (if (∑ i, m i) < K + 1 then 0 else p.coeff m * ∏ i, ξ i ^ m i) := by
      have h4 : ∑ m ∈ p.support, (if (∑ i, m i) < K + 1 then 0 else p.coeff m * ∏ i, ξ i ^ m i) =
          ∑ m ∈ p.support, p.coeff m * ∏ i, ξ i ^ m i -
            ∑ m ∈ p.support, (if (∑ i, m i) < K + 1 then p.coeff m * ∏ i, ξ i ^ m i else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      rw [h4, h1, sub_zero, MvPolynomial.eval_eq']
    rw [h3, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    split_ifs with hm
    · rw [abs_zero]; positivity
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [Finset.abs_prod]
      calc ∏ i, |ξ i ^ m i| ≤ ∏ i, ‖ξ‖ ^ m i := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm ξ i) _
        _ = ‖ξ‖ ^ (∑ i, m i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ ‖ξ‖ ^ (K + 1) := pow_le_pow_of_le_one (norm_nonneg _) hξ (by omega)
  refine ⟨C + ∑ m ∈ p.support, |p.coeff m|, min r₀ 1, by positivity, lt_min hr₀ one_pos, fun ξ hξ => ?_⟩
  have h1 := hp ξ ‖ξ‖ (norm_nonneg _) (hξ.trans (min_le_left _ _)) fun i => norm_le_pi_norm ξ i
  have h2 := hpoly ξ (hξ.trans (min_le_right _ _))
  have h3 : G ξ = (G ξ - MvPolynomial.eval ξ p) + MvPolynomial.eval ξ p := by ring
  rw [h3, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### 2. The Haar density -/

lemma alc_ad_skew {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ} (hW : Wᴴ = -W) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (matAd W B) = -frobInner (matAd W A) B := by
  have h1 : (W * Aᴴ * B).trace = (Aᴴ * (B * W)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  unfold frobInner matAd
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW, Matrix.mul_sub,
    Matrix.trace_sub, ← h1, ← Complex.neg_re, ← Matrix.trace_neg, ← Matrix.trace_sub]
  congr 2
  noncomm_ring

lemma alc_dexp_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    dexpSeries d (t • A) 1 = dexpSeries d A t := by
  unfold dexpSeries
  refine tsum_congr fun k => ?_
  rw [smul_pow, smul_smul, neg_pow t k]
  congr 1
  ring

lemma alc_log {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  have h3 : 0 < 1 + u := by linarith
  have h4 := Real.log_le_sub_one_of_pos h3
  have h5 := Real.one_sub_inv_le_log_of_pos h3
  have h6 : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
    have h7 : 1 - (1 + u)⁻¹ - (u - 2 * u ^ 2) = u ^ 2 * (1 + 2 * u) / (1 + u) := by field_simp; ring
    have h8 : 0 ≤ u ^ 2 * (1 + 2 * u) / (1 + u) := div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) h3.le
    linarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u]

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

lemma alc_lieElt_mem (x : Fin M.dim → ℝ) : lieElt T x ∈ Submodule.span ℝ (Set.range T) := by
  unfold lieElt
  refine Submodule.sum_mem _ fun a _ => ?_
  have h1 : (x a : ℂ) • T a = x a • T a := by ext i j; simp
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

lemma alc_lieElt_skew (hT : IsLieFrame M T) (x : Fin M.dim → ℝ) : (lieElt T x)ᴴ = -lieElt T x := by
  unfold lieElt
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hT.skew a, smul_neg]

lemma alc_ad_mem (hT : IsLieFrame M T) (x : Fin M.dim → ℝ) (b : Fin M.dim) :
    matAd (lieElt T x) (T b) ∈ Submodule.span ℝ (Set.range T) := by
  have h1 : matAd (lieElt T x) (T b) = ∑ c, x c • matAd (T c) (T b) := by
    unfold matAd lieElt
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    ext i j; simp
  rw [h1]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hT.closed c b)

lemma alc_adBasis_skew (hT : IsLieFrame M T) (x : Fin M.dim → ℝ) :
    (adBasisMat T (lieElt T x))ᵀ = -adBasisMat T (lieElt T x) := by
  ext a b
  change frobInner (T b) (matAd (lieElt T x) (T a)) = -frobInner (T a) (matAd (lieElt T x) (T b))
  rw [alc_ad_skew (alc_lieElt_skew hT x), frobInner_comm_oc]

/-- The trace of the square of the adjoint matrix. -/
lemma alc_ad_trace (hT : IsLieFrame M T) (x : Fin M.dim → ℝ) :
    ((adBasisMat T (lieElt T x)) ^ 2).trace = -M.cG * ∑ a, x a ^ 2 := by
  have h1 : ∀ a b, adBasisMat T (lieElt T x) b a = -adBasisMat T (lieElt T x) a b := fun a b =>
    congrFun (congrFun (alc_adBasis_skew hT x) a) b
  have h2 : ∀ b, ∑ a, adBasisMat T (lieElt T x) a b ^ 2 = frobNormSq (matAd (lieElt T x) (T b)) := fun b => by
    have h3 := lieElt_of_mem_span hT.orth (alc_ad_mem hT x b)
    have h4 := frobNormSq_lieElt hT.orth fun a => frobInner (T a) (matAd (lieElt T x) (T b))
    rw [h3] at h4
    exact h4.symm
  have h5 := (lie_metric_identities M T hT.skew hT.orth hT.closed hT.simple hT.casimir).2.2 _ (alc_lieElt_mem x)
  rw [frobNormSq_lieElt hT.orth] at h5
  rw [sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have h6 : ∀ a b, adBasisMat T (lieElt T x) a b * adBasisMat T (lieElt T x) b a =
      -(adBasisMat T (lieElt T x) a b ^ 2) := fun a b => by rw [h1 a b]; ring
  simp only [h6, Finset.sum_neg_distrib]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => h2 b, h5]
  ring

lemma alc_hasPoly_haar (J : ℕ) : HasPoly J fun ξ : Fin M.dim → ℝ => logHaar M T ξ - M.cG / 24 * ∑ a, ξ a ^ 2 := by
  refine hasPoly_of_contDiffAt (ContDiffAt.sub ((contDiffAt_logHaar M T).of_le (by exact_mod_cast le_top)) ?_)
  have h1 : ContDiff ℝ (J + 1) fun ξ : Fin M.dim → ℝ => M.cG / 24 * ∑ a, ξ a ^ 2 := by fun_prop
  exact h1.contDiffAt

/-- **The Haar density through order two.** -/
theorem alc_haar (hT : IsLieFrame M T) : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ ξ : Fin M.dim → ℝ, ‖ξ‖ ≤ r →
    |logHaar M T ξ - M.cG / 24 * ∑ a, ξ a ^ 2| ≤ C * ‖ξ‖ ^ 3 := by
  refine alc_ray (K := 2) (G := fun ξ => logHaar M T ξ - M.cG / 24 * ∑ a, ξ a ^ 2) ?_ fun ξ => ?_
  · exact alc_hasPoly_haar 2
  · obtain ⟨C, hC, h⟩ := dexpSeries_det_fourth_order _ (alc_adBasis_skew hT ξ)
    rw [alc_ad_trace hT ξ] at h
    set q : ℝ := ∑ a, ξ a ^ 2 with hq
    set K1 : ℝ := |M.cG / 24 * q| + C with hK1
    have hK0 : 0 ≤ K1 := by positivity
    refine ⟨C + 2 * K1 ^ 2, min 1 (1 / (2 * (K1 + 1))), by positivity, lt_min one_pos (by positivity), fun t ht => ?_⟩
    have ht1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
    have ht2 : |t| * (2 * (K1 + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (ht.trans (min_le_right _ _))
    have hdet : logHaar M T (t • ξ) = -Real.log (dexpSeries M.dim (adBasisMat T (lieElt T ξ)) t).det := by
      unfold logHaar dexpBasisMat
      have h2 : adBasisMat T (lieElt T (t • ξ)) = t • adBasisMat T (lieElt T ξ) := by
        ext a b
        change frobInner (T a) (matAd (lieElt T (t • ξ)) (T b)) = t * frobInner (T a) (matAd (lieElt T ξ) (T b))
        have h3 : lieElt T (t • ξ) = (t : ℂ) • lieElt T ξ := by
          unfold lieElt
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]
        have h4 : matAd (lieElt T (t • ξ)) (T b) = (t : ℂ) • matAd (lieElt T ξ) (T b) := by
          rw [h3]; unfold matAd; rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
        rw [h4, frobInner_smul_right_oc]
      rw [h2, alc_dexp_smul]
    set D : ℝ := (dexpSeries M.dim (adBasisMat T (lieElt T ξ)) t).det with hD
    have h5 := h t ht1
    have ht0 := abs_nonneg t
    have ht4 : t ^ 4 ≤ |t| ^ 3 := by
      have h6 : t ^ 4 = |t| ^ 4 := (Even.pow_abs (by decide) t).symm
      rw [h6]; exact pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    have ht42 : t ^ 4 ≤ t ^ 2 := by
      rw [← sq_abs t, ← Even.pow_abs (n := 4) (by decide) t]; exact pow_le_pow_of_le_one ht0 ht1 (by norm_num)
    have hu : |D - 1| ≤ K1 * t ^ 2 := by
      have h6 : D - 1 = (D - (1 + 1 / 24 * t ^ 2 * (-M.cG * q))) + -(M.cG / 24 * q * t ^ 2) := by ring
      rw [h6]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul (M.cG / 24 * q), abs_of_nonneg (sq_nonneg t), hK1, add_mul, add_comm]
      exact add_le_add le_rfl (h5.trans (mul_le_mul_of_nonneg_left ht42 hC))
    have hu2 : |D - 1| ≤ 1 / 2 := by
      refine hu.trans ?_
      have h7 : t ^ 2 ≤ |t| := by rw [← sq_abs t, sq]; exact mul_le_of_le_one_left ht0 ht1
      nlinarith [mul_le_mul_of_nonneg_left h7 hK0]
    have h8 := alc_log hu2
    rw [add_sub_cancel] at h8
    have h9 : (D - 1) ^ 2 ≤ K1 ^ 2 * t ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs] at this
      refine this.trans (le_of_eq (by ring))
    have h10 : ∑ a, (t • ξ) a ^ 2 = t ^ 2 * q := by
      rw [hq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    change |logHaar M T (t • ξ) - M.cG / 24 * ∑ a, (t • ξ) a ^ 2| ≤ _
    rw [hdet, h10]
    have h11 : -Real.log D - M.cG / 24 * (t ^ 2 * q) =
        -(Real.log D - (D - 1)) - (D - (1 + 1 / 24 * t ^ 2 * (-M.cG * q))) := by ring
    rw [h11]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have h12 : |Real.log D - (D - 1)| ≤ 2 * K1 ^ 2 * |t| ^ 3 := by
      refine h8.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left ht4 (sq_nonneg K1)]
    have h13 := h5.trans (mul_le_mul_of_nonneg_left ht4 hC)
    linarith

end PCMMassGap
