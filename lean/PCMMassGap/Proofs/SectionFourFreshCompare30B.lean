-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourFreshTorus30B
import Mathlib

/-!
# Section 4: torus against plane for the fresh quadratic term

The torus form and the bulk form of one block differ only in the covariance. The covariance of the
torus is the covariance of the plane plus its images, which are at most `H exp(-λ n) exp(λ |x - y|)`.
The decay of `K` absorbs the last factor. The total difference over all blocks is therefore at most a
constant times `n² V exp(-λ n)`, where `V` bounds the variance of the field at one site.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- `freshCore` depends on its numbers in a Lipschitz way. -/
lemma freshCore_sub_le_sff (I : Finset LatticeSite) (c₁ c₂ : ℝ) {η B : ℝ}
    {q a a' p p' Dq ll rl : LatticeSite → ℝ} {t t' u u' X X' rr : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i ∈ I, q i = 1)
    (ha : ∀ i ∈ I, |a i - a' i| ≤ η) (hp : ∀ i ∈ I, |p i - p' i| ≤ η)
    (ht : |t - t'| ≤ η) (hu : |u - u'| ≤ η) (hX : |X - X'| ≤ I.card * (η * B))
    (hD : ∀ i, |Dq i| ≤ B) (hl : ∀ i, |ll i| ≤ B) (hrl : ∀ i, |rl i| ≤ B) (hrr : |rr| ≤ B) :
    |freshCore I c₁ c₂ q a p t u X Dq ll rl rr - freshCore I c₁ c₂ q a' p' t' u' X' Dq ll rl rr| ≤
      (|c₁| * (I.card + 5) + |c₂| * (I.card + 6)) * (η * B) := by
  have hηB : 0 ≤ η * B := mul_nonneg hη hB
  have e : freshCore I c₁ c₂ q a p t u X Dq ll rl rr - freshCore I c₁ c₂ q a' p' t' u' X' Dq ll rl rr =
      c₁ * ((∑ i ∈ I, (a i - a' i) * Dq i) + (t - t') * rr - (u - u') * rr +
        2 * ((u - u') * ∑ i ∈ I, q i * ll i) - (t - t') * ∑ i ∈ I, q i * ll i) -
      c₂ * ((X - X') + 2 * ∑ i ∈ I, q i * ((p i - p' i) * (ll i + 2 * rl i))) := by
    unfold freshCore
    have h1 : ∑ i ∈ I, (a i - a' i) * Dq i = ∑ i ∈ I, a i * Dq i - ∑ i ∈ I, a' i * Dq i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i ∈ I, q i * ((p i - p' i) * (ll i + 2 * rl i)) =
        ∑ i ∈ I, q i * p i * (ll i + 2 * rl i) - ∑ i ∈ I, q i * p' i * (ll i + 2 * rl i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]; ring
  have havg : ∀ (g : LatticeSite → ℝ) (b : ℝ), (∀ i ∈ I, |g i| ≤ b) → |∑ i ∈ I, q i * g i| ≤ b := by
    intro g b hg
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans_eq
      (by rw [← Finset.sum_mul, hq1, one_mul] : ∑ i ∈ I, q i * b = b))
    rw [abs_mul, abs_of_nonneg (hq0 i)]
    exact mul_le_mul_of_nonneg_left (hg i hi) (hq0 i)
  have s1 : |∑ i ∈ I, (a i - a' i) * Dq i| ≤ I.card * (η * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul] : ∑ _i ∈ I, η * B = I.card * (η * B)))
    rw [abs_mul]; exact mul_le_mul (ha i hi) (hD i) (abs_nonneg _) hη
  have s2 : |(t - t') * rr| ≤ η * B := by rw [abs_mul]; exact mul_le_mul ht hrr (abs_nonneg _) hη
  have s3 : |(u - u') * rr| ≤ η * B := by rw [abs_mul]; exact mul_le_mul hu hrr (abs_nonneg _) hη
  have hS := havg ll B fun i _ => hl i
  have s4 : |(u - u') * ∑ i ∈ I, q i * ll i| ≤ η * B := by
    rw [abs_mul]; exact mul_le_mul hu hS (abs_nonneg _) hη
  have s5 : |(t - t') * ∑ i ∈ I, q i * ll i| ≤ η * B := by
    rw [abs_mul]; exact mul_le_mul ht hS (abs_nonneg _) hη
  have s6 : |∑ i ∈ I, q i * ((p i - p' i) * (ll i + 2 * rl i))| ≤ η * (3 * B) := by
    refine havg _ _ fun i hi => ?_
    rw [abs_mul]
    refine mul_le_mul (hp i hi) ?_ (abs_nonneg _) hη
    have h1 := abs_add_le (ll i) (2 * rl i)
    rw [abs_mul, abs_two] at h1
    linarith [hl i, hrl i]
  have k1 : |(∑ i ∈ I, (a i - a' i) * Dq i) + (t - t') * rr - (u - u') * rr +
        2 * ((u - u') * ∑ i ∈ I, q i * ll i) - (t - t') * ∑ i ∈ I, q i * ll i| ≤
      (I.card + 5) * (η * B) := by
    rw [abs_le] at s1 s2 s3 s4 s5 ⊢
    constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2, s5.1, s5.2]
  have k2 : |(X - X') + 2 * ∑ i ∈ I, q i * ((p i - p' i) * (ll i + 2 * rl i))| ≤
      (I.card + 6) * (η * B) := by
    rw [abs_le] at hX s6 ⊢
    constructor <;> linarith [hX.1, hX.2, s6.1, s6.2]
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left k1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left k2 (abs_nonneg _))

/-- Two kernel sums differ by at most the weighted sum of the differences. -/
lemma tsum_kernel_sub_le_sff {k c c' w : LatticeSite → ℝ} {B Cb : ℝ} (hk : Summable (fun j => |k j|))
    (hc : ∀ j, |c j| ≤ Cb) (hc' : ∀ j, |c' j| ≤ Cb) (hw : ∀ j, |c j - c' j| ≤ w j)
    (hs : Summable (fun j => |k j| * w j)) (hB : ∑' j, |k j| * w j ≤ B) :
    |∑' j, k j * c j - ∑' j, k j * c' j| ≤ B := by
  have hsum : ∀ d : LatticeSite → ℝ, (∀ j, |d j| ≤ Cb) → Summable (fun j => k j * d j) := fun d hd =>
    Summable.of_norm_bounded (hk.mul_right Cb) fun j => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hd j) (abs_nonneg _)
  rw [← (hsum c hc).tsum_sub (hsum c' hc')]
  have hle : ∀ j, ‖k j * c j - k j * c' j‖ ≤ |k j| * w j := fun j => by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
  have h1 := tsum_of_norm_bounded hs.hasSum hle
  rw [Real.norm_eq_abs] at h1
  exact h1.trans hB

section compare

variable {L : ℕ} [NeZero L] (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
  (h n : ℕ) [NeZero n]

include hL in
/-- The covariance of the torus differs from that of the plane by its images. -/
lemma torusC_blk_sub_le_sff {lam : ℝ} (hlam : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2)
    (O : TorusSite n) (x y : LatticeSite) :
    |torusC fam h n (blkSite L n O x) (blkSite L n O y) - fam.C_ker h x y| ≤
      covEnvConst fam * Real.exp (-lam * (n : ℝ)) * Real.exp (lam * latDist x y) := by
  let a : LatticeSite := latScale (L : ℤ) (liftSite O)
  have h1 := torusC_sub_inf_unrestricted_le hL fam h n hlam hlam_C (latAdd a x) (latAdd a y)
  have h2 : fam.C_ker h (latAdd a x) (latAdd a y) = fam.C_ker h x y := by
    rw [latAdd_comm_sff a x, latAdd_comm_sff a y]; exact (fam_trans_inv hL fam h).2.1 (liftSite O) x y
  have h3 : latDist (latAdd a x) (latAdd a y) = latDist x y := by
    unfold latDist latAdd; simp only [add_sub_add_left_eq_sub]
  rw [h2, h3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (covEnvConst_nonneg fam)) (Real.exp_pos _).le)
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hnr : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hLr (mul_nonneg hlam.le hnr)]

omit [NeZero L] in
lemma blockAvgKernel_zero_outside_sff {x : LatticeSite} (hx : x ∉ blockAnchorSites L (0, 0)) :
    blockAvgKernel smoothL5Profile1D L (0, 0) x = 0 := by
  unfold blockAvgKernel
  refine ite_eq_right_iff.mpr fun hm => absurd ?_ hx
  simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico]
  dsimp only at hm
  constructor <;> constructor <;> linarith [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]

omit [NeZero L] in
include hL in
lemma bulkP_eq_sff (o : LatticeSite) : fam.P h o (0, 0) =
    ∑ o' ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o' * fam.C_ker h o o' := by
  rw [fam_P_eq_C_Qstar hL fam h, tsum_eq_sum (s := blockAnchorSites L (0, 0)) fun z hz => by
    rw [blockAvgKernel_zero_outside_sff hz, mul_zero]]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

include hL in
lemma torusP_blk_eq_sff (O : TorusSite n) (o : LatticeSite) : torusP fam h n (blkSite L n O o) O =
    ∑ o' ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o' *
      torusC fam h n (blkSite L n O o) (blkSite L n O o') := by
  have h1 := torusQ_sum_sff hL n O fun z => torusC fam h n (blkSite L n O o) z
  simp only [smul_eq_mul] at h1
  rw [torus_P_eq_C_Qstar hL fam h n, ← h1]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

/-- The constant of the covariance comparison. -/
noncomputable def freshGapConst (lam : ℝ) : ℝ :=
  (famKExpConst fam + 1) * covEnvConst fam * Real.exp (2 * lam * (L : ℝ))

/-- The constant of the comparison of the fresh quadratic terms. -/
noncomputable def freshCmpConst (J W lam : ℝ) : ℝ :=
  (|J / 4| * ((blockAnchorSites L (0, 0)).card + 5) + |W / 16| * ((blockAnchorSites L (0, 0)).card + 6)) *
    (freshGapConst fam lam * (2 * (1 + fam.C0)) ^ 2)

omit [NeZero L] in
lemma famKExpConst_nonneg_sff : 0 ≤ famKExpConst fam :=
  (tsum_nonneg fun _ => by positivity).trans (fam_K_exp_tsum fam 0 (0, 0)).2

omit [NeZero L] in
lemma freshGapConst_nonneg (lam : ℝ) : 0 ≤ freshGapConst fam lam := by
  have := famKExpConst_nonneg_sff fam
  have := covEnvConst_nonneg fam
  unfold freshGapConst; positivity

omit [NeZero L] in
lemma freshCmpConst_nonneg (J W lam : ℝ) : 0 ≤ freshCmpConst fam J W lam := by
  have := freshGapConst_nonneg fam lam
  unfold freshCmpConst; positivity

section numbers

variable {lam : ℝ} (hlam : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op)

include hL hlam hlam_C hlam_op

omit hlam_op in
/-- All numbers of one block, on the torus and in the plane, differ by at most `G exp(-λ n)`. -/
lemma fresh_numbers_sub_le_sff (O : TorusSite n) :
    (∀ i ∈ blockAnchorSites L (0, 0), |torA fam h n O i - bulkA fam h i| ≤
      freshGapConst fam lam * Real.exp (-lam * (n : ℝ))) ∧
    (∀ i ∈ blockAnchorSites L (0, 0), |torusP fam h n (blkSite L n O i) O - fam.P h i (0, 0)| ≤
      freshGapConst fam lam * Real.exp (-lam * (n : ℝ))) ∧
    |torT fam h n O - bulkT fam h| ≤ freshGapConst fam lam * Real.exp (-lam * (n : ℝ)) ∧
    |torU fam h n O - bulkU fam h| ≤ freshGapConst fam lam * Real.exp (-lam * (n : ℝ)) := by
  let I := blockAnchorSites L (0, 0)
  let q := blockAvgKernel smoothL5Profile1D L (0, 0)
  let H : ℝ := covEnvConst fam
  let ε : ℝ := Real.exp (-lam * (n : ℝ))
  let KE : ℝ := famKExpConst fam
  have hε : 0 < ε := Real.exp_pos _
  have hH : 0 ≤ H := covEnvConst_nonneg fam
  have hKE : 0 ≤ KE := famKExpConst_nonneg_sff fam
  have hE1 : 1 ≤ Real.exp (2 * lam * (L : ℝ)) := Real.one_le_exp (by positivity)
  have hGH : H * Real.exp (2 * lam * (L : ℝ)) * ε ≤ freshGapConst fam lam * ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    unfold freshGapConst
    have : 0 ≤ KE * (H * Real.exp (2 * lam * (L : ℝ))) := by positivity
    calc _ ≤ KE * (H * Real.exp (2 * lam * (L : ℝ))) + H * Real.exp (2 * lam * (L : ℝ)) := by linarith
      _ = _ := by ring
  have hGK : (KE + 1) * (H * ε) ≤ freshGapConst fam lam * ε := by
    unfold freshGapConst
    calc (KE + 1) * (H * ε) = (KE + 1) * H * 1 * ε := by ring
      _ ≤ (KE + 1) * H * Real.exp (2 * lam * (L : ℝ)) * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 (by positivity)) hε.le
  have hq0 : ∀ i, 0 ≤ q i := fun i => blockAvgKernel_nonneg_sff _ _
  have hq1 : ∑ i ∈ I, q i = 1 := blockAvgKernel_sum_one_sff hL
  have havg : ∀ (g g' : LatticeSite → ℝ) (b : ℝ), (∀ i ∈ I, |g i - g' i| ≤ b) →
      |∑ i ∈ I, q i * g i - ∑ i ∈ I, q i * g' i| ≤ b := by
    intro g g' b hg
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans_eq
      (by rw [← Finset.sum_mul, hq1, one_mul] : ∑ i ∈ I, q i * b = b))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hq0 i)]
    exact mul_le_mul_of_nonneg_left (hg i hi) (hq0 i)
  have hdiag : ∀ j, |torusC fam h n (blkSite L n O j) (blkSite L n O j) - fam.C_ker h j j| ≤ H * ε :=
    fun j => by
      have h1 := torusC_blk_sub_le_sff hL fam h n hlam hlam_C O j j
      rwa [latDist_self_sff, mul_zero, Real.exp_zero, mul_one] at h1
  have hT : |torT fam h n O - bulkT fam h| ≤ H * ε := havg _ _ _ fun i _ => hdiag i
  have hP : ∀ i ∈ I, |torusP fam h n (blkSite L n O i) O - fam.P h i (0, 0)| ≤
      freshGapConst fam lam * ε := fun i hi => by
    rw [torusP_blk_eq_sff hL fam h n, bulkP_eq_sff hL fam h]
    refine (havg _ _ _ fun j hj => ?_).trans hGH
    have h1 := torusC_blk_sub_le_sff hL fam h n hlam hlam_C O i j
    refine h1.trans ?_
    have hd : latDist i j ≤ 2 * (L : ℝ) := by
      have hi' := mem_blockAnchorSites hi
      have hj' := mem_blockAnchorSites hj
      dsimp only at hi' hj'
      have h2 : |i.1 - j.1| ≤ (L : ℤ) := abs_le.mpr ⟨by linarith [hi'.1, hj'.2.1], by linarith [hi'.2.1, hj'.1]⟩
      have h3 : |i.2 - j.2| ≤ (L : ℤ) :=
        abs_le.mpr ⟨by linarith [hi'.2.2.1, hj'.2.2.2], by linarith [hi'.2.2.2, hj'.2.2.1]⟩
      have h4 : |i.1 - j.1| + |i.2 - j.2| ≤ 2 * (L : ℤ) := by linarith
      unfold latDist; exact_mod_cast h4
    have h5 : Real.exp (lam * latDist i j) ≤ Real.exp (2 * lam * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc H * ε * Real.exp (lam * latDist i j) ≤ H * ε * Real.exp (2 * lam * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  refine ⟨fun i hi => ?_, hP, ?_, havg _ _ _ hP⟩
  · have hq_le : q i ≤ 1 := hq1 ▸ Finset.single_le_sum (fun j _ => hq0 j) hi
    have hb := fam_C_uniform_H_bounds fam h n hlam hlam_C
    have hKs := summable_abs_K_sff fam h i
    have hKle : ∑' j, |fam.K h i j| ≤ KE := by
      refine (hKs.tsum_le_tsum (fun j => ?_) (fam_K_exp_tsum fam h i).1).trans (fam_K_exp_tsum fam h i).2
      exact le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg_sff i j)))
    have h1 := tsum_kernel_sub_le_sff (k := fam.K h i) (w := fun _ => H * ε) (B := KE * (H * ε)) hKs
      (fun j => hb.2.1 (blkSite L n O j) (blkSite L n O j)) (fun j => hb.1 j j) hdiag (hKs.mul_right _)
      (by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hKle (by positivity))
    refine le_trans ?_ hGK
    have e : torA fam h n O i - bulkA fam h i =
        (∑' j, fam.K h i j * torusC fam h n (blkSite L n O j) (blkSite L n O j) -
          ∑' j, fam.K h i j * fam.C_ker h j j) + q i * (torT fam h n O - bulkT fam h) := by
      unfold torA bulkA; ring
    rw [e, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_nonneg (hq0 i)]
    exact (mul_le_mul hq_le hT (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · refine hT.trans (le_trans ?_ hGH)
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    exact le_mul_of_one_le_right hH hE1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The terms `∑ K_ij C_ij |Y_i - Y_j|²` of one block, on the torus and in the plane. -/
lemma fresh_X_sub_le_sff (F : TorusSite n → E) (O : TorusSite n) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ i j, |inner ℝ (torY fam h n F i - torY fam h n F j) (torY fam h n F i - torY fam h n F j)| ≤ B) :
    |torX fam h n F O - bulkX fam h n F O| ≤ (blockAnchorSites L (0, 0)).card *
      (freshGapConst fam lam * Real.exp (-lam * (n : ℝ)) * B) := by
  let H : ℝ := covEnvConst fam
  let ε : ℝ := Real.exp (-lam * (n : ℝ))
  let KE : ℝ := famKExpConst fam
  have hε : 0 < ε := Real.exp_pos _
  have hH : 0 ≤ H := covEnvConst_nonneg fam
  have hKE : 0 ≤ KE := famKExpConst_nonneg_sff fam
  have hE1 : 1 ≤ Real.exp (2 * lam * (L : ℝ)) := Real.one_le_exp (by positivity)
  have hb := fam_C_uniform_H_bounds fam h n hlam hlam_C
  unfold torX bulkX
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]))
  let g : LatticeSite → ℝ := fun j => inner ℝ (torY fam h n F (blkSite L n O i) - torY fam h n F (blkSite L n O j))
    (torY fam h n F (blkSite L n O i) - torY fam h n F (blkSite L n O j))
  have hg : ∀ j, |g j| ≤ B := fun j => hF _ _
  have hdom : ∀ j, |fam.K h i j| * (H * ε * Real.exp (lam * latDist i j) * B) ≤
      (H * ε * B) * (|fam.K h i j| * Real.exp (fam.m_op * latDist i j)) := fun j => by
    have h1 : Real.exp (lam * latDist i j) ≤ Real.exp (fam.m_op * latDist i j) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam_op (latDist_nonneg_sff i j))
    calc _ = (H * ε * B * |fam.K h i j|) * Real.exp (lam * latDist i j) := by ring
      _ ≤ (H * ε * B * |fam.K h i j|) * Real.exp (fam.m_op * latDist i j) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hs : Summable (fun j => |fam.K h i j| * (H * ε * Real.exp (lam * latDist i j) * B)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hdom ((fam_K_exp_tsum fam h i).1.mul_left _)
  have h2 := tsum_kernel_sub_le_sff (k := fam.K h i)
    (c := fun j => torusC fam h n (blkSite L n O i) (blkSite L n O j) * g j)
    (c' := fun j => fam.C_ker h i j * g j)
    (w := fun j => H * ε * Real.exp (lam * latDist i j) * B) (B := H * ε * B * KE) (Cb := H * B)
    (summable_abs_K_sff fam h i)
    (fun j => by rw [abs_mul]; exact mul_le_mul (hb.2.1 _ _) (hg j) (abs_nonneg _) hH)
    (fun j => by rw [abs_mul]; exact mul_le_mul (hb.1 _ _) (hg j) (abs_nonneg _) hH)
    (fun j => by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (torusC_blk_sub_le_sff hL fam h n hlam hlam_C O i j) (hg j) (abs_nonneg _)
        (by positivity)) hs
    (by
      refine (hs.tsum_le_tsum hdom ((fam_K_exp_tsum fam h i).1.mul_left _)).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (fam_K_exp_tsum fam h i).2 (by positivity))
  simp only [← mul_assoc] at h2
  simp only [g] at h2 ⊢
  refine h2.trans ?_
  unfold freshGapConst
  have h3 : H * ε * B * KE ≤ (KE + 1) * H * ε * B * Real.exp (2 * lam * (L : ℝ)) := by
    calc H * ε * B * KE ≤ H * ε * B * KE + H * ε * B := by linarith [show 0 ≤ H * ε * B by positivity]
      _ = (KE + 1) * H * ε * B * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE1 (by positivity)
  calc _ ≤ _ := h3
    _ = _ := by ring

/-- The fresh quadratic term on the torus, compared with the bulk form of the same field. -/
theorem torusFreshQuad_cmp_sff (J W : ℝ) (F : TorusSite n → E) {V : ℝ} (hV : 0 ≤ V)
    (hF : ∀ y, ‖F y‖ ^ 2 ≤ V) :
    |torusFreshQuadForm fam h n J W F - ∑ O : TorusSite n,
      freshCore (blockAnchorSites L (0, 0)) (J / 4) (W / 16)
        (blockAvgKernel smoothL5Profile1D L (0, 0)) (bulkA fam h) (fun i => fam.P h i (0, 0))
        (bulkT fam h) (bulkU fam h) (bulkX fam h n F O)
        (fun o => torD fam h n F (blkSite L n O o))
        (fun o => inner ℝ (torY fam h n F (blkSite L n O o) - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o) - torAvg fam h n F O))
        (fun o => inner ℝ (F O - torAvg fam h n F O)
          (torY fam h n F (blkSite L n O o) - torAvg fam h n F O))
        (inner ℝ (F O - torAvg fam h n F O) (F O - torAvg fam h n F O))| ≤
      freshCmpConst fam J W lam * (n : ℝ) ^ 2 * V * Real.exp (-lam * (n : ℝ)) := by
  let s : ℝ := Real.sqrt V
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s * s = V := Real.mul_self_sqrt hV
  have hFs : ∀ y, ‖F y‖ ≤ s := fun y => Real.le_sqrt_of_sq_le (hF y)
  have hC0 := fam.hC0
  let κ : ℝ := 2 * (1 + fam.C0)
  have hκ : 0 ≤ κ := by positivity
  let B : ℝ := κ ^ 2 * V
  have hB : 0 ≤ B := by positivity
  have hY : ∀ i, ‖torY fam h n F i‖ ≤ fam.C0 * s := fun i => by
    unfold torY
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans
      ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (torusP_row_abs_sum_le fam h n i) hs0)))
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hFs y) (abs_nonneg _)
  have hAvg : ∀ O, ‖torAvg fam h n F O‖ ≤ fam.C0 * s := fun O => by
    rw [torAvg_eq_sff fam h n hL]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun o _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, blockAvgKernel_sum_one_sff hL, one_mul] :
        ∑ o ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o * (fam.C0 * s) =
          fam.C0 * s))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (blockAvgKernel_nonneg_sff _ _)]
    exact mul_le_mul_of_nonneg_left (hY _) (blockAvgKernel_nonneg_sff _ _)
  have hC0s : 0 ≤ fam.C0 * s := mul_nonneg hC0 hs0
  have hinner : ∀ x y : E, ‖x‖ ≤ κ * s → ‖y‖ ≤ κ * s → |inner ℝ x y| ≤ B := fun x y hx hy => by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul hx hy (norm_nonneg _) (by positivity)).trans_eq ?_)
    calc κ * s * (κ * s) = κ ^ 2 * (s * s) := by ring
      _ = B := by rw [hs2]
  have nR : ∀ O, ‖F O - torAvg fam h n F O‖ ≤ κ * s := fun O =>
    (norm_sub_le _ _).trans (by dsimp only [κ]; linarith [hFs O, hAvg O])
  have nL : ∀ O i, ‖torY fam h n F i - torAvg fam h n F O‖ ≤ κ * s := fun O i =>
    (norm_sub_le _ _).trans (by dsimp only [κ]; linarith [hY i, hAvg O])
  have nY : ∀ i j, ‖torY fam h n F i - torY fam h n F j‖ ≤ κ * s := fun i j =>
    (norm_sub_le _ _).trans (by dsimp only [κ]; linarith [hY i, hY j])
  have hD : ∀ i, |torD fam h n F i| ≤ B := fun i => by
    unfold torD
    have h1 : |inner ℝ (torY fam h n F i) (torY fam h n F i)| ≤ fam.C0 ^ 2 * V := by
      refine (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (hY i) (hY i) (norm_nonneg _) hC0s).trans_eq ?_)
      calc fam.C0 * s * (fam.C0 * s) = fam.C0 ^ 2 * (s * s) := by ring
        _ = _ := by rw [hs2]
    have h2 : |∑ y : TorusSite n, torusP fam h n i y * inner ℝ (F y) (F y)| ≤ fam.C0 * V := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans
        ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (torusP_row_abs_sum_le fam h n i) hV)))
      rw [abs_mul, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖F y‖)]
      exact mul_le_mul_of_nonneg_left (hF y) (abs_nonneg _)
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    dsimp only [B, κ]
    nlinarith [mul_nonneg hC0 hV, mul_nonneg (sq_nonneg fam.C0) hV]
  have hη : 0 ≤ freshGapConst fam lam * Real.exp (-lam * (n : ℝ)) :=
    mul_nonneg (freshGapConst_nonneg fam lam) (Real.exp_pos _).le
  rw [torusFreshQuadForm_eq_sff fam h n hL, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun O _ => ?_).trans_eq
    (?_ : ∑ _O : TorusSite n, (|J / 4| * ((blockAnchorSites L (0, 0)).card + 5) +
      |W / 16| * ((blockAnchorSites L (0, 0)).card + 6)) *
        (freshGapConst fam lam * Real.exp (-lam * (n : ℝ)) * B) = _))
  · obtain ⟨ha, hp, ht, hu⟩ := fresh_numbers_sub_le_sff hL fam h n hlam hlam_C O
    exact freshCore_sub_le_sff _ _ _ hη hB (fun i => blockAvgKernel_nonneg_sff _ _)
      (blockAvgKernel_sum_one_sff hL) ha hp ht hu
      (fresh_X_sub_le_sff hL fam h n hlam hlam_C hlam_op F O hB fun i j => hinner _ _ (nY i j) (nY i j))
      (fun i => hD _) (fun i => hinner _ _ (nL O _) (nL O _)) (fun i => hinner _ _ (nR O) (nL O _))
      (hinner _ _ (nR O) (nR O))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    unfold freshCmpConst
    dsimp only [B, κ]
    push_cast; ring

end numbers

end compare

end PCMMassGap
