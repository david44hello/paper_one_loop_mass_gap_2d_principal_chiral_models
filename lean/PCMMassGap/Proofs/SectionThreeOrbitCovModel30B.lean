-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCov30B
public import PCMMassGap.Proofs.SectionThreeOrbitGauss30B
public import PCMMassGap.Proofs.SectionFourFreshLift30B
import Mathlib

/-!
# Section 3, the canonical orbit: the conditional covariance

* `torusC_decay_uniform`, `planeC_decay`: the covariance decays like `L² exp(-ε |x - y| / L)` with `ε`
  fixed before `L`.
* `isPrec_colorCov`: the covariance of the fluctuation in all colors is the inverse of a precision with a
  lower bound that does not depend on the period.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-- Size of the covariance entries. -/
def covSize (L : ℕ) : ℝ := 2430000 * (L : ℝ) ^ 2

section Torus

variable {L : ℕ} [NeZero L]

lemma torusQ_nonneg_oc (m : ℕ) [NeZero m] (Y : TorusSite m) (x : TorusSite (m * L)) :
    0 ≤ torusQ smoothL5Profile1D L m Y x :=
  tsum_nonneg fun _ => blockAvgKernel_nonneg_sff _ _

lemma torusQ_row_sum (hL : 6 ≤ L) (m : ℕ) [NeZero m] (Y : TorusSite m) :
    ∑ x, torusQ smoothL5Profile1D L m Y x = 1 := by
  have h := torusQ_apply_eq hL m Y fun _ => 1
  simp only [mul_one] at h
  rw [h, smoothL5BumpWeight_sum L hL]

lemma torusQ_col_sum (hL : 6 ≤ L) (m : ℕ) [NeZero m] (x : TorusSite (m * L)) :
    ∑ Y, torusQ smoothL5Profile1D L m Y x ≤ 225 / (L : ℝ) ^ 2 := by
  classical
  -- a fine site lies in one block
  have h1 : ∑ x', ∑ Y, torusQ smoothL5Profile1D L m Y x' * (if x' = x then (1 : ℝ) else 0) =
      ∑ Y, torusQ smoothL5Profile1D L m Y x := by
    rw [Finset.sum_comm]; simp
  rw [← h1, Finset.sum_comm]
  have h2 : ∀ Y, ∑ x', torusQ smoothL5Profile1D L m Y x' * (if x' = x then (1 : ℝ) else 0) =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
        (if blkSite L m Y ((p.1.val : ℤ), (p.2.val : ℤ)) = x then 1 else 0) := fun Y => by
    rw [torusQ_apply_eq hL m Y fun x' => if x' = x then (1 : ℝ) else 0]
    exact Finset.sum_congr rfl fun p _ => by rw [blkSite_eq_sff]
  simp only [h2]
  have h3 : ∑ Y : TorusSite m, ∑ p : Fin L × Fin L,
      (if blkSite L m Y ((p.1.val : ℤ), (p.2.val : ℤ)) = x then (1 : ℝ) else 0) = 1 := by
    have h4 := sum_fine_eq_sff (L := L) m fun x' : TorusSite (m * L) => if x' = x then (1 : ℝ) else 0
    rw [Finset.sum_ite_eq' Finset.univ x fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ x)] at h4
    refine Eq.trans ?_ h4.symm
    exact Finset.sum_congr rfl fun Y _ =>
      (sum_anchor_eq_sff fun o => if blkSite L m Y o = x then (1 : ℝ) else 0).symm
  calc _ ≤ ∑ Y : TorusSite m, ∑ p : Fin L × Fin L, 225 / (L : ℝ) ^ 2 *
        (if blkSite L m Y ((p.1.val : ℤ), (p.2.val : ℤ)) = x then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_right (smoothL5BumpWeight_le L hL p) (by split_ifs <;> norm_num)
    _ = 225 / (L : ℝ) ^ 2 := by
        simp only [← Finset.mul_sum]; rw [h3, mul_one]

lemma torusQstarQ_row_sum (hL : 6 ≤ L) (m : ℕ) [NeZero m] (x : TorusSite (m * L)) :
    ∑ y, torusQstarQ L m x y ≤ 225 / (L : ℝ) ^ 2 := by
  unfold torusQstarQ
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, torusQ_row_sum hL, mul_one]
  exact torusQ_col_sum hL m x

lemma torusCondPrec_symm (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (h m : ℕ) [NeZero m] (x y : TorusSite (m * L)) :
    torusCondPrec fam h m x y = torusCondPrec fam h m y x := by
  unfold torusCondPrec
  rw [torusK_symm hL fam h (m * L) x y, (torusQstarQ_props hL m).2.1 x y]

lemma torusCondPrec_lower (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) (h m : ℕ) [NeZero m]
    (v : TorusSite (m * L) → ℝ) :
    holePrecLowerConst L * ∑ x, v x ^ 2 ≤ dotProduct v (torusCondPrec fam h m *ᵥ v) := by
  rw [torusCondPrec_quad_eq]
  have hpd := torus_cond_prec_posDef hL fam hhist h m v
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  unfold holePrecLowerConst
  rw [inv_mul_eq_div, div_le_iff₀' (by positivity)]
  exact hpd

lemma torusCondPrec_mul (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (h m : ℕ) [NeZero m] : torusCondPrec fam h m * Matrix.of (torusC fam h m) = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply, ← torus_KC_plus_QstarQC_eq_I hL fam h m x y]
  simp only [torusCondPrec, torusQstarQ, Matrix.of_apply, add_mul, Finset.sum_add_distrib]

end Torus

/-- Constant that controls the exponential moments of `K_h`. -/
noncomputable def O4Consts.kExp (K : O4Consts) : ℝ := max (4 + 4 * Real.exp K.m_op) (K.C_M ^ 2)

lemma O4Consts.kExp_pos (K : O4Consts) : 0 < K.kExp :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

lemma O4Consts.For.kExp_eq {K : O4Consts} {L : ℕ} {fam : ScalarBlockOperatorFamily smoothL5Profile1D L}
    (h : K.For fam) : famKExpConst fam = K.kExp := by
  obtain ⟨h1, _, _, _, h2, _, _⟩ := h
  unfold famKExpConst O4Consts.kExp
  rw [h1, h2]

/-- **Decay of the covariance on every torus,** with a rate in coarse units that does not depend on `L`. -/
theorem torusC_decay_uniform (K : O4Consts) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ K.m_op / 2 ∧ ∀ {L : ℕ} [NeZero L], 6 ≤ L →
      ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam →
      fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 → ∀ (h m : ℕ) [NeZero m] (x y : TorusSite (m * L)),
        |torusC fam h m x y| ≤ covSize L * Real.exp (-ε * (torusL1Dist (m * L) x y / L)) := by
  have hm := K.m_op_pos
  have hF := K.kExp_pos
  set D : ℝ := 8 / K.m_op ^ 2 * K.kExp + 8100 with hD
  have hD0 : 0 < D := by positivity
  -- the rate
  obtain ⟨ε, hε, hε1, hεm, hεD⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ K.m_op / 2 ∧
      ε ^ 2 * D ≤ 1 / 2430000 := by
    refine ⟨min (min 1 (K.m_op / 2)) (1 / (2430000 * D)), lt_min (lt_min one_pos (by positivity))
      (by positivity), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    set e := min (min 1 (K.m_op / 2)) (1 / (2430000 * D))
    have h1 : e ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : e ≤ 1 / (2430000 * D) := min_le_right _ _
    have h0 : 0 < e := lt_min (lt_min one_pos (by positivity)) (by positivity)
    calc e ^ 2 * D ≤ e * D := mul_le_mul_of_nonneg_right (by nlinarith) hD0.le
      _ ≤ 1 / (2430000 * D) * D := mul_le_mul_of_nonneg_right h2 hD0.le
      _ = 1 / 2430000 := by field_simp
  refine ⟨ε, hε, hε1, hεm, fun {L} _ hL fam hfam hhist h m _ x y => ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hlam := holePrecLowerConst_pos hL
  have hmop : fam.m_op = K.m_op := hfam.1
  have hα : 0 ≤ ε / L := by positivity
  have hdist0 : ∀ a b, 0 ≤ torusL1Dist (m * L) a b := fun a b => torusL1Dist_nonneg _ a b
  have hQ := torusQstarQ_props hL m (L := L)
  have hκ : ∀ a, ∑ b, |torusCondPrec fam h m a b| *
      (Real.cosh (ε / L * torusL1Dist (m * L) a b) - 1) ≤ holePrecLowerConst L / 2 := fun a => by
    have hcosh0 : ∀ b, 0 ≤ Real.cosh (ε / L * torusL1Dist (m * L) a b) - 1 := fun b => by
      have := Real.one_le_cosh (ε / L * torusL1Dist (m * L) a b); linarith
    -- the part of `K_h`
    have hK1 : ∀ b, |torusK fam h (m * L) a b| * (Real.cosh (ε / L * torusL1Dist (m * L) a b) - 1) ≤
        (ε ^ 2 / (L : ℝ) ^ 2 * (8 / K.m_op ^ 2)) *
          (|torusK fam h (m * L) a b| * Real.exp (fam.m_op * torusL1Dist (m * L) a b)) := fun b => by
      set t := torusL1Dist (m * L) a b
      have ht : 0 ≤ t := hdist0 a b
      have h1 := cosh_sub_one_le (mul_nonneg hα ht)
      have h2 : t ^ 2 ≤ 8 / K.m_op ^ 2 * Real.exp (K.m_op / 2 * t) := by
        have h3 := Real.quadratic_le_exp_of_nonneg (x := K.m_op / 2 * t) (by positivity)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg hm.le ht]
      have h4 : Real.exp (ε / L * t) ≤ Real.exp (K.m_op / 2 * t) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ ht)
        exact (div_le_self hε.le hL1).trans hεm
      have h5 : Real.exp (K.m_op / 2 * t) * Real.exp (K.m_op / 2 * t) = Real.exp (fam.m_op * t) := by
        rw [← Real.exp_add, hmop]; congr 1; ring
      calc _ ≤ |torusK fam h (m * L) a b| * ((ε / L * t) ^ 2 * Real.exp (ε / L * t)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |torusK fam h (m * L) a b| * ((ε / L) ^ 2 * (8 / K.m_op ^ 2 * Real.exp (K.m_op / 2 * t)) *
              Real.exp (K.m_op / 2 * t)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ h4 (Real.exp_pos _).le (by positivity))
              (abs_nonneg _)
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [← h5]; ring
    -- the part of `Q* Q`
    have hQ1 : ∀ b, torusQstarQ L m a b * (Real.cosh (ε / L * torusL1Dist (m * L) a b) - 1) ≤
        36 * ε ^ 2 * torusQstarQ L m a b := fun b => by
      by_cases hb : torusQstarQ L m a b = 0
      · rw [hb]; simp
      · have h1 := hQ.2.2.1 a b hb
        set t := torusL1Dist (m * L) a b
        have ht : 0 ≤ t := hdist0 a b
        have h2 : ε / L * t ≤ 2 * ε := by
          calc ε / L * t ≤ ε / L * (2 * L) := mul_le_mul_of_nonneg_left h1 hα
            _ = 2 * ε := by field_simp
        have h3 := cosh_sub_one_le (mul_nonneg hα ht)
        have h4 : (ε / L * t) ^ 2 * Real.exp (ε / L * t) ≤ (2 * ε) ^ 2 * 9 := by
          refine mul_le_mul (pow_le_pow_left₀ (mul_nonneg hα ht) h2 2) ?_ (Real.exp_pos _).le
            (by positivity)
          have h5 : Real.exp 2 ≤ 9 := by
            have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            have h7 := Real.exp_one_lt_d9
            rw [h6]; nlinarith [Real.exp_pos 1]
          exact (Real.exp_le_exp.mpr (by linarith)).trans h5
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (hQ.1 a b)
    calc _ ≤ ∑ b, ((ε ^ 2 / (L : ℝ) ^ 2 * (8 / K.m_op ^ 2)) *
            (|torusK fam h (m * L) a b| * Real.exp (fam.m_op * torusL1Dist (m * L) a b)) +
          36 * ε ^ 2 * torusQstarQ L m a b) := Finset.sum_le_sum fun b _ => by
          refine le_trans ?_ (add_le_add (hK1 b) (hQ1 b))
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hcosh0 b)
          unfold torusCondPrec
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (hQ.1 a b)])
      _ ≤ (ε ^ 2 / (L : ℝ) ^ 2 * (8 / K.m_op ^ 2)) * K.kExp + 36 * ε ^ 2 * (225 / (L : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (mul_le_mul_of_nonneg_left (torusQstarQ_row_sum hL m a) (by positivity))
          rw [← hfam.kExp_eq]
          exact torusK_exp_sum_le fam h (m * L) a
      _ = (ε ^ 2 * D) / (L : ℝ) ^ 2 := by rw [hD]; ring
      _ ≤ 1 / 2430000 / (L : ℝ) ^ 2 := div_le_div_of_nonneg_right hεD (by positivity)
      _ = holePrecLowerConst L / 2 := by unfold holePrecLowerConst; field_simp; norm_num
  have h1 := decay_of_conjugation (torusCondPrec_symm hL fam h m) hlam
    (torusCondPrec_lower hL fam hhist h m) (torusL1Dist (m * L)) (torusL1Dist_self _)
    (torusL1Dist_symm _) (torusL1Dist_triangle _) hα hκ (torusCondPrec_mul hL fam h m) x y
  rw [Matrix.of_apply] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : 2 / holePrecLowerConst L = covSize L := by
    unfold holePrecLowerConst covSize; rw [div_inv_eq_mul]; ring
  rw [h2]
  congr 2; ring

/-- On a large torus the torus distance of two lifts is their distance. -/
lemma torusL1Dist_proj_eq {n : ℕ} [NeZero n] {x y : LatticeSite} (h : 2 * latDist x y < n) :
    torusL1Dist n (projTorus n x) (projTorus n y) = latDist x y := by
  have key : ∀ a b : ℤ, 2 * |a - b| < n → (zmodDist n (a : ZMod n) (b : ZMod n) : ℤ) = |a - b| := by
    intro a b hab
    have h1 : zmodDist n (a : ZMod n) (b : ZMod n) = ((a - b : ℤ) : ZMod n).valMinAbs.natAbs := by
      have h2 := zmodDist_zero_eq n ((a - b : ℤ) : ZMod n)
      rw [← h2]
      unfold zmodDist
      push_cast
      rw [sub_zero, zero_sub, neg_sub]
    have h3 : ((a - b : ℤ) : ZMod n).valMinAbs = a - b := by
      refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩
      · have := neg_abs_le (a - b); omega
      · have := le_abs_self (a - b); omega
    rw [h1, h3, Int.natCast_natAbs]
  unfold latDist at h
  have hZ : 2 * (|x.1 - y.1| + |x.2 - y.2|) < (n : ℤ) := by exact_mod_cast h
  have h1 := key x.1 y.1 (by have := abs_nonneg (x.2 - y.2); omega)
  have h2 := key x.2 y.2 (by have := abs_nonneg (x.1 - y.1); omega)
  unfold torusL1Dist latDist projTorus
  have h1' : (zmodDist n (x.1 : ZMod n) (y.1 : ZMod n) : ℝ) = ((|x.1 - y.1| : ℤ) : ℝ) := by
    exact_mod_cast h1
  have h2' : (zmodDist n (x.2 : ZMod n) (y.2 : ZMod n) : ℝ) = ((|x.2 - y.2| : ℤ) : ℝ) := by
    exact_mod_cast h2
  simp only
  rw [h1', h2']; push_cast; ring

/-- The covariance on `ℤ²` inherits a bound that holds on all tori. -/
lemma planeC_decay {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {ε S : ℝ}
    (h1 : ∀ (h m : ℕ) [NeZero m] (x y : TorusSite (m * L)),
      |torusC fam h m x y| ≤ S * Real.exp (-ε * (torusL1Dist (m * L) x y / L)))
    (h : ℕ) (x y : LatticeSite) :
    |fam.C_ker h x y| ≤ S * Real.exp (-ε * (latDist x y / L)) := by
  have hlam : 0 < fam.m_C / 2 := half_pos fam.hm_C
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  -- the difference to the torus goes to zero
  have htend : Filter.Tendsto (fun m : ℕ => S * Real.exp (-ε * (latDist x y / L)) +
      covEnvConst fam * Real.exp (-(fam.m_C / 2) * (((m * L : ℕ)) : ℝ)) *
        Real.exp (fam.m_C / 2 * latDist x y)) Filter.atTop
      (nhds (S * Real.exp (-ε * (latDist x y / L)) + covEnvConst fam * 0 *
        Real.exp (fam.m_C / 2 * latDist x y))) := by
    refine tendsto_const_nhds.add ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
    refine Real.tendsto_exp_atBot.comp ?_
    have h2 : Filter.Tendsto (fun m : ℕ => ((m * L : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact Filter.tendsto_id.atTop_mul_const' (NeZero.pos L)
    exact h2.const_mul_atTop_of_neg (by linarith)
  rw [mul_zero, zero_mul, add_zero] at htend
  refine ge_of_tendsto htend ?_
  have hlarge : ∀ᶠ m : ℕ in Filter.atTop, 2 * latDist x y < m := by
    have := tendsto_natCast_atTop_atTop (R := ℝ)
    exact this.eventually_gt_atTop _
  filter_upwards [hlarge, Filter.eventually_ge_atTop 1] with m hm hm1
  have : NeZero m := ⟨by omega⟩
  have h2 := torusC_sub_inf_unrestricted_le hL fam h m hlam le_rfl x y
  have h3 := h1 h m (projTorus (m * L) x) (projTorus (m * L) y)
  have hmL : (m : ℝ) ≤ ((m * L : ℕ) : ℝ) := by
    have h4 : m * 1 ≤ m * L := Nat.mul_le_mul_left m (NeZero.pos L)
    exact_mod_cast (by simpa using h4)
  rw [torusL1Dist_proj_eq (hm.trans_le hmL)] at h3
  have h5 : |fam.C_ker h x y| ≤ |torusC fam h m (projTorus (m * L) x) (projTorus (m * L) y)| +
      |torusC fam h m (projTorus (m * L) x) (projTorus (m * L) y) - fam.C_ker h x y| := by
    have := abs_sub_abs_le_abs_sub (fam.C_ker h x y)
      (torusC fam h m (projTorus (m * L) x) (projTorus (m * L) y))
    rw [abs_sub_comm (fam.C_ker h x y)] at this
    linarith
  exact h5.trans (add_le_add h3 h2)

/-- On lifts at distance at most `m / 2` in coarse units the folded covariance is exponentially close to the
covariance on `ℤ²`. -/
lemma torusC_close {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m] {x y : LatticeSite}
    (hxy : latDist x y / L ≤ m / 2) :
    |torusC fam h m (projTorus (m * L) x) (projTorus (m * L) y) - fam.C_ker h x y| ≤
      covEnvConst fam * Real.exp (-(fam.m_C * L / 4) * m) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h2 := torusC_sub_inf_unrestricted_le hL fam h m (half_pos fam.hm_C) le_rfl x y
  refine h2.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (covEnvConst_nonneg fam)
  rw [div_le_iff₀ hL0] at hxy
  have h3 := mul_le_mul_of_nonneg_left hxy (half_pos fam.hm_C).le
  push_cast
  linarith

/-! ### The fluctuation in all colors -/

/-- The covariance of the fluctuation, diagonal in the colors, is the inverse of a precision matrix. -/
theorem isPrec_colorCov {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) (h m d : ℕ) [NeZero m] :
    IsPrec (Matrix.of fun p p' : TorusSite (m * L) × Fin d =>
        if p.2 = p'.2 then torusC fam h m p.1 p'.1 else 0)
      (Matrix.of fun p p' : TorusSite (m * L) × Fin d =>
        if p.2 = p'.2 then torusCondPrec fam h m p.1 p'.1 else 0) (holePrecLowerConst L) where
  herm := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext p p'
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [torusCondPrec_symm hL fam h m p'.1 p.1]
    simp only [eq_comm]
  pos := holePrecLowerConst_pos hL
  lower v := by
    have h1 : ∀ a : Fin d, holePrecLowerConst L * ∑ x, v (x, a) ^ 2 ≤
        dotProduct (fun x => v (x, a)) (torusCondPrec fam h m *ᵥ fun x => v (x, a)) := fun a =>
      torusCondPrec_lower hL fam hhist h m fun x => v (x, a)
    have h2 : dotProduct v ((Matrix.of fun p p' : TorusSite (m * L) × Fin d =>
        if p.2 = p'.2 then torusCondPrec fam h m p.1 p'.1 else 0) *ᵥ v) =
        ∑ a, dotProduct (fun x => v (x, a)) (torusCondPrec fam h m *ᵥ fun x => v (x, a)) := by
      unfold dotProduct Matrix.mulVec dotProduct
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    rw [h2, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => h1 a
  inv := by
    ext p p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 := congrFun (congrFun (torusCondPrec_mul hL fam h m) p.1) p'.1
    rw [Matrix.mul_apply] at h1
    have h2 : ∀ y : TorusSite (m * L), ∑ b : Fin d,
        (Matrix.of fun p p' : TorusSite (m * L) × Fin d =>
          if p.2 = p'.2 then torusCondPrec fam h m p.1 p'.1 else 0) p (y, b) *
        (Matrix.of fun p p' : TorusSite (m * L) × Fin d =>
          if p.2 = p'.2 then torusC fam h m p.1 p'.1 else 0) (y, b) p' =
        if p.2 = p'.2 then torusCondPrec fam h m p.1 y * torusC fam h m y p'.1 else 0 := fun y => by
      simp
    simp only [h2]
    by_cases hc : p.2 = p'.2
    · simp only [hc, ite_true]
      have h3 : ∑ y, torusCondPrec fam h m p.1 y * torusC fam h m y p'.1 =
          (1 : Matrix (TorusSite (m * L)) (TorusSite (m * L)) ℝ) p.1 p'.1 := h1
      rw [h3, Matrix.one_apply, Matrix.one_apply]
      have h4 : p = p' ↔ p.1 = p'.1 := ⟨fun h => by rw [h], fun h => Prod.ext h hc⟩
      simp only [h4]
    · simp only [hc, ite_false, Finset.sum_const_zero]
      rw [Matrix.one_apply_ne fun h => hc (by rw [h])]

end PCMMassGap
