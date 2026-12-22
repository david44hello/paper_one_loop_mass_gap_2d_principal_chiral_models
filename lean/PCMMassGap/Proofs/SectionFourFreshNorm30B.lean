-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourFreshCalc30B
import Mathlib

/-!
# Section 4: size and history of the fresh quadratic list

The list `S2_fresh_coeff` is built from the rows of `P_h`, `K_h` and `C_h` by the operations of
`SectionFourFreshCalc30B`. Its lists carry the weight `exp((μ/2)(|u| + |v|))`, where `μ` is the rate
of the operators. This weight dominates the quadratic packet weight at the rate `μ/4`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- The one-point weight `exp((μ/2)|u|)`. -/
noncomputable def freshWt (μ : ℝ) (u : LatticeSite) : ℝ := Real.exp ((μ / 2) * latDist (0, 0) u)

/-- The two-point weight `exp((μ/2)(|u| + |v|))`. -/
noncomputable def freshWt2 (μ : ℝ) (p : LatticeSite × LatticeSite) : ℝ :=
  freshWt μ p.1 * freshWt μ p.2

lemma freshWt_pos (μ : ℝ) (u : LatticeSite) : 0 < freshWt μ u := Real.exp_pos _

lemma freshWt2_pos (μ : ℝ) (p : LatticeSite × LatticeSite) : 0 < freshWt2 μ p :=
  mul_pos (freshWt_pos _ _) (freshWt_pos _ _)

lemma latDist_nonneg_sff (x y : LatticeSite) : 0 ≤ latDist x y := by unfold latDist; positivity

lemma latDist_self_sff (x : LatticeSite) : latDist x x = 0 := by simp [latDist]

lemma one_le_freshWt {μ : ℝ} (hμ : 0 ≤ μ) (u : LatticeSite) : 1 ≤ freshWt μ u :=
  Real.one_le_exp (mul_nonneg (by linarith) (latDist_nonneg_sff _ _))

/-- Quadratic packet weights grow at most like `exp(2σ(|u| + |v|))`. -/
lemma quadPacketWeight_le_freshWt2 {μ : ℝ} (hμ : 0 < μ) (uu : LatticeSite × LatticeSite) :
    quadPacketWeight (μ / 4) uu ≤ quadWtExpConst (μ / 2) * freshWt2 μ uu := by
  let ν : ℝ := μ / 2
  have hν : 0 < ν := half_pos hμ
  let s : ℝ := latDist (0, 0) uu.1 + latDist (0, 0) uu.2
  have hs_nn : 0 ≤ s := add_nonneg (latDist_nonneg_sff _ _) (latDist_nonneg_sff _ _)
  have hs_eq : ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ) = s := by
    dsimp only [s, latDist]
    simp only [zero_sub, abs_neg]
    push_cast; ring
  have hdot_le : (|(uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ)| : ℝ) ≤ s ^ 2 := by
    rw [← hs_eq]
    have hz : |uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2| ≤
        (|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2|) ^ 2 := by
      have ht := abs_add_le (uu.1.1 * uu.2.1) (uu.1.2 * uu.2.2)
      rw [abs_mul, abs_mul] at ht
      nlinarith [abs_nonneg uu.1.1, abs_nonneg uu.1.2, abs_nonneg uu.2.1, abs_nonneg uu.2.2,
        mul_nonneg (abs_nonneg uu.1.1) (abs_nonneg uu.2.1), mul_nonneg (abs_nonneg uu.1.2) (abs_nonneg uu.2.2),
        mul_nonneg (abs_nonneg uu.1.1) (abs_nonneg uu.1.2), mul_nonneg (abs_nonneg uu.1.1) (abs_nonneg uu.2.2),
        mul_nonneg (abs_nonneg uu.1.2) (abs_nonneg uu.2.1), mul_nonneg (abs_nonneg uu.2.1) (abs_nonneg uu.2.2)]
    exact_mod_cast hz
  have hsq : ∀ c : ℝ, 0 < c → s ^ 2 ≤ (2 / c ^ 2) * Real.exp (c * s) := fun c hc => by
    have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hs_nn) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    norm_num at hexp
    have h2 : s ^ 2 * c ^ 2 ≤ 2 * Real.exp (c * s) := by nlinarith [mul_nonneg hc.le hs_nn]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]; linarith
  have hhalf : Real.exp ((ν / 2) * s) * Real.exp ((ν / 2) * s) = Real.exp (ν * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpw1 : pathWeight (ν / 2) (1 + s) ≤ Real.exp (ν / 2) * (8 + 16 / ν ^ 2) * Real.exp (ν * s) := by
    unfold pathWeight
    have hpoly : (1 + (1 + s)) ^ 2 ≤ (8 + 16 / ν ^ 2) * Real.exp ((ν / 2) * s) := by
      have h1 : (1 + (1 + s)) ^ 2 ≤ 8 + 2 * s ^ 2 := by nlinarith [sq_nonneg (s - 2)]
      have h2 := hsq (ν / 2) (half_pos hν)
      have h3 : 2 / (ν / 2) ^ 2 = 8 / ν ^ 2 := by field_simp; ring
      rw [h3] at h2
      have h4 : (1 : ℝ) ≤ Real.exp ((ν / 2) * s) := Real.one_le_exp (by positivity)
      calc _ ≤ 8 + 2 * s ^ 2 := h1
        _ ≤ 8 * Real.exp ((ν / 2) * s) + 2 * (8 / ν ^ 2 * Real.exp ((ν / 2) * s)) := by linarith
        _ = _ := by ring
    calc Real.exp ((ν / 2) * (1 + s)) * (1 + (1 + s)) ^ 2
        ≤ Real.exp ((ν / 2) * (1 + s)) * ((8 + 16 / ν ^ 2) * Real.exp ((ν / 2) * s)) :=
          mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
      _ = Real.exp (ν / 2) * (8 + 16 / ν ^ 2) * (Real.exp ((ν / 2) * s) * Real.exp ((ν / 2) * s)) := by
          rw [mul_add, mul_one, Real.exp_add]; ring
      _ = _ := by rw [hhalf]
  have hpw3 : 0 ≤ pathWeight (ν / 2) 3 := by unfold pathWeight; positivity
  have h2 : (|(uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ)| : ℝ) * pathWeight (ν / 2) 3 ≤
      (2 / ν ^ 2) * Real.exp (ν * s) * pathWeight (ν / 2) 3 :=
    mul_le_mul_of_nonneg_right (hdot_le.trans (hsq ν hν)) hpw3
  have hw : freshWt2 μ uu = Real.exp (ν * s) := by
    unfold freshWt2 freshWt; rw [← Real.exp_add]; congr 1; ring
  have h4 : μ / 4 = ν / 2 := by dsimp only [ν]; ring
  unfold quadPacketWeight
  rw [h4, hs_eq, hw]
  unfold quadWtExpConst
  calc _ ≤ Real.exp (ν / 2) * (8 + 16 / ν ^ 2) * Real.exp (ν * s) +
        (2 / ν ^ 2) * Real.exp (ν * s) * pathWeight (ν / 2) 3 := add_le_add hpw1 h2
    _ = _ := by ring

variable {L : ℕ}

/-- The growth factor `exp(μ/2) exp((μ/2) |o - x|)` of the row of `P_h` at `x`, seen from the origin
block that contains `o`. -/
noncomputable def freshGr (μ : ℝ) (o x : LatticeSite) : ℝ :=
  Real.exp (μ / 2) * Real.exp ((μ / 2) * latDist o x)

lemma freshGr_nonneg (μ : ℝ) (o x : LatticeSite) : 0 ≤ freshGr μ o x := by unfold freshGr; positivity

lemma origin_dist_le_sff (hL : 6 ≤ L) {o : LatticeSite} (ho : o ∈ blockAnchorSites L (0, 0))
    (x u : LatticeSite) :
    latDist (0, 0) u ≤ siteDistToCoarse L x u + (1 + latDist o x) := by
  have hLr : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < (L : ℝ) := by linarith
  have ho0 := siteDistToCoarse_anchor_offset_le (by omega : 1 ≤ L) ho (0, 0)
  have h0eq : latAdd o (0, 0) = o := by cases o; simp [latAdd]
  have hd0 : latDist (0, 0) (0, 0) = 0 := latDist_self_sff _
  rw [h0eq, hd0, zero_div, add_zero] at ho0
  have key : ∀ a b c : ℤ, |((0 : ℤ) : ℝ) - (c : ℝ)| ≤
      |((b : ℝ) - blockCenterOffset L) / (L : ℝ) - (c : ℝ)| +
      (|((a : ℝ) - blockCenterOffset L) / (L : ℝ) - ((0 : ℤ) : ℝ)| + |(a : ℝ) - (b : ℝ)|) := by
    intro a b c
    have h1 : |((a : ℝ) - (b : ℝ)) / (L : ℝ)| ≤ |(a : ℝ) - (b : ℝ)| := by
      rw [abs_div, abs_of_pos hL0]
      exact div_le_self (abs_nonneg _) (by linarith)
    have e : ((0 : ℤ) : ℝ) - (c : ℝ) =
        (((b : ℝ) - blockCenterOffset L) / (L : ℝ) - (c : ℝ)) +
        (-(((a : ℝ) - blockCenterOffset L) / (L : ℝ) - ((0 : ℤ) : ℝ)) +
          ((a : ℝ) - (b : ℝ)) / (L : ℝ)) := by
      push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
    rw [abs_neg]
    exact add_le_add le_rfl h1
  have k1 := key o.1 x.1 u.1
  have k2 := key o.2 x.2 u.2
  unfold siteDistToCoarse at ho0 ⊢
  unfold latDist
  push_cast at k1 k2 ho0 ⊢
  linarith

section rows

variable (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

/-- The history scale `L^(-h)`. -/
noncomputable def histScale (L : ℕ) (h : ℕ) : ℝ := (L : ℝ) ^ (-(h : ℤ))

lemma histScale_nonneg (L h : ℕ) : 0 ≤ histScale L h := by unfold histScale; positivity

include hL in
/-- A row with a finite exponential norm around `x` has a finite norm around the origin. -/
lemma wbd_of_coarse_sff {μ : ℝ} (hμ : 0 < μ) {o : LatticeSite} (ho : o ∈ blockAnchorSites L (0, 0))
    (x : LatticeSite) {g : LatticeSite → ℝ} {A : ℝ}
    (hg : ∀ S : Finset LatticeSite, ∑ y ∈ S, |g y| * Real.exp (μ * siteDistToCoarse L x y) ≤ A) :
    WBd (freshWt μ) g (A * freshGr μ o x) ∧
    WBd (fun u => freshWt μ u * freshWt μ u) g (A * (freshGr μ o x * freshGr μ o x)) := by
  have h0 : WBd (fun u => Real.exp (μ * siteDistToCoarse L x u)) g A :=
    ⟨summable_of_sum_le (fun _ => by positivity) hg, Real.tsum_le_of_sum_le (fun _ => by positivity) hg⟩
  have hd := origin_dist_le_sff hL ho x
  have hs : ∀ u, 0 ≤ siteDistToCoarse L x u := fun u => siteDistToCoarse_nonneg_sfb L _ _
  constructor
  · refine (h0.of_le (fun u => (freshWt_pos μ u).le) (freshGr_nonneg μ o x) fun u => ?_).mono
      (le_of_eq (mul_comm _ _))
    have he : freshWt μ u ≤ freshGr μ o x * Real.exp (μ * siteDistToCoarse L x u) := by
      unfold freshWt freshGr
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hd u, hs u]
    calc |g u| * freshWt μ u ≤ |g u| * (freshGr μ o x * Real.exp (μ * siteDistToCoarse L x u)) :=
          mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = _ := by ring
  · refine (h0.of_le (fun u => (mul_pos (freshWt_pos μ u) (freshWt_pos μ u)).le)
      (mul_nonneg (freshGr_nonneg μ o x) (freshGr_nonneg μ o x)) fun u => ?_).mono
      (le_of_eq (mul_comm _ _))
    have he : freshWt μ u * freshWt μ u ≤
        (freshGr μ o x * freshGr μ o x) * Real.exp (μ * siteDistToCoarse L x u) := by
      unfold freshWt freshGr
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hd u, hs u]
    calc |g u| * (freshWt μ u * freshWt μ u)
        ≤ |g u| * ((freshGr μ o x * freshGr μ o x) * Real.exp (μ * siteDistToCoarse L x u)) :=
          mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = _ := by ring

include hL in
/-- Rows of `P_h` in the origin weight, with their history differences. -/
lemma hbd_P_row_sff {o : LatticeSite} (ho : o ∈ blockAnchorSites L (0, 0)) (x : LatticeSite) :
    HBd (freshWt fam.m_op) (histScale L) (fun h => fam.P h x)
      (fam.C0 * freshGr fam.m_op o x) (fam.C_hist * freshGr fam.m_op o x) ∧
    HBd (fun u => freshWt fam.m_op u * freshWt fam.m_op u) (histScale L) (fun h => fam.P h x)
      (fam.C0 * (freshGr fam.m_op o x * freshGr fam.m_op o x))
      (fam.C_hist * (freshGr fam.m_op o x * freshGr fam.m_op o x)) := by
  have h1 := fun h => wbd_of_coarse_sff hL fam.hm_op ho x ((fam.P_row_bounds h).1 x)
  have h2 := fun h h' (hh : h ≤ h') => wbd_of_coarse_sff hL fam.hm_op ho x
    ((fam.history_diff_bounds h h' hh).1 x)
  exact ⟨⟨fun h => (h1 h).1, fun h h' hh => (h2 h h' hh).1.mono (le_of_eq (by unfold histScale; ring))⟩,
    ⟨fun h => (h1 h).2, fun h h' hh => (h2 h h' hh).2.mono (le_of_eq (by unfold histScale; ring))⟩⟩

include hL in
/-- The linear list `r` is good. -/
lemma hgood_freshKr_sff : HGood (freshWt fam.m_op) (histScale L) (fun h => freshKr fam h) := by
  have h := (HGood.sum (fun u => (freshWt_pos fam.m_op u).le) (blockAnchorSites L (0, 0))
    (F := fun o h u => blockAvgKernel smoothL5Profile1D L (0, 0) o * fam.P h o u)
    (fun o ho => HGood.smul (fun u => (freshWt_pos fam.m_op u).le) _
      ⟨_, _, (hbd_P_row_sff hL fam ho o).1⟩)).smul (fun u => (freshWt_pos fam.m_op u).le) (-1)
  have e : (fun h => freshKr fam h) = fun h u => (-1 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
      blockAvgKernel smoothL5Profile1D L (0, 0) o * fam.P h o u := by
    funext h u; simp [freshKr]
  rw [e]; exact h

include hL in
/-- The linear lists `l_i` are good. -/
lemma hgood_freshKrel_sff {o : LatticeSite} (ho : o ∈ blockAnchorSites L (0, 0)) :
    HGood (freshWt fam.m_op) (histScale L) (fun h => freshKrel fam h o) :=
  HGood.add (fun u => (freshWt_pos fam.m_op u).le) ⟨_, _, (hbd_P_row_sff hL fam ho o).1⟩
    (hgood_freshKr_sff hL fam)

include hL in
/-- The quadratic lists `D_i` are good. -/
lemma hgood_freshKD_sff {o : LatticeSite} (ho : o ∈ blockAnchorSites L (0, 0)) :
    HGood (freshWt2 fam.m_op) (histScale L) (fun h p => freshKD fam h o p.1 p.2) := by
  have hw : ∀ u, 0 ≤ freshWt fam.m_op u := fun u => (freshWt_pos fam.m_op u).le
  obtain ⟨h1, h2⟩ := hbd_P_row_sff hL fam ho o
  exact HGood.sub (fun p => (freshWt2_pos fam.m_op p).le) ⟨_, _, h1.tensor hw hw h1⟩ ⟨_, _, h2.diag⟩

include hL in
/-- The quadratic list `S_0` is good. -/
lemma hgood_freshKS_sff :
    HGood (freshWt2 fam.m_op) (histScale L) (fun h p => freshKS fam h p.1 p.2) := by
  have hw : ∀ u, 0 ≤ freshWt fam.m_op u := fun u => (freshWt_pos fam.m_op u).le
  have hw2 : ∀ p, 0 ≤ freshWt2 fam.m_op p := fun p => (freshWt2_pos fam.m_op p).le
  have h := HGood.sum hw2 (blockAnchorSites L (0, 0))
    (F := fun o h p => blockAvgKernel smoothL5Profile1D L (0, 0) o *
      (freshKrel fam h o p.1 * freshKrel fam h o p.2))
    (fun o ho => HGood.smul hw2 _
      ((hgood_freshKrel_sff hL fam ho).tensor hw hw (hgood_freshKrel_sff hL fam ho)))
  simpa [freshKS, mul_assoc] using h

include hL in
/-- Entries of `C_h` are bounded, with history differences of size `L^(-h)`. -/
lemma hsc_C_sff : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : LatticeSite,
    HSc (histScale L) (fun h => fam.C_ker h x y) fam.C_cov B := by
  have : NeZero L := ⟨by omega⟩
  let lam : ℝ := min fam.m_op (fam.m_C / 2)
  have hlam : 0 < lam := lt_min fam.hm_op (half_pos fam.hm_C)
  refine ⟨covEnvConst fam ^ 2 * fam.C_hist, mul_nonneg (sq_nonneg _) fam.hC_hist, fun x y => ⟨fun h => ?_,
    fun h h' hh => ?_⟩⟩
  · refine (fam.C_decay h x y).trans (mul_le_of_le_one_right fam.hC_cov (Real.exp_le_one_iff.mpr ?_))
    have := latDist_nonneg_sff x y
    unfold latDist at this
    nlinarith [fam.hm_C]
  · refine (fam_C_history_entry_le hL fam h h' hh hlam (min_le_left _ _) (min_le_right _ _) x y).trans ?_
    have hle : Real.exp (-lam * latDist x y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [latDist_nonneg_sff x y])
    exact mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (sq_nonneg _) fam.hC_hist) (histScale_nonneg L h)) hle

/-- Rows of `K_h` in the exponential weight, with their history differences. -/
lemma hbd_K_row_sff (x : LatticeSite) :
    HBd (fun y => Real.exp (fam.m_op * latDist x y)) (histScale L) (fun h => fam.K h x)
      (famKExpConst fam) fam.C_hist :=
  ⟨fun h => fam_K_exp_tsum fam h x, fun h h' hh =>
    ⟨summable_of_sum_le (fun _ => by positivity) ((fam.history_diff_bounds h h' hh).2 x),
      Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.history_diff_bounds h h' hh).2 x)⟩⟩

lemma hbd_K_row_one_sff (x : LatticeSite) :
    HBd (fun _ => (1 : ℝ)) (histScale L) (fun h => fam.K h x) (famKExpConst fam) fam.C_hist := by
  have h := hbd_K_row_sff fam x
  have hle : ∀ (g : LatticeSite → ℝ) (A : ℝ), WBd (fun y => Real.exp (fam.m_op * latDist x y)) g A →
      WBd (fun _ => (1 : ℝ)) g A := fun g A hg =>
    (hg.of_le (c := 1) (fun _ => zero_le_one) zero_le_one fun i => by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg_sff _ _))) (abs_nonneg _)).mono
      (le_of_eq (one_mul _))
  exact ⟨fun h' => hle _ _ (h.1 h'), fun h₁ h₂ hh => hle _ _ (h.2 h₁ h₂ hh)⟩

include hL in
/-- The list `∑_j K_ij C_ij (P_i - P_j) ⊗ (P_i - P_j)` is good. -/
lemma hgood_KC_sff {o : LatticeSite} (ho : o ∈ blockAnchorSites L (0, 0)) :
    HGood (freshWt2 fam.m_op) (histScale L) (fun h p => ∑' j : LatticeSite,
      fam.K h o j * fam.C_ker h o j *
        ((fam.P h o p.1 - fam.P h j p.1) * (fam.P h o p.2 - fam.P h j p.2))) := by
  have hw : ∀ u, 0 ≤ freshWt fam.m_op u := fun u => (freshWt_pos fam.m_op u).le
  obtain ⟨B, hB, hC⟩ := hsc_C_sff hL fam
  have hk := (hbd_K_row_sff fam o).mul_bdd (fun _ => (Real.exp_pos _).le) (hC o) fam.hC_cov
    (fun h => mul_nonneg hB (histScale_nonneg L h))
  have hC0 := fam.hC0
  have hCh := fam.hC_hist
  have hE := Real.exp_pos fam.m_op
  have hgr : ∀ j, freshGr fam.m_op o o ≤ freshGr fam.m_op o j := fun j => by
    unfold freshGr
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    rw [latDist_self_sff]
    nlinarith [latDist_nonneg_sff o j, fam.hm_op]
  have hgr2 : ∀ j, freshGr fam.m_op o j * freshGr fam.m_op o j =
      Real.exp fam.m_op * Real.exp (fam.m_op * latDist o j) := fun j => by
    unfold freshGr
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hd : ∀ j, HBd (freshWt fam.m_op) (histScale L) (fun h u => fam.P h o u - fam.P h j u)
      (2 * fam.C0 * freshGr fam.m_op o j) (2 * fam.C_hist * freshGr fam.m_op o j) := fun j =>
    ((hbd_P_row_sff hL fam ho o).1.sub hw (hbd_P_row_sff hL fam ho j).1).mono (histScale_nonneg L)
      (by nlinarith [mul_le_mul_of_nonneg_left (hgr j) hC0])
      (by nlinarith [mul_le_mul_of_nonneg_left (hgr j) hCh])
  have hF : ∀ j, HBd (freshWt2 fam.m_op) (histScale L)
      (fun h p => (fam.P h o p.1 - fam.P h j p.1) * (fam.P h o p.2 - fam.P h j p.2))
      ((4 * fam.C0 ^ 2 * Real.exp fam.m_op) * Real.exp (fam.m_op * latDist o j))
      ((8 * fam.C0 * fam.C_hist * Real.exp fam.m_op) * Real.exp (fam.m_op * latDist o j)) := fun j =>
    ((hd j).tensor hw hw (hd j)).mono (histScale_nonneg L)
      (le_of_eq (by
        calc _ = 4 * fam.C0 ^ 2 * (freshGr fam.m_op o j * freshGr fam.m_op o j) := by ring
          _ = _ := by rw [hgr2 j]; ring))
      (le_of_eq (by
        calc _ = 8 * fam.C0 * fam.C_hist * (freshGr fam.m_op o j * freshGr fam.m_op o j) := by ring
          _ = _ := by rw [hgr2 j]; ring))
  exact ⟨_, _, HBd.ktsum (freshWt2_pos fam.m_op) hk
    (F := fun h j p => (fam.P h o p.1 - fam.P h j p.1) * (fam.P h o p.2 - fam.P h j p.2)) hF
    (by positivity) (fun h => mul_nonneg (by positivity) (histScale_nonneg L h))⟩

include hL in
/-- The fresh quadratic list has a uniform weighted bound and history differences of size `L^(-h)`. -/
theorem S2_fresh_good (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    HGood (freshWt2 fam.m_op) (histScale L) (fun h => S2_fresh_coeff M T fam h) := by
  have hw : ∀ u, 0 ≤ freshWt fam.m_op u := fun u => (freshWt_pos fam.m_op u).le
  have hw2 : ∀ p, 0 ≤ freshWt2 fam.m_op p := fun p => (freshWt2_pos fam.m_op p).le
  obtain ⟨B, hB, hC⟩ := hsc_C_sff hL fam
  have h00 : (0, 0) ∈ blockAnchorSites L (0, 0) := by
    simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico]; omega
  -- numbers
  have sC : ∀ x y, SGood (histScale L) (fun h => fam.C_ker h x y) := fun x y => ⟨_, _, hC x y⟩
  have sp : ∀ o ∈ blockAnchorSites L (0, 0), SGood (histScale L) (fun h => fam.P h o (0, 0)) :=
    fun o ho => by
      have hP := (hbd_P_row_sff hL fam ho o).1
      have hpt : ∀ (g : LatticeSite → ℝ) (A : ℝ), WBd (freshWt fam.m_op) g A → |g (0, 0)| ≤ A :=
        fun g A hg => by
          have h1 := (hg.1.le_tsum (0, 0) fun i _ => mul_nonneg (abs_nonneg _) (hw i)).trans hg.2
          exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_freshWt fam.hm_op.le _)).trans h1
      exact ⟨_, _, fun h => hpt _ _ (hP.1 h), fun h h' hh => hpt _ _ (hP.2 h h' hh)⟩
  have st : SGood (histScale L) (fun h => ∑ i ∈ blockAnchorSites L (0, 0),
      blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.C_ker h i i) :=
    SGood.sum _ fun i _ => (sC i i).smul _
  have su : SGood (histScale L) (fun h => ∑ i ∈ blockAnchorSites L (0, 0),
      blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P h i (0, 0)) :=
    SGood.sum _ fun i hi => (sp i hi).smul _
  have sK : ∀ i, SGood (histScale L) (fun h => ∑' j : LatticeSite, fam.K h i j * fam.C_ker h j j) :=
    fun i => ⟨_, _, HSc.ktsum (hbd_K_row_one_sff fam i) (fun j => hC j j) fam.hC_cov
      (fun h => mul_nonneg hB (histScale_nonneg L h))⟩
  have hr := hgood_freshKr_sff hL fam
  have hrr := hr.tensor hw hw hr
  unfold S2_fresh_coeff
  refine HGood.sub hw2 (HGood.smul hw2 _ (HGood.add hw2 (HGood.add hw2 ?_ ?_) ?_))
    (HGood.smul hw2 _ (HGood.add hw2 ?_ (HGood.smul hw2 _ ?_)))
  · exact HGood.sum hw2 _ fun i hi => HGood.scalar hw2 ((sK i).add (st.smul _)) (hgood_freshKD_sff hL fam hi)
  · exact HGood.scalar hw2 (st.sub su) hrr
  · exact HGood.scalar hw2 ((su.smul 2).sub st) (hgood_freshKS_sff hL fam)
  · exact HGood.sum hw2 _ fun i hi => hgood_KC_sff hL fam hi
  · refine HGood.sum hw2 _ fun i hi => HGood.scalar hw2 ((sp i hi).smul _) (HGood.add hw2 ?_ ?_)
    · exact (hgood_freshKrel_sff hL fam hi).tensor hw hw (hgood_freshKrel_sff hL fam hi)
    · exact HGood.smul hw2 _ (hr.tensor hw hw (hgood_freshKrel_sff hL fam hi))

end rows

end PCMMassGap
