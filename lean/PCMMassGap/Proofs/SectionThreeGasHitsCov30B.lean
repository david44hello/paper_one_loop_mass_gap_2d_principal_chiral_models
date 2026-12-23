-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasHitsCount30B
public import PCMMassGap.Proofs.SectionThreeGasVac30B
import Mathlib

/-!
# Section 3, the gas of one step: size of the window covariance

* `hit_cutPrec_lower`: the cut precision is coercive if its range is large.
* `hit_window_col`: a column of a window inverse has Euclidean norm at most the inverse of the coercivity.
* `hit_winCov_quad`: the window covariance of the empty pattern is at most `C_L R` as a quadratic form.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. The cut precision -/

section Prec

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m R : ℕ) [NeZero m]

/-- The part of the periodized precision beyond the cut. -/
noncomputable def hitTailK (x y : TorusSite (m * L)) : ℝ :=
  ∑' k : LatticeSite, let z := latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)
    if latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ) then 0 else fam.K h (liftSite x) z

/-- The weighted images of one entry are summable. -/
lemma hit_images_summable (x : TorusSite (m * L)) :
    Summable fun p : TorusSite (m * L) × LatticeSite =>
      |fam.K h (liftSite x) (torusLatticeEquiv (m * L) p)| *
        Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv (m * L) p)) :=
  (torusLatticeEquiv (m * L)).summable_iff.mpr (fam_K_exp_tsum fam h (liftSite x)).1

lemma hit_latDist_nonneg (x y : LatticeSite) : 0 ≤ latDist x y := by unfold latDist; positivity

lemma hit_prec_split (x y : TorusSite (m * L)) :
    torusCondPrec fam h m x y - cutPrec fam h m R x y = hitTailK fam h m R x y := by
  have hE := (hit_images_summable fam h m x).prod_factor y
  have habs : Summable fun k : LatticeSite =>
      |fam.K h (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k))| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hE
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg fam.hm_op.le (hit_latDist_nonneg _ _)))
  have h1 : Summable fun k : LatticeSite =>
      fam.K h (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)) := habs.of_abs
  have h2 : Summable fun k : LatticeSite =>
      if latDist (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)) ≤ 4 * (kernelRange R : ℝ)
        then fam.K h (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)) else 0 := by
    refine Summable.of_norm_bounded habs fun k => ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact abs_nonneg _
  unfold torusCondPrec cutPrec torusK hitTailK
  rw [add_sub_add_right_eq_sub, ← h1.tsum_sub h2]
  refine tsum_congr fun k => ?_
  dsimp only
  split_ifs <;> simp

/-- Row sums of the part beyond the cut. -/
lemma hit_cut_row (x : TorusSite (m * L)) :
    ∑ y, |hitTailK fam h m R x y| ≤
      famKExpConst fam * Real.exp (-(fam.m_op * (4 * (kernelRange R : ℝ)))) := by
  set e := Real.exp (-(fam.m_op * (4 * (kernelRange R : ℝ)))) with he
  have hS := hit_images_summable fam h m x
  have hterm : ∀ y : TorusSite (m * L), |hitTailK fam h m R x y| ≤
      ∑' k : LatticeSite, |fam.K h (liftSite x) (torusLatticeEquiv (m * L) (y, k))| *
        Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv (m * L) (y, k))) * e := by
    intro y
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded ((hS.prod_factor y).mul_right e).hasSum fun k => ?_
    dsimp only
    have h0 : 0 ≤ |fam.K h (liftSite x) (torusLatticeEquiv (m * L) (y, k))| := abs_nonneg _
    split_ifs with hd
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, mul_assoc, he, ← Real.exp_add]
      refine le_mul_of_one_le_right h0 (Real.one_le_exp ?_)
      have h1 := mul_le_mul_of_nonneg_left (not_le.1 hd).le fam.hm_op.le
      change 0 ≤ fam.m_op * latDist (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)) + _
      linarith
  calc ∑ y, |hitTailK fam h m R x y| ≤ ∑ y : TorusSite (m * L), ∑' k : LatticeSite,
        |fam.K h (liftSite x) (torusLatticeEquiv (m * L) (y, k))| *
          Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv (m * L) (y, k))) * e :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = (∑' p : TorusSite (m * L) × LatticeSite, |fam.K h (liftSite x) (torusLatticeEquiv (m * L) p)| *
          Real.exp (fam.m_op * latDist (liftSite x) (torusLatticeEquiv (m * L) p))) * e := by
        rw [Summable.tsum_prod' hS (fun y => hS.prod_factor y), tsum_fintype, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => tsum_mul_right
    _ = (∑' z : LatticeSite, |fam.K h (liftSite x) z| * Real.exp (fam.m_op * latDist (liftSite x) z)) * e := by
        rw [(torusLatticeEquiv (m * L)).tsum_eq
          (fun z : LatticeSite => |fam.K h (liftSite x) z| * Real.exp (fam.m_op * latDist (liftSite x) z))]
    _ ≤ _ := mul_le_mul_of_nonneg_right (fam_K_exp_tsum fam h (liftSite x)).2 (Real.exp_pos _).le

lemma hit_tail_symm (hL : 6 ≤ L) (x y : TorusSite (m * L)) :
    hitTailK fam h m R x y = hitTailK fam h m R y x := by
  unfold hitTailK
  let negE : LatticeSite ≃ LatticeSite :=
    { toFun := fun k => (-k.1, -k.2)
      invFun := fun k => (-k.1, -k.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  rw [← negE.tsum_eq (fun k => let z := latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)
    if latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ) then 0 else fam.K h (liftSite x) z)]
  refine tsum_congr fun k => ?_
  change (if latDist (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) ≤
      4 * (kernelRange R : ℝ) then 0 else
      fam.K h (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2)))) =
    if latDist (liftSite y) (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k)) ≤
      4 * (kernelRange R : ℝ) then 0 else fam.K h (liftSite y) (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k))
  have hK : fam.K h (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) =
      fam.K h (liftSite y) (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k)) := by
    rw [fam.K_symm h, ← (fam_trans_inv hL fam h).1 (latScale ((m * L : ℕ) : ℤ) k)
      (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) (liftSite x)]
    congr 1
    simp [latAdd, latScale]
  have hd : latDist (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) =
      latDist (liftSite y) (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k)) := by
    unfold latDist latAdd latScale
    dsimp only
    congr 2
    · rw [abs_sub_comm]; congr 1; ring
    · rw [abs_sub_comm]; congr 1; ring
  rw [hK, hd]

/-- The cut precision is coercive. -/
lemma hit_cutPrec_lower (hL : 6 ≤ L) (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (hR : famKExpConst fam * Real.exp (-(fam.m_op * (4 * (kernelRange R : ℝ)))) ≤ holePrecLowerConst L / 2)
    (v : TorusSite (m * L) → ℝ) :
    holePrecLowerConst L / 2 * ∑ x, v x ^ 2 ≤ ∑ x, ∑ y, v x * cutPrec fam h m R x y * v y := by
  have h1 : holePrecLowerConst L * ∑ x, v x ^ 2 ≤ dotProduct v (torusCondPrec fam h m *ᵥ v) := by
    rw [torusCondPrec_quad_eq]
    have hpd := torus_cond_prec_posDef hL fam hL_hist h m v
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hpos : 0 < 1215000 * (L : ℝ) ^ 2 := by positivity
    unfold holePrecLowerConst
    rw [inv_mul_eq_div, div_le_iff₀' hpos]; exact hpd
  have h2 := schur_l2_quad_bound (Matrix.of fun x y => hitTailK fam h m R x y) _
    (fun x => (hit_cut_row fam h m R x).trans hR)
    (fun y => (le_of_eq (Finset.sum_congr rfl fun x _ => by
      rw [Matrix.of_apply, hit_tail_symm fam h m R hL])).trans
      ((hit_cut_row fam h m R y).trans hR)) v
  have hexp : ∀ A : Matrix (TorusSite (m * L)) (TorusSite (m * L)) ℝ,
      dotProduct v (A *ᵥ v) = ∑ x, ∑ y, v x * A x y * v y := fun A => by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  rw [hexp] at h1
  rw [hexp] at h2
  simp only [Matrix.of_apply] at h2
  have h3 : ∑ x, ∑ y, v x * cutPrec fam h m R x y * v y =
      ∑ x, ∑ y, v x * torusCondPrec fam h m x y * v y - ∑ x, ∑ y, v x * hitTailK fam h m R x y * v y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hit_prec_split]; ring
  rw [h3]
  have h4 := le_abs_self (∑ x, ∑ y, v x * hitTailK fam h m R x y * v y)
  linarith

end Prec

/-! ### 2. Window inverses -/

/-- A column of a window inverse. -/
lemma hit_window_col {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v : V → ℝ, c * ∑ z, v z ^ 2 ≤ ∑ x, ∑ y, v x * A x y * v y) (Win : V → Finset V) (x : V) :
    ∑ y, principalWindowInvMat A Win y x ^ 2 ≤ (c⁻¹) ^ 2 := by
  let v : V → ℝ := fun y => principalWindowInvMat A Win y x
  have hout : ∀ y, y ∉ Win x → v y = 0 := fun y hy => by simp [v, principalWindowInvMat, hy]
  have hq : ∑ y, ∑ z, v y * A y z * v z ≤ |v x| := by
    by_cases hx : x ∈ Win x
    · let B : Matrix {z // z ∈ Win x} {z // z ∈ Win x} ℝ := Matrix.of fun a b => A a.1 b.1
      have hv : ∀ y (hy : y ∈ Win x), v y = B⁻¹ ⟨y, hy⟩ ⟨x, hx⟩ := fun y hy => by
        simp only [v, principalWindowInvMat, hy, hx, dite_true]; rfl
      by_cases hB : IsUnit B.det
      · have hmul := Matrix.mul_nonsing_inv B hB
        have hrow : ∀ y (hy : y ∈ Win x), ∑ z, A y z * v z = if y = x then 1 else 0 := by
          intro y hy
          have h1 := congrFun (congrFun hmul ⟨y, hy⟩) ⟨x, hx⟩
          rw [Matrix.mul_apply, Matrix.one_apply] at h1
          simp only [Subtype.mk.injEq] at h1
          rw [← h1, ← Finset.sum_subset (Finset.subset_univ (Win x)) fun z _ hz => by rw [hout z hz, mul_zero],
            ← Finset.sum_coe_sort (Win x)]
          exact Finset.sum_congr rfl fun z _ => by rw [hv z.1 z.2]; rfl
        refine le_trans (le_of_eq ?_) (le_abs_self (v x))
        calc ∑ y, ∑ z, v y * A y z * v z = ∑ y, v y * ∑ z, A y z * v z := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
          _ = ∑ y, if y = x then v y else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hy : y ∈ Win x
              · rw [hrow y hy]; split_ifs <;> simp
              · rw [hout y hy]; simp
          _ = v x := by simp
      · have h0 : ∀ y, v y = 0 := fun y => by
          by_cases hy : y ∈ Win x
          · rw [hv y hy, Matrix.nonsing_inv_apply_not_isUnit B hB]; rfl
          · exact hout y hy
        simp [h0]
    · have h0 : ∀ y, v y = 0 := fun y => by simp [v, principalWindowInvMat, hx]
      simp [h0]
  have h1 := (hlo v).trans hq
  set s := ∑ y, v y ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun y _ => sq_nonneg _
  have h2 : v x ^ 2 ≤ s := Finset.single_le_sum (f := fun y => v y ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
  have h3 : (c * s) ^ 2 ≤ s := (pow_le_pow_left₀ (by positivity) h1 2).trans (by rw [sq_abs]; exact h2)
  change s ≤ _
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · rw [← one_div, div_pow, one_pow, le_div_iff₀ (by positivity)]
    have h4 : (s * c ^ 2) * s ≤ 1 * s := by linarith [show (c * s) ^ 2 = (s * c ^ 2) * s by ring]
    exact le_of_mul_le_mul_right h4 h0

/-- A window inverse as a quadratic form. -/
lemma hit_window_quad {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v : V → ℝ, c * ∑ z, v z ^ 2 ≤ ∑ x, ∑ y, v x * A x y * v y) (Win : V → Finset V)
    (hsymm : ∀ x y, y ∈ Win x → x ∈ Win y) {n : ℕ} (hn : 0 < n) (hcard : ∀ x, (Win x).card ≤ n ^ 2)
    (v : V → ℝ) :
    ∑ x, ∑ y, v x * principalWindowInvMat A Win x y * v y ≤ c⁻¹ * n * ∑ x, v x ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let w : V → ℝ := fun y => ∑ x, v x * principalWindowInvMat A Win x y
  let P : V → ℝ := fun y => ∑ x ∈ Win y, v x ^ 2
  have hw : ∀ y, w y ^ 2 ≤ P y * (c⁻¹) ^ 2 := by
    intro y
    have h1 : w y = ∑ x ∈ Win y, v x * principalWindowInvMat A Win x y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp [principalWindowInvMat, hx]
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Win y) v fun x => principalWindowInvMat A Win x y).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun x _ => sq_nonneg _)
    exact (Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _).trans (hit_window_col A hc hlo Win y)
  have hP : ∑ y, P y ≤ (n : ℝ) ^ 2 * ∑ x, v x ^ 2 := by
    calc ∑ y, P y = ∑ x, ∑ y ∈ Finset.univ.filter (fun y => x ∈ Win y), v x ^ 2 :=
          Finset.sum_comm' fun y x => by simp
      _ ≤ ∑ x, (n : ℝ) ^ 2 * v x ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1 : (Finset.univ.filter fun y => x ∈ Win y) ⊆ Win x := fun y hy =>
            hsymm y x (Finset.mem_filter.1 hy).2
          exact_mod_cast (Finset.card_le_card h1).trans (hcard x)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hswap : ∑ x, ∑ y, v x * principalWindowInvMat A Win x y * v y = ∑ y, w y * v y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by simp only [w]; rw [Finset.sum_mul]
  rw [hswap]
  have hpt : ∀ y, w y * v y ≤ (c⁻¹ * n / 2) * v y ^ 2 + (c⁻¹ / (2 * n)) * P y := by
    intro y
    have h1 : w y * v y ≤ (c⁻¹ * n / 2) * v y ^ 2 + (c / (2 * n)) * w y ^ 2 := by
      have h2 : 0 ≤ (c / (2 * n)) * (w y - c⁻¹ * n * v y) ^ 2 := by positivity
      have h3 : (c / (2 * n)) * (w y - c⁻¹ * n * v y) ^ 2 =
          (c / (2 * n)) * w y ^ 2 - w y * v y + (c⁻¹ * n / 2) * v y ^ 2 := by field_simp; ring
      linarith
    have h4 : (c / (2 * n)) * w y ^ 2 ≤ (c⁻¹ / (2 * n)) * P y := by
      calc (c / (2 * n)) * w y ^ 2 ≤ (c / (2 * n)) * (P y * (c⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left (hw y) (by positivity)
        _ = _ := by field_simp
    linarith
  calc ∑ y, w y * v y ≤ ∑ y, ((c⁻¹ * n / 2) * v y ^ 2 + (c⁻¹ / (2 * n)) * P y) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = (c⁻¹ * n / 2) * ∑ y, v y ^ 2 + (c⁻¹ / (2 * n)) * ∑ y, P y := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (c⁻¹ * n / 2) * ∑ y, v y ^ 2 + (c⁻¹ / (2 * n)) * ((n : ℝ) ^ 2 * ∑ x, v x ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hP (by positivity))
    _ = _ := by field_simp; ring

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The window covariance of the empty pattern as a quadratic form. -/
theorem hit_winCov_quad {c : ℝ} (hc : 0 < c)
    (hlo : ∀ v : TorusSite (m * 𝒟.L) → ℝ, c * ∑ x, v x ^ 2 ≤
      ∑ x, ∑ y, v x * cutPrec 𝒟.fam 𝒟.h m 𝒟.R x y * v y) (v : TorusSite (m * 𝒟.L) → ℝ) :
    ∑ x, ∑ y, v x * 𝒟.winCov m ∅ x y * v y ≤ c⁻¹ * ((2 * 𝒟.R + 1 : ℕ) : ℝ) * ∑ x, v x ^ 2 := by
  have hmem : ∀ z, z ∈ holeExteriorSites m 𝒟.L (∅ : Finset (TorusSite (m * 𝒟.L))) := fun z => by
    simp [holeExteriorSites]
  let e : TorusSite (m * 𝒟.L) ≃ {z // z ∈ holeExteriorSites m 𝒟.L (∅ : Finset (TorusSite (m * 𝒟.L)))} :=
    (Equiv.subtypeUnivEquiv hmem).symm
  let A : Matrix {z // z ∈ holeExteriorSites m 𝒟.L (∅ : Finset (TorusSite (m * 𝒟.L)))}
      {z // z ∈ holeExteriorSites m 𝒟.L (∅ : Finset (TorusSite (m * 𝒟.L)))} ℝ :=
    fun x y => cutPrec 𝒟.fam 𝒟.h m 𝒟.R x.1 y.1
  let W := principalWindowInvMat A (holeExtWindow m 𝒟.L ∅ (kernelRange 𝒟.R : ℝ))
  have hA : ∀ u : {z // z ∈ holeExteriorSites m 𝒟.L (∅ : Finset (TorusSite (m * 𝒟.L)))} → ℝ,
      c * ∑ z, u z ^ 2 ≤ ∑ x, ∑ y, u x * A x y * u y := fun u => by
    have h1 := hlo fun x => u (e x)
    rw [e.sum_comp fun z => u z ^ 2] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← e.sum_comp fun x => ∑ y, u x * A x y * u y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp fun y => u (e x) * A (e x) y * u y]
    rfl
  have hquad := hit_window_quad A hc hA (holeExtWindow m 𝒟.L ∅ (kernelRange 𝒟.R : ℝ))
    (fun x y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [torusL1Dist_symm]; exact (Finset.mem_filter.1 hy).2⟩) (n := 2 * 𝒟.R + 1) (Nat.succ_pos _) (fun x => by
      have hsub : (holeExtWindow m 𝒟.L ∅ (kernelRange 𝒟.R : ℝ) x).image Subtype.val ⊆
          Finset.univ.filter fun y => torusSiteDist (m * 𝒟.L) x.1 y ≤ 𝒟.R := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have h1 : torusL1Dist (m * 𝒟.L) x.1 z.1 ≤ (kernelRange 𝒟.R : ℝ) := (Finset.mem_filter.1 hz).2
        have h2 : torusSiteDist (m * 𝒟.L) x.1 z.1 ≤ kernelRange 𝒟.R := by
          unfold torusL1Dist at h1; unfold torusSiteDist; exact_mod_cast h1
        exact h2.trans (Nat.div_le_self _ _)
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact (Finset.card_le_card hsub).trans (torusSiteDist_ball_card_le _ _ _)) fun z => v (e.symm z)
  have hval : ∀ x y, 𝒟.winCov m ∅ x y = 1 / 2 * (W (e x) (e y) + W (e y) (e x)) := fun x y =>
    winCov_empty 𝒟 m x y
  have hform : ∑ x, ∑ y, v x * W (e x) (e y) * v y ≤ c⁻¹ * ((2 * 𝒟.R + 1 : ℕ) : ℝ) * ∑ x, v x ^ 2 := by
    refine le_trans (le_of_eq ?_) (hquad.trans (le_of_eq ?_))
    · rw [← e.sum_comp fun x => ∑ y, v (e.symm x) * W x y * v (e.symm y)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e.sum_comp fun y => v (e.symm (e x)) * W (e x) y * v (e.symm y)]
      simp
    · rw [← e.sum_comp fun z => v (e.symm z) ^ 2]
      simp
  have hform' : ∑ x, ∑ y, v x * W (e y) (e x) * v y = ∑ x, ∑ y, v x * W (e x) (e y) * v y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  calc ∑ x, ∑ y, v x * 𝒟.winCov m ∅ x y * v y
      = 1 / 2 * (∑ x, ∑ y, v x * W (e x) (e y) * v y + ∑ x, ∑ y, v x * W (e y) (e x) * v y) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hval]; ring
    _ ≤ _ := by rw [hform']; linarith

end GasData

end PCMMassGap
