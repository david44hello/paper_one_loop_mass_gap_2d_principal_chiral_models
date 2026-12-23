-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsCov30B
public import PCMMassGap.Proofs.SectionThreeGasSectorWindow30B
public import PCMMassGap.Proofs.SectionThreeGasSectorMoeb30B
import Mathlib

/-!
# Sector identity: a symmetrized window inverse is an approximate inverse

`v1.tex` lines 1017-1042, `[SharpO4, (5.18), (5.19)]`, for a general matrix on a finite metric space. Let `B` be
symmetric with lower bound `c` and exponential moment `K`, and `C` the symmetrized window inverse with radius `r`.

* `secr_window`: `C` has an exponential moment, and `B C - 1` is exponentially small in `r`.
* `secr_cov_lower`, `secr_inv_coercive`: `C` and `C⁻¹` have lower bounds that do not depend on the size of the space.
* `secr_facts`: for large radii all facts about `C` that the sector identity needs, uniformly in the space.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Row and column sums of the absolute values of the entries are at most `a`. -/
def SecrNorm {A : Type*} [Fintype A] (B : Matrix A A ℝ) (a : ℝ) : Prop :=
  (∀ x, ∑ y, |B x y| ≤ a) ∧ ∀ y, ∑ x, |B x y| ≤ a

section Norm

variable {A : Type*} [Fintype A] {B C : Matrix A A ℝ} {a b : ℝ}

theorem secr_norm_mono (h : SecrNorm B a) (hab : a ≤ b) : SecrNorm B b :=
  ⟨fun x => (h.1 x).trans hab, fun y => (h.2 y).trans hab⟩

theorem secr_norm_transpose (h : SecrNorm B a) : SecrNorm Bᵀ a := ⟨h.2, h.1⟩

theorem secr_norm_of_symm (hB : B.IsHermitian) (h : ∀ x, ∑ y, |B x y| ≤ a) : SecrNorm B a :=
  ⟨h, fun y => by
    have h1 : ∀ x, |B x y| = |B y x| := fun x => by
      have := hB.apply x y
      rw [star_trivial] at this
      rw [this]
    simpa only [h1] using h y⟩

theorem secr_norm_add (h : SecrNorm B a) (h' : SecrNorm C b) : SecrNorm (B + C) (a + b) := by
  constructor
  · intro x
    calc ∑ y, |(B + C) x y| ≤ ∑ y, (|B x y| + |C x y|) := Finset.sum_le_sum fun y _ => abs_add_le _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (h.1 x) (h'.1 x)
  · intro y
    calc ∑ x, |(B + C) x y| ≤ ∑ x, (|B x y| + |C x y|) := Finset.sum_le_sum fun x _ => abs_add_le _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (h.2 y) (h'.2 y)

theorem secr_norm_smul {s : ℝ} (hs : 0 ≤ s) (h : SecrNorm B a) : SecrNorm (s • B) (s * a) := by
  constructor
  · intro x
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.1 x) hs
  · intro y
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2 y) hs

theorem secr_norm_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (h : SecrNorm B a) (h' : SecrNorm C b) : SecrNorm (B * C) (a * b) := by
  have h1 : ∀ x y, |(B * C) x y| ≤ ∑ z, |B x z| * |C z y| := fun x y => by
    rw [Matrix.mul_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun z _ => abs_mul _ _)
  constructor
  · intro x
    calc ∑ y, |(B * C) x y| ≤ ∑ y, ∑ z, |B x z| * |C z y| := Finset.sum_le_sum fun y _ => h1 x y
      _ = ∑ z, |B x z| * ∑ y, |C z y| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ z, |B x z| * b := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h'.1 z) (abs_nonneg _)
      _ ≤ a * b := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h.1 x) hb
  · intro y
    calc ∑ x, |(B * C) x y| ≤ ∑ x, ∑ z, |B x z| * |C z y| := Finset.sum_le_sum fun x _ => h1 x y
      _ = ∑ z, (∑ x, |B x z|) * |C z y| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ z, a * |C z y| := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (h.2 z) (abs_nonneg _)
      _ ≤ a * b := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h'.2 y) ha

/-- Weighted row sums bound the row sums. -/
theorem secr_norm_of_weight (hB : B.IsHermitian) {w : A → A → ℝ} (hw : ∀ x y, 1 ≤ w x y)
    (h : ∀ x, ∑ y, |B x y| * w x y ≤ a) : SecrNorm B a :=
  secr_norm_of_symm hB fun x =>
    (Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (abs_nonneg _) (hw x y)).trans (h x)

end Norm

section Lower

variable {A : Type*} [Fintype A] {B C : Matrix A A ℝ} {c K G e : ℝ}

theorem secr_quad (B : Matrix A A ℝ) (u : A → ℝ) :
    ∑ x, ∑ y, u x * B x y * u y = dotProduct u (B *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem secr_coercive_mono {c' : ℝ} (h : Coercive B c) (hc : c' ≤ c) : Coercive B c' := fun u =>
  (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h u)

theorem secr_unit (h : Coercive B c) (hc : 0 < c) : IsUnit B.det := h.isUnit_det hc

theorem secr_posDef (hB : B.IsHermitian) (h : Coercive B c) (hc : 0 < c) : B.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hB fun u hu => ?_
  have h1 := h u
  rw [secr_quad] at h1
  have h2 : 0 < ∑ x, u x ^ 2 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, by
      have : u x ≠ 0 := hx
      positivity⟩
  rw [star_trivial]
  exact (mul_pos hc h2).trans_le h1

/-- The inverse of a symmetric matrix with lower bound `c` and norm `K` has the lower bound `c / K²`. -/
theorem secr_inv_coercive (hB : B.IsHermitian) (h : Coercive B c) (hc : 0 < c) (hK : 0 < K) (hn : SecrNorm B K) :
    Coercive (B⁻¹ : Matrix A A ℝ) (c / K ^ 2) := by
  intro u
  set w : A → ℝ := B⁻¹ *ᵥ u with hw
  have hBw : B *ᵥ w = u := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (secr_unit h hc), Matrix.one_mulVec]
  have hBT : Bᵀ = B := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB
  have hsym : ∀ v v' : A → ℝ, dotProduct (B *ᵥ v) v' = dotProduct v (B *ᵥ v') := fun v v' => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBT]
  have h1 : ∑ x, u x ^ 2 ≤ K * K * ∑ x, w x ^ 2 := by
    have hBB := secr_norm_mul hK.le hK.le hn hn
    have h2 := (le_abs_self _).trans (schur_l2_quad_bound (B * B) (K * K) hBB.1 hBB.2 w)
    rw [← Matrix.mulVec_mulVec, ← hsym, hBw] at h2
    refine le_trans (le_of_eq ?_) h2
    exact Finset.sum_congr rfl fun x _ => sq _
  have h3 := h w
  rw [secr_quad, hBw] at h3
  rw [secr_quad, ← hw, dotProduct_comm]
  refine le_trans ?_ h3
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- A matrix `C` with `B C` close to `1` keeps half of the lower bound of `B⁻¹`. -/
theorem secr_cov_lower (hB : B.IsHermitian) (h : Coercive B c) (hc : 0 < c) (hK : 0 < K) (hn : SecrNorm B K)
    (hG : 0 ≤ G) (he : 0 ≤ e) (hi : SecrNorm B⁻¹ G) (hC : SecrNorm (B * C - 1) e) (hsmall : G * e ≤ c / (2 * K ^ 2)) :
    Coercive C (c / (2 * K ^ 2)) := by
  have h1 : C - B⁻¹ = B⁻¹ * (B * C - 1) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (secr_unit h hc), Matrix.one_mul, Matrix.mul_one]
  have h2 : SecrNorm (C - B⁻¹) (G * e) := by rw [h1]; exact secr_norm_mul hG he hi hC
  have h4 : Coercive C (c / K ^ 2 - G * e) :=
    (secr_inv_coercive hB h hc hK hn).perturb (fun x => h2.1 x) (fun y => h2.2 y)
  refine secr_coercive_mono h4 ?_
  have h3 : c / K ^ 2 = c / (2 * K ^ 2) + c / (2 * K ^ 2) := by field_simp; ring
  rw [h3]
  linarith

end Lower

/-- A distance on a finite set whose exponential sums are bounded by `S`. -/
structure SecrDist {A : Type*} [Fintype A] (d : A → A → ℝ) (S : ℝ → ℝ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  nonneg : ∀ x y, 0 ≤ d x y
  sum : ∀ l, 0 < l → ∀ x, ∑ y, Real.exp (-l * d x y) ≤ S l

section Window

variable {A : Type*} [Fintype A] {d : A → A → ℝ} {S : ℝ → ℝ}

/-- The ball of radius `r`. -/
noncomputable def secrBall (d : A → A → ℝ) (r : ℝ) (x : A) : Finset A := Finset.univ.filter fun y => d x y ≤ r

/-- The symmetrized window inverse with windows of radius `r`. -/
noncomputable def secrCov (d : A → A → ℝ) (B : Matrix A A ℝ) (r : ℝ) : Matrix A A ℝ :=
  (1 / 2 : ℝ) • (principalWindowInvMat B (secrBall d r) + (principalWindowInvMat B (secrBall d r))ᵀ)

theorem secr_cov_symm (B : Matrix A A ℝ) (r : ℝ) : (secrCov d B r).IsHermitian := by
  ext x y
  simp only [secrCov, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    star_trivial]
  rw [add_comm]

/-- Exponential moment, residual and inverse for a window of radius `r`. -/
theorem secr_window (hd : SecrDist d S) {B : Matrix A A ℝ} (hB : B.IsHermitian) {c K μ r : ℝ} (hc : 0 < c)
    (hK0 : 0 < K) (hμ : 0 < μ) (hlo : Coercive B c) (hK : ∀ y, ∑ z, |B y z| * Real.exp (μ * d y z) ≤ K)
    (hr : 0 ≤ r) (hS : 0 ≤ S (secRate c K μ / 2)) :
    let G := 2 / c * S (secRate c K μ / 2)
    (∀ y, ∑ z, |secrCov d B r y z| * Real.exp (secRate c K μ / 2 * d y z) ≤ G) ∧ SecrNorm B⁻¹ G ∧
      SecrNorm (B * secrCov d B r - 1) ((1 + K * G) * (G * K * Real.exp (-(secRate c K μ / 2) * r))) := by
  intro G
  have hρ := secw_rate_pos hc hK0 hμ
  set ρ := secRate c K μ with hρdef
  have hG : 0 ≤ G := by positivity
  have hlo' : ∀ v : A → ℝ, c * ∑ x, v x ^ 2 ≤ dotProduct v (B *ᵥ v) := fun v => by
    rw [← secr_quad]; exact hlo v
  have hBK : SecrNorm B K := secr_norm_of_weight hB
    (fun x y => Real.one_le_exp (mul_nonneg hμ.le (hd.nonneg x y))) hK
  have hBinv : SecrNorm B⁻¹ G := by
    have h1 : ∀ x y, |B⁻¹ x y| ≤ 2 / c * Real.exp (-(ρ / 2) * d x y) := fun x y => by
      have h2 := combes_thomas_resolvent_decay B hB c hc hlo' d hd.self hd.symm hd.tri ρ hρ.le
        (secw_schur d B hc hK0 hK) 0 le_rfl x y
      simp only [zero_smul, add_zero] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      nlinarith [mul_nonneg hρ.le (hd.nonneg x y)]
    refine secr_norm_of_symm hB.inv fun x => (Finset.sum_le_sum fun y _ => h1 x y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hd.sum _ (by positivity) x) (by positivity)
  have hw := sec_window d hd.self hd.symm hd.tri hd.nonneg B hB hc hK0 hμ hlo' hK
    (fun x => hd.sum _ (half_pos hρ) x) hr (le_refl (0 : ℝ))
  simp only [zero_smul, add_zero] at hw
  set P := principalWindowInvMat B (secrBall d r) with hP
  obtain ⟨hdec, hrow, hcol⟩ : (∀ y x, |P y x| ≤ 2 / c * Real.exp (-ρ * d y x)) ∧
      (∀ y, ∑ x, |(B * P - 1) y x| ≤ 2 / c * K * (S (ρ / 2) * Real.exp (-(ρ / 2) * r))) ∧
      ∀ x, ∑ y, |(B * P - 1) y x| ≤ 2 / c * K * (S (ρ / 2) * Real.exp (-(ρ / 2) * r)) := hw
  have he : 2 / c * K * (S (ρ / 2) * Real.exp (-(ρ / 2) * r)) = G * K * Real.exp (-(ρ / 2) * r) := by ring
  rw [he] at hrow hcol
  set e := G * K * Real.exp (-(ρ / 2) * r) with hedef
  have he0 : 0 ≤ e := by positivity
  have hE : SecrNorm (B * P - 1) e := ⟨hrow, hcol⟩
  refine ⟨fun y => ?_, hBinv, ?_⟩
  · have h1 : ∀ z, |secrCov d B r y z| ≤ 2 / c * Real.exp (-ρ * d y z) := fun z => by
      have h2 := abs_le.mp (hdec y z)
      have h3 := abs_le.mp (hdec z y)
      rw [hd.symm z y] at h3
      simp only [secrCov, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    calc ∑ z, |secrCov d B r y z| * Real.exp (ρ / 2 * d y z)
        ≤ ∑ z, 2 / c * Real.exp (-(ρ / 2) * d y z) := Finset.sum_le_sum fun z _ => by
          refine (mul_le_mul_of_nonneg_right (h1 z) (Real.exp_pos _).le).trans_eq ?_
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ G := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hd.sum _ (by positivity) y) (by positivity)
  · have hu := secr_unit hlo hc
    have hBT : Bᵀ = B := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB
    have hPE : P = B⁻¹ * (1 + (B * P - 1)) := by
      rw [add_sub_cancel, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    have hPT : B * Pᵀ - 1 = B * (B * P - 1)ᵀ * B⁻¹ := by
      conv_lhs => rw [hPE]
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hBT, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_nonsing_inv _ hu, ← Matrix.mul_assoc,
        add_sub_cancel_left]
    have hval : B * secrCov d B r - 1 = (1 / 2 : ℝ) • ((B * P - 1) + B * (B * P - 1)ᵀ * B⁻¹) := by
      rw [← hPT, secrCov, Matrix.mul_smul, Matrix.mul_add]
      ext x y
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [hval]
    refine secr_norm_mono (secr_norm_smul (by norm_num) (secr_norm_add hE
      (secr_norm_mul (mul_nonneg hK0.le he0) hG (secr_norm_mul hK0.le he0 hBK (secr_norm_transpose hE)) hBinv))) ?_
    have : 0 ≤ K * G * e := by positivity
    linarith

end Window

end PCMMassGap
