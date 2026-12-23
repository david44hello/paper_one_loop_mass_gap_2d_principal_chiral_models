-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
import Mathlib

/-!
# Sector identity: window inverses of a matrix with exponential decay

`v1.tex` lines 1017-1042, `[SharpO4, (5.18)]`. A positive matrix `A` with exponential moment `K` at the rate `μ` has
a window inverse with exponential decay. The residual `A Π - 1` vanishes inside the window and is exponentially
small in its radius.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Decay rate of the resolvent of a matrix with lower bound `c` and exponential moment `K` at the rate `μ`. -/
noncomputable def secRate (c K μ : ℝ) : ℝ := μ * min 1 (c / (2 * K))

/-- The rate of the resolvent is positive. -/
theorem secw_rate_pos {c K μ : ℝ} (hc : 0 < c) (hK0 : 0 < K) (hμ : 0 < μ) : 0 < secRate c K μ :=
  mul_pos hμ (lt_min one_pos (by positivity))

/-- The rate of the resolvent is at most the rate of the matrix. -/
theorem secw_rate_le {c K μ : ℝ} (hμ : 0 < μ) : secRate c K μ ≤ μ :=
  (mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.le).trans (mul_one μ).le

/-- Convexity of the exponential: `exp (θ s) - 1 ≤ θ exp s` for `0 ≤ θ ≤ 1`. -/
theorem secw_exp_convex {θ s : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) : Real.exp (θ * s) - 1 ≤ θ * Real.exp s := by
  have h := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ (0 : ℝ)) hθ (sub_nonneg.mpr hθ1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  linarith

/-- The weighted row sums that the decay of the resolvent needs. -/
theorem secw_schur {A : Type*} [Fintype A] (d : A → A → ℝ) (B : Matrix A A ℝ) {c K μ : ℝ} (hc : 0 < c)
    (hK0 : 0 < K) (hK : ∀ y, ∑ z, |B y z| * Real.exp (μ * d y z) ≤ K) (y : A) :
    ∑ z, |B y z| * (Real.exp (secRate c K μ * d y z) - 1) ≤ c / 2 := by
  have hθ : 0 ≤ min 1 (c / (2 * K)) := (lt_min one_pos (by positivity)).le
  calc ∑ z, |B y z| * (Real.exp (secRate c K μ * d y z) - 1)
      ≤ ∑ z, min 1 (c / (2 * K)) * (|B y z| * Real.exp (μ * d y z)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h := secw_exp_convex (s := μ * d y z) hθ (min_le_left 1 (c / (2 * K)))
        have he : secRate c K μ * d y z = min 1 (c / (2 * K)) * (μ * d y z) := by unfold secRate; ring
        rw [he]
        exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
    _ = min 1 (c / (2 * K)) * ∑ z, |B y z| * Real.exp (μ * d y z) := (Finset.mul_sum _ _ _).symm
    _ ≤ c / (2 * K) * K := mul_le_mul (min_le_right _ _) (hK y)
        (Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (by positivity)
    _ = c / 2 := by field_simp

/-- A principal submatrix keeps the lower bound. -/
theorem secw_sub_lower {A : Type*} [Fintype A] (B : Matrix A A ℝ) {c : ℝ}
    (hlo : ∀ v : A → ℝ, c * ∑ x, v x ^ 2 ≤ dotProduct v (B *ᵥ v)) (W : Finset A) (w : {z // z ∈ W} → ℝ) :
    c * ∑ a, w a ^ 2 ≤ dotProduct w ((Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1) *ᵥ w) := by
  let wE : A → ℝ := fun z => if hz : z ∈ W then w ⟨z, hz⟩ else 0
  have hin : ∀ a : {z // z ∈ W}, wE a.1 = w a := fun a => by simp [wE, a.2]
  have hout : ∀ z, z ∉ W → wE z = 0 := fun z hz => by simp [wE, hz]
  have hred : ∀ f : A → ℝ, (∀ z, z ∉ W → f z = 0) → ∑ z, f z = ∑ a : {z // z ∈ W}, f a.1 := fun f hf => by
    rw [Finset.sum_coe_sort W f, ← Finset.sum_subset (Finset.subset_univ W)]
    exact fun z _ hz => hf z hz
  have h := hlo wE
  have h1 : ∑ x, wE x ^ 2 = ∑ a, w a ^ 2 := by
    rw [hred (fun z => wE z ^ 2) fun z hz => by simp [hout z hz]]
    exact Finset.sum_congr rfl fun a _ => by rw [hin]
  have h2 : dotProduct wE (B *ᵥ wE) =
      dotProduct w ((Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    rw [hred (fun z => wE z * ∑ z', B z z' * wE z') fun z hz => by simp [hout z hz]]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hin, hred (fun z' => B a.1 z' * wE z') fun z hz => by simp [hout z hz]]
    exact congrArg _ (Finset.sum_congr rfl fun b _ => by rw [hin])
  rwa [h1, h2] at h

/-- Exponential decay of a window inverse. -/
theorem secw_window_decay {A : Type*} [Fintype A] (d : A → A → ℝ) (d_self : ∀ x, d x x = 0)
    (d_symm : ∀ x y, d x y = d y x) (d_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (B : Matrix A A ℝ) (hB : B.IsHermitian) {c K μ u : ℝ} (hc : 0 < c) (hK0 : 0 < K) (hμ : 0 < μ)
    (hlo : ∀ v : A → ℝ, c * ∑ x, v x ^ 2 ≤ dotProduct v (B *ᵥ v))
    (hK : ∀ y, ∑ z, |B y z| * Real.exp (μ * d y z) ≤ K) (hu : 0 ≤ u) (Win : A → Finset A) (y x : A) :
    |principalWindowInvMat (B + u • (1 : Matrix A A ℝ)) Win y x| ≤
      2 / (c + u) * Real.exp (-secRate c K μ * d y x) := by
  have hρ := secw_rate_pos hc hK0 hμ
  have hnn : 0 ≤ 2 / (c + u) * Real.exp (-secRate c K μ * d y x) := by positivity
  by_cases hy : y ∈ Win x
  swap
  · simpa [principalWindowInvMat, hy] using hnn
  by_cases hx : x ∈ Win x
  swap
  · simpa [principalWindowInvMat, hx] using hnn
  let BW : Matrix {z // z ∈ Win x} {z // z ∈ Win x} ℝ := Matrix.of fun a b => B a.1 b.1
  have hshift : (Matrix.of fun a b : {z // z ∈ Win x} => (B + u • (1 : Matrix A A ℝ)) a.1 b.1) =
      BW + u • (1 : Matrix {z // z ∈ Win x} {z // z ∈ Win x} ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [BW]
    · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [BW, hab, hab']
  have hval : principalWindowInvMat (B + u • (1 : Matrix A A ℝ)) Win y x =
      (BW + u • (1 : Matrix {z // z ∈ Win x} {z // z ∈ Win x} ℝ))⁻¹ ⟨y, hy⟩ ⟨x, hx⟩ := by
    rw [← hshift]
    simp [principalWindowInvMat, hy, hx]
  have hBW : BW.IsHermitian := by
    ext a b
    simpa [BW] using hB.apply a.1 b.1
  rw [hval]
  refine combes_thomas_resolvent_decay BW hBW c hc (secw_sub_lower B hlo (Win x)) (fun a b => d a.1 b.1)
    (fun a => d_self _) (fun a b => d_symm _ _) (fun a b e => d_tri _ _ _) (secRate c K μ) hρ.le ?_ u hu _ _
  intro a
  refine le_trans ?_ (secw_schur d B hc hK0 hK a.1)
  change ∑ b : {z // z ∈ Win x}, |B a.1 b.1| * (Real.exp (secRate c K μ * d a.1 b.1) - 1) ≤ _
  rw [Finset.sum_coe_sort (Win x) fun z => |B a.1 z| * (Real.exp (secRate c K μ * d a.1 z) - 1)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => ?_
  have hdz : 0 ≤ d a.1 z := by
    have h1 := d_tri a.1 z a.1
    rw [d_self, d_symm z a.1] at h1
    linarith
  exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hρ.le hdz)))

/-- One entry of the residual of the window inverses. -/
theorem secw_residual_entry {A : Type*} [Fintype A] (d : A → A → ℝ) (d_self : ∀ x, d x x = 0)
    (d_symm : ∀ x y, d x y = d y x) (d_tri : ∀ x y z, d x z ≤ d x y + d y z) (d_nonneg : ∀ x y, 0 ≤ d x y)
    (B : Matrix A A ℝ) (hB : B.IsHermitian) {c K μ r u : ℝ} (hc : 0 < c) (hK0 : 0 < K) (hμ : 0 < μ)
    (hlo : ∀ v : A → ℝ, c * ∑ x, v x ^ 2 ≤ dotProduct v (B *ᵥ v))
    (hK : ∀ y, ∑ z, |B y z| * Real.exp (μ * d y z) ≤ K) (hr : 0 ≤ r) (hu : 0 ≤ u) (y x : A) :
    |((B + u • (1 : Matrix A A ℝ)) * principalWindowInvMat (B + u • (1 : Matrix A A ℝ))
        (fun x => Finset.univ.filter fun y => d x y ≤ r) - 1) y x| ≤
      2 / (c + u) * K * (Real.exp (-(secRate c K μ / 2) * r) * Real.exp (-(secRate c K μ / 2) * d y x)) := by
  have hρ := secw_rate_pos hc hK0 hμ
  set Win : A → Finset A := fun x => Finset.univ.filter fun y => d x y ≤ r with hWin
  set P := principalWindowInvMat (B + u • (1 : Matrix A A ℝ)) Win with hP
  have hcu : 0 < c + u := by linarith
  by_cases hmem : y ∈ Win x
  · have hBu : (B + u • (1 : Matrix A A ℝ)).IsHermitian := by
      ext a b
      have h : B b a = B a b := by simpa using hB.apply a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [h, hab, Ne.symm hab]
    have hlou : ∀ v : A → ℝ, c * ∑ z, v z ^ 2 ≤ dotProduct v ((B + u • (1 : Matrix A A ℝ)) *ᵥ v) := by
      intro v
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h0 : 0 ≤ dotProduct v v := Finset.sum_nonneg fun z _ => mul_self_nonneg _
      nlinarith [hlo v]
    have hx : x ∈ Win x := by simp [hWin, d_self, hr]
    rw [hP, principal_window_inv_residual_vanishes _ hBu c hc hlou Win x y hx hmem, abs_zero]
    positivity
  · have hd : r < d y x := by
      simp only [hWin, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hmem
      rwa [d_symm] at hmem
    have hne : y ≠ x := fun h => by rw [h, d_self] at hd; linarith
    have hP0 : P y x = 0 := by simp [hP, principalWindowInvMat, hmem]
    have hval : ((B + u • (1 : Matrix A A ℝ)) * P - 1) y x = ∑ z, B y z * P z x := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hP0, hne, Matrix.mul_apply]
    rw [hval]
    calc |∑ z, B y z * P z x| ≤ ∑ z, |B y z| * |P z x| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by rw [abs_mul])
      _ ≤ ∑ z, 2 / (c + u) * Real.exp (-secRate c K μ * d y x) * (|B y z| * Real.exp (μ * d y z)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h1 : |P z x| ≤ 2 / (c + u) * Real.exp (-secRate c K μ * d z x) :=
            secw_window_decay d d_self d_symm d_tri B hB hc hK0 hμ hlo hK hu Win z x
          have h2 : Real.exp (-secRate c K μ * d z x) ≤
              Real.exp (-secRate c K μ * d y x) * Real.exp (μ * d y z) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h3 := mul_le_mul_of_nonneg_left (d_tri y z x) hρ.le
            have h4 := mul_le_mul_of_nonneg_right (secw_rate_le (c := c) (K := K) hμ) (d_nonneg y z)
            linarith
          calc |B y z| * |P z x| ≤ |B y z| * (2 / (c + u) *
                (Real.exp (-secRate c K μ * d y x) * Real.exp (μ * d y z))) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (abs_nonneg _)
            _ = _ := by ring
      _ = 2 / (c + u) * Real.exp (-secRate c K μ * d y x) * ∑ z, |B y z| * Real.exp (μ * d y z) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 / (c + u) * Real.exp (-secRate c K μ * d y x) * K :=
          mul_le_mul_of_nonneg_left (hK y) (by positivity)
      _ ≤ 2 / (c + u) * (Real.exp (-(secRate c K μ / 2) * r) * Real.exp (-(secRate c K μ / 2) * d y x)) * K := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hK0.le
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left hd.le hρ.le
          linarith
      _ = _ := by ring

/-- **Window inverses.** -/
theorem sec_window {A : Type*} [Fintype A] (d : A → A → ℝ) (d_self : ∀ x, d x x = 0)
    (d_symm : ∀ x y, d x y = d y x) (d_tri : ∀ x y z, d x z ≤ d x y + d y z) (d_nonneg : ∀ x y, 0 ≤ d x y)
    (B : Matrix A A ℝ) (hB : B.IsHermitian) {c K μ S r u : ℝ} (hc : 0 < c) (hK0 : 0 < K) (hμ : 0 < μ)
    (hlo : ∀ v : A → ℝ, c * ∑ x, v x ^ 2 ≤ dotProduct v (B *ᵥ v))
    (hK : ∀ y, ∑ z, |B y z| * Real.exp (μ * d y z) ≤ K)
    (hS : ∀ x, ∑ y, Real.exp (-(secRate c K μ / 2) * d x y) ≤ S) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    let P := principalWindowInvMat (B + u • (1 : Matrix A A ℝ)) fun x => Finset.univ.filter fun y => d x y ≤ r
    (∀ y x, |P y x| ≤ 2 / (c + u) * Real.exp (-secRate c K μ * d y x)) ∧
    (∀ y, ∑ x, |((B + u • (1 : Matrix A A ℝ)) * P - 1) y x| ≤
      2 / (c + u) * K * (S * Real.exp (-(secRate c K μ / 2) * r))) ∧
    ∀ x, ∑ y, |((B + u • (1 : Matrix A A ℝ)) * P - 1) y x| ≤
      2 / (c + u) * K * (S * Real.exp (-(secRate c K μ / 2) * r)) := by
  intro P
  have hentry : ∀ y x, |((B + u • (1 : Matrix A A ℝ)) * P - 1) y x| ≤ 2 / (c + u) * K *
      (Real.exp (-(secRate c K μ / 2) * r) * Real.exp (-(secRate c K μ / 2) * d y x)) :=
    secw_residual_entry d d_self d_symm d_tri d_nonneg B hB hc hK0 hμ hlo hK hr hu
  have hcu : 0 < c + u := by linarith
  have hsum : ∀ g : A → ℝ, ∑ x, g x ≤ S →
      ∑ x, 2 / (c + u) * K * (Real.exp (-(secRate c K μ / 2) * r) * g x) ≤
        2 / (c + u) * K * (S * Real.exp (-(secRate c K μ / 2) * r)) := fun g hg => by
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_comm S]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le) (by positivity)
  refine ⟨secw_window_decay d d_self d_symm d_tri B hB hc hK0 hμ hlo hK hu _, fun y => ?_, fun x => ?_⟩
  · exact (Finset.sum_le_sum fun x _ => hentry y x).trans (hsum _ (hS y))
  · refine (Finset.sum_le_sum fun y _ => hentry y x).trans (hsum _ ?_)
    simpa only [d_symm x] using hS x

end PCMMassGap
