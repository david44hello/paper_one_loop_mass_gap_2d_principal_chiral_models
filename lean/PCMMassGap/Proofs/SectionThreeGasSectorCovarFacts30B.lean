-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorCovarNorm30B
import Mathlib

/-!
# Sector identity: facts about window covariances, uniformly in the space

`v1.tex` lines 1017-1042. `secr_facts`: for large radii the symmetrized window inverse `C` of `B` is positive, it is
an approximate inverse of every matrix close to `B`, and the window inverses of `C + u` are approximate inverses
for all `u > 0`. The thresholds depend only on the lower bound, the exponential moment, the rate, and the
exponential sums of the space.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Exponentials beat constants. -/
theorem secr_exp_small {X l e : ℝ} (hX : 0 ≤ X) (hl : 0 < l) (he : 0 < e) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ ∀ r, r₀ ≤ r → X * Real.exp (-l * r) ≤ e := by
  refine ⟨X / (e * l), by positivity, fun r hr => ?_⟩
  have h1 : X ≤ e * (l * r) := by
    rw [div_le_iff₀ (by positivity)] at hr
    linarith
  have h2 : l * r ≤ Real.exp (l * r) := by linarith [Real.add_one_le_exp (l * r)]
  have h3 : X ≤ e * Real.exp (l * r) := h1.trans (mul_le_mul_of_nonneg_left h2 he.le)
  calc X * Real.exp (-l * r) ≤ e * Real.exp (l * r) * Real.exp (-l * r) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = e := by rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- What is used about the window covariance `C` of `B` and a matrix `A'` close to `B`: `C` is positive, `A' C` is
close to `1`, and the ratio letters are far below the lower bound of `C⁻¹`. -/
structure SecrFacts {A : Type*} [Fintype A] [DecidableEq A] (C A' : Matrix A A ℝ) : Prop where
  pos : C.PosDef
  ratio : ∃ ρ a κ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ a ∧ 0 ≤ κ ∧ SecrNorm (A' * C - 1) ρ ∧ SecrNorm A' a ∧
    1 / 2 * (ρ * a / (1 - ρ)) ≤ κ ∧ Coercive (C⁻¹ : Matrix A A ℝ) (4 * κ)

/-- **Uniform facts.** -/
theorem secr_facts {c K μ : ℝ} (hc : 0 < c) (hK0 : 0 < K) (hμ : 0 < μ) {S : ℝ → ℝ} (hS : ∀ l, 0 < l → 0 < S l) :
    ∃ r₀ η : ℝ, 0 ≤ r₀ ∧ 0 < η ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (d : A → A → ℝ), SecrDist d S →
      ∀ B A' : Matrix A A ℝ, B.IsHermitian → Coercive B c → (∀ y, ∑ z, |B y z| * Real.exp (μ * d y z) ≤ K) →
      SecrNorm (A' - B) η → ∀ r, r₀ ≤ r → SecrFacts (secrCov d B r) A' ∧
        ∀ r', r₀ ≤ r' → ∀ u : ℝ, 0 < u → IsUnit ((secrCov d B r + u • (1 : Matrix A A ℝ)) *
          principalWindowInvMat (secrCov d B r + u • (1 : Matrix A A ℝ)) (secrBall d r')).det := by
  have hρ := secw_rate_pos hc hK0 hμ
  set l := secRate c K μ / 2 with hl
  have hl0 : 0 < l := half_pos hρ
  set G := 2 / c * S l with hG
  have hG0 : 0 < G := mul_pos (by positivity) (hS l hl0)
  set c₂ := c / (2 * K ^ 2) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set θ := min (1 / 2 : ℝ) (min (c₂ / G) (c₂ / (4 * G ^ 2 * (K + 1)))) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ2 : G * θ ≤ c₂ := by
    have h1 : θ ≤ c₂ / G := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hG0] at h1
    linarith
  have hθ3 : 4 * (θ * (K + 1)) ≤ c₂ / G ^ 2 := by
    have h1 : θ ≤ c₂ / (4 * G ^ 2 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hρ₂ := secw_rate_pos hc₂0 hG0 hl0
  set l₂ := secRate c₂ G l / 2 with hl₂
  have hl₂0 : 0 < l₂ := half_pos hρ₂
  have hS₂ := hS l₂ hl₂0
  obtain ⟨r₁, hr₁, h1⟩ := secr_exp_small (X := (1 + K * G) * (G * K)) (by positivity) hl0 (half_pos hθ0)
  obtain ⟨r₂, hr₂, h2⟩ := secr_exp_small (X := 2 / c₂ * G * S l₂) (by positivity) hl₂0 (e := 1 / 2) (by norm_num)
  refine ⟨max r₁ r₂, min 1 (θ / (2 * G)), le_max_of_le_left hr₁, lt_min one_pos (by positivity), ?_⟩
  intro A _ inst d hd B A' hB hlo hK hA' r hr
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans hr
  obtain ⟨hmom, hBi, hres⟩ := secr_window hd hB hc hK0 hμ hlo hK (hr₁.trans hr1) (hS l hl0).le
  set C := secrCov d B r with hC
  have hCs : C.IsHermitian := secr_cov_symm B r
  have hCG : SecrNorm C G := secr_norm_of_weight hCs
    (fun x y => Real.one_le_exp (mul_nonneg hl0.le (hd.nonneg x y))) hmom
  have hBK : SecrNorm B K := secr_norm_of_weight hB
    (fun x y => Real.one_le_exp (mul_nonneg hμ.le (hd.nonneg x y))) hK
  have hres' : SecrNorm (B * C - 1) (θ / 2) := by
    refine secr_norm_mono hres (le_trans (le_of_eq ?_) (h1 r hr1))
    change (1 + K * G) * (G * K * Real.exp (-l * r)) = _
    ring
  have hlow : Coercive C c₂ := by
    refine secr_cov_lower hB hlo hc hK0 hBK hG0.le (half_pos hθ0).le hBi hres' ?_
    have := mul_le_mul_of_nonneg_left (half_le_self hθ0.le) hG0.le
    exact this.trans hθ2
  refine ⟨⟨secr_posDef hCs hlow hc₂0, θ, K + 1, θ * (K + 1), hθ0.le, by linarith, by positivity, by positivity,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h3 : A' * C - 1 = (A' - B) * C + (B * C - 1) := by rw [Matrix.sub_mul]; abel
    rw [h3]
    refine secr_norm_mono (secr_norm_add (secr_norm_mul (by positivity) hG0.le hA' hCG) hres') ?_
    have h4 : min 1 (θ / (2 * G)) * G ≤ θ / (2 * G) * G := mul_le_mul_of_nonneg_right (min_le_right _ _) hG0.le
    have h5 : θ / (2 * G) * G = θ / 2 := by field_simp
    linarith
  · have h3 : A' = (A' - B) + B := by abel
    rw [h3]
    refine secr_norm_mono (secr_norm_add hA' hBK) ?_
    linarith [min_le_left (1 : ℝ) (θ / (2 * G))]
  · have h3 : θ * (K + 1) / (1 - θ) ≤ 2 * (θ * (K + 1)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_pos hθ0 (by linarith : 0 < K + 1)]
    linarith
  · exact secr_coercive_mono (secr_inv_coercive hCs hlow hc₂0 hG0 hCG) hθ3
  · intro r' hr' u hu
    have hr2 : r₂ ≤ r' := (le_max_right _ _).trans hr'
    have hlo' : ∀ v : A → ℝ, c₂ * ∑ x, v x ^ 2 ≤ dotProduct v (C *ᵥ v) := fun v => by
      rw [← secr_quad]; exact hlow v
    have hw := (sec_window d hd.self hd.symm hd.tri hd.nonneg C hCs hc₂0 hG0 hl0 hlo' hmom
      (fun x => hd.sum _ hl₂0 x) (hr₂.trans hr2) hu.le).2.1
    have h3 : 2 / (c₂ + u) * G * (S l₂ * Real.exp (-(secRate c₂ G l / 2) * r')) ≤ 1 / 2 := by
      refine le_trans ?_ (h2 r' hr2)
      have h4 : 2 / (c₂ + u) ≤ 2 / c₂ := div_le_div_of_nonneg_left (by norm_num) hc₂0 (by linarith)
      have h5 : 0 ≤ G * (S l₂ * Real.exp (-l₂ * r')) := by positivity
      calc _ = 2 / (c₂ + u) * (G * (S l₂ * Real.exp (-l₂ * r'))) := by rw [mul_assoc]
        _ ≤ 2 / c₂ * (G * (S l₂ * Real.exp (-l₂ * r'))) := mul_le_mul_of_nonneg_right h4 h5
        _ = _ := by ring
    have h6 := secw_unit _ (by norm_num : (1 / 2 : ℝ) < 1) fun x => (hw x).trans h3
    rwa [add_sub_cancel] at h6

end PCMMassGap
