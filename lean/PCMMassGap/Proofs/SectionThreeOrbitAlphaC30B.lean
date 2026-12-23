-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaCHaar30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaCAct30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaCList30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the action through order two

In the chart `q = exp(g X)` the action, the lists and the Haar density have no odd orders below `g³`. The order `g²` is `alpAct`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- The norm of a scaled field. -/
lemma alc_scale {S : Type*} [Fintype S] {d : ℕ} {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) {Z : S → Fin d → ℝ}
    (h : ∀ x a, |g * Z x a| ≤ r) :
    g * ‖Z‖ ≤ r ∧ ‖(fun x a => g * Z x a : S → Fin d → ℝ)‖ ≤ g * ‖Z‖ := by
  constructor
  · rw [mul_comm, ← le_div_iff₀ hg]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [le_div_iff₀ hg, Real.norm_eq_abs, mul_comm]
    have h1 := h x a
    rwa [abs_mul, abs_of_pos hg] at h1
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (Z x) a).trans (norm_le_pi_norm Z x)) hg.le

/-- The norm of a field against its sums. -/
lemma alc_norm_sums {S : Type*} [Fintype S] {d : ℕ} (Z : S → Fin d → ℝ) :
    ‖Z‖ ≤ ∑ x, ∑ a, |Z x a| ∧ ‖Z‖ ^ 2 ≤ ∑ x, ∑ a, Z x a ^ 2 := by
  have h1 : ∀ (F : S → Fin d → ℝ), (∀ x a, 0 ≤ F x a) → ∀ x a, F x a ≤ ∑ x, ∑ a, F x a := fun F hF x a =>
    (Finset.single_le_sum (f := fun a => F x a) (fun a _ => hF x a) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun x => ∑ a, F x a) (fun x _ => Finset.sum_nonneg fun a _ => hF x a)
        (Finset.mem_univ x))
  constructor
  · have h0 : 0 ≤ ∑ x, ∑ a, |Z x a| := by positivity
    exact (pi_norm_le_iff_of_nonneg h0).mpr fun x => (pi_norm_le_iff_of_nonneg h0).mpr fun a =>
      h1 (fun x a => |Z x a|) (fun _ _ => abs_nonneg _) x a
  · have h0 : 0 ≤ ∑ x, ∑ a, Z x a ^ 2 := by positivity
    have h2 : ‖Z‖ ≤ Real.sqrt (∑ x, ∑ a, Z x a ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun x =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
          Real.abs_le_sqrt (h1 (fun x a => Z x a ^ 2) (fun _ _ => sq_nonneg _) x a)
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (Real.sq_sqrt h0)

/-- Numbers in the bound for small fields. -/
lemma alc_fin1 {g y w q t r₀ ε C₁ C₂ C₃ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hy : 0 ≤ y) (hw : 0 ≤ w) (hwq : w ^ 2 ≤ q)
    (ht : 0 ≤ t) (htR : t ≤ g * y + g * w) (hr : 0 ≤ r₀) (hr1 : r₀ ≤ 1) (hrε : r₀ ≤ ε / (8 * (2 * C₁ + C₂) + 1))
    (hR2 : g * y + g * w ≤ 2 * r₀) (hR1 : g * y + g * w ≤ 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    (g ^ 2)⁻¹ * (C₁ * (g * y + g * w) ^ 5) + (g ^ 2)⁻¹ * (C₁ * (g * y + g * w) ^ 4) +
        C₂ * ((g ^ 2)⁻¹ * t ^ 4 + 1 + g ^ 2) + C₃ ≤
      ε * q + ((C₁ + 3 * C₂ + C₃) * (1 + y) ^ 6 + ε * y ^ 2 + 2 * C₂ + C₃) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * C₁ + C₂ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [← hK] at hrε
  have hb : 0 < (g ^ 2)⁻¹ := by positivity
  have h1 : (g ^ 2)⁻¹ * (g * y + g * w) ^ 4 = (g * y + g * w) ^ 2 * (y + w) ^ 2 := by
    rw [← mul_add, mul_pow, mul_pow]; field_simp
  have hR0 : 0 ≤ g * y + g * w := by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = g * y + g * w := ⟨_, rfl⟩
  rw [← hR] at h1 hR0 hR1 hR2 htR ⊢
  have h2 : R ^ 2 ≤ (2 * r₀) ^ 2 := pow_le_pow_left₀ hR0 hR2 2
  have h3 : (y + w) ^ 2 ≤ 2 * (y ^ 2 + q) := by nlinarith only [sq_nonneg (y - w), hwq]
  have hq0 : 0 ≤ q := (sq_nonneg w).trans hwq
  have h4 : r₀ * (8 * K + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp hrε
  have h5 : r₀ ^ 2 ≤ r₀ := by rw [sq]; exact mul_le_of_le_one_left hr hr1
  have h6 : K * (8 * r₀ ^ 2) ≤ ε := by
    have h7 := mul_le_mul_of_nonneg_left h5 hK0
    linarith only [h7, h4, hr]
  have h7 : K * ((g ^ 2)⁻¹ * R ^ 4) ≤ ε * (y ^ 2 + q) := by
    rw [h1]
    calc K * (R ^ 2 * (y + w) ^ 2) ≤ K * ((2 * r₀) ^ 2 * (2 * (y ^ 2 + q))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (sq_nonneg _) (sq_nonneg _)) hK0
      _ = K * (8 * r₀ ^ 2) * (y ^ 2 + q) := by ring
      _ ≤ ε * (y ^ 2 + q) := mul_le_mul_of_nonneg_right h6 (by positivity)
  have h8 : (g ^ 2)⁻¹ * (C₁ * R ^ 5) ≤ C₁ * ((g ^ 2)⁻¹ * R ^ 4) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR0 hR1 (by norm_num)) hb.le) hC₁
  have h9 : C₂ * ((g ^ 2)⁻¹ * t ^ 4 + 1 + g ^ 2) ≤ C₂ * ((g ^ 2)⁻¹ * R ^ 4 + 1 + 1) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htR 4) hb.le)
      le_rfl) (pow_le_one₀ hg.le hg1)) hC₂
  have h10 : (g ^ 2)⁻¹ * (C₁ * R ^ 4) = C₁ * ((g ^ 2)⁻¹ * R ^ 4) := mul_left_comm _ _ _
  have h11 : 0 ≤ (C₁ + 3 * C₂ + C₃) * (1 + y) ^ 6 := by positivity
  rw [hK] at h7
  linarith only [h7, h8, h9, h10, h11]

/-- Numbers in the error of order three. -/
lemma alc_fin2 {g y w s t ε C₁ C₂ C₃ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hy : 0 ≤ y) (hw : 0 ≤ w) (hws : w ≤ s)
    (ht : 0 ≤ t) (htR : t ≤ g * y + g * w) (hε : 0 ≤ ε) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    (g ^ 2)⁻¹ * (C₁ * (g * y + g * w) ^ 5) + C₂ * ((g ^ 2)⁻¹ * t ^ 5 + t ^ 3 + g ^ 2 * t ^ 2) + C₃ * t ^ 3 ≤
      ((C₁ + 3 * C₂ + C₃) * (1 + y) ^ 6 + ε * y ^ 2 + 2 * C₂ + C₃) * (g ^ 3 * (1 + s) ^ 6) := by
  have hb : 0 < (g ^ 2)⁻¹ := by positivity
  have hR0 : 0 ≤ g * y + g * w := by positivity
  have hs : 0 ≤ s := hw.trans hws
  obtain ⟨U, hU⟩ : ∃ U, U = (1 + y) * (1 + s) := ⟨_, rfl⟩
  have hys : 0 ≤ y * s := mul_nonneg hy hs
  have hU1 : 1 ≤ U := by rw [hU]; nlinarith only [hys, hy, hs]
  have hRU : g * y + g * w ≤ g * U := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hg.le
    rw [hU]; nlinarith only [hys, hws]
  obtain ⟨R, hR⟩ : ∃ R, R = g * y + g * w := ⟨_, rfl⟩
  rw [← hR] at hR0 hRU htR ⊢
  have hRk : ∀ k, k ≤ 6 → R ^ k ≤ g ^ k * U ^ 6 := fun k hk => by
    refine (pow_le_pow_left₀ hR0 hRU k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU1 hk) (by positivity)
  have htk : ∀ k, t ^ k ≤ R ^ k := fun k => pow_le_pow_left₀ ht htR k
  have hU0 : 0 ≤ U ^ 6 := by positivity
  have m1 : (g ^ 2)⁻¹ * R ^ 5 ≤ g ^ 3 * U ^ 6 := by
    refine (mul_le_mul_of_nonneg_left (hRk 5 (by norm_num)) hb.le).trans (le_of_eq ?_)
    field_simp
  have m2 : t ^ 3 ≤ g ^ 3 * U ^ 6 := (htk 3).trans (hRk 3 (by norm_num))
  have m3 : g ^ 2 * t ^ 2 ≤ g ^ 3 * U ^ 6 := by
    refine (mul_le_mul_of_nonneg_left ((htk 2).trans (hRk 2 (by norm_num))) (sq_nonneg g)).trans ?_
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg.le hg1 (by norm_num)) hU0
  have m4 : (g ^ 2)⁻¹ * t ^ 5 ≤ g ^ 3 * U ^ 6 := (mul_le_mul_of_nonneg_left (htk 5) hb.le).trans m1
  have h7 : (g ^ 2)⁻¹ * (C₁ * R ^ 5) ≤ C₁ * (g ^ 3 * U ^ 6) := by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left m1 hC₁
  have h8 : C₂ * ((g ^ 2)⁻¹ * t ^ 5 + t ^ 3 + g ^ 2 * t ^ 2) ≤ C₂ * (3 * (g ^ 3 * U ^ 6)) :=
    mul_le_mul_of_nonneg_left (by linarith only [m2, m3, m4]) hC₂
  have h9 : C₃ * t ^ 3 ≤ C₃ * (g ^ 3 * U ^ 6) := mul_le_mul_of_nonneg_left m2 hC₃
  have h10 : 0 ≤ (ε * y ^ 2 + 2 * C₂ + C₃) * (g ^ 3 * (1 + s) ^ 6) := by positivity
  have h11 : ((C₁ + 3 * C₂ + C₃) * (1 + y) ^ 6 + ε * y ^ 2 + 2 * C₂ + C₃) * (g ^ 3 * (1 + s) ^ 6) =
      (C₁ + 3 * C₂ + C₃) * (g ^ 3 * U ^ 6) + (ε * y ^ 2 + 2 * C₂ + C₃) * (g ^ 3 * (1 + s) ^ 6) := by
    rw [hU, mul_pow]; ring
  rw [h11]
  linarith only [h7, h8, h9, h10]

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- The Haar density of a whole torus. -/
lemma alc_haar_sum (hT : IsLieFrame M T) (m : ℕ) [NeZero m] : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
    ∀ (g : ℝ) (X : TorusSite m → Fin M.dim → ℝ), ‖(fun x a => g * X x a : TorusSite m → Fin M.dim → ℝ)‖ ≤ r →
      |∑ x, logHaar M T (fun a => g * X x a) - g ^ 2 * (M.cG / 24 * ∑ x, ∑ a, X x a ^ 2)| ≤
          C * ‖(fun x a => g * X x a : TorusSite m → Fin M.dim → ℝ)‖ ^ 3 ∧
        |∑ x, logHaar M T (fun a => g * X x a)| ≤ C := by
  obtain ⟨C, r, hC, hr, h⟩ := alc_haar hT
  have hcG := M.cG_pos
  refine ⟨∑ _x : TorusSite m, (C + M.cG / 24 * M.dim), min r 1, by positivity, lt_min hr one_pos, fun g X hX => ?_⟩
  set ξ : TorusSite m → Fin M.dim → ℝ := fun x a => g * X x a
  have hξ1 : ‖ξ‖ ≤ 1 := hX.trans (min_le_right _ _)
  have h1 : ∀ x, |logHaar M T (ξ x) - M.cG / 24 * ∑ a, ξ x a ^ 2| ≤ C * ‖ξ‖ ^ 3 := fun x =>
    (h (ξ x) ((norm_le_pi_norm ξ x).trans (hX.trans (min_le_left _ _)))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ x) 3) hC)
  have h2 : g ^ 2 * (M.cG / 24 * ∑ x, ∑ a, X x a ^ 2) = ∑ x, M.cG / 24 * ∑ a, ξ x a ^ 2 := by
    simp only [ξ, mul_pow, ← Finset.mul_sum]; ring
  have hd : (0 : ℝ) ≤ M.cG / 24 * M.dim := by positivity
  constructor
  · rw [h2, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => (h1 x).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have h3 : |M.cG / 24 * ∑ a, ξ x a ^ 2| ≤ M.cG / 24 * M.dim := by
      rw [abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ a, ξ x a ^ 2 ≤ ∑ _a : Fin M.dim, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (((norm_le_pi_norm (ξ x) a).trans (norm_le_pi_norm ξ x)).trans hξ1)
        _ = M.dim := by simp
    have h4 : C * ‖ξ‖ ^ 3 ≤ C := mul_le_of_le_one_right hC (pow_le_one₀ (norm_nonneg _) hξ1)
    have h5 : logHaar M T (ξ x) = (logHaar M T (ξ x) - M.cG / 24 * ∑ a, ξ x a ^ 2) + M.cG / 24 * ∑ a, ξ x a ^ 2 := by ring
    change |logHaar M T (ξ x)| ≤ _
    rw [h5]
    exact (abs_add_le _ _).trans (add_le_add ((h1 x).trans h4) h3)

/-- **Expansion of the action.** `S` is what remains after the exponent of the fluctuation is taken out. It is a small part of
that exponent plus a constant, and it equals `g² alpAct` up to the order `g³`. -/
theorem alp_taylor (H : TorCtx M T L fam spec τ) (hσ : 0 < σ) (h : ℕ) (l : CanonLists M σ) (n : ℕ) [NeZero n]
    (Y : TorusSite n → Fin M.dim → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∀ g, 0 < g → g ≤ 1 → (∀ x a, |g * Y x a| ≤ r₀) →
      ∀ X : TorusSite (n * L) → Fin M.dim → ℝ, (∀ x a, |g * X x a| ≤ r₀) →
        let S : ℝ := (g ^ 2)⁻¹ * alpAction fam spec h n (cfgOf T fun x a => g * Y x a) (cfgOf T fun x a => g * X x a) +
          ∑ x, listsAt T l (g ^ 2)⁻¹ (fun _ => True) (anchoredCfg (cfgOf T fun x a => g * X x a) x) +
          ∑ x, logHaar M T (fun a => g * X x a) - alpGauss fam h n fun x a => X x a - alpPred fam h n Y x a
        |S| ≤ ε * ∑ x, ∑ a, X x a ^ 2 + C ∧
          |S - g ^ 2 * alpAct T fam h l n Y X| ≤ C * (g ^ 3 * (1 + ∑ x, ∑ a, |X x a|) ^ 6) := by
  have hT := H.frame
  obtain ⟨C₁, r₁, hC₁, hr₁, h₁⟩ := alc_action H h n
  obtain ⟨C₂, r₂, hC₂, hr₂, -, h₂⟩ := alc_lists hT hσ.le l (n * L)
  obtain ⟨C₃, r₃, hC₃, hr₃, h₃⟩ := alc_haar_sum hT (n * L)
  set y := ‖Y‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg _
  set K : ℝ := 2 * C₁ + C₂ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (r₁ / 2) (min r₂ (min r₃ (min (1 / 2) (ε / (8 * K + 1))))),
    (C₁ + 3 * C₂ + C₃) * (1 + y) ^ 6 + ε * y ^ 2 + 2 * C₂ + C₃,
    lt_min (by positivity) (lt_min hr₂ (lt_min hr₃ (lt_min (by norm_num) (by positivity)))), by positivity,
    fun g hg hg1 hY X hX => ?_⟩
  intro S
  set r₀ := min (r₁ / 2) (min r₂ (min r₃ (min (1 / 2) (ε / (8 * K + 1))))) with hr₀
  have hr₀pos : 0 < r₀ := lt_min (by positivity) (lt_min hr₂ (lt_min hr₃ (lt_min (by norm_num) (by positivity))))
  obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ : r₀ ≤ r₁ / 2 ∧ r₀ ≤ r₂ ∧ r₀ ≤ r₃ ∧ r₀ ≤ 1 / 2 ∧ r₀ ≤ ε / (8 * K + 1) := by
    have h0 := le_refl r₀
    conv_rhs at h0 => rw [hr₀]
    simp only [le_min_iff] at h0
    exact h0
  obtain ⟨y1, y2⟩ := alc_scale hg hr₀pos.le hY
  obtain ⟨x1, x2⟩ := alc_scale hg hr₀pos.le hX
  obtain ⟨s1, s2⟩ := alc_norm_sums X
  set s := ∑ x, ∑ a, |X x a|
  set q := ∑ x, ∑ a, X x a ^ 2
  set w := ‖X‖
  have hw0 : 0 ≤ w := norm_nonneg _
  set ξ : TorusSite (n * L) → Fin M.dim → ℝ := fun x a => g * X x a with hξ
  set t := ‖ξ‖
  have ht0 : 0 ≤ t := norm_nonneg _
  set R : ℝ := g * y + g * w with hR
  have hgy : 0 ≤ g * y := by positivity
  have hgw : 0 ≤ g * w := by positivity
  have hR0 : 0 ≤ R := by positivity
  have htR : t ≤ R := by linarith
  have hR2 : R ≤ 2 * r₀ := by linarith
  have hR1 : R ≤ 1 := by linarith
  have hg2 : 0 < g ^ 2 := by positivity
  have hb : 0 < (g ^ 2)⁻¹ := inv_pos.mpr hg2
  obtain ⟨a1, a2⟩ := h₁ g R hg hR0 (by linarith) Y X (y2.trans (by linarith)) (x2.trans (by linarith))
  obtain ⟨b1, b2⟩ := h₂ (g ^ 2)⁻¹ hb ξ (x2.trans (x1.trans q₂))
  obtain ⟨c1, c2⟩ := h₃ g X (x2.trans (x1.trans q₃))
  rw [inv_inv] at b1 b2
  -- the leading values of the lists
  have e1 : (g ^ 2)⁻¹ * ∑ x, alpQuart l.P4 (alpSee ξ x) + ∑ a, evalTorusQuadComp (n * L) l.I2 (fun x => ξ x a) =
      g ^ 2 * (∑ x, alpQuart l.P4 (alpSee X x) + ∑ a, evalTorusQuadComp (n * L) l.I2 fun x => X x a) := by
    simp only [hξ, alc_quart_smul, alc_comp_smul, ← Finset.mul_sum]
    field_simp
  rw [e1] at b2
  set Q := stepSchurDelta M fam n (h + 1) 0 (fun y => colMat T (Y y)) (fun x => colMat T (X x))
  set G := alpGauss fam h n fun x a => X x a - alpPred fam h n Y x a
  set A := (g ^ 2)⁻¹ * alpAction fam spec h n (cfgOf T fun x a => g * Y x a) (cfgOf T ξ)
  set Ls := ∑ x, listsAt T l (g ^ 2)⁻¹ (fun _ => True) (anchoredCfg (cfgOf T ξ) x)
  set Hs := ∑ x, logHaar M T (fun a => g * X x a)
  set P := ∑ x, alpQuart l.P4 (alpSee X x) + ∑ a, evalTorusQuadComp (n * L) l.I2 fun x => X x a
  have hS : S = A + Ls + Hs - G := rfl
  have hAct : alpAct T fam h l n Y X = Q + P := by
    change Q + _ + _ = Q + (_ + _)
    rw [add_assoc]
  constructor
  · have h5 : S = (A - G - g ^ 2 * (Q - M.cG / 24 * q)) + g ^ 2 * (Q - M.cG / 24 * q) + Ls + Hs := by rw [hS]; ring
    rw [h5]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add a1 a2)) b1)) c2)).trans ?_
    exact alc_fin1 hg hg1 hy0 hw0 s2 ht0 htR hr₀pos.le (q₄.trans (by norm_num)) q₅ hR2 hR1 hC₁ hC₂ hC₃
  · have h5 : S - g ^ 2 * alpAct T fam h l n Y X = (A - G - g ^ 2 * (Q - M.cG / 24 * q)) + (Ls - g ^ 2 * P) +
        (Hs - g ^ 2 * (M.cG / 24 * q)) := by rw [hS, hAct]; ring
    rw [h5]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 b2)) c1)).trans ?_
    exact alc_fin2 hg hg1 hy0 hw0 s1 ht0 htR hε.le hC₁ hC₂ hC₃

end PCMMassGap
