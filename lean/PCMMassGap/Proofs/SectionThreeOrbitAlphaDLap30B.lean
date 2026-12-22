-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitLaplaceMain30B
public import PCMMassGap.Proofs.SectionThreeOrbitCoef30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, a Laplace expansion through order two

* `ald_second`: the integral of `exp(-w)` over a region of small fluctuations through the order `g²`.
* `ald_unique`: the coefficients of the orders `g` and `g²` are determined.
* `ald_sum_expCoef`: the second orders of the parts of a vertex add up to the second cumulant of the vertex.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The exponential of a vertex through order two, at one point. -/
lemma ald_point {C g n q w a b : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hn : 1 ≤ n) (hq : 0 ≤ q)
    (ha : |a| ≤ C * n) (hb : |b| ≤ C * n) (h1 : |w - (g * a + g ^ 2 * b)| ≤ C * (g ^ 3 * n)) (h2 : |w| ≤ q + C) :
    |Real.exp (-w) - (1 - g * a + g ^ 2 * (a ^ 2 / 2 - b))| ≤
      g ^ 3 * ((27 * C ^ 3 * Real.exp C + C + 4 * C ^ 2) * (n ^ 3 * Real.exp q)) := by
  have hg3 : g ^ 3 ≤ g := (pow_le_pow_of_le_one hg hg1 (by norm_num : 1 ≤ 3)).trans (by simp)
  have hg2 : g ^ 2 ≤ g := (pow_le_pow_of_le_one hg hg1 (by norm_num : 1 ≤ 2)).trans (by simp)
  have hg43 : g ^ 4 ≤ g ^ 3 := pow_le_pow_of_le_one hg hg1 (by norm_num)
  have hn0 : 0 ≤ n := by linarith
  have hCn : 0 ≤ C * n := mul_nonneg hC hn0
  set P := g * a + g ^ 2 * b with hP
  have hP1 : |P| ≤ 2 * (C * n) * g := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_of_nonneg (sq_nonneg g)]
    have e1 := mul_le_mul_of_nonneg_left ha hg
    have e2 := mul_le_mul hg2 hb (abs_nonneg _) hg
    linarith
  have hd : |w - P| ≤ (C * n) * g := h1.trans (by
    calc C * (g ^ 3 * n) = (C * n) * g ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg3 hCn)
  have hw : |w| ≤ 3 * (C * n) * g := by
    have : w = (w - P) + P := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  have hq1 : 1 ≤ Real.exp q := Real.one_le_exp hq
  have hn3 : 1 ≤ n ^ 3 := one_le_pow₀ hn
  -- the exponential series
  have t1 : |Real.exp (-w) - (1 - w + w ^ 2 / 2)| ≤ g ^ 3 * ((27 * C ^ 3 * Real.exp C) * (n ^ 3 * Real.exp q)) := by
    have e1 := abs_exp_sub_sum_le (-w) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at e1
    norm_num at e1
    have e2 : Real.exp |w| ≤ Real.exp q * Real.exp C := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h2
    have e3 : |w| ^ 3 ≤ (3 * (C * n) * g) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hw 3
    have e4 : Real.exp (-w) - (1 - w + w ^ 2 / 2) = Real.exp (-w) - (1 + -w + w ^ 2 / 2) := by ring
    rw [e4]
    calc _ ≤ |w| ^ 3 * Real.exp |w| := e1
      _ ≤ (3 * (C * n) * g) ^ 3 * (Real.exp q * Real.exp C) := mul_le_mul e3 e2 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have t2 : |(w ^ 2 - P ^ 2) / 2| ≤ g ^ 3 * (5 / 2 * C ^ 2 * (n ^ 3 * Real.exp q)) := by
    have e1 : (w ^ 2 - P ^ 2) / 2 = (w - P) * ((w + P) / 2) := by ring
    have e2 : |(w + P) / 2| ≤ 5 / 2 * (C * n) := by
      rw [abs_div, abs_two]
      have := abs_add_le w P
      have e3 : (C * n) * g ≤ C * n := mul_le_of_le_one_right hCn hg1
      linarith
    rw [e1, abs_mul]
    calc _ ≤ (C * (g ^ 3 * n)) * (5 / 2 * (C * n)) := mul_le_mul h1 e2 (abs_nonneg _) (by positivity)
      _ = g ^ 3 * (5 / 2 * C ^ 2 * (n ^ 2 * 1)) := by ring
      _ ≤ _ := by
        have : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn (by norm_num)
        gcongr
  have t3 : |(P ^ 2 - g ^ 2 * a ^ 2) / 2| ≤ g ^ 3 * (3 / 2 * C ^ 2 * (n ^ 3 * Real.exp q)) := by
    have e1 : (P ^ 2 - g ^ 2 * a ^ 2) / 2 = g ^ 3 * (a * b) + g ^ 4 * (b ^ 2 / 2) := by rw [hP]; ring
    have e2 : |a * b| ≤ (C * n) * (C * n) := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hCn
    have e3 : |b ^ 2 / 2| ≤ (C * n) * (C * n) / 2 := by
      rw [abs_div, abs_two, abs_pow, sq]
      have := mul_le_mul hb hb (abs_nonneg _) hCn
      linarith
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (g ^ 3), abs_mul (g ^ 4), abs_of_nonneg (pow_nonneg hg 3), abs_of_nonneg (pow_nonneg hg 4)]
    calc _ ≤ g ^ 3 * ((C * n) * (C * n)) + g ^ 3 * ((C * n) * (C * n) / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left e2 (by positivity)) (mul_le_mul hg43 e3 (abs_nonneg _) (by positivity))
      _ = g ^ 3 * (3 / 2 * C ^ 2 * (n ^ 2 * 1)) := by ring
      _ ≤ _ := by
        have : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn (by norm_num)
        gcongr
  have t4 : |w - P| ≤ g ^ 3 * (C * (n ^ 3 * Real.exp q)) := by
    calc _ ≤ g ^ 3 * (C * (n * 1)) := h1.trans (le_of_eq (by ring))
      _ ≤ _ := by
        have : n ≤ n ^ 3 := le_self_pow₀ hn (by norm_num)
        gcongr
  have hsplit : Real.exp (-w) - (1 - g * a + g ^ 2 * (a ^ 2 / 2 - b)) =
      (Real.exp (-w) - (1 - w + w ^ 2 / 2)) + (w ^ 2 - P ^ 2) / 2 + (P ^ 2 - g ^ 2 * a ^ 2) / 2 - (w - P) := by
    rw [hP]; ring
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_three _ _ _).trans (add_le_add (add_le_add t1 t2) t3)) t4).trans
    (le_of_eq ?_))
  ring

/-- **Laplace expansion through order two**, uniform in the region and in the vertex. -/
lemma ald_second {N q a b : Ω → ℝ} {k : ℕ} {C R : ℝ}
    (hN : ∀ ω, 1 ≤ N ω) (hq : ∀ ω, 0 ≤ q ω) (hint : ∀ j : ℕ, Integrable (fun ω => N ω ^ j * Real.exp (q ω)) μ)
    (hNm : AEStronglyMeasurable N μ) (hC : 0 ≤ C) (hR : 0 ≤ R) (ham : AEStronglyMeasurable a μ)
    (hbm : AEStronglyMeasurable b μ) (ha : ∀ ω, |a ω| ≤ C * N ω ^ k) (hb : ∀ ω, |b ω| ≤ C * N ω ^ k) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ g, 0 < g → g ≤ 1 → ∀ (sm : Set Ω) (w : Ω → ℝ), MeasurableSet sm → AEStronglyMeasurable w μ →
      (∀ ω ∉ sm, 1 ≤ R * (g * N ω)) → (∀ ω ∈ sm, |w ω - (g * a ω + g ^ 2 * b ω)| ≤ C * (g ^ 3 * N ω ^ k)) →
      (∀ ω ∈ sm, |w ω| ≤ q ω + C) →
      |∫ ω in sm, Real.exp (-w ω) ∂μ -
        (1 - g * ∫ ω, a ω ∂μ + g ^ 2 * ((∫ ω, a ω ^ 2 ∂μ) / 2 - ∫ ω, b ω ∂μ))| ≤ C' * g ^ 3 := by
  have hN0 : ∀ ω, 0 ≤ N ω := fun ω => zero_le_one.trans (hN ω)
  have hNi : ∀ j : ℕ, Integrable (fun ω => N ω ^ j) μ := fun j =>
    (hint j).mono' (hNm.pow j) (Filter.Eventually.of_forall fun ω => by
      have h1 := pow_nonneg (hN0 ω) j
      rw [Real.norm_eq_abs, abs_of_nonneg h1]
      exact le_mul_of_one_le_right h1 (Real.one_le_exp (hq ω)))
  have hai : Integrable a μ := ((hNi k).const_mul C).mono' ham (Filter.Eventually.of_forall ha)
  have hbi : Integrable b μ := ((hNi k).const_mul C).mono' hbm (Filter.Eventually.of_forall hb)
  have hai2 : Integrable (fun ω => a ω ^ 2) μ :=
    ((hNi (k * 2)).const_mul (C ^ 2)).mono' (ham.pow 2) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ha ω) 2)
  set C₁ : ℝ := 27 * C ^ 3 * Real.exp C + C + 4 * C ^ 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set K : ℝ := 1 + 2 * C + C ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  let X : Ω → ℝ := fun ω => C₁ * (N ω ^ (k * 3) * Real.exp (q ω)) + K * R ^ 3 * N ω ^ (k * 2 + 3)
  have hXi : Integrable X μ := ((hint (k * 3)).const_mul C₁).add ((hNi (k * 2 + 3)).const_mul (K * R ^ 3))
  have hX1 : ∀ ω, 0 ≤ C₁ * (N ω ^ (k * 3) * Real.exp (q ω)) := fun ω => by have := hN0 ω; positivity
  have hX2 : ∀ ω, 0 ≤ K * R ^ 3 * N ω ^ (k * 2 + 3) := fun ω => by have := hN0 ω; positivity
  refine ⟨∫ ω, X ω ∂μ, integral_nonneg fun ω => add_nonneg (hX1 ω) (hX2 ω),
    fun g hg hg1 sm w hsm hwm hfar hexp hle => ?_⟩
  have hFi : Integrable (fun ω => 1 - g * a ω + g ^ 2 * (a ω ^ 2 / 2 - b ω)) μ :=
    ((integrable_const 1).sub (hai.const_mul g)).add (((hai2.div_const 2).sub hbi).const_mul (g ^ 2))
  have hFe : ∫ ω, (1 - g * a ω + g ^ 2 * (a ω ^ 2 / 2 - b ω)) ∂μ =
      1 - g * ∫ ω, a ω ∂μ + g ^ 2 * ((∫ ω, a ω ^ 2 ∂μ) / 2 - ∫ ω, b ω ∂μ) := by
    have e1 : Integrable (fun ω => 1 - g * a ω) μ := (integrable_const 1).sub (hai.const_mul g)
    have e2 : Integrable (fun ω => a ω ^ 2 / 2 - b ω) μ := (hai2.div_const 2).sub hbi
    rw [integral_add e1 (e2.const_mul (g ^ 2)), integral_sub (integrable_const 1) (hai.const_mul g),
      integral_const_mul, integral_const_mul, integral_sub (hai2.div_const 2) hbi, integral_div]
    simp
  have hg3 : 0 ≤ g ^ 3 := by positivity
  have h := (setIntegral_compare hsm (f := fun ω => Real.exp (-w ω))
    (F := fun ω => 1 - g * a ω + g ^ 2 * (a ω ^ 2 / 2 - b ω)) (X := fun ω => g ^ 3 * X ω)
    (Real.continuous_exp.comp_aestronglyMeasurable hwm.neg) hFi (hXi.const_mul _) (fun ω hω => ?_) fun ω hω => ?_).2
  · rw [hFe, integral_const_mul] at h
    exact h.trans (le_of_eq (mul_comm _ _))
  · refine (ald_point hC hg.le hg1 (one_le_pow₀ (hN ω)) (hq ω) (ha ω) (hb ω) (hexp ω hω) (hle ω hω)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hg3
    rw [← pow_mul]
    exact le_add_of_nonneg_right (hX2 ω)
  · have h1 : 1 ≤ (R * (g * N ω)) ^ 3 := one_le_pow₀ (hfar ω hω)
    have hNk : 1 ≤ N ω ^ k := one_le_pow₀ (hN ω)
    have h2 : |1 - g * a ω + g ^ 2 * (a ω ^ 2 / 2 - b ω)| ≤ K * (N ω ^ k) ^ 2 := by
      have ha1 := ha ω
      have hb1 := hb ω
      set n := N ω ^ k
      have hg2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
      have hnn : n ≤ n ^ 2 := le_self_pow₀ hNk (by norm_num)
      have hCn : 0 ≤ C * n := by positivity
      have e1 : |g * a ω| ≤ C * n ^ 2 := by
        rw [abs_mul, abs_of_pos hg]
        exact (mul_le_of_le_one_left (abs_nonneg _) hg1).trans (ha1.trans (mul_le_mul_of_nonneg_left hnn hC))
      have e2 : |a ω ^ 2 / 2 - b ω| ≤ C ^ 2 * n ^ 2 + C * n ^ 2 := by
        refine (abs_sub _ _).trans (add_le_add ?_ (hb1.trans (mul_le_mul_of_nonneg_left hnn hC)))
        rw [abs_div, abs_two, abs_pow]
        have := pow_le_pow_left₀ (abs_nonneg _) ha1 2
        rw [mul_pow] at this
        have h0 : 0 ≤ C ^ 2 * n ^ 2 := by positivity
        linarith
      have e3 : |g ^ 2 * (a ω ^ 2 / 2 - b ω)| ≤ C ^ 2 * n ^ 2 + C * n ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hg2).trans e2
      have e4 : |(1 : ℝ) - g * a ω| ≤ 1 + C * n ^ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
      have e5 : (1 : ℝ) ≤ n ^ 2 := one_le_pow₀ hNk
      refine (abs_add_le _ _).trans ((add_le_add e4 e3).trans ?_)
      rw [hK]; nlinarith
    have h3 : 0 ≤ K * (N ω ^ k) ^ 2 := by positivity
    calc _ ≤ K * (N ω ^ k) ^ 2 * (R * (g * N ω)) ^ 3 := h2.trans (le_mul_of_one_le_right h3 h1)
      _ = g ^ 3 * (K * R ^ 3 * N ω ^ (k * 2 + 3)) := by rw [pow_add, pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hX1 ω)) hg3

/-- The coefficients of the orders one and two are determined. -/
lemma ald_unique {F : ℝ → ℝ} {a b a' b' C C' g₀ : ℝ} (hg₀ : 0 < g₀)
    (h : ∀ g, 0 < g → g ≤ g₀ → |F g - (1 - g * a + g ^ 2 * b)| ≤ C * g ^ 3)
    (h' : ∀ g, 0 < g → g ≤ g₀ → |F g - (1 - g * a' + g ^ 2 * b')| ≤ C' * g ^ 3) : a = a' ∧ b = b' := by
  let c : ℕ → ℝ := fun j => if j = 1 then a - a' else if j = 2 then b' - b else 0
  have h1 := coeffs_zero_of_order (J := 2) (k := 3) c (C := C + C') hg₀ fun t ht htt => by
    have e : ∑ j ∈ Finset.range (2 + 1), t ^ j * c j =
        (F t - (1 - t * a + t ^ 2 * b)) - (F t - (1 - t * a' + t ^ 2 * b')) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
      norm_num
      ring
    rw [e, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h t ht htt) (h' t ht htt))
  have h2 := h1 1 (by norm_num) (by norm_num)
  have h3 := h1 2 (by norm_num) (by norm_num)
  simp only [c] at h2 h3
  norm_num at h2 h3
  constructor <;> linarith

/-- Connected expectations with equal factors after the first one. -/
lemma ald_cexp_card (v w : Ω → ℝ) (n : ℕ) :
    cexp μ (Fin.cons v fun _ => w : Fin (n + 1) → Ω → ℝ) =
      cardUrsell (fun k => ∫ ω, v ω * w ω ^ k ∂μ) (fun k => ∫ ω, w ω ^ k ∂μ) n := by
  unfold cexp
  have := ursell_of_card (τ := Fin n)
    (N := fun S => ∫ ω, (Fin.cons v fun _ => w : Fin (n + 1) → Ω → ℝ) 0 ω *
      ∏ t ∈ S, (Fin.cons v fun _ => w : Fin (n + 1) → Ω → ℝ) t.succ ω ∂μ)
    (D := fun S => ∫ ω, ∏ t ∈ S, (Fin.cons v fun _ => w : Fin (n + 1) → Ω → ℝ) t.succ ω ∂μ)
    (a := fun k => ∫ ω, v ω * w ω ^ k ∂μ) (b := fun k => ∫ ω, w ω ^ k ∂μ)
    (by simp) (fun S => by simp) (fun S => by simp) Finset.univ
  simpa using this

/-- The second order in terms of means. -/
lemma ald_expCoef_two (vc wc : Fin 4 → Ω → ℝ) :
    expCoef μ vc wc 2 = ∫ ω, vc 1 ω ∂μ -
      1 / 2 * (∫ ω, vc 0 ω * wc 0 ω ∂μ - (∫ ω, vc 0 ω ∂μ) * ∫ ω, wc 0 ω ∂μ) := by
  -- terms with at least three factors have order at least three
  have hbig : ∀ n : ℕ, 2 ≤ n → ∑ js : Fin (n + 1) → Fin 4, (if pickOrd js = 2 then cexp μ (pickVW vc wc js) else 0) = 0 :=
    fun n hn => Finset.sum_eq_zero fun js _ => by
      have h1 : n + 1 ≤ pickOrd js := by
        unfold pickOrd
        calc n + 1 = ∑ _t : Fin (n + 1), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun t _ => Nat.le_add_left 1 _
      exact ite_eq_right (by omega)
  have h0 : ∑ js : Fin (0 + 1) → Fin 4, (if pickOrd js = 2 then cexp μ (pickVW vc wc js) else 0) = ∫ ω, vc 1 ω ∂μ := by
    rw [Finset.sum_eq_single (fun _ => 1)]
    · have e : pickVW vc wc (fun _ : Fin (0 + 1) => 1) = Fin.cons (vc 1) fun _ => wc 0 := by
        unfold pickVW; congr 1; funext t; exact t.elim0
      rw [ite_eq_left (by unfold pickOrd; simp), e, ald_cexp_card, cardUrsell_zero]
      simp
    · intro js _ hne
      refine ite_eq_right fun h => hne ?_
      unfold pickOrd at h
      funext t
      have ht : t = 0 := Fin.ext (by omega)
      subst ht
      simp at h
      exact Fin.ext (by simpa using h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ∑ js : Fin (1 + 1) → Fin 4, (if pickOrd js = 2 then cexp μ (pickVW vc wc js) else 0) =
      ∫ ω, vc 0 ω * wc 0 ω ∂μ - (∫ ω, vc 0 ω ∂μ) * ∫ ω, wc 0 ω ∂μ := by
    rw [Finset.sum_eq_single (fun _ => 0)]
    · have e : pickVW vc wc (fun _ : Fin (1 + 1) => 0) = Fin.cons (vc 0) fun _ => wc 0 := rfl
      rw [ite_eq_left (by unfold pickOrd; simp), e, ald_cexp_card, cardUrsell_one]
      simp
    · intro js _ hne
      refine ite_eq_right fun h => hne ?_
      unfold pickOrd at h
      rw [Fin.sum_univ_two] at h
      funext t
      fin_cases t
      · exact Fin.ext (by simp; omega)
      · exact Fin.ext (by simp; omega)
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold expCoef
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1,
    hbig 2 le_rfl, hbig 3 (by norm_num)]
  simp [Nat.factorial]
  ring

/-- **The second orders of the parts of a vertex** add up to the second cumulant of the vertex. -/
lemma ald_sum_expCoef {κ : Type} [Fintype κ] (v : κ → Fin 4 → Ω → ℝ) (w : Fin 4 → Ω → ℝ)
    (hw : ∀ j ω, w j ω = ∑ i, v i j ω) (h0 : ∀ i, Integrable (v i 0) μ) (h1 : ∀ i, Integrable (v i 1) μ)
    (h2 : ∀ i, Integrable (fun ω => v i 0 ω * w 0 ω) μ) :
    ∑ i, expCoef μ (v i) w 2 = ∫ ω, w 1 ω ∂μ - 1 / 2 * (∫ ω, w 0 ω ^ 2 ∂μ - (∫ ω, w 0 ω ∂μ) ^ 2) := by
  have e0 : ∫ ω, w 0 ω ∂μ = ∑ i, ∫ ω, v i 0 ω ∂μ := by
    rw [← integral_finsetSum _ fun i _ => h0 i]; simp only [hw]
  have e1 : ∫ ω, w 1 ω ∂μ = ∑ i, ∫ ω, v i 1 ω ∂μ := by
    rw [← integral_finsetSum _ fun i _ => h1 i]; simp only [hw]
  have e2 : ∫ ω, w 0 ω ^ 2 ∂μ = ∑ i, ∫ ω, v i 0 ω * w 0 ω ∂μ := by
    rw [← integral_finsetSum _ fun i _ => h2 i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce
    rw [← Finset.sum_mul, ← hw, sq]
  simp only [ald_expCoef_two]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← e0, ← e1, ← e2, sq]

end PCMMassGap
