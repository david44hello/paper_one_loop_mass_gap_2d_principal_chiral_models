-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Proofs: Square-Root Weight Convolution and Ordered Dual2

Complete proofs of:
1. `liu_prop_6_4_sqrt_correction_proof` — `i`-indexed `√w(k_i)` sum-frequency `i + l`
   regrouping via `[O4, (3.38)]` (`w * w ≤ C_conv T_w w`) + coupled Cauchy–Schwarz
   resolution giving `max(U_r, U_{r'}) ≤ C v (v + T_w)`, long `O(v²)`, short `O(v(v + 1))`;
2. `ordered_dual2_and_five_term_proof` — `eq:dual2`, `eq:five` without commuting derivations,
   and contact-tensor transpose contraction bound.

The proof of Corollary 2.2 is `cor_2_2_infinite_screening_proof` in `ScreeningAndTerminal.lean`.
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Section 2.1: `i + l` sum-frequency convolution & coupled Cauchy–Schwarz -/

private lemma finset_weighted_cs {J : Type*} [Fintype J] (b x y : J → ℝ)
    (hb : ∀ j, 0 < b j) :
    (∑ j : J, b j * x j * y j) ^ 2 ≤
      (∑ j : J, b j * x j ^ 2) * (∑ j : J, b j * y j ^ 2) := by
  set A : ℝ := ∑ j : J, b j * x j ^ 2
  set B : ℝ := ∑ j : J, b j * x j * y j
  set C : ℝ := ∑ j : J, b j * y j ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => by have := hb j; positivity
  by_cases hA0 : A = 0
  · have hx0 : ∀ j : J, x j = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => by have := hb j; positivity)).mp hA0
      intro j
      have hj := hall j (Finset.mem_univ j)
      have hbj := hb j
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left (ne_of_gt hbj))
    have hB0 : B = 0 := Finset.sum_eq_zero fun j _ => by rw [hx0 j]; ring
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
      intro t
      have hsum : 0 ≤ ∑ j : J, b j * (t * x j - y j) ^ 2 :=
        Finset.sum_nonneg fun j _ => by have := hb j; positivity
      have hexp : ∑ j : J, b j * (t * x j - y j) ^ 2 = A * t ^ 2 - 2 * B * t + C := by
        dsimp only [A, B, C]
        have h1 : ∀ j : J, b j * (t * x j - y j) ^ 2 =
            (b j * x j ^ 2) * t ^ 2 - 2 * (b j * x j * y j) * t + b j * y j ^ 2 := fun j => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
      linarith
    have hmin := hquad (B / A)
    have hsimp : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [hsimp] at hmin
    have hdiv : B ^ 2 / A ≤ C := by linarith
    have hmul := (div_le_iff₀ hApos).mp hdiv
    linarith

private lemma sum_freq_conv_bound
    {J : Type*} [Fintype J] (b : J → ℝ) (hb : ∀ j, 0 < b j)
    (I_freq : Finset (ℤ × ℤ)) (w : (ℤ × ℤ) → ℝ) (hw : ∀ k, 0 ≤ w k)
    (Tw Cconv_w : ℝ) (hTw : 0 ≤ Tw) (hCconv_w : 0 < Cconv_w)
    (hconv : ∀ n : ℤ × ℤ, ∑ i ∈ I_freq, ∑ l ∈ I_freq, (if i + l = n then w i * w l else 0) ≤
      Cconv_w * Tw * w n)
    (E_mode : J → (ℤ × ℤ) → ℝ) (hE : ∀ j n, 0 ≤ E_mode j n) :
    ∑ j : J, ∑ i ∈ I_freq, ∑ l ∈ I_freq,
        b j * ((Real.sqrt (w i)) ^ 2 * (Real.sqrt (w l)) ^ 2) * E_mode j (i + l) ≤
      Cconv_w * Tw *
        ((∑ j : J, ∑ n ∈ I_freq, b j * (Real.sqrt (w n)) ^ 2 * E_mode j n) +
         (∑ j : J, ∑ n ∈ (I_freq.product I_freq).image (fun p => p.1 + p.2) \ I_freq,
           b j * w n * E_mode j n)) := by
  classical
  have hsq : ∀ k : ℤ × ℤ, (Real.sqrt (w k)) ^ 2 = w k := fun k => Real.sq_sqrt (hw k)
  simp_rw [hsq]
  set S_sum : Finset (ℤ × ℤ) := (I_freq.product I_freq).image (fun p => p.1 + p.2)
  have hregroup : ∀ j : J,
      ∑ i ∈ I_freq, ∑ l ∈ I_freq, b j * (w i * w l) * E_mode j (i + l) =
      ∑ n ∈ S_sum, b j * (∑ i ∈ I_freq, ∑ l ∈ I_freq, (if i + l = n then w i * w l else 0)) * E_mode j n := by
    intro j
    have hrhs :
        ∑ n ∈ S_sum, b j * (∑ i ∈ I_freq, ∑ l ∈ I_freq, (if i + l = n then w i * w l else 0)) * E_mode j n =
        ∑ i ∈ I_freq, ∑ l ∈ I_freq, ∑ n ∈ S_sum, (if i + l = n then b j * (w i * w l) * E_mode j n else 0) := by
      trans (∑ n ∈ S_sum, ∑ i ∈ I_freq, ∑ l ∈ I_freq,
          (if i + l = n then b j * (w i * w l) * E_mode j n else 0))
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    rw [hrhs]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l hl => ?_
    have hmem : i + l ∈ S_sum :=
      Finset.mem_image.mpr ⟨(i, l), Finset.mem_product.mpr ⟨hi, hl⟩, rfl⟩
    rw [Finset.sum_eq_single (i + l)]
    · simp
    · intro n _ hne
      simp [Ne.symm hne]
    · intro hnot; exact (hnot hmem).elim
  have hsplit : ∀ j : J,
      ∑ n ∈ S_sum, b j * w n * E_mode j n ≤
        (∑ n ∈ I_freq, b j * w n * E_mode j n) +
        (∑ n ∈ S_sum \ I_freq, b j * w n * E_mode j n) := by
    intro j
    have hsub : S_sum ⊆ I_freq ∪ (S_sum \ I_freq) := by
      intro n hn
      by_cases hni : n ∈ I_freq
      · exact Finset.mem_union_left _ hni
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn, hni⟩)
    have hdisj : Disjoint I_freq (S_sum \ I_freq) := disjoint_sdiff_self_right
    calc ∑ n ∈ S_sum, b j * w n * E_mode j n
        ≤ ∑ n ∈ I_freq ∪ (S_sum \ I_freq), b j * w n * E_mode j n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
            have := hb j; have := hw n; have := hE j n; positivity
      _ = (∑ n ∈ I_freq, b j * w n * E_mode j n) +
          (∑ n ∈ S_sum \ I_freq, b j * w n * E_mode j n) :=
          Finset.sum_union hdisj
  calc ∑ j : J, ∑ i ∈ I_freq, ∑ l ∈ I_freq, b j * (w i * w l) * E_mode j (i + l)
      = ∑ j : J, ∑ n ∈ S_sum,
          b j * (∑ i ∈ I_freq, ∑ l ∈ I_freq, (if i + l = n then w i * w l else 0)) * E_mode j n :=
        Finset.sum_congr rfl fun j _ => hregroup j
    _ ≤ ∑ j : J, ∑ n ∈ S_sum, b j * (Cconv_w * Tw * w n) * E_mode j n := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun n _ => ?_
        have hbj := hb j; have hEjn := hE j n; have hc := hconv n
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (le_of_lt hbj)) hEjn
    _ = Cconv_w * Tw * ∑ j : J, ∑ n ∈ S_sum, b j * w n * E_mode j n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ Cconv_w * Tw *
          ((∑ j : J, ∑ n ∈ I_freq, b j * w n * E_mode j n) +
           (∑ j : J, ∑ n ∈ S_sum \ I_freq, b j * w n * E_mode j n)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => hsplit j

/-- Proof of `PCMMassGap.liu_prop_6_4_sqrt_correction`. -/
public theorem liu_prop_6_4_sqrt_correction_proof (I : LiuWeightedSumInputs) :
    (I.C3_raw * I.ω ^ 2 *
      (∑ j : I.J, ∑ i ∈ I.I_freq, ∑ l ∈ I.I_freq,
        I.b j * ((Real.sqrt (I.w i)) ^ 2 * (Real.sqrt (I.w l)) ^ 2) * I.E_mode_r' j (i + l)) ≤
      (I.C3_raw * I.Cconv_w) * I.ω ^ 2 * I.Tw * I.Ur' + I.err) ∧
    max I.Ur I.Ur' ≤
      (8 * I.C1 * I.C2 / I.ω₀ ^ 2 + 8 * I.C1 * (I.C3_raw * I.Cconv_w) +
        4 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) + 4) * I.v * (I.v + I.Tw) ∧
    (∀ Cw h : ℝ, 0 ≤ Cw → 2 ≤ I.v → h < I.v → I.Tw ≤ Cw * (1 + h) →
      I.v * (I.v + I.Tw) ≤ (1 + 2 * Cw) * I.v ^ 2) ∧
    (∀ Cs : ℝ, 0 ≤ Cs → I.Tw ≤ Cs →
      I.v * (I.v + I.Tw) ≤ (1 + Cs) * I.v * (I.v + 1)) := by
  have hTw : 0 ≤ I.Tw := by
    rw [I.hTw_eq]
    exact Finset.sum_nonneg fun i _ => I.hw_nonneg i
  have hUr : 0 ≤ I.Ur := by
    rw [I.hUr_eq]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by
      have := I.hb_pos j; have := I.hE_mode_r j i; positivity
  have hUr' : 0 ≤ I.Ur' := by
    rw [I.hUr'_eq]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by
      have := I.hb_pos j; have := I.hE_mode_r' j i; positivity
  have hω_pos : 0 < I.ω := lt_of_lt_of_le I.hω₀ I.hω
  have hconv_r' :
      I.C3_raw * I.ω ^ 2 *
        (∑ j : I.J, ∑ i ∈ I.I_freq, ∑ l ∈ I.I_freq,
          I.b j * ((Real.sqrt (I.w i)) ^ 2 * (Real.sqrt (I.w l)) ^ 2) * I.E_mode_r' j (i + l)) ≤
      (I.C3_raw * I.Cconv_w) * I.ω ^ 2 * I.Tw * I.Ur' + I.err := by
    have h1 := sum_freq_conv_bound I.b I.hb_pos I.I_freq I.w I.hw_nonneg I.Tw I.Cconv_w
      hTw I.hCconv_w I.weight_conv I.E_mode_r' I.hE_mode_r'
    rw [← I.hUr'_eq] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by have := I.hC3_raw; positivity : 0 ≤ I.C3_raw * I.ω ^ 2)
    have htail := I.tail_r'
    linarith
  have hconv_r :
      I.C3_raw * I.ω ^ 2 *
        (∑ j : I.J, ∑ i ∈ I.I_freq, ∑ l ∈ I.I_freq,
          I.b j * ((Real.sqrt (I.w i)) ^ 2 * (Real.sqrt (I.w l)) ^ 2) * I.E_mode_r j (i + l)) ≤
      (I.C3_raw * I.Cconv_w) * I.ω ^ 2 * I.Tw * I.Ur + I.err := by
    have h1 := sum_freq_conv_bound I.b I.hb_pos I.I_freq I.w I.hw_nonneg I.Tw I.Cconv_w
      hTw I.hCconv_w I.weight_conv I.E_mode_r I.hE_mode_r
    rw [← I.hUr_eq] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by have := I.hC3_raw; positivity : 0 ≤ I.C3_raw * I.ω ^ 2)
    have htail := I.tail_r
    linarith
  refine ⟨hconv_r', ?_, ?_, ?_⟩
  · -- Coupled Cauchy–Schwarz resolution on U = max(Ur, Ur')
    set U : ℝ := max I.Ur I.Ur'
    have hU : 0 ≤ U := le_trans hUr (le_max_left _ _)
    set C3 : ℝ := I.C3_raw * I.Cconv_w
    have hC3 : 0 < C3 := mul_pos I.hC3_raw I.hCconv_w
    have hstep : ∀ (Ux Uy : ℝ) (normJ normD : I.J → ℝ),
        0 ≤ Ux → Ux ≤ U → Uy ≤ U →
        Ux - I.err * Real.sqrt Ux ≤ ∑ j : I.J, I.b j * normJ j * normD j →
        ∑ j : I.J, I.b j * normJ j ^ 2 ≤ I.C1 * I.v / I.ω ^ 2 →
        ∑ j : I.J, I.b j * normD j ^ 2 ≤ I.C2 * I.v * Ux + C3 * I.ω ^ 2 * I.Tw * Uy + 2 * I.err →
        Ux ≤ (8 * I.C1 * I.C2 / I.ω₀ ^ 2 + 8 * I.C1 * C3 +
              4 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) + 4) * I.v * (I.v + I.Tw) ∨
        Ux < U := by
      intro Ux Uy normJ normD hUx hUxU hUyU hadj hward hD
      by_cases hlt : Ux < U
      · exact Or.inr hlt
      · left
        have hEq : Ux = U := le_antisymm hUxU (not_lt.mp hlt)
        have hcs := finset_weighted_cs I.b normJ normD I.hb_pos
        have hJ_nn : 0 ≤ ∑ j : I.J, I.b j * normJ j ^ 2 :=
          Finset.sum_nonneg fun j _ => by have := I.hb_pos j; positivity
        have hD_nn : 0 ≤ ∑ j : I.J, I.b j * normD j ^ 2 :=
          Finset.sum_nonneg fun j _ => by have := I.hb_pos j; positivity
        have hD_U : ∑ j : I.J, I.b j * normD j ^ 2 ≤
            I.C2 * I.v * U + C3 * I.ω ^ 2 * I.Tw * U + 2 * I.err := by
          have h1 : I.C2 * I.v * Ux ≤ I.C2 * I.v * U :=
            mul_le_mul_of_nonneg_left hUxU (by have := I.hC2; have := I.hv; positivity)
          have h2 : C3 * I.ω ^ 2 * I.Tw * Uy ≤ C3 * I.ω ^ 2 * I.Tw * U :=
            mul_le_mul_of_nonneg_left hUyU (by positivity)
          linarith
        have hprod : (∑ j : I.J, I.b j * normJ j * normD j) ^ 2 ≤
            (I.C1 * I.v / I.ω ^ 2) * (I.C2 * I.v * U + C3 * I.ω ^ 2 * I.Tw * U + 2 * I.err) := by
          calc (∑ j : I.J, I.b j * normJ j * normD j) ^ 2
              ≤ (∑ j : I.J, I.b j * normJ j ^ 2) * (∑ j : I.J, I.b j * normD j ^ 2) := hcs
            _ ≤ (I.C1 * I.v / I.ω ^ 2) * (I.C2 * I.v * U + C3 * I.ω ^ 2 * I.Tw * U + 2 * I.err) :=
                mul_le_mul hward hD_U hD_nn (by have := I.hC1; have := I.hv; positivity)
        have hω_sq : I.ω₀ ^ 2 ≤ I.ω ^ 2 := pow_le_pow_left₀ (le_of_lt I.hω₀) I.hω 2
        have hinv_le : 1 / I.ω ^ 2 ≤ 1 / I.ω₀ ^ 2 :=
          one_div_le_one_div_of_le (by have := I.hω₀; positivity) hω_sq
        have hsimp : (I.C1 * I.v / I.ω ^ 2) * (I.C2 * I.v * U + C3 * I.ω ^ 2 * I.Tw * U + 2 * I.err) ≤
            (I.C1 * I.C2 / I.ω₀ ^ 2 * I.v ^ 2 + I.C1 * C3 * I.v * I.Tw) * U +
            (2 * I.C1 / I.ω₀ ^ 2) * I.v ^ 4 := by
          have h1 : (I.C1 * I.v / I.ω ^ 2) * (I.C2 * I.v * U) ≤
              (I.C1 * I.C2 / I.ω₀ ^ 2) * I.v ^ 2 * U := by
            have heq1 : (I.C1 * I.v / I.ω ^ 2) * (I.C2 * I.v * U) =
                (I.C1 * I.C2 * I.v ^ 2 * U) * (1 / I.ω ^ 2) := by ring
            have heq2 : (I.C1 * I.C2 / I.ω₀ ^ 2) * I.v ^ 2 * U =
                (I.C1 * I.C2 * I.v ^ 2 * U) * (1 / I.ω₀ ^ 2) := by ring
            rw [heq1, heq2]
            exact mul_le_mul_of_nonneg_left hinv_le (by have := I.hC1; have := I.hC2; have := I.hv; positivity)
          have h2 : (I.C1 * I.v / I.ω ^ 2) * (C3 * I.ω ^ 2 * I.Tw * U) =
              I.C1 * C3 * I.v * I.Tw * U := by
            field_simp [ne_of_gt hω_pos]
          have h3 : (I.C1 * I.v / I.ω ^ 2) * (2 * I.err) ≤
              (2 * I.C1 / I.ω₀ ^ 2) * I.v ^ 4 := by
            have heq1 : (I.C1 * I.v / I.ω ^ 2) * (2 * I.err) =
                (2 * I.C1 * I.v * I.err) * (1 / I.ω ^ 2) := by ring
            have heq2 : (2 * I.C1 / I.ω₀ ^ 2) * I.v ^ 4 =
                (2 * I.C1 * I.v * I.v ^ 3) * (1 / I.ω₀ ^ 2) := by ring
            rw [heq1, heq2]
            calc (2 * I.C1 * I.v * I.err) * (1 / I.ω ^ 2)
                ≤ (2 * I.C1 * I.v * I.err) * (1 / I.ω₀ ^ 2) :=
                  mul_le_mul_of_nonneg_left hinv_le
                    (by have := I.hC1; have := I.hv; have := I.herr_nonneg; positivity)
              _ ≤ (2 * I.C1 * I.v * I.v ^ 3) * (1 / I.ω₀ ^ 2) := by
                  apply mul_le_mul_of_nonneg_right _ (by have := I.hω₀; positivity)
                  exact mul_le_mul_of_nonneg_left I.herr_le_v3 (by have := I.hC1; have := I.hv; positivity)
          linarith
        -- Now U - err √U ≤ √(A U + B) with A = (C1 C2/ω₀² v² + C1 C3 v Tw), B = (2 C1/ω₀²) v⁴
        set A : ℝ := I.C1 * I.C2 / I.ω₀ ^ 2 * I.v ^ 2 + I.C1 * C3 * I.v * I.Tw
        set B : ℝ := (2 * I.C1 / I.ω₀ ^ 2) * I.v ^ 4
        have hA : 0 ≤ A := by have := I.hC1; have := I.hC2; have := I.hω₀; have := I.hv; positivity
        have hB : 0 ≤ B := by have := I.hC1; have := I.hω₀; have := I.hv; positivity
        have hsum_le : ∑ j : I.J, I.b j * normJ j * normD j ≤ Real.sqrt (A * U + B) := by
          have hle : (∑ j : I.J, I.b j * normJ j * normD j) ^ 2 ≤ A * U + B :=
            le_trans hprod hsimp
          calc ∑ j : I.J, I.b j * normJ j * normD j
              ≤ |∑ j : I.J, I.b j * normJ j * normD j| := le_abs_self _
            _ = Real.sqrt ((∑ j : I.J, I.b j * normJ j * normD j) ^ 2) :=
                (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (A * U + B) := Real.sqrt_le_sqrt hle
        rw [hEq] at hadj ⊢
        have hsqrt_add : Real.sqrt (A * U + B) ≤ Real.sqrt (A * U) + Real.sqrt B := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (A * U) + Real.sqrt B)]
          apply Real.sqrt_le_sqrt
          nlinarith [Real.sq_sqrt (mul_nonneg hA hU), Real.sq_sqrt hB,
            Real.sqrt_nonneg (A * U), Real.sqrt_nonneg B]
        have h1 : U ≤ (I.v + Real.sqrt A) * Real.sqrt U + Real.sqrt B := by
          have herr_sqrt : I.err * Real.sqrt U ≤ I.v * Real.sqrt U :=
            mul_le_mul_of_nonneg_right I.herr_le_v (Real.sqrt_nonneg U)
          have hAU : Real.sqrt (A * U) = Real.sqrt A * Real.sqrt U := Real.sqrt_mul hA U
          linarith only [hadj, hsum_le, hsqrt_add, herr_sqrt, hAU]
        have hamgm : (I.v + Real.sqrt A) * Real.sqrt U ≤ U / 2 + I.v ^ 2 + A := by
          have hsq0 : 0 ≤ (Real.sqrt U - (I.v + Real.sqrt A)) ^ 2 := sq_nonneg _
          have hsq1 : (I.v + Real.sqrt A) ^ 2 ≤ 2 * (I.v ^ 2 + A) := by
            have h0' : 0 ≤ (I.v - Real.sqrt A) ^ 2 := sq_nonneg _
            have hA2 := Real.sq_sqrt hA
            nlinarith only [h0', hA2]
          have hU2 := Real.sq_sqrt hU
          nlinarith only [hsq0, hsq1, hU2]
        have hsqrtB : Real.sqrt B = Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) * I.v ^ 2 := by
          dsimp only [B]
          rw [Real.sqrt_mul (by have := I.hC1; have := I.hω₀; positivity)]
          have hv4 : Real.sqrt (I.v ^ 4) = I.v ^ 2 := by
            have : I.v ^ 4 = (I.v ^ 2) ^ 2 := by ring
            rw [this, Real.sqrt_sq (sq_nonneg I.v)]
          rw [hv4]
        have hU_le : U ≤ 2 * I.v ^ 2 + 2 * A + 2 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) * I.v ^ 2 := by
          linarith only [h1, hamgm, hsqrtB]
        have hA_le : A ≤ (I.C1 * I.C2 / I.ω₀ ^ 2 + I.C1 * C3) * I.v * (I.v + I.Tw) := by
          have h1' : 0 ≤ (I.C1 * I.C2 / I.ω₀ ^ 2) * I.v * I.Tw := by
            have := I.hC1; have := I.hC2; have := I.hω₀; have := I.hv; positivity
          have h2' : 0 ≤ (I.C1 * C3) * I.v ^ 2 := by
            have := I.hC1; have := I.hv; positivity
          have hA_eq : A = (I.C1 * I.C2 / I.ω₀ ^ 2) * I.v ^ 2 + (I.C1 * C3) * I.v * I.Tw := rfl
          have hrhs : (I.C1 * I.C2 / I.ω₀ ^ 2 + I.C1 * C3) * I.v * (I.v + I.Tw) =
              (I.C1 * I.C2 / I.ω₀ ^ 2) * I.v ^ 2 + (I.C1 * C3) * I.v * I.Tw +
              (I.C1 * I.C2 / I.ω₀ ^ 2) * I.v * I.Tw + (I.C1 * C3) * I.v ^ 2 := by ring
          linarith only [hA_eq, hrhs, h1', h2']
        have hv2_le : I.v ^ 2 ≤ I.v * (I.v + I.Tw) := by
          have h0 : 0 ≤ I.v * I.Tw := mul_nonneg (le_of_lt I.hv) hTw
          have heq : I.v * (I.v + I.Tw) = I.v ^ 2 + I.v * I.Tw := by ring
          linarith only [h0, heq]
        have hsqrt_nn : 0 ≤ Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) := Real.sqrt_nonneg _
        have h1' : 2 * I.v ^ 2 ≤ 2 * (I.v * (I.v + I.Tw)) := by linarith only [hv2_le]
        have h2' : 2 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) * I.v ^ 2 ≤
            2 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) * (I.v * (I.v + I.Tw)) :=
          mul_le_mul_of_nonneg_left hv2_le (by positivity)
        have hpos_vTw : 0 ≤ I.v * (I.v + I.Tw) := by have := I.hv; positivity
        have hpos_c12 : 0 ≤ I.C1 * I.C2 / I.ω₀ ^ 2 := by
          have := I.hC1; have := I.hC2; have := I.hω₀; positivity
        have hpos_c13 : 0 ≤ I.C1 * C3 := by have := I.hC1; positivity
        have hcoef :
            (2 + 2 * (I.C1 * I.C2 / I.ω₀ ^ 2 + I.C1 * C3) + 2 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2)) ≤
            (8 * I.C1 * I.C2 / I.ω₀ ^ 2 + 8 * I.C1 * C3 +
              4 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) + 4) := by
          have heq : 8 * I.C1 * I.C2 / I.ω₀ ^ 2 = 8 * (I.C1 * I.C2 / I.ω₀ ^ 2) := by ring
          linarith only [hpos_c12, hpos_c13, hsqrt_nn, heq]
        have h3'' : 2 * A ≤ 2 * (I.C1 * I.C2 / I.ω₀ ^ 2 + I.C1 * C3) * (I.v * (I.v + I.Tw)) := by
          have hr : 2 * (I.C1 * I.C2 / I.ω₀ ^ 2 + I.C1 * C3) * (I.v * (I.v + I.Tw)) =
              2 * ((I.C1 * I.C2 / I.ω₀ ^ 2 + I.C1 * C3) * I.v * (I.v + I.Tw)) := by ring
          linarith only [hA_le, hr]
        calc U ≤ 2 * I.v ^ 2 + 2 * A + 2 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) * I.v ^ 2 := hU_le
          _ ≤ 2 * (I.v * (I.v + I.Tw)) +
              2 * (I.C1 * I.C2 / I.ω₀ ^ 2 + I.C1 * C3) * (I.v * (I.v + I.Tw)) +
              2 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) * (I.v * (I.v + I.Tw)) := by
              linarith only [h1', h2', h3'']
          _ = (2 + 2 * (I.C1 * I.C2 / I.ω₀ ^ 2 + I.C1 * C3) + 2 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2)) *
              (I.v * (I.v + I.Tw)) := by ring
          _ ≤ (8 * I.C1 * I.C2 / I.ω₀ ^ 2 + 8 * I.C1 * C3 +
              4 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) + 4) * (I.v * (I.v + I.Tw)) :=
              mul_le_mul_of_nonneg_right hcoef hpos_vTw
          _ = (8 * I.C1 * I.C2 / I.ω₀ ^ 2 + 8 * I.C1 * C3 +
              4 * Real.sqrt (2 * I.C1 / I.ω₀ ^ 2) + 4) * I.v * (I.v + I.Tw) := by ring
    have hDr : ∑ j : I.J, I.b j * I.normD_r j ^ 2 ≤
        I.C2 * I.v * I.Ur + C3 * I.ω ^ 2 * I.Tw * I.Ur' + 2 * I.err := by
      linarith only [I.hessian_crossed_r, hconv_r']
    have hDr' : ∑ j : I.J, I.b j * I.normD_r' j ^ 2 ≤
        I.C2 * I.v * I.Ur' + C3 * I.ω ^ 2 * I.Tw * I.Ur + 2 * I.err := by
      linarith only [I.hessian_crossed_r', hconv_r]
    rcases le_total I.Ur I.Ur' with hle | hle
    · have hUeq : U = I.Ur' := max_eq_right hle
      rcases hstep I.Ur' I.Ur I.normJ_r' I.normD_r' hUr' (le_max_right _ _) (le_max_left _ _)
        I.adjoint_r' I.ward_r' hDr' with hok | hlt
      · rwa [← hUeq] at hok
      · linarith
    · have hUeq : U = I.Ur := max_eq_left hle
      rcases hstep I.Ur I.Ur' I.normJ_r I.normD_r hUr (le_max_left _ _) (le_max_right _ _)
        I.adjoint_r I.ward_r hDr with hok | hlt
      · rwa [← hUeq] at hok
      · linarith
  · intro Cw h hCw hv2 hhv hTw_le
    have hv_pos : 0 < I.v := by linarith
    have h1h : 1 + h ≤ 2 * I.v := by linarith
    have hTw2 : I.Tw ≤ 2 * Cw * I.v := by nlinarith
    nlinarith
  · intro Cs hCs hTw_le
    have hv_pos : 0 < I.v := I.hv
    have h1 : I.v + I.Tw ≤ (1 + Cs) * (I.v + 1) := by nlinarith only [hCs, hTw_le, hv_pos]
    calc I.v * (I.v + I.Tw) ≤ I.v * ((1 + Cs) * (I.v + 1)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hv_pos)
      _ = (1 + Cs) * I.v * (I.v + 1) := by ring

/-! ### 2. Section 2.2: Ordered second-derivative duality & five-term expansion -/

private lemma ordered_dual2_aux {A : Type*} [CommRing A] (S : OrderedDerivationSystem A) (F : A) :
    S.E (S.si * F) = S.E (S.Dg (S.Df F)) := by
  have h1 : S.E (S.Dg (S.Df F)) = S.E (S.Zg * S.Df F) := S.ibp_g (S.Df F)
  have h2 : S.Df (S.Zg * F) = S.Df S.Zg * F + S.Zg * S.Df F := S.Df_mul S.Zg F
  have h3 : S.E (S.Df (S.Zg * F)) = S.E (S.Zf * (S.Zg * F)) := S.ibp_f (S.Zg * F)
  have h4 : S.Zg * S.Df F = S.Df (S.Zg * F) - S.Df S.Zg * F := by
    rw [h2]; ring
  have h5 : S.si * F = S.Zf * (S.Zg * F) - S.Df S.Zg * F := by
    unfold OrderedDerivationSystem.si; ring
  rw [h1, h4, h5, map_sub, map_sub, h3]

/-- Proof of `PCMMassGap.ordered_dual2_and_five_term`. -/
public theorem ordered_dual2_and_five_term_proof :
    (∀ {A : Type*} [CommRing A] (S : OrderedDerivationSystem A) (F : A),
      S.E (S.si * F) = S.E (S.Dg (S.Df F))) ∧
    (∀ {A : Type*} [CommRing A] (S : OrderedDerivationSystem A) (Zu Zw : A),
      S.E (S.si * S.sj Zu Zw) =
        S.E (S.Df Zu * S.Dg Zw + S.Dg Zu * S.Df Zw +
             Zw * S.Dg (S.Df Zu) + Zu * S.Dg (S.Df Zw) -
             S.Dg (S.Df (S.Du Zw)))) ∧
    (∀ {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ),
      (∑ i : Fin m, ∑ j : Fin m, D i j ^ 2) +
        (∑ i : Fin m, ∑ j : Fin m, D i j * D j i) ≤
      2 * ∑ i : Fin m, ∑ j : Fin m, D i j ^ 2) := by
  refine ⟨fun S F => ordered_dual2_aux S F, ?_, ?_⟩
  · intro A _ S Zu Zw
    rw [ordered_dual2_aux S (S.sj Zu Zw)]
    unfold OrderedDerivationSystem.sj
    have hsub_f : S.Df (Zu * Zw - S.Du Zw) = S.Df (Zu * Zw) - S.Df (S.Du Zw) := by
      rw [sub_eq_add_neg, S.Df_add, S.Df_neg, ← sub_eq_add_neg]
    have hsub_g : ∀ x y : A, S.Dg (x - y) = S.Dg x - S.Dg y := fun x y => by
      rw [sub_eq_add_neg, S.Dg_add, S.Dg_neg, ← sub_eq_add_neg]
    rw [hsub_f, hsub_g, S.Df_mul, S.Dg_add, S.Dg_mul, S.Dg_mul]
    congr 1
    ring
  · intro m D
    have hsym : ∑ i : Fin m, ∑ j : Fin m, D j i ^ 2 = ∑ i : Fin m, ∑ j : Fin m, D i j ^ 2 :=
      Finset.sum_comm
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (D i j - D j i) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i : Fin m, ∑ j : Fin m, (D i j - D j i) ^ 2 =
        (∑ i : Fin m, ∑ j : Fin m, D i j ^ 2) -
        2 * (∑ i : Fin m, ∑ j : Fin m, D i j * D j i) +
        (∑ i : Fin m, ∑ j : Fin m, D j i ^ 2) := by
      have h1 : ∀ i j : Fin m, (D i j - D j i) ^ 2 = D i j ^ 2 - 2 * (D i j * D j i) + D j i ^ 2 :=
        fun i j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith

end PCMMassGap.Proofs
