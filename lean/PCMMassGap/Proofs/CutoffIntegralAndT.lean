-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff

/-!
# Section 2.1 Concrete Boundary Cutoff `I_χ ≥ 1 - 16 / B²` (`v1.tex:248–250`)

Proves directly in Lean, with zero external assumptions, the quantitative lower bound on the
2D smooth boundary cutoff integral (`v1.tex:248–250`, `[Liu, §6.6]`):
- `ψ_m(x, y) = (1 - cos^{2m}(π x)) (1 - cos^{2m}(π y))`, `χ_m = ψ_m²`,
- `I_χ(m) = ∫_0^1 ∫_0^1 χ_m(x, y)² dy dx ≥ 1 - 16 / √m`,
- hence for `m = ⌈B⁴⌉` (`B ≥ 1`), `I_χ(m) ≥ 1 - 16 / B²`.
-/

@[expose] public section

namespace PCMMassGap

open MeasureTheory intervalIntegral

/-- Concrete 1D boundary factor `1 - cos^{2m}(π t)` vanishing at `t = 0, 1`. -/
noncomputable def cutoffFactor1D (m : ℕ) (t : ℝ) : ℝ :=
  1 - (Real.cos (Real.pi * t)) ^ (2 * m)

/-- Concrete 2D cutoff `χ_m(x, y) = ψ_m(x, y)² = ((1 - cos^{2m}(π x))(1 - cos^{2m}(π y)))²`
(`v1.tex:248–249`). -/
noncomputable def cutoffChi (m : ℕ) (x y : ℝ) : ℝ :=
  (cutoffFactor1D m x * cutoffFactor1D m y) ^ 2

/-- Concrete 2D cutoff `L²` integral `I_χ(m) = ∫_0^1 ∫_0^1 χ_m(x, y)² dy dx` (`v1.tex:249`). -/
noncomputable def cutoffIntegral (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (cutoffChi m x y) ^ 2

/-- Pointwise bound on `[0, 1/2]`: `(cos(π t))^(2m) ≤ exp(-4 m t²)` for `m ≥ 1`. -/
private lemma cos_even_pow_le_exp {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (Real.cos (Real.pi * t)) ^ (2 * m) ≤ Real.exp (-4 * (m : ℝ) * t ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 ≤ Real.pi * t := by positivity
  have hx1 : Real.pi * t ≤ Real.pi / 2 := by nlinarith
  have hsin_ge : 2 * t ≤ Real.sin (Real.pi * t) := by
    have h1 := Real.mul_le_sin hx0 hx1
    have h2 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [hpi.ne']
    linarith
  have hsin_sq : 4 * t ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by nlinarith
  have hcos_sq : Real.cos (Real.pi * t) ^ 2 ≤ 1 - 4 * t ^ 2 := by
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * t)
    linarith
  have hcos_exp : Real.cos (Real.pi * t) ^ 2 ≤ Real.exp (-4 * t ^ 2) := by
    have hexp := Real.add_one_le_exp (-4 * t ^ 2)
    linarith
  have hpow : (Real.cos (Real.pi * t)) ^ (2 * m) = (Real.cos (Real.pi * t) ^ 2) ^ m := by
    rw [pow_mul]
  rw [hpow]
  calc (Real.cos (Real.pi * t) ^ 2) ^ m
      ≤ (Real.exp (-4 * t ^ 2)) ^ m :=
        pow_le_pow_left₀ (sq_nonneg _) hcos_exp m
    _ = Real.exp ((m : ℝ) * (-4 * t ^ 2)) := (Real.exp_nat_mul (-4 * t ^ 2) m).symm
    _ = Real.exp (-4 * (m : ℝ) * t ^ 2) := by congr 1; ring

/-- Exact 1D upper bound on `[0, 1/2]`:
`∫ t in (0:ℝ)..(1/2), (cos(π t))^(2m) ≤ 1 / √m` for every `m ≥ 1`. -/
public lemma cos_even_pow_integral_half_le {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (Real.cos (Real.pi * t)) ^ (2 * m)) ≤
      1 / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm_ge1
  set δ : ℝ := 1 / (2 * Real.sqrt (m : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcont : Continuous (fun t : ℝ => (Real.cos (Real.pi * t)) ^ (2 * m)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow (2 * m))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := δ) (c := (1 / 2 : ℝ)) (μ := volume)
    (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ (1 / 2))
  rw [← hsplit]
  -- Part 1: `∫_0^δ cos^(2m) ≤ δ = 1 / (2 √m)`
  have hpart1 : (∫ t in (0 : ℝ)..δ, (Real.cos (Real.pi * t)) ^ (2 * m)) ≤ δ := by
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) δ, (Real.cos (Real.pi * t)) ^ (2 * m) ≤ 1 := by
      intro t _
      have habs : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
      have hsq : Real.cos (Real.pi * t) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (Real.pi * t))]
      rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg _) hsq
    calc (∫ t in (0 : ℝ)..δ, (Real.cos (Real.pi * t)) ^ (2 * m))
        ≤ ∫ _t in (0 : ℝ)..δ, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hδ_pos.le (hcont.intervalIntegrable 0 δ)
            intervalIntegrable_const hle
      _ = δ := by simp
  -- Part 2: `∫_δ^(1/2) cos^(2m) ≤ ∫_δ^(1/2) (4 m t²)⁻¹ ≤ 1 / (2 √m)`
  have hpart2 : (∫ t in δ..(1 / 2 : ℝ), (Real.cos (Real.pi * t)) ^ (2 * m)) ≤ δ := by
    let g : ℝ → ℝ := fun t => (4 * (m : ℝ))⁻¹ * t ^ (-2 : ℤ)
    have hg_cont : ContinuousOn g (Set.uIcc δ (1 / 2 : ℝ)) := by
      rw [Set.uIcc_of_le hδ_le]
      refine continuousOn_const.mul ?_
      intro t ht
      have ht_ne : t ≠ 0 := by linarith [ht.1]
      exact (continuousAt_zpow₀ t (-2) (Or.inl ht_ne)).continuousWithinAt
    have hg_int : IntervalIntegrable g volume δ (1 / 2 : ℝ) :=
      hg_cont.intervalIntegrable
    have hdom : ∀ t ∈ Set.Icc δ (1 / 2 : ℝ), (Real.cos (Real.pi * t)) ^ (2 * m) ≤ g t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
      have h1 := cos_even_pow_le_exp (m := m) ht_pos.le ht.2
      have hu_pos : 0 < 4 * (m : ℝ) * t ^ 2 := by positivity
      have hexp_ge : 4 * (m : ℝ) * t ^ 2 ≤ Real.exp (4 * (m : ℝ) * t ^ 2) := by
        have := Real.add_one_le_exp (4 * (m : ℝ) * t ^ 2)
        linarith
      have hinv : Real.exp (-4 * (m : ℝ) * t ^ 2) ≤ (4 * (m : ℝ) * t ^ 2)⁻¹ := by
        have hrew : -4 * (m : ℝ) * t ^ 2 = -(4 * (m : ℝ) * t ^ 2) := by ring
        rw [hrew, Real.exp_neg]
        exact inv_anti₀ hu_pos hexp_ge
      have hg_eq : g t = (4 * (m : ℝ) * t ^ 2)⁻¹ := by
        dsimp only [g]
        rw [zpow_neg, zpow_two, ← sq, ← mul_inv]
      rw [hg_eq]
      exact le_trans h1 hinv
    have hmono := intervalIntegral.integral_mono_on hδ_le
      (hcont.intervalIntegrable δ (1 / 2)) hg_int hdom
    -- Evaluate `∫_δ^(1/2) (4 m)⁻¹ t⁻² dt = (4 m)⁻¹ (δ⁻¹ - 2)` via FTC on `-t⁻¹`
    have hftc : (∫ t in δ..(1 / 2 : ℝ), t ^ (-2 : ℤ)) = δ⁻¹ - 2 := by
      have hderiv : ∀ t ∈ Set.uIcc δ (1 / 2 : ℝ),
          HasDerivAt (fun x : ℝ => -(x⁻¹)) (t ^ (-2 : ℤ)) t := by
        intro t ht
        rw [Set.uIcc_of_le hδ_le] at ht
        have ht_ne : t ≠ 0 := by linarith [ht.1]
        have h1 := (hasDerivAt_inv ht_ne).neg
        convert h1 using 1
        rw [neg_neg, zpow_neg, zpow_two, sq]
      have hpow_int : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℤ)) volume δ (1 / 2 : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hδ_le]
        intro t ht
        have ht_ne : t ≠ 0 := by linarith [ht.1]
        exact (continuousAt_zpow₀ t (-2) (Or.inl ht_ne)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hpow_int]
      norm_num; ring
    have hgeval : (∫ t in δ..(1 / 2 : ℝ), g t) = (4 * (m : ℝ))⁻¹ * (δ⁻¹ - 2) := by
      dsimp only [g]
      rw [intervalIntegral.integral_const_mul, hftc]
    rw [hgeval] at hmono
    have hδ_eval : (4 * (m : ℝ))⁻¹ * (δ⁻¹ - 2) ≤ δ := by
      have hδ_inv : δ⁻¹ = 2 * Real.sqrt (m : ℝ) := by dsimp only [δ]; simp
      rw [hδ_inv]
      have h1 : (4 * (m : ℝ))⁻¹ * (2 * Real.sqrt (m : ℝ) - 2) ≤
          (4 * (m : ℝ))⁻¹ * (2 * Real.sqrt (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (4 * (m : ℝ))⁻¹ * (2 * Real.sqrt (m : ℝ)) = δ := by
        dsimp only [δ]
        have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        field_simp [hm_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]
      linarith
    linarith
  have hsum : δ + δ = 1 / Real.sqrt (m : ℝ) := by dsimp only [δ]; ring
  linarith

/-- Exact 1D integral bound on `[0, 1]`:
`∫ t in (0:ℝ)..1, (cos(π t))^(2m) ≤ 2 / √m` for every `m ≥ 1`. -/
public lemma cos_even_pow_integral_unit_le {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..1, (Real.cos (Real.pi * t)) ^ (2 * m)) ≤
      2 / Real.sqrt (m : ℝ) := by
  have hcont : Continuous (fun t : ℝ => (Real.cos (Real.pi * t)) ^ (2 * m)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow (2 * m))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := 1) (μ := volume)
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)
  rw [← hsplit]
  have hsymm : (∫ t in (1 / 2 : ℝ)..1, (Real.cos (Real.pi * t)) ^ (2 * m)) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (Real.cos (Real.pi * t)) ^ (2 * m) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ => (Real.cos (Real.pi * t)) ^ (2 * m)) (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (d := 1)
    norm_num at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hcos : Real.cos (Real.pi * (1 - t)) = -Real.cos (Real.pi * t) := by
      have h1 : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
      rw [h1, Real.cos_pi_sub]
    rw [hcos, pow_mul, neg_sq, ← pow_mul]
  rw [hsymm]
  have hhalf := cos_even_pow_integral_half_le hm
  have h2 : 1 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) = 2 / Real.sqrt (m : ℝ) := by ring
  linarith

/-- Exact Section 2.1 2D cutoff integral lower bound (`v1.tex:249`):
for every `m ≥ 1`, `1 - 16 / √m ≤ cutoffIntegral m`. -/
public theorem cutoffIntegral_lower {m : ℕ} (hm : 1 ≤ m) :
    1 - 16 / Real.sqrt (m : ℝ) ≤ cutoffIntegral m := by
  have h1d_cont : Continuous (fun t : ℝ => (Real.cos (Real.pi * t)) ^ (2 * m)) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow (2 * m))
  have h1d_le : (∫ t in (0 : ℝ)..1, (Real.cos (Real.pi * t)) ^ (2 * m)) ≤
      2 / Real.sqrt (m : ℝ) := cos_even_pow_integral_unit_le hm
  have hval_bounds : ∀ t : ℝ,
      0 ≤ (Real.cos (Real.pi * t)) ^ (2 * m) ∧ (Real.cos (Real.pi * t)) ^ (2 * m) ≤ 1 := by
    intro t
    rw [pow_mul]
    have habs : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
    have hsq : Real.cos (Real.pi * t) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (Real.pi * t))]
    exact ⟨pow_nonneg (sq_nonneg _) m, pow_le_one₀ (sq_nonneg _) hsq⟩
  have hinner : ∀ x : ℝ,
      1 - 4 * (Real.cos (Real.pi * x)) ^ (2 * m) -
          4 * (∫ y in (0 : ℝ)..1, (Real.cos (Real.pi * y)) ^ (2 * m)) ≤
      ∫ y in (0 : ℝ)..1, (cutoffChi m x y) ^ 2 := by
    intro x
    have hchi_cont : Continuous (fun y : ℝ => (cutoffChi m x y) ^ 2) := by
      unfold cutoffChi cutoffFactor1D
      exact (((continuous_const.mul (continuous_const.sub h1d_cont)).pow 2).pow 2)
    have hlow_int : IntervalIntegrable
        (fun y : ℝ => 1 - 4 * (Real.cos (Real.pi * x)) ^ (2 * m) -
          4 * (Real.cos (Real.pi * y)) ^ (2 * m)) volume 0 1 :=
      (continuous_const.sub (continuous_const.mul h1d_cont)).intervalIntegrable 0 1
    have hpt : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        1 - 4 * (Real.cos (Real.pi * x)) ^ (2 * m) - 4 * (Real.cos (Real.pi * y)) ^ (2 * m) ≤
        (cutoffChi m x y) ^ 2 := by
      intro y _
      unfold cutoffChi cutoffFactor1D
      have hpow4 : (((1 - Real.cos (Real.pi * x) ^ (2 * m)) *
          (1 - Real.cos (Real.pi * y) ^ (2 * m))) ^ 2) ^ 2 =
          ((1 - Real.cos (Real.pi * x) ^ (2 * m)) *
          (1 - Real.cos (Real.pi * y) ^ (2 * m))) ^ 4 := by ring
      rw [hpow4]
      exact cutoff_sq_pointwise_lower (hval_bounds x).1 (hval_bounds x).2
        (hval_bounds y).1 (hval_bounds y).2
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hlow_int (hchi_cont.intervalIntegrable 0 1) hpt
    have heval :
        (∫ y in (0 : ℝ)..1, (1 - 4 * (Real.cos (Real.pi * x)) ^ (2 * m) -
          4 * (Real.cos (Real.pi * y)) ^ (2 * m))) =
        1 - 4 * (Real.cos (Real.pi * x)) ^ (2 * m) -
          4 * (∫ y in (0 : ℝ)..1, (Real.cos (Real.pi * y)) ^ (2 * m)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((h1d_cont.intervalIntegrable 0 1).const_mul 4),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp
    linarith
  have houter_cont : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, (cutoffChi m x y) ^ 2) := by
    have hfact : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (cutoffChi m x y) ^ 2) =
        (cutoffFactor1D m x) ^ 4 * (∫ y in (0 : ℝ)..1, (cutoffFactor1D m y) ^ 4) := by
      intro x
      have hrew : (fun y : ℝ => (cutoffChi m x y) ^ 2) =
          fun y => (cutoffFactor1D m x) ^ 4 * (cutoffFactor1D m y) ^ 4 := by
        ext y; unfold cutoffChi; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    simp_rw [hfact]
    exact ((continuous_const.sub h1d_cont).pow 4).mul continuous_const
  have hlow_outer_int : IntervalIntegrable
      (fun x : ℝ => 1 - 4 * (Real.cos (Real.pi * x)) ^ (2 * m) -
        4 * (∫ y in (0 : ℝ)..1, (Real.cos (Real.pi * y)) ^ (2 * m))) volume 0 1 :=
    ((continuous_const.sub (continuous_const.mul h1d_cont)).sub continuous_const).intervalIntegrable 0 1
  have hmono_outer := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hlow_outer_int (houter_cont.intervalIntegrable 0 1) (fun x _ => hinner x)
  have heval_outer :
      (∫ x in (0 : ℝ)..1, (1 - 4 * (Real.cos (Real.pi * x)) ^ (2 * m) -
        4 * (∫ y in (0 : ℝ)..1, (Real.cos (Real.pi * y)) ^ (2 * m)))) =
      1 - 4 * (∫ x in (0 : ℝ)..1, (Real.cos (Real.pi * x)) ^ (2 * m)) -
        4 * (∫ y in (0 : ℝ)..1, (Real.cos (Real.pi * y)) ^ (2 * m)) := by
    rw [intervalIntegral.integral_sub
        (intervalIntegrable_const.sub ((h1d_cont.intervalIntegrable 0 1).const_mul 4))
        intervalIntegrable_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((h1d_cont.intervalIntegrable 0 1).const_mul 4),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    simp
  unfold cutoffIntegral
  have h8 : 8 * (2 / Real.sqrt (m : ℝ)) = 16 / Real.sqrt (m : ℝ) := by ring
  rw [heval_outer] at hmono_outer
  linarith

/-- Corollary at `m = ⌈B⁴⌉` (`B ≥ 1`): `1 - 16 / B² ≤ cutoffIntegral ⌈B⁴⌉` (`v1.tex:249`). -/
public theorem cutoffIntegral_ceil_B4_lower {B : ℝ} (hB : 1 ≤ B) :
    1 - 16 / B ^ 2 ≤ cutoffIntegral (Nat.ceil (B ^ 4)) := by
  have hm1 : 1 ≤ Nat.ceil (B ^ 4) := by
    have h1 : (1 : ℝ) ≤ B ^ 4 := one_le_pow₀ hB
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle : B ^ 4 ≤ (Nat.ceil (B ^ 4) : ℝ) := Nat.le_ceil (B ^ 4)
      rw [h0] at hle; norm_num at hle; linarith)
  have hB4_le : B ^ 4 ≤ (Nat.ceil (B ^ 4) : ℝ) := Nat.le_ceil (B ^ 4)
  have hB2_le : B ^ 2 ≤ Real.sqrt (Nat.ceil (B ^ 4) : ℝ) := by
    have h1 : B ^ 2 = Real.sqrt ((B ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hdiv : 16 / Real.sqrt (Nat.ceil (B ^ 4) : ℝ) ≤ 16 / B ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hB2_le
  have hlow := cutoffIntegral_lower hm1
  linarith

end PCMMassGap
