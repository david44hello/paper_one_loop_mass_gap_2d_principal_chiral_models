-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasNums30B
import Mathlib

/-!
# Section 3, the gas of one step: scales for the opened defaults

`v1.tex` lines 1041-1066. Relations between the scales that the opened defaults need, and the payment of a failed
test by the Gaussian growth.

* `envd_nums`: the relations hold in the regime of the constants, for numbers that may depend on the noise
  threshold, the tube radius, `L` and the operators.
* `envd_pay`: if `∑ |Z|²` is at least `64 R⁴ p`, all losses are paid by `exp(R⁻⁴ ∑ |Z|²)`.
-/

@[expose] public section

namespace PCMMassGap

open Filter Classical

/-- Relations between the scales of one step. `A₀` is fixed before `W` and `L`, and `A` before `Cadm`, `P` and
the level. -/
structure GasData.EnvdNums {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (hM : IsSimpleNonAbelianModel M)
    (r₀ A₀ A : ℝ) : Prop where
  chart_r : 𝒟.chart.r₀ = r₀
  spec_eq : ∃ (δ : ℝ) (hL : 6 ≤ 𝒟.L) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2),
    𝒟.spec = groupSpec M hM 𝒟.L hL δ hδ hδ_le ∧ 𝒟.spec.δ = δ
  A₀_le_L : A₀ ≤ 𝒟.L
  A₀_le_W : A₀ ≤ 𝒟.W
  one_le_W : 1 ≤ 𝒟.W
  one_le_R : (1 : ℝ) ≤ 𝒟.R
  one_le_p : 1 ≤ 𝒟.p
  t_pos : 0 < 𝒟.t
  t_le_one : 𝒟.t ≤ 1
  rate : A * (𝒟.R : ℝ) ^ 4 ≤ 𝒟.p
  field : A * (𝒟.R : ℝ) ^ 4 * 𝒟.p ≤ 𝒟.b
  far : A * Real.exp (-((𝒟.R : ℝ) / A)) ≤ 𝒟.t'
  width : 𝒟.p ^ 2 ≤ 2 * (𝒟.b * 𝒟.t ^ 2)
  small : A * ((𝒟.R : ℝ) ^ 20 * 𝒟.t) ≤ 1
  pow : A * ((𝒟.R : ℝ) ^ 96 * (𝒟.t⁻¹) ^ 24) ≤ Real.exp 𝒟.p

/-- The number `p` beats `A R⁴`. -/
lemma envd_eventually_rate {P A : ℝ} (hP : 9 ≤ P) (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, A * (radX x : ℝ) ^ 4 ≤ x ^ P := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (16 * A)] with x h1 hx
  have hx0 : 0 < x := by linarith
  calc A * (radX x : ℝ) ^ 4 ≤ A * (2 * x ^ 2) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le h1) 4) hA
    _ = 16 * A * x ^ 8 := by ring
    _ ≤ x * x ^ 8 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = x ^ (9 : ℝ) := by rw [← pow_succ']; exact (Real.rpow_natCast x 9).symm
    _ ≤ x ^ P := Real.rpow_le_rpow_of_exponent_le h1 hP

/-- The coupling beats `A R⁴ p`. -/
lemma envd_eventually_field (P : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, A * (radX x : ℝ) ^ 4 * x ^ P ≤ Real.exp x / 2 := by
  filter_upwards [eventually_ge_atTop 1, eventually_power_exp (8 + P) one_pos (32 * A)] with x h1 hx
  have hx0 : 0 < x := by linarith
  have h2 : x ^ (8 + P) = x ^ 8 * x ^ P := by
    rw [Real.rpow_add hx0]; congr 1; exact Real.rpow_natCast x 8
  rw [h2, neg_one_mul, Real.exp_neg] at hx
  have h3 : 32 * A * (x ^ 8 * x ^ P) ≤ Real.exp x := by
    have h4 := mul_le_mul_of_nonneg_right hx (Real.exp_pos x).le
    rwa [one_mul, mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel₀ (Real.exp_pos x).ne', mul_one,
      ← mul_assoc] at h4
  have h5 : 0 ≤ x ^ P := Real.rpow_nonneg hx0.le _
  calc A * (radX x : ℝ) ^ 4 * x ^ P ≤ A * (2 * x ^ 2) ^ 4 * x ^ P :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le h1) 4) hA) h5
    _ = 32 * A * (x ^ 8 * x ^ P) / 2 := by ring
    _ ≤ _ := by linarith

/-- Every power of `R` and of `1 / t` is below `exp p`. -/
lemma envd_eventually_pow {P A : ℝ} (hP : 9 ≤ P) (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, A * ((radX x : ℝ) ^ 96 * ((cutX P x)⁻¹) ^ 24) ≤ Real.exp (x ^ P) := by
  filter_upwards [eventually_ge_atTop 2, eventually_power_exp 192 one_pos (A * 2 ^ 96)] with x h2 hx
  have h1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h3 : (cutX P x)⁻¹ ≤ Real.exp (x / 2) := by
    unfold cutX
    rw [mul_inv, ← Real.exp_neg, neg_neg]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by linarith)))
  have h4 : ((cutX P x)⁻¹) ^ 24 ≤ Real.exp (12 * x) := by
    refine (pow_le_pow_left₀ (inv_nonneg.mpr (cutX_pos hx0).le) h3 24).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h5 : (radX x : ℝ) ^ 96 ≤ 2 ^ 96 * x ^ 192 := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le h1) 96).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]
  have h6 : A * 2 ^ 96 * x ^ 192 ≤ Real.exp x := by
    have h7 : x ^ (192 : ℝ) = x ^ 192 := Real.rpow_natCast x 192
    rw [h7, neg_one_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)] at hx
    exact hx
  have h8 : 13 * x ≤ x ^ P := by
    calc 13 * x ≤ x ^ 8 * x := by
          refine mul_le_mul_of_nonneg_right ?_ hx0.le
          calc (13 : ℝ) ≤ 2 ^ 8 := by norm_num
            _ ≤ x ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
      _ = x ^ (9 : ℝ) := by rw [← pow_succ]; exact (Real.rpow_natCast x 9).symm
      _ ≤ x ^ P := Real.rpow_le_rpow_of_exponent_le h1 hP
  calc A * ((radX x : ℝ) ^ 96 * ((cutX P x)⁻¹) ^ 24)
      ≤ A * ((2 ^ 96 * x ^ 192) * Real.exp (12 * x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h5 h4 (pow_nonneg (inv_nonneg.mpr (cutX_pos hx0).le) _)
          (by positivity)) hA
    _ = A * 2 ^ 96 * x ^ 192 * Real.exp (12 * x) := by ring
    _ ≤ Real.exp x * Real.exp (12 * x) := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = Real.exp (13 * x) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr h8

/-- The scales in the regime of the constants. -/
theorem envd_nums (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (A₀ : ℝ) (A : ℝ → ℝ → ∀ (L : ℕ), ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 =>
      𝒟.EnvdNums hM ch.r₀ A₀ (max 1 (A 𝒟.W 𝒟.spec.δ 𝒟.L 𝒟.fam)) := by
  refine ⟨max 1 A₀, 0, zero_lt_one.trans_le (le_max_left _ _), fun W D hW _ δ hδ hδ_le =>
    ⟨max 16 ⌈A₀⌉₊, le_max_left _ _, fun L hL neL hLL _ fam hfam _ B => ?_⟩⟩
  refine ⟨0, 9, fun Cadm P _ hP => ?_⟩
  have hP0 : 0 ≤ P := by linarith
  have hγ := gas_blockGamma_nonneg M L
  set A₁ := max 1 (A W δ L fam) with hA₁
  have hA1 : 1 ≤ A₁ := le_max_left _ _
  have hA0 : 0 ≤ A₁ := by linarith
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hev := (hlog.eventually (envd_eventually_rate hP hA0)).and
    ((hlog.eventually (envd_eventually_field P hA0)).and
    ((hlog.eventually (envd_eventually_pow hP hA0)).and
    ((hlog.eventually (eventually_rad_pow P A₁ hA0 20)).and
    ((hlog.eventually (eventually_rad_tail P (2 * A₁) hP0 (by linarith) (c := A₁⁻¹) (by positivity))).and
    ((hlog.eventually (eventually_rad_pow P 1 zero_le_one 0)).and
    ((hlog.eventually (eventually_ge_atTop 1)).and
    ((eventually_cutoff_ratio hP0 hγ).and (eventually_gt_atTop 1))))))))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists _ _ b hb1 _ S _ N _ => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, ⟨e8, -⟩, e9⟩ := hH₀ H' hH'
  have hH0 : 0 < H' + blockGamma M L := by linarith
  set x := Real.log (H' + blockGamma M L) with hx
  have hx0 : 0 < x := by linarith
  have ht : terminalCutoff P (H' + blockGamma M L) = cutX P x := terminalCutoff_eq hH0
  have hc0 := cutX_pos (P := P) hx0
  have hcc : cutX P x ≤ 1 := by simpa using e6
  have hR1 : (1 : ℝ) ≤ radX x := by have := le_radX x; nlinarith
  have hxP : 1 ≤ x ^ P := Real.one_le_rpow e7 hP0
  refine
    { chart_r := rfl, spec_eq := ⟨δ, hL, hδ, hδ_le, rfl, rfl⟩
      A₀_le_L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hLL)
      A₀_le_W := (le_max_right _ _).trans hW, one_le_W := (le_max_left _ _).trans hW
      one_le_R := hR1, one_le_p := hxP, t_pos := ?_, t_le_one := ?_, rate := e1, field := ?_, far := ?_
      width := ?_, small := ?_, pow := ?_ }
  · change 0 < terminalCutoff P (H' + blockGamma M L); rw [ht]; exact hc0
  · change terminalCutoff P (H' + blockGamma M L) ≤ 1; rw [ht]; exact hcc
  · refine e2.trans ?_
    rw [hx, Real.exp_log hH0]; exact hb1
  · change A₁ * Real.exp (-((radX x : ℝ) / A₁)) ≤ terminalCutoff P H'
    rw [ht] at e8
    have h1 : Real.exp (-((radX x : ℝ) / A₁)) ≤ Real.exp (-(A₁⁻¹ * x ^ 2)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (le_radX x) (by positivity)
    have h2 : Real.exp (-(A₁⁻¹ * x ^ 2)) ≤ (radX x : ℝ) ^ 2 * Real.exp (-(A₁⁻¹ * x ^ 2)) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hR1)
    have h3 : cutX P x ^ 2 ≤ cutX P x := by rw [sq]; exact mul_le_of_le_one_left hc0.le hcc
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith : 0 ≤ 2 * A₁)
    linarith
  · change (x ^ P) ^ 2 ≤ 2 * (b * terminalCutoff P (H' + blockGamma M L) ^ 2)
    have h1 : terminalCutoff P (H' + blockGamma M L) ^ 2 = (H' + blockGamma M L)⁻¹ * (x ^ P) ^ 2 := by
      rw [ht, cutX, mul_pow, ← Real.exp_nat_mul]
      congr 1
      rw [show ((2 : ℕ) : ℝ) * -(x / 2) = -x by push_cast; ring, Real.exp_neg, hx, Real.exp_log hH0]
    rw [h1]
    have h2 : (1 : ℝ) ≤ 2 * (b * (H' + blockGamma M L)⁻¹) := by
      have h3 := mul_le_mul_of_nonneg_right hb1 (inv_pos.mpr hH0).le
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ hH0.ne'] at h3
      linarith
    calc (x ^ P) ^ 2 = 1 * (x ^ P) ^ 2 := (one_mul _).symm
      _ ≤ 2 * (b * (H' + blockGamma M L)⁻¹) * (x ^ P) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by ring
  · change A₁ * ((radX x : ℝ) ^ 20 * terminalCutoff P (H' + blockGamma M L)) ≤ 1
    rw [ht]; exact e4
  · change A₁ * ((radX x : ℝ) ^ 96 * ((terminalCutoff P (H' + blockGamma M L))⁻¹) ^ 24) ≤ Real.exp (x ^ P)
    rw [ht]; exact e3

/-- **Payment.** The loss of eight derivatives, with the factor `exp(R m)` for angles of size `m`, is paid by the
growth if `S = ∑ |Z|²` is at least `64 R⁴ p`. -/
lemma envd_pay {R p b t A c m S : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) (hb : 0 < b) (ht : 0 < t) (hA : 64 ≤ A)
    (hcA : 8 * c ≤ A) (hfield : A * R ^ 4 * p ≤ b) (hsmall : A * (R ^ 20 * t) ≤ 1)
    (hpow : A * (R ^ 96 * (t⁻¹) ^ 24) ≤ Real.exp p) (hrate : A * R ^ 4 ≤ p)
    (hS : 64 * R ^ 4 * p ≤ S) (hm : m ≤ c * (R ^ 9 * t) + Real.sqrt b⁻¹ * Real.sqrt S) :
    A * (R ^ 12 * Real.exp (R * m) * (t⁻¹) ^ 3) ^ 8 ≤
      Real.exp (-(2 * p)) / 2 * Real.exp ((R ^ 4)⁻¹ * S) := by
  have hR0 : 0 < R := by linarith
  have hR4 : 0 < R ^ 4 := by positivity
  have hS0 : 0 ≤ S := le_trans (by positivity) hS
  set z := Real.sqrt b⁻¹ * Real.sqrt S with hz
  have hz0 : 0 ≤ z := by positivity
  have hz2 : z ^ 2 = b⁻¹ * S := by
    rw [hz, mul_pow, Real.sq_sqrt (inv_pos.mpr hb).le, Real.sq_sqrt hS0]
  -- the first part of the angle
  have h1 : 8 * R * (c * (R ^ 9 * t)) ≤ 1 := by
    have h2 : R ^ 10 * t ≤ R ^ 20 * t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by norm_num)) ht.le
    calc 8 * R * (c * (R ^ 9 * t)) = 8 * c * (R ^ 10 * t) := by ring
      _ ≤ A * (R ^ 20 * t) := mul_le_mul hcA h2 (by positivity) (by linarith)
      _ ≤ 1 := hsmall
  -- the second part
  have hbR : 64 * R ^ 8 ≤ b := by
    calc 64 * R ^ 8 = 64 * R ^ 4 * R ^ 4 := by ring
      _ ≤ A * R ^ 4 * p := by
          have h3 : R ^ 4 ≤ p := le_trans (by nlinarith) hrate
          exact mul_le_mul (mul_le_mul_of_nonneg_right hA hR4.le) h3 hR4.le (by positivity)
      _ ≤ b := hfield
  have h2 : 8 * R * z ≤ (R ^ 4)⁻¹ * S / 8 + 2 := by
    have h3 : (R ^ 4)⁻¹ * S = b / R ^ 4 * z ^ 2 := by rw [hz2]; field_simp
    rw [h3]
    have h4 : 64 * R ^ 4 ≤ b / R ^ 4 := by
      rw [le_div_iff₀ hR4]
      calc 64 * R ^ 4 * R ^ 4 = 64 * R ^ 8 := by ring
        _ ≤ b := hbR
    have h5 : 64 * R ^ 2 ≤ b / R ^ 4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by norm_num)) (by norm_num)).trans h4
    have h6 : 64 * R ^ 2 * z ^ 2 ≤ b / R ^ 4 * z ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg z)
    nlinarith [sq_nonneg (2 * R * z - 1)]
  have hR4S : 64 * p ≤ (R ^ 4)⁻¹ * S := by
    rw [inv_mul_eq_div, le_div_iff₀ hR4]; linarith
  have h7 : 8 * (R * m) ≤ 3 + (R ^ 4)⁻¹ * S / 8 := by
    have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8 * R)
    linarith
  have h8 : A * (R ^ 12 * Real.exp (R * m) * (t⁻¹) ^ 3) ^ 8 =
      A * (R ^ 96 * (t⁻¹) ^ 24) * Real.exp (8 * (R * m)) := by
    rw [show Real.exp (8 * (R * m)) = Real.exp (R * m) ^ 8 by rw [← Real.exp_nat_mul]; norm_num]
    ring
  have h9 : (1 : ℝ) / 2 ≥ Real.exp (-1) := by
    rw [Real.exp_neg, ge_iff_le, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    norm_num at this ⊢
    exact this
  rw [h8]
  calc A * (R ^ 96 * (t⁻¹) ^ 24) * Real.exp (8 * (R * m))
      ≤ Real.exp p * Real.exp (3 + (R ^ 4)⁻¹ * S / 8) :=
        mul_le_mul hpow (Real.exp_le_exp.mpr h7) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (p + (3 + (R ^ 4)⁻¹ * S / 8)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(2 * p) + (-1) + (R ^ 4)⁻¹ * S) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-(2 * p)) * Real.exp (-1) * Real.exp ((R ^ 4)⁻¹ * S) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_left h9 (Real.exp_pos (-(2 * p))).le
        linarith

/-- The size of a letter is paid as well. -/
lemma envd_pay_one {R p S : ℝ} (hR : 1 ≤ R) (hp : 1 ≤ p) (hS : 64 * R ^ 4 * p ≤ S) :
    1 ≤ Real.exp (-(2 * p)) / 2 * Real.exp ((R ^ 4)⁻¹ * S) := by
  have hR4 : 0 < R ^ 4 := by positivity
  have hR4S : 64 * p ≤ (R ^ 4)⁻¹ * S := by
    rw [inv_mul_eq_div, le_div_iff₀ hR4]; linarith
  have h1 : (2 : ℝ) ≤ Real.exp (-(2 * p) + (R ^ 4)⁻¹ * S) := by
    have := Real.add_one_le_exp (-(2 * p) + (R ^ 4)⁻¹ * S)
    linarith
  rw [Real.exp_add] at h1
  linarith

end PCMMassGap
