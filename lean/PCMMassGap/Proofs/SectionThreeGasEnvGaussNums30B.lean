-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussBase30B
import Mathlib

/-!
# Section 3, the gas of one step: `exp (-c R)` against the powers of `tiny`

In the regime of the constants `exp (-c R)` with a constant `c` that depends on `L` and the operators only is
smaller than every power of `exp (-R ^ (3 / 4))`, also after multiplication with powers of `R` and `p` and with
`√b`.
-/

@[expose] public section

namespace PCMMassGap

open Filter Classical

/-- The comparison in the variable `R`. -/
lemma envq_eventually_R {A c s : ℝ} (hc : 0 < c) (N : ℕ) :
    ∀ᶠ y : ℝ in atTop, A * (y ^ s * (3 * Real.exp (y ^ (1 / 2 : ℝ)))) * Real.exp (-(c * y)) ≤
      Real.exp (-(N * y ^ (3 / 4 : ℝ))) := by
  have hsmall : ∀ (q δ : ℝ), q < 1 → 0 < δ → ∀ᶠ y : ℝ in atTop, y ^ q ≤ δ * y := fun q δ hq hδ => by
    have h1 := (tendsto_rpow_neg_atTop (y := 1 - q) (by linarith)).eventually_le_const hδ
    filter_upwards [h1, eventually_gt_atTop 0] with y hy hy0
    calc y ^ q = y ^ (-(1 - q)) * y := by
          conv_rhs => rw [← Real.rpow_one y, ← Real.rpow_mul hy0.le, ← Real.rpow_add hy0]
          congr 1; ring
      _ ≤ δ * y := mul_le_mul_of_nonneg_right hy hy0.le
  filter_upwards [hsmall (1 / 2) (c / 4) (by norm_num) (by positivity),
    hsmall (3 / 4) (c / (4 * (N + 1))) (by norm_num) (by positivity),
    eventually_power_exp s (b := c / 2) (by positivity) (3 * A), eventually_gt_atTop 0] with y h1 h2 h3 hy
  have h4 : (N : ℝ) * y ^ (3 / 4 : ℝ) ≤ c / 4 * y := by
    have h5 : (0 : ℝ) ≤ y ^ (3 / 4 : ℝ) := Real.rpow_nonneg hy.le _
    calc (N : ℝ) * y ^ (3 / 4 : ℝ) ≤ (N + 1) * y ^ (3 / 4 : ℝ) := by nlinarith
      _ ≤ (N + 1) * (c / (4 * (N + 1)) * y) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  calc A * (y ^ s * (3 * Real.exp (y ^ (1 / 2 : ℝ)))) * Real.exp (-(c * y))
      = 3 * A * (y ^ s * Real.exp (-(c / 2) * y)) * Real.exp (y ^ (1 / 2 : ℝ) - c / 2 * y) := by
        have e1 : Real.exp (-(c * y)) * Real.exp (y ^ (1 / 2 : ℝ)) =
            Real.exp (-(c / 2) * y) * Real.exp (y ^ (1 / 2 : ℝ) - c / 2 * y) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ = 3 * A * y ^ s * (Real.exp (-(c * y)) * Real.exp (y ^ (1 / 2 : ℝ))) := by ring
          _ = _ := by rw [e1]; ring
    _ ≤ 1 * Real.exp (y ^ (1 / 2 : ℝ) - c / 2 * y) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ ≤ _ := by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith)

theorem envq_nums (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (A c : ∀ (L : ℕ), ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ) (hc : ∀ L fam, 6 ≤ L → 0 < c L fam)
    (k N : ℕ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => 1 ≤ 𝒟.p ∧ 𝒟.tiny 1 ≤ 1 / 4 ∧
      A 𝒟.L 𝒟.fam * ((𝒟.R : ℝ) ^ k * 𝒟.p ^ k * (1 + Real.sqrt 𝒟.b)) *
        Real.exp (-(c 𝒟.L 𝒟.fam * 𝒟.R)) ≤ 𝒟.tiny 1 ^ N := by
  refine ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL _ _ fam _ _ B => ?_⟩⟩
  refine ⟨0, 0, fun Cadm P _ hP => ?_⟩
  have hγ := gas_blockGamma_nonneg M L
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hrad : Tendsto (fun x : ℝ => (radX x : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun x => le_radX x) (tendsto_pow_atTop two_ne_zero)
  have hev := ((hrad.comp hlog).eventually
    (envq_eventually_R (A := |A L fam|) (s := (k : ℝ) + P / 2 * k) (hc L fam hL) N)).and
    ((hlog.eventually_ge_atTop 1).and (((hrad.comp hlog).eventually_ge_atTop 4).and (eventually_gt_atTop 1)))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists _ _ b hb1 hb2 S _ Nn _ => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hH₀ H' hH'
  simp only [Function.comp] at e1 e3
  set x := Real.log (H' + blockGamma M L) with hx
  set y : ℝ := (radX x : ℝ) with hy
  have hH : 0 < H' + blockGamma M L := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy : x ≤ y ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (le_radX x)
  have hp : x ^ P ≤ y ^ (P / 2) := by
    calc x ^ P ≤ (y ^ (1 / 2 : ℝ)) ^ P := Real.rpow_le_rpow hx0.le hxy hP
      _ = _ := by rw [← Real.rpow_mul hy0.le]; congr 1; ring
  have hp1 : 1 ≤ x ^ P := Real.one_le_rpow e2 hP
  have hsq : 1 + Real.sqrt b ≤ 3 * Real.exp (y ^ (1 / 2 : ℝ)) := by
    have h1 : Real.sqrt b ≤ 2 * Real.exp (y ^ (1 / 2 : ℝ)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h2 : H' + blockGamma M L = Real.exp x := (Real.exp_log hH).symm
      have h3 : Real.exp x ≤ Real.exp (y ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        push_cast; linarith
      rw [mul_pow]
      nlinarith [Real.exp_pos x]
    have h2 := Real.one_le_exp (Real.rpow_nonneg hy0.le (1 / 2 : ℝ))
    linarith
  have htiny : ∀ n : ℕ, Real.exp (-(((1 : ℕ) : ℝ) * y ^ (3 / 4 : ℝ))) ^ n = Real.exp (-(n * y ^ (3 / 4 : ℝ))) :=
    fun n => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨hp1, ?_, ?_⟩
  · change Real.exp (-(((1 : ℕ) : ℝ) * y ^ (3 / 4 : ℝ))) ≤ 1 / 4
    have h1 : (2 : ℝ) ≤ y ^ (3 / 4 : ℝ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2 * (3 / 4) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_mul (by norm_num) _ _
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) e3) (by norm_num)
    calc Real.exp (-(((1 : ℕ) : ℝ) * y ^ (3 / 4 : ℝ))) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, one_div]
          refine inv_anti₀ (by norm_num) ?_
          have h2 := Real.add_one_le_exp (1 : ℝ)
          have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [h3]; nlinarith
  · change A L fam * (y ^ k * (x ^ P) ^ k * (1 + Real.sqrt b)) * Real.exp (-(c L fam * y)) ≤
      Real.exp (-(((1 : ℕ) : ℝ) * y ^ (3 / 4 : ℝ))) ^ N
    rw [htiny]
    refine le_trans ?_ e1
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : y ^ k * (x ^ P) ^ k ≤ y ^ ((k : ℝ) + P / 2 * k) := by
      rw [Real.rpow_add hy0, Real.rpow_natCast, Real.rpow_mul hy0.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hp k) (by positivity)
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 hsq (by positivity) (by positivity)) (abs_nonneg _)

end PCMMassGap
