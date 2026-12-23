-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasNums30B
public import PCMMassGap.Proofs.MarginalLawAndClampedHistory30B
import Mathlib

/-!
# Section 3, the gas of one step: scales of the tails, of the theta term and of the old errors

`envo_nums`: further relations between the scales in the regime of the constants, and the data of the class.
-/

@[expose] public section

namespace PCMMassGap

open Filter Classical

/-- Relations between the scales for the letters of `env_old`. `A` and `c` depend on `L` and on the operators only, `n`
is a fixed power of `R`. -/
structure GasData.EnvoNums {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (A c : ℝ) (n : ℕ) : Prop where
  L_ge : 16 ≤ 𝒟.L
  D_ge : 300 ≤ 𝒟.D
  c_pos : 0 < c
  t_eq : 𝒟.t = terminalCutoff 𝒟.P 𝒟.H
  cls : InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  nrm : 𝒟.N.For 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  per : ∀ m : ℕ, 𝒟.Period m → LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L) ∧ 64 * 𝒟.R ≤ m
  H_ge : 1 ≤ 𝒟.H
  /-- An old error is small. -/
  cap : A * errCap 𝒟.H ≤ 1
  /-- The term with theta. -/
  theta : A * ((𝒟.R : ℝ) ^ n * (𝒟.H ^ (-(2 : ℝ)) * 𝒟.t ^ 2)) ≤ 𝒟.H ^ (-(5 / 2 : ℝ))
  /-- A tail beats every power of the scales. -/
  tail : 𝒟.b * (A * (𝒟.R : ℝ) ^ n) * Real.exp (-(c * 𝒟.R)) ≤ Real.exp (-(20 * (𝒟.R : ℝ) ^ (3 / 4 : ℝ)))
  /-- The load of a tail grows slower than its distance. -/
  rate : 4 * (𝒟.R : ℝ) ^ (3 / 4 : ℝ) ≤ c * 𝒟.R'
  /-- A mask reads bonds within `R' / 2` only. -/
  mask : 2 * Real.sqrt M.repDim ≤ 4 * 𝒟.t' * Real.exp ((𝒟.R' / 2 : ℝ) / maskLen 𝒟.fam)

lemma envo_blockGamma_pos (M : PCMGroupRep) {L : ℕ} (hL : 2 ≤ L) : 0 < blockGamma M L := by
  unfold blockGamma
  have h1 : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
  have h2 := M.cG_pos
  positivity

lemma envo_radX_tendsto : Tendsto (fun x : ℝ => (radX x : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun x => le_radX x) (tendsto_pow_atTop two_ne_zero)

/-- A fractional power is far below a linear function. -/
lemma envo_rad_frac {a : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, (radX x : ℝ) ^ (3 / 4 : ℝ) ≤ a * radX x := by
  have h1 := envo_radX_tendsto
  have h2 := h1.eventually ((tendsto_rpow_neg_atTop (y := 1 / 4) (by norm_num)).eventually (ge_mem_nhds ha))
  filter_upwards [h2, h1.eventually (eventually_gt_atTop 0)] with x h3 h4
  have h5 : (radX x : ℝ) ^ (3 / 4 : ℝ) = (radX x : ℝ) ^ (-(1 / 4) : ℝ) * (radX x : ℝ) ^ (1 : ℝ) := by
    rw [← Real.rpow_add h4]; norm_num
  rw [h5, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right h3 h4.le

/-- A tail beats every power of the scales and the coupling. -/
lemma envo_rad_tail {A c : ℝ} (hc : 0 < c) (n : ℕ) : ∀ᶠ x : ℝ in atTop,
    2 * Real.exp x * (A * (radX x : ℝ) ^ n) * Real.exp (-(c * radX x)) ≤
      Real.exp (-(20 * (radX x : ℝ) ^ (3 / 4 : ℝ))) := by
  have h1 := envo_radX_tendsto
  have h2 := h1.eventually (eventually_power_exp (n : ℝ) (b := c / 2) (by positivity) (2 * A))
  filter_upwards [h2, envo_rad_frac (a := c / 80) (by positivity), envo_rad_frac (a := c / 4) (by positivity),
    h1.eventually (eventually_ge_atTop 1)] with x h3 h4 h5 h6
  set R : ℝ := (radX x : ℝ) with hR
  have h7 : x ≤ R ^ (3 / 4 : ℝ) := by
    calc x ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (le_radX x)
      _ = R ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow R
      _ ≤ R ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h6 (by norm_num)
  rw [Real.rpow_natCast] at h3
  calc 2 * Real.exp x * (A * R ^ n) * Real.exp (-(c * R))
      = 2 * A * (R ^ n * Real.exp (-(c / 2) * R)) * Real.exp (x - c / 2 * R) := by
        rw [show -(c * R) = -(c / 2) * R + (-(c / 2 * R)) by ring, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    _ ≤ 1 * Real.exp (x - c / 2 * R) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ ≤ _ := by
        rw [one_mul]
        refine Real.exp_le_exp.mpr ?_
        linarith

/-- The term with theta. -/
lemma envo_rad_theta (P : ℝ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : ∀ᶠ x : ℝ in atTop,
    A * ((radX x : ℝ) ^ n * (Real.exp x ^ (-(2 : ℝ)) * cutX P x ^ 2)) ≤ Real.exp x ^ (-(5 / 2 : ℝ)) := by
  filter_upwards [eventually_power_exp (2 * n + 2 * P) (b := 1 / 2) (by norm_num) (A * 2 ^ n), eventually_ge_atTop 1]
    with x h1 hx
  have hx0 : 0 < x := by linarith
  have h2 : (radX x : ℝ) ^ n ≤ 2 ^ n * x ^ (2 * (n : ℝ)) := by
    calc (radX x : ℝ) ^ n ≤ (2 * x ^ 2) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le hx) n
      _ = 2 ^ n * x ^ (2 * (n : ℝ)) := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast x (2 * n)]; push_cast; ring_nf
  have h3 : Real.exp x ^ (-(2 : ℝ)) * cutX P x ^ 2 =
      x ^ (2 * P) * (Real.exp (-(1 / 2) * x) * Real.exp (-(5 / 2) * x)) := by
    have e1 : (x ^ P) ^ 2 = x ^ (2 * P) := by
      rw [← Real.rpow_natCast (x ^ P), ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
    have e2 : Real.exp x ^ (-(2 : ℝ)) * Real.exp (-(x / 2)) ^ 2 =
        Real.exp (-(1 / 2) * x) * Real.exp (-(5 / 2) * x) := by
      rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    unfold cutX
    rw [mul_pow, e1, ← mul_assoc, e2, mul_comm]
  have h4 : Real.exp x ^ (-(5 / 2 : ℝ)) = Real.exp (-(5 / 2) * x) := by rw [← Real.exp_mul]; congr 1; ring
  rw [h3, h4]
  have h5 : 0 ≤ x ^ (2 * P) := Real.rpow_nonneg hx0.le _
  calc A * ((radX x : ℝ) ^ n * (x ^ (2 * P) * (Real.exp (-(1 / 2) * x) * Real.exp (-(5 / 2) * x))))
      ≤ A * (2 ^ n * x ^ (2 * (n : ℝ)) * (x ^ (2 * P) * (Real.exp (-(1 / 2) * x) * Real.exp (-(5 / 2) * x)))) := by
        gcongr
    _ = A * 2 ^ n * (x ^ (2 * (n : ℝ) + 2 * P) * Real.exp (-(1 / 2) * x)) * Real.exp (-(5 / 2) * x) := by
        rw [Real.rpow_add hx0]; ring
    _ ≤ 1 * Real.exp (-(5 / 2) * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := one_mul _

/-- Beyond a multiple of `R'` a mask is true for every configuration. -/
lemma envo_rad_mask {P N ℓ : ℝ} (hP : 0 ≤ P) (hℓ : 0 < ℓ) : ∀ᶠ x : ℝ in atTop,
    2 * N ≤ 4 * cutX P x * Real.exp ((radX x / 2 : ℝ) / ℓ) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * ℓ), eventually_ge_atTop N] with x h1 h2 h3
  have hx0 : 0 < x := by linarith
  have h4 : 1 ≤ x ^ P := Real.one_le_rpow h1 hP
  have h5 : x ≤ (radX x / 2 : ℝ) / ℓ := by
    rw [le_div_iff₀ hℓ, le_div_iff₀ two_pos]
    have := le_radX x
    nlinarith
  have h6 : Real.exp (x / 2) ≤ cutX P x * Real.exp ((radX x / 2 : ℝ) / ℓ) := by
    unfold cutX
    calc Real.exp (x / 2) = Real.exp (-(x / 2)) * 1 * Real.exp x := by
          rw [mul_one, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have h7 := Real.add_one_le_exp (x / 2)
  nlinarith

theorem envo_nums (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (n : ℕ) (A c : ∀ (L : ℕ), ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ) (hc : ∀ L fam, 1 ≤ L → 0 < c L fam) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.EnvoNums (max 1 (A 𝒟.L 𝒟.fam)) (c 𝒟.L 𝒟.fam) n := by
  refine ⟨1, 300, one_pos, fun W D _ hD δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL hLL hdy fam hfam _ B => ?_⟩⟩
  refine ⟨64, 0, fun Cadm P hC hP => ?_⟩
  have hγ0 := gas_blockGamma_nonneg M L
  have hγ : 0 < blockGamma M L := envo_blockGamma_pos M (by omega)
  set A₁ := max 1 (A L fam) with hA₁
  have hA1 : 1 ≤ A₁ := le_max_left _ _
  have hA0 : 0 ≤ A₁ := by linarith
  have hc1 : 0 < c L fam := hc L fam (by omega)
  have hℓ : 0 < maskLen fam := div_pos (by norm_num) fam.hm_op
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hev := (hlog.eventually (eventually_power_exp 0 (b := 2.05) (by norm_num) A₁)).and
    ((hlog.eventually (envo_rad_theta P hA0 n)).and
    ((hlog.eventually (envo_rad_tail (A := A₁) hc1 n)).and
    ((hlog.eventually (envo_rad_frac (a := c L fam / 8) (by positivity))).and
    ((Real.tendsto_log_atTop.eventually (envo_rad_mask (N := Real.sqrt M.repDim) hP hℓ)).and
    ((radX_shift hγ0).and ((eventually_ge_atTop 8).and (eventually_ge_atTop (blockGamma M L))))))))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists _ _ b _ hb2 S hS N hN => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, ⟨-, e7⟩, e8, e9⟩ := hH₀ H' hH'
  have hH'0 : 0 < H' := by linarith
  have hH0 : 0 < H' + blockGamma M L := by linarith
  have ht : terminalCutoff P (H' + blockGamma M L) = cutX P (Real.log (H' + blockGamma M L)) := terminalCutoff_eq hH0
  have hexp : Real.exp (Real.log (H' + blockGamma M L)) = H' + blockGamma M L := Real.exp_log hH0
  rw [hexp] at e2 e3
  refine
    { L_ge := hLL, D_ge := hD, c_pos := hc1, t_eq := rfl, cls := hS, nrm := hN, per := ?_, H_ge := ?_
      cap := ?_, theta := ?_, tail := ?_, rate := ?_, mask := ?_ }
  · intro m hm
    have hq : ∃ q : ℕ, 1 ≤ q ∧ L = 2 ^ q := by
      obtain ⟨q, hq⟩ := hdy
      refine ⟨q, ?_, hq⟩
      by_contra h0
      have h00 : q = 0 := by omega
      rw [h00] at hq; omega
    refine ⟨isAdmittedPeriodAt_step_transfer (S := H' + blockGamma M L) (by linarith) hγ (by linarith)
      (by linarith) hL hq hm, ?_⟩
    have h1 := hm.2
    have h2 : (64 : ℝ) * (levelRad (H' + blockGamma M L) : ℝ) ≤ m :=
      (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)).trans h1
    exact_mod_cast h2
  · change 1 ≤ H' + blockGamma M L; linarith
  · change A₁ * (H' + blockGamma M L) ^ (-(2.05 : ℝ)) ≤ 1
    rw [Real.rpow_zero, one_mul] at e1
    rwa [Real.rpow_def_of_pos hH0, mul_comm (Real.log _)]
  · change A₁ * ((radX (Real.log (H' + blockGamma M L)) : ℝ) ^ n * ((H' + blockGamma M L) ^ (-(2 : ℝ)) *
      terminalCutoff P (H' + blockGamma M L) ^ 2)) ≤ (H' + blockGamma M L) ^ (-(5 / 2 : ℝ))
    rw [ht]; exact e2
  · change b * (A₁ * (radX (Real.log (H' + blockGamma M L)) : ℝ) ^ n) *
      Real.exp (-(c L fam * (radX (Real.log (H' + blockGamma M L)) : ℝ))) ≤
        Real.exp (-(20 * (radX (Real.log (H' + blockGamma M L)) : ℝ) ^ (3 / 4 : ℝ)))
    refine le_trans ?_ e3
    gcongr
  · change 4 * (radX (Real.log (H' + blockGamma M L)) : ℝ) ^ (3 / 4 : ℝ) ≤ c L fam * (levelRad H' : ℝ)
    have h1 : (radX (Real.log (H' + blockGamma M L)) : ℝ) ≤ 2 * (levelRad H' : ℝ) := by exact_mod_cast e7
    nlinarith
  · change 2 * Real.sqrt M.repDim ≤ 4 * terminalCutoff P H' * Real.exp ((levelRad H' / 2 : ℝ) / maskLen fam)
    rw [terminalCutoff_eq hH'0]; exact e5

end PCMMassGap
