-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexBase30B
import Mathlib

/-!
# Section 3, the gas of one step: the scales for the smooth vertices

`envv_nums`: the relations `EnvNums` hold in the regime of the constants. The relations that do not involve the
numbers `A` and `c` come from `gas_nums`, the others from `envg_rest`. All of them are read in the variable `x = log H`.
-/

@[expose] public section

namespace PCMMassGap

open Filter Classical

lemma envg_radX_tendsto : Tendsto (fun x : ℝ => (radX x : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun x => le_radX x) (tendsto_pow_atTop two_ne_zero)

/-- A fractional power is far below a linear function. -/
lemma envg_rad_frac {a : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, (radX x : ℝ) ^ (3 / 4 : ℝ) ≤ a * radX x := by
  have h1 := envg_radX_tendsto
  have h2 := h1.eventually ((tendsto_rpow_neg_atTop (y := 1 / 4) (by norm_num)).eventually (ge_mem_nhds ha))
  filter_upwards [h2, h1.eventually (eventually_gt_atTop 0)] with x h3 h4
  have h5 : (radX x : ℝ) ^ (3 / 4 : ℝ) = (radX x : ℝ) ^ (-(1 / 4) : ℝ) * (radX x : ℝ) ^ (1 : ℝ) := by
    rw [← Real.rpow_add h4]; norm_num
  rw [h5, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right h3 h4.le

/-- A tail beats every power of `R` and the coupling. -/
lemma envg_rad_tail {A c : ℝ} (hc : 0 < c) (n : ℕ) : ∀ᶠ x : ℝ in atTop,
    2 * Real.exp x * (A * (radX x : ℝ) ^ n) * Real.exp (-(c * radX x)) ≤
      Real.exp (-((radX x : ℝ) ^ (3 / 4 : ℝ))) := by
  have h1 := envg_radX_tendsto
  have h2 := h1.eventually (eventually_power_exp (n : ℝ) (b := c / 2) (by positivity) (2 * A))
  filter_upwards [h2, envg_rad_frac (a := c / 4) (by positivity), h1.eventually (eventually_ge_atTop 1)] with x h3 h5 h6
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

/-- The same with the range `R / 1000` of the cut kernels. -/
lemma envg_kernel_tail {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (n : ℕ) : ∀ᶠ x : ℝ in atTop,
    2 * Real.exp x * (A * ((radX x : ℝ) ^ n * Real.exp (-(c * (kernelRange (radX x) : ℝ))))) ≤
      Real.exp (-((radX x : ℝ) ^ (3 / 4 : ℝ))) := by
  filter_upwards [envg_rad_tail (A := A * Real.exp c) (c := c / 1000) (by positivity) n] with x h1
  refine le_trans ?_ h1
  have h5 : (radX x : ℝ) ≤ 1000 * ((kernelRange (radX x) : ℝ) + 1) := by
    have : radX x ≤ 1000 * (kernelRange (radX x) + 1) := by unfold kernelRange; omega
    exact_mod_cast this
  have h6 : Real.exp (-(c * (kernelRange (radX x) : ℝ))) ≤ Real.exp c * Real.exp (-(c / 1000 * radX x)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left h5 hc.le]
  calc 2 * Real.exp x * (A * ((radX x : ℝ) ^ n * Real.exp (-(c * (kernelRange (radX x) : ℝ)))))
      ≤ 2 * Real.exp x * (A * ((radX x : ℝ) ^ n * (Real.exp c * Real.exp (-(c / 1000 * radX x))))) := by gcongr
    _ = _ := by ring

/-- The square of a cutoff. -/
lemma envg_cut_sq (P x : ℝ) : cutX P x ^ 2 = Real.exp (-x) * (x ^ P) ^ 2 := by
  unfold cutX
  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- A cubic vertex with the coupling is below `H ^ (-2/5)`. -/
lemma envg_vertex (P : ℝ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : ∀ᶠ x : ℝ in atTop,
    A * ((radX x : ℝ) ^ n * (2 * Real.exp x * cutX P x ^ 3)) ≤ Real.exp x ^ (-(2 / 5 : ℝ)) := by
  filter_upwards [eventually_power_exp (2 * n + 3 * P) (b := 1 / 10) (by norm_num) (2 * A * 2 ^ n),
    eventually_ge_atTop 1] with x h1 hx
  have hx0 : 0 < x := by linarith
  have h2 : (radX x : ℝ) ^ n ≤ 2 ^ n * x ^ (2 * (n : ℝ)) := by
    calc (radX x : ℝ) ^ n ≤ (2 * x ^ 2) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le hx) n
      _ = 2 ^ n * x ^ (2 * (n : ℝ)) := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast x (2 * n)]; push_cast; ring_nf
  have h3 : 2 * Real.exp x * cutX P x ^ 3 =
      2 * (x ^ (3 * P) * (Real.exp (-(1 / 10) * x) * Real.exp (-(2 / 5) * x))) := by
    have e1 : (x ^ P) ^ 3 = x ^ (3 * P) := by
      rw [← Real.rpow_natCast (x ^ P), ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
    have e2 : Real.exp x * Real.exp (-(x / 2)) ^ 3 = Real.exp (-(1 / 10) * x) * Real.exp (-(2 / 5) * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    unfold cutX
    rw [mul_pow, e1, ← e2]; ring
  have h4 : Real.exp x ^ (-(2 / 5 : ℝ)) = Real.exp (-(2 / 5) * x) := by rw [← Real.exp_mul]; congr 1; ring
  rw [h3, h4]
  have h5 : 0 ≤ x ^ (3 * P) := Real.rpow_nonneg hx0.le _
  calc A * ((radX x : ℝ) ^ n * (2 * (x ^ (3 * P) * (Real.exp (-(1 / 10) * x) * Real.exp (-(2 / 5) * x)))))
      ≤ A * (2 ^ n * x ^ (2 * (n : ℝ)) * (2 * (x ^ (3 * P) * (Real.exp (-(1 / 10) * x) * Real.exp (-(2 / 5) * x))))) := by
        gcongr
    _ = 2 * A * 2 ^ n * (x ^ (2 * (n : ℝ) + 3 * P) * Real.exp (-(1 / 10) * x)) * Real.exp (-(2 / 5) * x) := by
        rw [Real.rpow_add hx0]; ring
    _ ≤ 1 * Real.exp (-(2 / 5) * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := one_mul _

/-- The coupling times a cutoff beats `R ^ 2`. -/
lemma envg_rad {P : ℝ} (hP : 0 ≤ P) : ∀ᶠ x : ℝ in atTop, (radX x : ℝ) ^ 2 ≤ Real.exp x / 2 * cutX P x := by
  filter_upwards [eventually_power_exp 4 (b := 1 / 2) (by norm_num) 8, eventually_ge_atTop 1] with x h1 hx
  have h2 : (radX x : ℝ) ^ 2 ≤ 4 * x ^ 4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le hx) 2).trans (le_of_eq (by ring))
  have h3 : x ^ (4 : ℝ) = x ^ 4 := Real.rpow_natCast x 4
  have h4 : 8 * x ^ 4 ≤ Real.exp (x / 2) := by
    rw [h3, show -(1 / 2) * x = -(x / 2) by ring, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv,
      div_le_one (Real.exp_pos _)] at h1
    exact h1
  have h5 : Real.exp (x / 2) ≤ Real.exp x * cutX P x := by
    unfold cutX
    rw [← mul_assoc, ← Real.exp_add, show x + -(x / 2) = x / 2 by ring]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_rpow hx hP)
  linarith

/-- Beyond the range of the cut kernels a mask is true for every configuration. -/
lemma envg_rad_mask {P N k l : ℝ} (hP : 0 ≤ P) (hk : 0 < k) (hl : 0 < l) : ∀ᶠ x : ℝ in atTop,
    2 * N ≤ cutX P x * Real.exp ((radX x : ℝ) / k / l) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (l * k), eventually_ge_atTop (4 * N)] with x h1 h2 h3
  have hx0 : 0 < x := by linarith
  have h4 : 1 ≤ x ^ P := Real.one_le_rpow h1 hP
  have h5 : x ≤ (radX x : ℝ) / k / l := by
    rw [le_div_iff₀ hl, le_div_iff₀ hk]
    have := le_radX x
    nlinarith
  have h6 : Real.exp (x / 2) ≤ cutX P x * Real.exp ((radX x : ℝ) / k / l) := by
    unfold cutX
    calc Real.exp (x / 2) = Real.exp (-(x / 2)) * 1 * Real.exp x := by
          rw [mul_one, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have h7 := Real.add_one_le_exp (x / 2)
  linarith

/-- A cap of the lists may be enlarged. -/
lemma envg_cap_mono {M : PCMGroupRep} {σ : ℝ} {P : CanonLists M σ} {B B' : ℝ} (h : P.CapLe B) (hB : B ≤ B') :
    P.CapLe B' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.trans hB, h2.trans hB, h3.trans hB, h4.trans hB, h5.trans hB, h6.trans hB, h7.trans hB⟩

/-- The relations of `EnvNums` that involve `A`, `c` or the cap of the lists. -/
theorem envg_rest (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (n : ℕ) (A c : EnvConst M) (hc : ∀ (L : ℕ) [NeZero L] fam spec B, 0 < c L fam spec B) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∃ B : ℝ, 𝒟.d0 = d0 ∧ 0 ≤ B ∧
      (∀ p, 𝒟.spec.b_wt p = smoothL5BumpWeight 𝒟.L p) ∧ 𝒟.lists.CapLe B ∧
      max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B) ≤ 𝒟.R ∧ 1000 * 𝒟.L ≤ kernelRange 𝒟.R ∧ 1 ≤ 𝒟.H ∧
      max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B) * ((𝒟.R : ℝ) ^ n * 𝒟.t) ≤ 1 ∧ 1 ≤ 𝒟.b * 𝒟.t ^ 2 ∧
      (𝒟.R : ℝ) ^ 2 ≤ 𝒟.b * 𝒟.t ∧
      max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B) * ((𝒟.R : ℝ) ^ n * 𝒟.envTail (c 𝒟.L 𝒟.fam 𝒟.spec B)) ≤ 𝒟.t ^ 2 ∧
      max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B) * ((𝒟.R : ℝ) ^ n * (𝒟.b * 𝒟.t ^ 3)) ≤ 𝒟.H ^ (-(2 / 5 : ℝ)) ∧
      max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B) * ((𝒟.R : ℝ) ^ n * (𝒟.b * 𝒟.envTail (c 𝒟.L 𝒟.fam 𝒟.spec B))) ≤ 𝒟.tiny 1 ∧
      2 * Real.sqrt M.repDim ≤ 𝒟.t' * Real.exp ((𝒟.R : ℝ) / (1000 * 𝒟.L) / maskLen 𝒟.fam) := by
  refine ⟨1, 0, one_pos, fun W D _ _ δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL hLL _ fam _ _ B₀ => ?_⟩⟩
  refine ⟨0, 1, fun Cadm P _ hP => ?_⟩
  have hP0 : 0 ≤ P := by linarith
  have hγ := gas_blockGamma_nonneg M L
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hℓ : 0 < maskLen fam := div_pos (by norm_num) fam.hm_op
  set B := max B₀ 0 with hB
  set A₁ := max 1 (A L fam (groupSpec M hM L hL δ hδ hδ_le) B) with hA₁
  set c₁ := c L fam (groupSpec M hM L hL δ hδ hδ_le) B with hc₁
  have hc0 : 0 < c₁ := hc L fam _ B
  have hA1 : 1 ≤ A₁ := le_max_left _ _
  have hA0 : 0 ≤ A₁ := by linarith
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M L)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hev := (hlog.eventually (eventually_rad_pow P A₁ hA0 n)).and
    ((hlog.eventually (envg_kernel_tail hA0 hc0 n)).and
    ((hlog.eventually (envg_vertex P hA0 n)).and
    ((hlog.eventually (envg_rad hP0)).and
    ((hlog.eventually (eventually_rad_ge (max A₁ (1000000 * L)))).and
    ((hlog.eventually (eventually_ge_atTop 2)).and
    ((Real.tendsto_log_atTop.eventually (envg_rad_mask (N := Real.sqrt M.repDim) (k := 1000 * L) hP0
      (by positivity) hℓ)).and
    ((radX_shift hγ).and (eventually_gt_atTop 1))))))))
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.1 hev
  refine ⟨H₀, fun H' hH' h lists hcap _ b hb1 hb2 S _ N _ => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, ⟨e8, -⟩, e9⟩ := hH₀ H' hH'
  have hH'0 : 0 < H' := by linarith
  have hH0 : 0 < H' + blockGamma M L := by linarith
  have ht : terminalCutoff P (H' + blockGamma M L) = cutX P (Real.log (H' + blockGamma M L)) := terminalCutoff_eq hH0
  have hexp : Real.exp (Real.log (H' + blockGamma M L)) = H' + blockGamma M L := Real.exp_log hH0
  have hR : (levelRad (H' + blockGamma M L) : ℝ) = (radX (Real.log (H' + blockGamma M L)) : ℝ) := rfl
  set x := Real.log (H' + blockGamma M L) with hx
  have hx0 : 0 < x := by linarith
  have hcut : 0 < cutX P x := cutX_pos hx0
  have hb0 : 0 < b := by linarith
  have hxP : 2 ≤ x ^ P := by
    calc (2 : ℝ) ≤ x := e6
      _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ P := Real.rpow_le_rpow_of_exponent_le (by linarith) hP
  have hsq : 4 * Real.exp (-x) ≤ cutX P x ^ 2 := by
    rw [envg_cut_sq, mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
  have hRn : 0 ≤ (radX x : ℝ) ^ n := by positivity
  have htail0 : 0 ≤ A₁ * ((radX x : ℝ) ^ n * Real.exp (-(c₁ * (kernelRange (radX x) : ℝ)))) := by positivity
  refine ⟨B, rfl, le_max_right _ _, fun p => rfl, envg_cap_mono hcap (le_max_left _ _), (le_max_left _ _).trans e5,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 1000 * L ≤ kernelRange (radX x)
    have h1 : 1000000 * L ≤ radX x := by exact_mod_cast (le_max_right _ _).trans e5
    unfold kernelRange; omega
  · change 1 ≤ H' + blockGamma M L; linarith
  · change A₁ * ((radX x : ℝ) ^ n * terminalCutoff P (H' + blockGamma M L)) ≤ 1
    rw [ht]; exact e1
  · change 1 ≤ b * terminalCutoff P (H' + blockGamma M L) ^ 2
    rw [ht]
    have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 : ℝ) ≤ Real.exp x / 2 * (4 * Real.exp (-x)) := by linarith
      _ ≤ b * cutX P x ^ 2 := by
          refine mul_le_mul ?_ hsq (by positivity) hb0.le
          rw [hexp]; exact hb1
  · change (radX x : ℝ) ^ 2 ≤ b * terminalCutoff P (H' + blockGamma M L)
    rw [ht]
    refine e4.trans (mul_le_mul_of_nonneg_right ?_ hcut.le)
    rw [hexp]; exact hb1
  · change A₁ * ((radX x : ℝ) ^ n * Real.exp (-(c₁ * (kernelRange (radX x) : ℝ)))) ≤
      terminalCutoff P (H' + blockGamma M L) ^ 2
    rw [ht]
    have h1 : Real.exp (-((radX x : ℝ) ^ (3 / 4 : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 := e2.trans h1
    have h3 : A₁ * ((radX x : ℝ) ^ n * Real.exp (-(c₁ * (kernelRange (radX x) : ℝ)))) ≤ Real.exp (-x) := by
      rw [Real.exp_neg x, ← one_div, le_div_iff₀ (Real.exp_pos x)]
      nlinarith [mul_nonneg htail0 (Real.exp_pos x).le]
    linarith [Real.exp_pos (-x)]
  · change A₁ * ((radX x : ℝ) ^ n * (b * terminalCutoff P (H' + blockGamma M L) ^ 3)) ≤
      (H' + blockGamma M L) ^ (-(2 / 5 : ℝ))
    rw [ht]
    rw [hexp] at e3
    refine le_trans ?_ e3
    gcongr
  · change A₁ * ((radX x : ℝ) ^ n * (b * Real.exp (-(c₁ * (kernelRange (radX x) : ℝ))))) ≤
      Real.exp (-(((1 : ℕ) : ℝ) * (radX x : ℝ) ^ (3 / 4 : ℝ)))
    rw [Nat.cast_one, one_mul]
    rw [hexp] at e2
    refine le_trans ?_ e2
    calc A₁ * ((radX x : ℝ) ^ n * (b * Real.exp (-(c₁ * (kernelRange (radX x) : ℝ)))))
        = b * (A₁ * ((radX x : ℝ) ^ n * Real.exp (-(c₁ * (kernelRange (radX x) : ℝ))))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb2 htail0
  · change 2 * Real.sqrt M.repDim ≤ terminalCutoff P H' * Real.exp ((radX x : ℝ) / (1000 * L) / maskLen fam)
    rw [terminalCutoff_eq hH'0]
    refine e7.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (cutX_pos (Real.log_pos e9)).le)
    have h1 : (radX (Real.log H') : ℝ) ≤ radX x := by exact_mod_cast e8
    gcongr

/-- **The scales.** All relations of `EnvNums` hold in the regime, for any numbers `A` and `c > 0` that depend on `L`,
the operators, the observation and the cap of the lists, and for any power of `R`. -/
theorem envv_nums (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (n : ℕ) (A c : EnvConst M) (hc : ∀ (L : ℕ) [NeZero L] fam spec B, 0 < c L fam spec B) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∃ B : ℝ, K.For 𝒟.fam ∧ 𝒟.d0 = d0 ∧ 0 ≤ B ∧
      𝒟.EnvNums T B (max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B)) (c 𝒟.L 𝒟.fam 𝒟.spec B) n := by
  refine ((gas_nums M hM T ch K d0 σ 1 fun _ _ => 1).and (envg_rest M hM T ch K d0 σ n A c hc)).mono ?_
  rintro 𝒟 ⟨hN, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨B, hN.fam_for, h1, h2,
    { T_eq := hN.T_eq, six_le := hN.six_le, hist := hN.hist, prec := hN.prec, weights := h3, lists := h4
      one_le_A := le_max_left _ _, A_le_R := h5, rng := h6, R'_le := hN.R'_le, R_le := hN.R_le, one_le_H := h7
      t_pos := hN.t_pos, t'_pos := hN.t'_pos, t'_le := hN.t'_le, t_le := hN.t_le, b_pos := hN.b_pos
      p_pos := hN.p_pos, noise := hN.noise, small := h8, one_le := h9, rad := h10, tail := h11, vertex := h12
      defect := h13, mask := h14 }⟩

end PCMMassGap
