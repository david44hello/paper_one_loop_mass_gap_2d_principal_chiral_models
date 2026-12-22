-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexMain30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexWindow30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexCut30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexNums30B
public import PCMMassGap.Proofs.SectionThreeGasVac30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsMove30B
public import PCMMassGap.Proofs.SectionThreeVacuumLoc30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
import Mathlib

/-!
# Section 3, the vacuum part: a vertex on configurations with larger bond chords

The normalized angles of the comparison differ by up to `√R' (log H')^P` along a bond. So the chords are at most the
output cutoff for the exponent `P + 2`, but not for `P`. The estimates of the gas for the exponent `P + 2` control the
angles and the vertex on these configurations, and the cutoffs for the exponent `P` are smooth functions of the angles.

* `vacl_env_nums`, `vacl_mean_along`, `vacl_env_small`: the scales and the predicted angles.
* `vacl_wide_jet`: a vertex times cutoffs at a level `ρ` between `t` and `R t`.
* `vacl_letter_wide`: size of the vertices of the step on configurations with bond chords below the larger cutoff.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

set_option linter.unusedVariables false

variable {M : PCMGroupRep}

/-! ### 1. The scales and the predicted angles -/

/-- A cubic vertex with the coupling is below `H ^ (-19/40)`. -/
lemma vacl_vertex_size (P : ℝ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : ∀ᶠ x : ℝ in atTop,
    A * ((radX x : ℝ) ^ n * (2 * Real.exp x * cutX P x ^ 3)) ≤ Real.exp x ^ (-(19 / 40 : ℝ)) := by
  filter_upwards [eventually_power_exp (2 * n + 3 * P) (b := 1 / 40) (by norm_num) (2 * A * 2 ^ n),
    eventually_ge_atTop 1] with x h1 hx
  have hx0 : 0 < x := by linarith
  have h2 : (radX x : ℝ) ^ n ≤ 2 ^ n * x ^ (2 * (n : ℝ)) := by
    calc (radX x : ℝ) ^ n ≤ (2 * x ^ 2) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le hx) n
      _ = 2 ^ n * x ^ (2 * (n : ℝ)) := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast x (2 * n)]; push_cast; ring_nf
  have h3 : 2 * Real.exp x * cutX P x ^ 3 =
      2 * (x ^ (3 * P) * (Real.exp (-(1 / 40) * x) * Real.exp (-(19 / 40) * x))) := by
    have e1 : (x ^ P) ^ 3 = x ^ (3 * P) := by
      rw [← Real.rpow_natCast (x ^ P), ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
    have e2 : Real.exp x * Real.exp (-(x / 2)) ^ 3 = Real.exp (-(1 / 40) * x) * Real.exp (-(19 / 40) * x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    unfold cutX
    rw [mul_pow, e1, ← e2]; ring
  have h4 : Real.exp x ^ (-(19 / 40 : ℝ)) = Real.exp (-(19 / 40) * x) := by rw [← Real.exp_mul]; congr 1; ring
  rw [h3, h4]
  have h5 : 0 ≤ x ^ (3 * P) := Real.rpow_nonneg hx0.le _
  calc A * ((radX x : ℝ) ^ n * (2 * (x ^ (3 * P) * (Real.exp (-(1 / 40) * x) * Real.exp (-(19 / 40) * x)))))
      ≤ A * (2 ^ n * x ^ (2 * (n : ℝ)) * (2 * (x ^ (3 * P) * (Real.exp (-(1 / 40) * x) * Real.exp (-(19 / 40) * x))))) := by
        gcongr
    _ = 2 * A * 2 ^ n * (x ^ (2 * (n : ℝ) + 3 * P) * Real.exp (-(1 / 40) * x)) * Real.exp (-(19 / 40) * x) := by
        rw [Real.rpow_add hx0]; ring
    _ ≤ 1 * Real.exp (-(19 / 40) * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := one_mul _

set_option maxHeartbeats 800000 in
/-- **The relations between the scales hold in a frame.** -/
theorem vacl_env_nums {hM : IsSimpleNonAbelianModel M} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {K : O4Consts} {d0 σ : ℝ} {L₀ : ℕ} {fr : VacFrame M} (hfr : fr.Ok hM T K d0 L₀)
    (hL₀ : 1350 * K.C_hist / K.m_op ^ 2 ≤ L₀) {B : ℝ} (hB : 1 ≤ B) (Cadm : ℝ) {P : ℝ} (hP : 1 ≤ P) (n : ℕ)
    (A₁ A₂ A₃ : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ H' : ℝ in atTop,
      ∀ (h : ℕ) (b : ℝ) (lists lists' : CanonLists M σ) (al ka : ℝ),
        (fr.data Cadm P H' h b lists lists' al ka).Depth B →
        ∀ ch : LieChart M (fr.data Cadm P H' h b lists lists' al ka).T,
          ((fr.data Cadm P H' h b lists lists' al ka).gas ch).Nums T K (max 1 A₁) 1 ∧
          ((fr.data Cadm P H' h b lists lists' al ka).gas ch).EnvNums T B (max 1 A₂) c n ∧
          A₃ * (((fr.data Cadm P H' h b lists lists' al ka).R : ℝ) ^ n *
            (b * (fr.data Cadm P H' h b lists lists' al ka).t ^ 3)) ≤ H' ^ (-(19 / 40 : ℝ)) := by
  have hP0 : 0 ≤ P := by linarith
  have hL6 : 6 ≤ fr.L := le_trans (by norm_num) hfr.L_16
  have hL0 : (0 : ℝ) < fr.L := by exact_mod_cast (by omega : 0 < fr.L)
  have hγ := gas_blockGamma_nonneg M fr.L
  have hℓ : 0 < maskLen fr.fam := div_pos (by norm_num) fr.fam.hm_op
  have hmu : 0 < fr.fam.m_op := fr.fam.hm_op
  have hcL := holePrecLowerConst_pos hL6
  set A := max (max 1 A₁) (max (max 1 A₂) (max |A₃| (2 / holePrecLowerConst fr.L))) with hA
  have hA1 : max 1 A₁ ≤ A := le_max_left _ _
  have hA2 : max 1 A₂ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : |A₃| ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA4 : 2 / holePrecLowerConst fr.L ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAone : 1 ≤ A := (le_max_left _ _).trans hA1
  have hA0 : 0 ≤ A := by linarith
  have h1A1 : 1 ≤ max 1 A₁ := le_max_left _ _
  have h1A2 : 1 ≤ max 1 A₂ := le_max_left _ _
  have hhist : fr.fam.C_hist / (fr.fam.m_op ^ 2 * (fr.L : ℝ)) ≤ 1 / 1350 := by
    obtain ⟨h1, -, -, -, -, h6, -⟩ := hfr.consts
    rw [h1, h6, div_le_div_iff₀ (by have := K.m_op_pos; positivity) (by norm_num)]
    have h7 : 1350 * K.C_hist / K.m_op ^ 2 ≤ fr.L := hL₀.trans (by exact_mod_cast hfr.L_le)
    rw [div_le_iff₀ (by have := K.m_op_pos; positivity)] at h7
    linarith
  have hlog : Tendsto (fun H' : ℝ => Real.log (H' + blockGamma M fr.L)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  filter_upwards [hlog.eventually (eventually_rad_pow P A hA0 1), hlog.eventually (eventually_rad_pow P A hA0 0),
    hlog.eventually (eventually_rad_pow P A hA0 n),
    hlog.eventually (eventually_kernel_tail (P := P) (A := 2 * A) (c := fr.fam.m_op / fr.L) hP0 (by linarith)
      (by positivity)),
    hlog.eventually (eventually_kernel_tail (P := P) (A := famKExpConst fr.fam) (c := fr.fam.m_op * 4) hP0
      (le_trans (sq_nonneg fr.fam.C_M) (le_max_right _ _)) (by positivity)),
    hlog.eventually (envg_kernel_tail hA0 hc n), hlog.eventually (envg_vertex P hA0 n),
    hlog.eventually (vacl_vertex_size P hA0 n), hlog.eventually (envg_rad hP0),
    Real.tendsto_log_atTop.eventually (eventually_rad_ge (max A (1000000 * fr.L))),
    hlog.eventually (eventually_ge_atTop 2), eventually_cutoff_ratio hP0 hγ,
    Real.tendsto_log_atTop.eventually (envg_rad_mask (N := Real.sqrt M.repDim) (k := 1000 * fr.L) hP0
      (by positivity) hℓ), radX_shift hγ, eventually_gt_atTop 1] with
    H' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 h b lists lists' al ka hD ch
  have hb1 : (H' + blockGamma M fr.L) / 2 ≤ b := hD.b_low
  have hb2 : b ≤ 2 * (H' + blockGamma M fr.L) := hD.b_up
  have hH'0 : 0 < H' := by linarith
  have hH0 : 0 < H' + blockGamma M fr.L := by linarith
  have ht : terminalCutoff P (H' + blockGamma M fr.L) = cutX P (Real.log (H' + blockGamma M fr.L)) := terminalCutoff_eq hH0
  have hexp : Real.exp (Real.log (H' + blockGamma M fr.L)) = H' + blockGamma M fr.L := Real.exp_log hH0
  have ht' : 0 < terminalCutoff P H' := by rw [terminalCutoff_eq hH'0]; exact cutX_pos (Real.log_pos e15)
  set x := Real.log (H' + blockGamma M fr.L) with hx
  have hx0 : 0 < x := by linarith
  have hcut : 0 < cutX P x := cutX_pos hx0
  have hb0 : 0 < b := by linarith
  have hR' : (radX (Real.log H') : ℝ) ≤ radX x := by exact_mod_cast e14.1
  have hAR : A ≤ (radX x : ℝ) := (le_max_left _ _).trans (e10.trans hR')
  have hAR' : A ≤ (radX (Real.log H') : ℝ) := (le_max_left _ _).trans e10
  have hxP : 2 ≤ x ^ P := by
    calc (2 : ℝ) ≤ x := e11
      _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ P := Real.rpow_le_rpow_of_exponent_le (by linarith) hP
  have hsq : 4 * Real.exp (-x) ≤ cutX P x ^ 2 := by
    rw [envg_cut_sq, mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
  have hRn : 0 ≤ (radX x : ℝ) ^ n := by positivity
  have htail0 : 0 ≤ (radX x : ℝ) ^ n * Real.exp (-(c * (kernelRange (radX x) : ℝ))) := by positivity
  have hprec : famKExpConst fr.fam * Real.exp (-(fr.fam.m_op * (4 * (kernelRange (radX x) : ℝ)))) ≤
      holePrecLowerConst fr.L / 2 := by
    rw [show fr.fam.m_op * (4 * (kernelRange (radX x) : ℝ)) = fr.fam.m_op * 4 * (kernelRange (radX x) : ℝ) by ring]
    refine e5.trans ?_
    rw [pow_zero, one_mul] at e2
    have h1 : 2 / holePrecLowerConst fr.L * cutX P x ≤ 1 := (mul_le_mul_of_nonneg_right hA4 hcut.le).trans e2
    rw [div_mul_eq_mul_div, div_le_one hcL] at h1
    linarith
  have hnoise : Real.sqrt b⁻¹ * x ^ P ≤ 2 * terminalCutoff P (H' + blockGamma M fr.L) := by
    unfold terminalCutoff
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx0 P).le
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq : ((H' + blockGamma M fr.L) ^ (-(1 / 2 : ℝ))) ^ 2 = (H' + blockGamma M fr.L)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
      norm_num
      exact Real.rpow_neg_one _
    rw [mul_pow, hsq, show (2 : ℝ) ^ 2 = 4 by norm_num]
    calc b⁻¹ ≤ ((H' + blockGamma M fr.L) / 2)⁻¹ := inv_anti₀ (by linarith) hb1
      _ ≤ 4 * (H' + blockGamma M fr.L)⁻¹ := by
          rw [inv_div, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by norm_num) (inv_pos.mpr hH0).le
  have hweights : ∀ p, fr.spec.b_wt p = smoothL5BumpWeight fr.L p := by
    obtain ⟨hL, δ, hδ, hδ_le, hspec⟩ := hfr.spec_eq
    intro p; rw [hspec]; rfl
  have hrng : 1000 * fr.L ≤ kernelRange (radX x) := by
    have h1 : 1000000 * fr.L ≤ radX x := by exact_mod_cast (le_max_right _ _).trans (e10.trans hR')
    unfold kernelRange; omega
  refine ⟨?_, ?_, ?_⟩
  · refine
      { T_eq := hfr.T_eq, fam_for := hfr.consts, six_le := hL6, hist := hhist, one_le_A := h1A1
        A_le_R := hA1.trans hAR, A_le_R' := hA1.trans hAR', R'_le := e14.1, R_le := e14.2
        t_pos := ?_, t'_pos := ht', t'_le := e12.2, t_le := e12.1, small := ?_, tail := ?_, prec := hprec
        b_pos := hb0, p_pos := Real.rpow_pos_of_pos hx0 P, noise := hnoise }
    · change 0 < terminalCutoff P (H' + blockGamma M fr.L); rw [ht]; exact hcut
    · change max 1 A₁ * ((radX x : ℝ) ^ 1 * terminalCutoff P (H' + blockGamma M fr.L)) ≤ 1
      rw [ht]
      exact (mul_le_mul_of_nonneg_right hA1 (by positivity)).trans e1
    · change max 1 A₁ * cutTail fr.fam.m_op (kernelRange (radX x)) fr.L ≤ terminalCutoff P H'
      have h1 : cutTail fr.fam.m_op (kernelRange (radX x)) fr.L =
          Real.exp (-(fr.fam.m_op / fr.L * (kernelRange (radX x) : ℝ))) := by
        unfold cutTail; congr 2; ring
      have h2 := e12.1
      rw [ht] at h2
      rw [h1]
      have h3 : max 1 A₁ * Real.exp (-(fr.fam.m_op / fr.L * (kernelRange (radX x) : ℝ))) ≤
          A * Real.exp (-(fr.fam.m_op / fr.L * (kernelRange (radX x) : ℝ))) :=
        mul_le_mul_of_nonneg_right hA1 (Real.exp_pos _).le
      linarith
  · refine
      { T_eq := hfr.T_eq, six_le := hL6, hist := hhist, prec := hprec, weights := hweights, lists := hD.cap
        one_le_A := h1A2, A_le_R := hA2.trans hAR, rng := hrng, R'_le := e14.1, R_le := e14.2
        one_le_H := ?_, t_pos := ?_, t'_pos := ht', t'_le := e12.2, t_le := e12.1, b_pos := hb0
        p_pos := Real.rpow_pos_of_pos hx0 P, noise := hnoise, small := ?_, one_le := ?_, rad := ?_
        tail := ?_, vertex := ?_, defect := ?_, mask := ?_ }
    · change 1 ≤ H' + blockGamma M fr.L; linarith
    · change 0 < terminalCutoff P (H' + blockGamma M fr.L); rw [ht]; exact hcut
    · change max 1 A₂ * ((radX x : ℝ) ^ n * terminalCutoff P (H' + blockGamma M fr.L)) ≤ 1
      rw [ht]
      exact (mul_le_mul_of_nonneg_right hA2 (by positivity)).trans e3
    · change 1 ≤ b * terminalCutoff P (H' + blockGamma M fr.L) ^ 2
      rw [ht]
      have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (1 : ℝ) ≤ Real.exp x / 2 * (4 * Real.exp (-x)) := by linarith
        _ ≤ b * cutX P x ^ 2 := by
            refine mul_le_mul ?_ hsq (by positivity) hb0.le
            rw [hexp]; exact hb1
    · change (radX x : ℝ) ^ 2 ≤ b * terminalCutoff P (H' + blockGamma M fr.L)
      rw [ht]
      refine e9.trans (mul_le_mul_of_nonneg_right ?_ hcut.le)
      rw [hexp]; exact hb1
    · change max 1 A₂ * ((radX x : ℝ) ^ n * Real.exp (-(c * (kernelRange (radX x) : ℝ)))) ≤
        terminalCutoff P (H' + blockGamma M fr.L) ^ 2
      rw [ht]
      have h1 : Real.exp (-((radX x : ℝ) ^ (3 / 4 : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h2 := e6.trans h1
      have h3 : A * ((radX x : ℝ) ^ n * Real.exp (-(c * (kernelRange (radX x) : ℝ)))) ≤ Real.exp (-x) := by
        rw [Real.exp_neg x, ← one_div, le_div_iff₀ (Real.exp_pos x)]
        nlinarith [mul_nonneg (mul_nonneg hA0 htail0) (Real.exp_pos x).le]
      have h4 := mul_le_mul_of_nonneg_right hA2 htail0
      linarith [Real.exp_pos (-x)]
    · change max 1 A₂ * ((radX x : ℝ) ^ n * (b * terminalCutoff P (H' + blockGamma M fr.L) ^ 3)) ≤
        (H' + blockGamma M fr.L) ^ (-(2 / 5 : ℝ))
      rw [ht]
      rw [hexp] at e7
      refine le_trans ?_ e7
      gcongr
    · change max 1 A₂ * ((radX x : ℝ) ^ n * (b * Real.exp (-(c * (kernelRange (radX x) : ℝ))))) ≤
        Real.exp (-(((1 : ℕ) : ℝ) * (radX x : ℝ) ^ (3 / 4 : ℝ)))
      rw [Nat.cast_one, one_mul]
      rw [hexp] at e6
      refine le_trans ?_ e6
      calc max 1 A₂ * ((radX x : ℝ) ^ n * (b * Real.exp (-(c * (kernelRange (radX x) : ℝ)))))
          = b * (max 1 A₂ * ((radX x : ℝ) ^ n * Real.exp (-(c * (kernelRange (radX x) : ℝ))))) := by ring
        _ ≤ 2 * (H' + blockGamma M fr.L) * (A * ((radX x : ℝ) ^ n * Real.exp (-(c * (kernelRange (radX x) : ℝ))))) :=
            mul_le_mul hb2 (mul_le_mul_of_nonneg_right hA2 htail0) (by positivity) (by positivity)
    · change 2 * Real.sqrt M.repDim ≤ terminalCutoff P H' * Real.exp ((radX x : ℝ) / (1000 * fr.L) / maskLen fr.fam)
      rw [terminalCutoff_eq hH'0]
      refine e13.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (cutX_pos (Real.log_pos e15)).le)
      gcongr
  · change A₃ * ((radX x : ℝ) ^ n * (b * terminalCutoff P (H' + blockGamma M fr.L) ^ 3)) ≤ H' ^ (-(19 / 40 : ℝ))
    rw [ht]
    rw [hexp] at e8
    have h1 : (H' + blockGamma M fr.L) ^ (-(19 / 40 : ℝ)) ≤ H' ^ (-(19 / 40 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hH'0 (by linarith) (by norm_num)
    refine le_trans ?_ (e8.trans h1)
    refine mul_le_mul ((le_abs_self _).trans hA3) ?_ (by positivity) hA0
    gcongr

/-- **Derivatives of the predicted angles without seeds**, on the torus of any side. -/
theorem vacl_mean_along {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    (ch : LieChart M T) (K : O4Consts) (σ : ℝ) :
    ∃ A : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ, ∀ 𝒟 : GasData M σ,
      𝒟.Nums T K (max 1 (A 𝒟.L 𝒟.fam)) 1 → 𝒟.SpinChartEq ch → ∀ (m : ℕ) [NeZero m], 𝒟.MeanAlong m := by
  obtain ⟨A₁, hmean⟩ := GasData.spin_mean hT ch K σ
  refine ⟨fun L fam => |A₁ L fam| + 100, fun 𝒟 hD hch m _ x X hX B hB r v hv V hV u => ?_⟩
  have hmax := le_max_right 1 (|A₁ 𝒟.L 𝒟.fam| + 100)
  have hA0 := abs_nonneg (A₁ 𝒟.L 𝒟.fam)
  have hD₁ : 𝒟.Nums T K (max 1 (A₁ 𝒟.L 𝒟.fam)) 1 := hD.spin_anti (le_max_left _ _)
    (max_le (le_max_left _ _) (by have := le_abs_self (A₁ 𝒟.L 𝒟.fam); linarith))
  have hreg := GasData.spin_mean_region hD (by linarith)
  have hmem : ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 4 * kernelRange 𝒟.R + 4 → Y ∈ X :=
    fun Y hY => hX Y (by omega)
  refine (hmean 𝒟 hD₁ hch m ∅ x V u).2 (fun z d hz => ?_) B hB r v fun k Y hY => hv k Y (hmem Y hY)
  refine (hV (z, d) (hmem z hz) (hX _ ?_)).le
  have h1 := torusSiteDist_triangle m (blockOfFine m 𝒟.L x) z (z + bondStep m d)
  have h2 := spin_dist_step m z d
  change torusSiteDist m _ (z + bondStep m d) ≤ _
  omega

/-- Every vertex reads the general conditions on the scales with its own constants. -/
lemma vacl_env_small {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ : ℝ} (𝒟 : GasData M σ) {B A c r₁ c₁ : ℝ} {n : ℕ} (hN : 𝒟.EnvNums T B A c n) (hn : 20 ≤ n)
    (hr₁ : 0 < r₁) (hA : 1 / r₁ ≤ A) (hc : c ≤ c₁) : 𝒟.EnvSmall T B r₁ c₁ 𝒟.envSize := by
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hN.A_le_R
  have ht := hN.t_pos
  have hA0 : 0 < 1 / r₁ := by positivity
  have h10 : (𝒟.R : ℝ) ^ 10 ≤ (𝒟.R : ℝ) ^ n := pow_le_pow_right₀ hR1 (by omega)
  have h1 : A * 𝒟.envSize ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h10 ht.le) (hA0.le.trans hA)).trans hN.small
  have hs : 0 < 𝒟.envSize := by unfold GasData.envSize; positivity
  have hts : 𝒟.t ≤ 𝒟.envSize := by
    unfold GasData.envSize; exact le_mul_of_one_le_left ht.le (one_le_pow₀ hR1)
  refine ⟨hN.T_eq, hN.six_le, hN.hist, hN.prec, hN.weights, hN.lists, hN.rng, hN.b_pos, hs, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := (mul_le_mul_of_nonneg_right hA hs.le).trans h1
    rwa [one_div, inv_mul_le_iff₀ hr₁, mul_one] at h2
  · exact (le_mul_of_one_le_left hs.le hN.one_le_A).trans h1
  · have h2 : 𝒟.envTail c₁ ≤ 𝒟.envTail c := by
      unfold GasData.envTail
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
    have h3 : 0 < 𝒟.envTail c := Real.exp_pos _
    have h4 : 𝒟.envTail c ≤ A * ((𝒟.R : ℝ) ^ n * 𝒟.envTail c) := by
      calc 𝒟.envTail c = 1 * (1 * 𝒟.envTail c) := by ring
        _ ≤ _ := mul_le_mul hN.one_le_A (mul_le_mul_of_nonneg_right (one_le_pow₀ hR1) h3.le) (by positivity)
          (zero_le_one.trans hN.one_le_A)
    exact h2.trans (h4.trans (hN.tail.trans (pow_le_pow_left₀ ht.le hts 2)))
  · exact hN.one_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hts 2) hN.b_pos.le)
  · exact hN.rad.trans (mul_le_mul_of_nonneg_left hts hN.b_pos.le)

/-! ### 2. A vertex with cutoffs at another level -/

/-- **Size of a vertex with cutoffs at the level `ρ`.** -/
theorem vacl_wide_jet {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    (ch : LieChart M T) : ∃ A C c : EnvConst M,
    (∀ (L : ℕ) [NeZero L] fam spec B, 1 ≤ C L fam spec B ∧ 0 < c L fam spec B) ∧
    ∀ {σ : ℝ}, 0 ≤ σ → ∀ (𝒟 : GasData M σ) {B : ℝ}, 0 ≤ B →
      𝒟.EnvNums T B (max 1 (A 𝒟.L 𝒟.fam 𝒟.spec B)) (c 𝒟.L 𝒟.fam 𝒟.spec B) 700 →
    ∀ {ρ : ℝ}, 𝒟.t ≤ ρ → ρ ≤ 𝒟.R * 𝒟.t →
    ∀ (m : ℕ) [NeZero m], 𝒟.MeanAlong m → ∀ (i : StepModel.VacIdx m 𝒟.L)
      (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
      (∀ j, ∀ Y ∈ 𝒟.supp m (.vac i), ∑ a, v j Y a ^ 2 ≤ 𝒟.t' ^ 2) →
      ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') (𝒟.supp m (.vac i)) V → ∀ u Z,
        ContDiffAt ℝ 8 (fun θ : Fin r → ℝ =>
          (∏ x ∈ 𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R),
            StepModel.angleCut ρ (𝒟.ang m ∅ (moveCfg M T v θ V) u Z x)) *
          𝒟.vertexAt m (moveCfg M T v θ V) (𝒟.mean m ∅ (moveCfg M T v θ V) u) (𝒟.ang m ∅ (moveCfg M T v θ V) u Z)
            (𝒟.spins m ∅ (moveCfg M T v θ V) u Z) i) 0 ∧
        (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
          (∏ x ∈ 𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R),
            StepModel.angleCut ρ (𝒟.ang m ∅ (moveCfg M T v θ V) u Z x)) *
          𝒟.vertexAt m (moveCfg M T v θ V) (𝒟.mean m ∅ (moveCfg M T v θ V) u) (𝒟.ang m ∅ (moveCfg M T v θ V) u Z)
            (𝒟.spins m ∅ (moveCfg M T v θ V) u Z) i) 0‖ ≤
          C 𝒟.L 𝒟.fam 𝒟.spec B * ((𝒟.R : ℝ) ^ 718 * (𝒟.b * 𝒟.t ^ 3))) := by
  obtain ⟨rv, Cv, cv, hv, hvertex⟩ := envv_vertex_jet hT
  obtain ⟨rh, Ch, hrh, hCh, hhaar⟩ := envv_haar M T
  obtain ⟨C₀, hC₀, hwin⟩ := envv_win hT ch
  obtain ⟨K, hK, hcut⟩ := envx_cut_jet M.dim
  refine ⟨fun L _ fam spec B => 100 * C₀ + K + 1 / rh + 1 / rv L fam spec B, fun L _ fam spec B =>
    256 * max Ch (Cv L fam spec B), cv, fun L _ fam spec B => ⟨?_, (hv L fam spec B).2.2⟩, ?_⟩
  · have := le_max_left Ch (Cv L fam spec B); linarith
  intro σ hσ 𝒟 B hB hN ρ hρt hρR m _ hmean i r v hvb V hV u Z
  obtain ⟨hv1, hv2, hv3⟩ := hv 𝒟.L 𝒟.fam 𝒟.spec B
  set A' := max 1 (100 * C₀ + K + 1 / rh + 1 / rv 𝒟.L 𝒟.fam 𝒟.spec B) with hA'
  have hAle : 100 * C₀ + K + 1 / rh + 1 / rv 𝒟.L 𝒟.fam 𝒟.spec B ≤ A' := le_max_right _ _
  set Cm := max Ch (Cv 𝒟.L 𝒟.fam 𝒟.spec B) with hCm
  have hCm1 : 1 ≤ Cm := le_max_of_le_left hCh
  have q1 : 0 < 1 / rh := by positivity
  have q2 : 0 < 1 / rv 𝒟.L 𝒟.fam 𝒟.spec B := by positivity
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hN.A_le_R
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have ht := hN.t_pos
  have hb := hN.b_pos
  have hρ0 : 0 < ρ := lt_of_lt_of_le ht hρt
  have hKR : K ≤ 𝒟.R := by have := hN.A_le_R; linarith
  have hS := vacl_env_small 𝒟 hN (by norm_num) hv1 (by linarith) le_rfl
  have hSh : 𝒟.envSize ≤ rh := (vacl_env_small 𝒟 hN (by norm_num) hrh (by linarith) le_rfl).s_le
  have hs0 := hS.s_pos
  have hRnat : 1000000 * 𝒟.L ≤ 𝒟.R := by have := hN.rng; unfold kernelRange at this; omega
  have hLpos : 0 < 𝒟.L := NeZero.pos _
  set Y₀ := StepModel.vacAnchor m i with hY₀
  have hsupp : ∀ Y, Y ∈ 𝒟.supp m (.vac i) ↔ torusSiteDist m Y₀ Y ≤ 𝒟.R' := fun Y => 𝒟.envv_mem_supp m rfl
  have hnear : ∀ Y (d : Bool), 𝒟.L * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L →
      Y ∈ 𝒟.supp m (.vac i) ∧ Y + bondStep m d ∈ 𝒟.supp m (.vac i) := by
    intro Y d hY
    have h1 : 6 * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L := (Nat.mul_le_mul_right _ hN.six_le).trans hY
    have h2 := hN.R_le
    have h3 : torusSiteDist m Y Y₀ + 1 ≤ 𝒟.R' := by omega
    refine ⟨(hsupp Y).mpr ?_, (hsupp _).mpr ?_⟩
    · rw [torusSiteDist_symm]; omega
    · have h4 := torusSiteDist_triangle m Y₀ Y (Y + bondStep m d)
      have h5 := spin_dist_step m Y d
      rw [torusSiteDist_symm m Y₀ Y] at h4
      omega
  have hsz : 𝒟.b * 𝒟.envSize ^ 3 = (𝒟.R : ℝ) ^ 30 * (𝒟.b * 𝒟.t ^ 3) := by unfold GasData.envSize; ring
  have hsizeρ : 𝒟.envSize ≤ (𝒟.R : ℝ) ^ 10 * ρ := by
    unfold GasData.envSize; exact mul_le_mul_of_nonneg_left hρt (by positivity)
  obtain ⟨D, hD, hDC, hD8, hcont, hang⟩ := envv_ang 𝒟 hN (by linarith) hC₀ m hmean hsupp (B' := 1) le_rfl r v
    (fun _ => 0) (fun j Y hY => by rw [mul_one]; exact hvb j Y hY)
    (fun _ x _ => by
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity) V hV u Z
  simp only [smul_zero, Finset.sum_const_zero, add_zero] at hcont hang
  have hmv0 : moveCfg M T v 0 V = V := moveCfg_zero v V
  have hbig0 : 0 ≤ 𝒟.b * 𝒟.envSize ^ 3 := by positivity
  have hjet : EnvJet (fun θ : Fin r → ℝ =>
      (∏ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), StepModel.angleCut ρ (𝒟.ang m ∅ (moveCfg M T v θ V) u Z x)) *
        𝒟.vertexAt m (moveCfg M T v θ V) (𝒟.mean m ∅ (moveCfg M T v θ V) u) (𝒟.ang m ∅ (moveCfg M T v θ V) u Z)
          (𝒟.spins m ∅ (moveCfg M T v θ V) u Z) i) 0
      ((𝒟.R : ℝ) ^ 85 * D) (256 * (1 * (Cm * (𝒟.b * 𝒟.envSize ^ 3)))) := by
    have hrate : D ≤ (𝒟.R : ℝ) ^ 85 * D := le_mul_of_one_le_left hD (one_le_pow₀ hR1)
    have hD85 : 0 ≤ (𝒟.R : ℝ) ^ 85 * D := by positivity
    by_cases hall : ∀ x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R), ∑ a, 𝒟.ang m ∅ V u Z x a ^ 2 ≤ 2 * ρ ^ 2
    · have hangj := hang fun x hx => (hall x hx).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le hρR 2) (by norm_num))
      refine envv_jet_mul hD85 ?_ (envv_jet_mono hD hrate le_rfl ?_)
      · -- the cutoffs
        have h1 := envv_jet_prod (𝒟.blockBall m Y₀ (2 * 𝒟.R))
          (f := fun x (θ : Fin r → ℝ) => StepModel.angleCut ρ (𝒟.ang m ∅ (moveCfg M T v θ V) u Z x)) (x := 0)
          fun x hx => hcut hD (one_le_pow₀ hR1 (n := 10)) hρ0 (envv_jet_mono hD le_rfl hsizeρ (hangj x hx)) (by
            simp only [hmv0]; exact hall x hx)
        refine envv_jet_mono (by positivity) ?_ le_rfl h1
        have h2 : ((𝒟.blockBall m Y₀ (2 * 𝒟.R)).card : ℝ) + 1 ≤ (𝒟.R : ℝ) ^ 4 := by
          exact_mod_cast 𝒟.envv_ball_card m hN.rng
        calc ((𝒟.blockBall m Y₀ (2 * 𝒟.R)).card : ℝ) * (K * ((𝒟.R : ℝ) ^ 10) ^ 8 * D)
            ≤ (𝒟.R : ℝ) ^ 4 * (𝒟.R * ((𝒟.R : ℝ) ^ 10) ^ 8 * D) := by
              gcongr
              linarith
          _ = _ := by ring
      · -- the vertex
        by_cases hi : ∃ x, i = .inr (.inr (.inr (.inr x)))
        · obtain ⟨x, hxi⟩ := hi
          have hx : x ∈ 𝒟.blockBall m Y₀ (2 * 𝒟.R) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, by
            rw [hY₀, hxi]; rfl, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩
          have h3 := hhaar hD hs0 hSh (hangj x hx)
          have hbs1 : 1 ≤ 𝒟.b * 𝒟.envSize ^ 2 := hS.one_le
          have hle : Ch * 𝒟.envSize ≤ Cm * (𝒟.b * 𝒟.envSize ^ 3) := by
            refine mul_le_mul (le_max_left _ _) ?_ hs0.le (by linarith)
            calc 𝒟.envSize ≤ 𝒟.b * 𝒟.envSize ^ 2 * 𝒟.envSize := le_mul_of_one_le_left hs0.le hbs1
              _ = _ := by ring
          subst hxi
          rw [← hN.T_eq] at h3 ⊢
          exact envv_jet_mono hD le_rfl hle h3
        · have hfar : 𝒟.EnvFar m ∅ Y₀ := 𝒟.envv_far_empty m
          obtain ⟨y, hy⟩ := hwin 𝒟 hN (by linarith) (by norm_num) m hfar r v V u (fun _ => Z) (B' := 1) zero_le_one
            (fun Y d hY => (hV (Y, d) (hnear Y d hY).1 (hnear Y d hY).2).le)
            (fun j Y a hY => by
              rw [mul_one]
              refine abs_le_of_sq_le_sq ?_ hN.t'_pos.le
              exact (Finset.single_le_sum (f := fun a => v j Y a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)).trans
                (hvb j Y (hnear Y false hY).1)) hDC hangj
          exact envv_jet_mono hD le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hbig0)
            (hvertex hσ 𝒟 hB hS m ∅ u hy hfar i (fun x hx => hi ⟨x, hx⟩) rfl)
    · push Not at hall
      obtain ⟨x, hx, hbig⟩ := hall
      refine envv_jet_congr (envv_jet_const hD85 (0 : ℝ) (by rw [norm_zero]; positivity)) ?_
      have h1 : ContinuousAt (fun θ : Fin r → ℝ => ∑ a, 𝒟.ang m ∅ (moveCfg M T v θ V) u Z x a ^ 2) 0 :=
        tendsto_finsetSum _ fun a _ => ((continuousAt_pi.mp (hcont x hx) a).pow 2)
      have h2 : 2 * ρ ^ 2 < ∑ a, 𝒟.ang m ∅ (moveCfg M T v 0 V) u Z x a ^ 2 := by rw [hmv0]; exact hbig
      filter_upwards [h1.eventually (lt_mem_nhds h2)] with θ hθ
      have h3 : StepModel.angleCut ρ (𝒟.ang m ∅ (moveCfg M T v θ V) u Z x) = 0 := by
        unfold StepModel.angleCut
        refine Real.smoothTransition.zero_of_nonpos ?_
        have h4 : 2 ≤ (∑ a, 𝒟.ang m ∅ (moveCfg M T v θ V) u Z x a ^ 2) / ρ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; exact hθ.le
        linarith
      rw [Finset.prod_eq_zero hx h3, zero_mul]
  refine ⟨hjet.1, fun hr j hj => (hjet.2 j hj).trans ?_⟩
  have hbase : (𝒟.R : ℝ) ^ 85 * D ≤ (𝒟.R : ℝ) ^ 86 := by
    have h1 := hD8 hr
    rw [mul_one] at h1
    calc (𝒟.R : ℝ) ^ 85 * D ≤ (𝒟.R : ℝ) ^ 85 * 𝒟.R := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hpow : ((𝒟.R : ℝ) ^ 85 * D) ^ j ≤ (𝒟.R : ℝ) ^ 688 := by
    calc _ ≤ ((𝒟.R : ℝ) ^ 86) ^ j := pow_le_pow_left₀ (by positivity) hbase j
      _ ≤ ((𝒟.R : ℝ) ^ 86) ^ 8 := pow_le_pow_right₀ (one_le_pow₀ hR1) hj
      _ = _ := by rw [← pow_mul]
  rw [hsz]
  calc _ ≤ (𝒟.R : ℝ) ^ 688 * (256 * (1 * (Cm * ((𝒟.R : ℝ) ^ 30 * (𝒟.b * 𝒟.t ^ 3))))) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

/-! ### 3. The vertices of the step -/

/-- The angles, spins and vertices of the empty pattern are those of the model. -/
lemma vacl_wide_eq {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (ρ : ℝ) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L) (i : StepModel.VacIdx m 𝒟.L) :
    (∏ x ∈ 𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R), StepModel.angleCut ρ (𝒟.ang m ∅ V u Z x)) *
        𝒟.vertexAt m V (𝒟.mean m ∅ V u) (𝒟.ang m ∅ V u Z) (𝒟.spins m ∅ V u Z) i =
      (∏ x ∈ 𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R),
        StepModel.angleCut ρ (𝒟.model.angle m 𝒟.b V Z x)) * 𝒟.model.vertex m 𝒟.b V Z i := by
  rw [GasData.ang_empty, GasData.spins_empty, GasData.mean_empty, GasData.vertexAt_empty]

/-- The output cutoff for the exponent `P + 2`. -/
noncomputable def VacData.tWide {σ : ℝ} (𝒟 : VacData M σ) : ℝ := terminalCutoff (𝒟.P + 2) 𝒟.H'

/-- **Size of the vertices on configurations with larger bond chords.** The factor `A₀ R'^16` is free for the change to
other variables. -/
theorem vacl_letter_wide (A₀ : ℝ) (hA₀ : 0 ≤ A₀) (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      ∀ (m : ℕ) [NeZero m] (i : StepModel.VacIdx m 𝒟.L) (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ j, ∀ Y ∈ StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i, ∑ a, v j Y a ^ 2 ≤ 𝒟.tWide ^ 2) →
        ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.tWide) (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i) V → ∀ Z,
          ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.cutV m (moveCfg M 𝒟.T v θ V) i Z) 0 ∧
          (r ≤ 8 → ∀ j ≤ 8, A₀ * (𝒟.R' : ℝ) ^ 16 *
            ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ => 𝒟.cutV m (moveCfg M 𝒟.T v θ V) i Z) 0‖ ≤
              𝒟.H' ^ (-(19 / 40 : ℝ))) := by
  obtain ⟨ch⟩ := exists_lieChart hT
  obtain ⟨Am, hmean⟩ := vacl_mean_along hT ch K σ
  obtain ⟨Av, Cv, cv, hv, hjet⟩ := vacl_wide_jet hT ch
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (1350 * K.C_hist / K.m_op ^ 2)
  refine VacRegime.of_frame L₀ fun fr hfr B hB => ⟨0, 1, fun Cadm P _ hP ε _ => ?_⟩
  have hTe : fr.T = T := hfr.T_eq
  subst hTe
  obtain ⟨hCv, hcv⟩ := hv fr.L fr.fam fr.spec B
  have hP2 : 1 ≤ P + 2 := by linarith
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm (by linarith : 0 ≤ P),
    vacl_env_nums (σ := σ) hfr hL₀ hB Cadm hP2 700 (Am fr.L fr.fam) (Av fr.L fr.fam fr.spec B) 0 hcv,
    vacl_env_nums (σ := σ) hfr hL₀ hB Cadm hP2 734 0 0 (A₀ * Cv fr.L fr.fam fr.spec B) hcv] with
    H' hnum henv henv' h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  have hD₂ : (fr.data Cadm (P + 2) H' h b lists lists' al ka).Depth B :=
    ⟨hD.cap, hD.cap', hD.inv, hD.inv', hD.al_le, hD.ka_le, hD.step, hD.b_low, hD.b_up⟩
  obtain ⟨hG, hE, -⟩ := henv h b lists lists' al ka hD₂ ch
  obtain ⟨-, -, hsize⟩ := henv' h b lists lists' al ka hD₂ ch
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  set 𝒟₂ := fr.data Cadm (P + 2) H' h b lists lists' al ka with h𝒟₂
  intro m _ i r v hvb V hV Z
  have hMA : (𝒟₂.gas ch).MeanAlong m := hmean (𝒟₂.gas ch) hG (fun _ _ => rfl) m
  have hsupp : (𝒟₂.gas ch).supp m (.vac i) = StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i :=
    GasData.supp_vac (𝒟₂.gas ch) m i
  -- the two cutoffs
  have hH1 : 1 ≤ Real.log 𝒟.H := by
    refine hN.one_le_log.trans (Real.log_le_log (by linarith [hN.one_le_H']) hN.H'_le)
  have hH0 : 0 < Real.log 𝒟.H := by linarith
  have ht2 : 𝒟₂.t = 𝒟.t * Real.log 𝒟.H ^ 2 := by
    change 𝒟.H ^ (-(1 / 2 : ℝ)) * Real.log 𝒟.H ^ (P + 2) = 𝒟.H ^ (-(1 / 2 : ℝ)) * Real.log 𝒟.H ^ P * Real.log 𝒟.H ^ 2
    rw [Real.rpow_add hH0, mul_assoc]
    congr 2
    exact_mod_cast Real.rpow_natCast (Real.log 𝒟.H) 2
  have hRlog : Real.log 𝒟.H ^ 2 ≤ 𝒟.R := Nat.le_ceil _
  have hR0 : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have h1 : (𝒟₂.gas ch).t ≤ 𝒟.R * 𝒟.t := by
    change 𝒟₂.t ≤ _
    rw [ht2, mul_comm]
    exact mul_le_mul_of_nonneg_right hRlog hN.t_pos.le
  have h2 : 𝒟.R * 𝒟.t ≤ (𝒟₂.gas ch).R * (𝒟₂.gas ch).t := by
    change 𝒟.R * 𝒟.t ≤ 𝒟.R * 𝒟₂.t
    rw [ht2]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hN.t_pos.le (one_le_pow₀ hH1)) hR0
  have hexp : ∀ V, 𝒟.cutV m V i Z =
      (∏ x ∈ (𝒟₂.gas ch).blockBall m (StepModel.vacAnchor m i) (2 * (𝒟₂.gas ch).R),
        StepModel.angleCut (𝒟.R * 𝒟.t) ((𝒟₂.gas ch).ang m ∅ V (fun _ => 1) Z x)) *
      (𝒟₂.gas ch).vertexAt m V ((𝒟₂.gas ch).mean m ∅ V fun _ => 1) ((𝒟₂.gas ch).ang m ∅ V (fun _ => 1) Z)
        ((𝒟₂.gas ch).spins m ∅ V (fun _ => 1) Z) i := fun V =>
    (vacl_wide_eq (𝒟₂.gas ch) m (𝒟.R * 𝒟.t) V (fun _ => 1) Z i).symm
  have h3 := hjet hσ.le (𝒟₂.gas ch) (by linarith) hE h1 h2 m hMA i r v (by rw [hsupp]; exact hvb) V
    (by rw [hsupp]; exact hV) (fun _ => 1) Z
  have h4 : (fun θ : Fin r → ℝ => 𝒟.cutV m (moveCfg M 𝒟.T v θ V) i Z) = _ := funext fun θ => hexp _
  rw [h4]
  refine ⟨h3.1, fun hr j hj => le_trans ?_ hsize⟩
  have hx : 0 ≤ b * 𝒟₂.t ^ 3 := mul_nonneg (by linarith [hN.b_one] : (0 : ℝ) ≤ 𝒟.b) (pow_nonneg hE.t_pos.le 3)
  have hRR : (𝒟.R' : ℝ) ^ 16 ≤ (𝒟.R : ℝ) ^ 16 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hN.R'_le) 16
  calc _ ≤ A₀ * (𝒟.R : ℝ) ^ 16 * (Cv fr.L fr.fam fr.spec B * ((𝒟.R : ℝ) ^ 718 * (b * 𝒟₂.t ^ 3))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRR hA₀) (h3.2 hr j hj) (norm_nonneg _) (by positivity)
    _ = A₀ * Cv fr.L fr.fam fr.spec B * ((𝒟.R : ℝ) ^ 734 * (b * 𝒟₂.t ^ 3)) := by ring

end PCMMassGap
