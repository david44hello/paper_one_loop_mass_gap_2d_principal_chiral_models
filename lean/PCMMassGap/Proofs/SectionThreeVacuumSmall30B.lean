-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumEnv30B
public import PCMMassGap.Proofs.SectionThreeVacuumReach30B
import Mathlib

/-!
# Section 3, the vacuum part: a vertex with its cutoffs is small with eight derivatives

* `vac_env_nums`: the relations between the scales hold in a frame.
* `vac_mean_along`: derivatives of the predicted angles, on every torus.
* `vac_joint`: joint smoothness in the moved spins and the field.
* `letter_small`: the size of the vertices.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep}

/-! ### 1. The scales -/

/-- A cubic vertex with the coupling is below `H ^ (-19/40)`. -/
lemma vac_vertex_size (P : ℝ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : ∀ᶠ x : ℝ in atTop,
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
theorem vac_env_nums {hM : IsSimpleNonAbelianModel M} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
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
    hlog.eventually (vac_vertex_size P hA0 n), hlog.eventually (envg_rad hP0),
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

/-! ### 2. Predicted angles -/

/-- **Derivatives of the predicted angles without seeds**, on the torus of any side. -/
theorem vac_mean_along {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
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

/-! ### 3. Joint smoothness -/

/-- One number bounds finitely many directions at a given scale. -/
lemma vac_dir_bound {κ : Type*} [Fintype κ] (g : κ → ℝ) (hg : ∀ k, 0 ≤ g k) {s : ℝ} (hs : 0 < s) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B, B₀ ≤ B → ∀ k, g k ≤ (s * B) ^ 2 := by
  have h0 : 0 ≤ ∑ k, g k / s ^ 2 := Finset.sum_nonneg fun k _ => div_nonneg (hg k) (sq_nonneg s)
  refine ⟨1 + ∑ k, g k / s ^ 2, by linarith, fun B hB k => ?_⟩
  have h1 : g k / s ^ 2 ≤ B :=
    (Finset.single_le_sum (f := fun k => g k / s ^ 2) (fun k _ => div_nonneg (hg k) (sq_nonneg s))
      (Finset.mem_univ k)).trans (by linarith)
  have hB1 : 1 ≤ B := by linarith
  have h2 : g k ≤ B * s ^ 2 := by rwa [div_le_iff₀ (by positivity)] at h1
  calc g k ≤ B * s ^ 2 := h2
    _ ≤ B ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg s)
    _ = _ := by ring

section Joint

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {ι : Type*} [Fintype ι]

/-- **Joint smoothness.** Smoothness along every finite number of directions of the spins and of the field together is
joint smoothness in the parameters and the field. -/
lemma vac_joint {S : Type*} (f : (S → M.G) → EuclideanSpace ℝ ι → ℝ) {r : ℕ} (v : Fin r → S → Fin M.dim → ℝ)
    (q : S → M.G) (Z₀ : EuclideanSpace ℝ ι)
    (h : ∀ (n : ℕ) (z : Fin n → EuclideanSpace ℝ ι),
      ContDiffAt ℝ 8 (fun θ : Fin (r + n) → ℝ =>
        f (moveCfg M T (Fin.append v fun _ => 0) θ q)
          (Z₀ + ∑ j, θ j • (Fin.append (fun _ => 0) z : Fin (r + n) → EuclideanSpace ℝ ι) j)) 0) :
    ContDiffAt ℝ 8 (fun p : (Fin r → ℝ) × EuclideanSpace ℝ ι => f (moveCfg M T v p.1 q) p.2) (0, Z₀) := by
  let e := Fintype.equivFin ι
  let z : Fin (Fintype.card ι) → EuclideanSpace ℝ ι := fun j => EuclideanSpace.single (e.symm j) 1
  let Λ : (Fin r → ℝ) × EuclideanSpace ℝ ι → (Fin (r + Fintype.card ι) → ℝ) := fun p =>
    Fin.append p.1 fun j => p.2 (e.symm j) - Z₀ (e.symm j)
  have hΛ0 : Λ (0, Z₀) = 0 := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [Λ, Fin.append_left]
    · simp [Λ, Fin.append_right]
  have hΛ : ContDiff ℝ 8 Λ := by
    refine contDiff_pi.mpr fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Λ, Fin.append_left]
      exact (contDiff_pi.mp contDiff_id i).comp contDiff_fst
    · simp only [Λ, Fin.append_right]
      refine ContDiff.sub ?_ contDiff_const
      exact (EuclideanSpace.proj (𝕜 := ℝ) (e.symm i)).contDiff.comp contDiff_snd
  have h1 := h (Fintype.card ι) z
  rw [← hΛ0] at h1
  have h2 := h1.comp (0, Z₀) hΛ.contDiffAt
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  have h3 : moveCfg M T (Fin.append v fun _ => 0) (Λ p) q = moveCfg M T v p.1 q := by
    funext x
    unfold moveCfg
    congr 2
    funext a
    rw [Fin.sum_univ_add]
    simp [Λ, Fin.append_left, Fin.append_right]
  have h4 : Z₀ + ∑ j, Λ p j • (Fin.append (fun _ => 0) z : Fin (r + Fintype.card ι) → EuclideanSpace ℝ ι) j = p.2 := by
    rw [Fin.sum_univ_add]
    simp only [Λ, Fin.append_left, Fin.append_right, smul_zero, Finset.sum_const_zero, zero_add]
    rw [e.symm.sum_comp fun k => (p.2 k - Z₀ k) • (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ ι)]
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  change f (moveCfg M T v p.1 q) p.2 = f (moveCfg M T (Fin.append v fun _ => 0) (Λ p) q) _
  rw [h3]
  exact congrArg _ h4.symm

end Joint

/-! ### 4. The vertices -/

/-- **Size of a vertex with eight derivatives.** Rows and projection are of third order, the stationary squares are of
fourth order, and the lists have their own power of the coupling. -/
theorem letter_small (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      ∀ (m : ℕ) [NeZero m], 2 ^ 12 * (𝒟.R' + 1) ≤ m → ∀ (i : StepModel.VacIdx m 𝒟.L),
        ∀ a ∈ StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i,
          FamC8 M 𝒟.T (fun x => (torusSiteDist m a x : ℝ)) 𝒟.t'
            {V | SmallOnTorus M m (4 * 𝒟.t') (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i) V}
            (fun Z V => 𝒟.cutV m V i Z) (𝒟.H' ^ (-(19 / 40 : ℝ))) := by
  obtain ⟨ch⟩ := exists_lieChart hT
  obtain ⟨Am, hmean⟩ := vac_mean_along hT ch K σ
  obtain ⟨Av, Cv, cv, hv, hjet⟩ := vac_vertex_jet hT ch
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (1350 * K.C_hist / K.m_op ^ 2)
  refine VacRegime.of_frame L₀ fun fr hfr B hB => ⟨0, 1, fun Cadm P _ hP ε _ => ?_⟩
  have hTe : fr.T = T := hfr.T_eq
  subst hTe
  obtain ⟨hCv, hcv⟩ := hv fr.L fr.fam fr.spec B
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm (by linarith : 0 ≤ P),
    vac_env_nums (σ := σ) hfr hL₀ hB Cadm hP 700 (Am fr.L fr.fam) (max 100 (Av fr.L fr.fam fr.spec B))
      0 hcv,
    vac_env_nums (σ := σ) hfr hL₀ hB Cadm hP 782 0 0 (Cv fr.L fr.fam fr.spec B) hcv,
    vac_env_nums (σ := σ) hfr hL₀ hB Cadm hP 700 (Am fr.L fr.fam) (Av fr.L fr.fam fr.spec B) 0 hcv,
    eventually_le_levelRad 3] with H' hnum henv henv' henv'' hR3 h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  obtain ⟨hG, hE, -⟩ := henv h b lists lists' al ka hD ch
  obtain ⟨-, -, hsize⟩ := henv' h b lists lists' al ka hD ch
  obtain ⟨-, hE', -⟩ := henv'' h b lists lists' al ka hD ch
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  intro m _ _ i a ha
  have hMA : (𝒟.gas ch).MeanAlong m := hmean (𝒟.gas ch) hG (fun _ _ => rfl) m
  have hR3' : 3 ≤ 𝒟.R := (by exact_mod_cast hR3 : 3 ≤ 𝒟.R').trans hN.R'_le
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by exact_mod_cast (by omega : 1 ≤ 𝒟.R)
  have hRt : 0 < 𝒟.R * 𝒟.t := mul_pos (by linarith) hN.t_pos
  have hsupp : (𝒟.gas ch).supp m (.vac i) = StepModel.letterSupp (L := 𝒟.L) m 𝒟.R' i :=
    GasData.supp_vac (𝒟.gas ch) m i
  have hexp : ∀ V Z, (𝒟.gas ch).vacExp m i V (fun _ => 1) Z = 𝒟.cutV m V i Z := fun V Z =>
    GasData.vacExp_eq (𝒟.gas ch) m i V _ Z
  intro r v hv' q hq
  have hqs : SmallOnTorus M m (4 * (𝒟.gas ch).t') ((𝒟.gas ch).supp m (.vac i)) q := by rw [hsupp]; exact hq
  constructor
  · -- a neighborhood that is uniform in the field
    refine cutVertex_uniform 𝒟.model m (le_trans (by norm_num) hfr.L_16) (R := 𝒟.R) (fun d hd => ?_) rfl
      (by linarith [hN.b_one] : 0 < 𝒟.b) hRt i (fun θ => moveCfg M 𝒟.T v θ q) (fun x hx => ?_) fun Z₀ => ?_
    · have h1 : d ≤ (kernelRange 𝒟.R : ℝ) := hd
      refine h1.trans ?_
      have h2 : kernelRange 𝒟.R ≤ 2 * 𝒟.R := (Nat.div_le_self _ _).trans (by omega)
      exact_mod_cast h2
    · -- the prediction is continuous
      obtain ⟨B₀, hB₀, hb⟩ := vac_dir_bound (fun p : Fin r × TorusSite m => ∑ a, v p.1 p.2 a ^ 2)
        (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _) hN.t'_pos
      obtain ⟨D, -, -, -, hcont, -⟩ := envv_ang (𝒟.gas ch) hE (C₀ := 1)
        (by rw [mul_one]; exact (le_max_left _ _).trans (le_max_right _ _)) le_rfl m hMA
        (Y₀ := StepModel.vacAnchor m i) (X := (𝒟.gas ch).supp m (.vac i))
        (fun Y => (𝒟.gas ch).envv_mem_supp m rfl) hB₀ r v (fun _ => 0)
        (fun j Y _ => hb B₀ le_rfl (j, Y)) (fun j x _ => by simp; positivity) q hqs (fun _ => 1) 0
      have h1 := hcont x hx
      simp only [smul_zero, Finset.sum_const_zero, add_zero, GasData.ang_empty] at h1
      have h2 : (fun θ : Fin r → ℝ => (𝒟.gas ch).model.angle m (𝒟.gas ch).b (moveCfg M fr.T v θ q) 0 x) =
          fun θ => 𝒟.model.predMean m (moveCfg M 𝒟.T v θ q) x := by
        funext θ a
        change 𝒟.model.predMean m (moveCfg M 𝒟.T v θ q) x a + _ * (0 : EuclideanSpace ℝ _) (x, a) = _
        simp
      rwa [h2] at h1
    · -- joint smoothness
      refine vac_joint (T := 𝒟.T) (fun V Z => 𝒟.cutV m V i Z) v q Z₀ fun n z => ?_
      obtain ⟨B₁, hB₁, hb₁⟩ := vac_dir_bound (fun p : Fin (r + n) × TorusSite m =>
        ∑ a, (Fin.append v (fun _ => 0) : Fin (r + n) → TorusSite m → Fin M.dim → ℝ) p.1 p.2 a ^ 2)
        (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _) hN.t'_pos
      obtain ⟨B₂, hB₂, hb₂⟩ := vac_dir_bound (fun p : Fin (r + n) × TorusSite (m * 𝒟.L) =>
        ∑ a, (Fin.append (fun _ => 0) z : Fin (r + n) → EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) p.1
          (p.2, a) ^ 2) (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _) hG.p_pos
      have h1 := (hjet hσ.le (𝒟.gas ch) (by linarith) hE' m hMA i (B' := max B₁ B₂) (hB₁.trans (le_max_left _ _)) (r + n)
        (Fin.append v fun _ => 0) (Fin.append (fun _ => 0) z) (fun j Y _ => hb₁ _ (le_max_left _ _) (j, Y))
        (fun j x _ => hb₂ _ (le_max_right _ _) (j, x)) q hqs (fun _ => 1) Z₀).1
      simp only [hexp] at h1
      exact h1
  · -- the size
    intro hr Z k hk
    have hdist : ∀ Y ∈ (𝒟.gas ch).supp m (.vac i), (1 : ℝ) + torusSiteDist m a Y ≤ (𝒟.R : ℝ) ^ 2 := by
      intro Y hY
      rw [hsupp] at hY
      have h1 : torusSiteDist m (StepModel.vacAnchor m i) Y ≤ 𝒟.R' := (Finset.mem_filter.mp hY).2
      have h2 : torusSiteDist m (StepModel.vacAnchor m i) a ≤ 𝒟.R' := (Finset.mem_filter.mp ha).2
      have h3 := torusSiteDist_triangle m a (StepModel.vacAnchor m i) Y
      rw [torusSiteDist_symm m a (StepModel.vacAnchor m i)] at h3
      have h4 := hN.R'_le
      have h5 : 1 + torusSiteDist m a Y ≤ 𝒟.R ^ 2 := by nlinarith
      exact_mod_cast h5
    have h1 := (hjet hσ.le (𝒟.gas ch) (by linarith) hE' m hMA i (B' := (𝒟.R : ℝ) ^ 16) (one_le_pow₀ hR1) r v
      (fun _ => 0) (fun j Y hY => ?_) (fun j x _ => by simp; positivity) q hqs (fun _ => 1) Z).2 hr k hk
    · let Z₁ : GasData.Field M m (𝒟.gas ch).L := Z
      have hfun : (fun θ : Fin r → ℝ => (𝒟.gas ch).vacExp m i (moveCfg M fr.T v θ q) (fun _ => 1)
          (Z₁ + ∑ j, θ j • (0 : GasData.Field M m (𝒟.gas ch).L))) = fun θ => 𝒟.cutV m (moveCfg M 𝒟.T v θ q) i Z := by
        funext θ
        have hz : ∑ j, θ j • (0 : GasData.Field M m (𝒟.gas ch).L) = 0 :=
          Finset.sum_eq_zero fun j _ => smul_zero (θ j)
        rw [hexp, hz]
        exact congrArg (𝒟.cutV m (moveCfg M 𝒟.T v θ q) i) (add_zero Z₁)
      change ‖iteratedFDeriv ℝ k (fun θ : Fin r → ℝ => (𝒟.gas ch).vacExp m i (moveCfg M fr.T v θ q) (fun _ => 1)
          (Z₁ + ∑ j, θ j • (0 : GasData.Field M m (𝒟.gas ch).L))) 0‖ ≤ _ at h1
      rw [hfun] at h1
      refine h1.trans (le_trans (le_of_eq ?_) hsize)
      change Cv fr.L fr.fam fr.spec B * (((𝒟.R : ℝ) ^ 16) ^ 8 * ((𝒟.R : ℝ) ^ 654 * (b * 𝒟.t ^ 3))) = _
      ring
    · refine (hv' j Y).trans (pow_le_pow_left₀ (by have := hN.t'_pos; positivity) ?_ 2)
      refine mul_le_mul_of_nonneg_left ?_ hN.t'_pos.le
      calc (1 + (torusSiteDist m a Y : ℝ)) ^ 8 ≤ ((𝒟.R : ℝ) ^ 2) ^ 8 := pow_le_pow_left₀ (by positivity) (hdist Y hY) 8
        _ = _ := by rw [← pow_mul]

end PCMMassGap
