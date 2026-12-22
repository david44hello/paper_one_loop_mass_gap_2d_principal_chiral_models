-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpGood30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpFullR30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpBadCount30B
import Mathlib

/-!
# Section 3, the vacuum part: the vertices on good fields, in the regime

* `vacx_short_full_proof`: at small fields the vertices with cut kernels and with complete kernels differ by less than
  `H'^(-5/2)`.
* `vacx_good_regime`: on good fields the short vertices are the polynomials of the complete vertices, given the size of the
  predicted angles.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. The coupling and the cutoffs -/

/-- Size of `g`. -/
lemma vacx_g_le {𝒟 : VacData M σ} (hN : 𝒟.Nums) : 𝒟.g ≤ 2 * 𝒟.H' ^ (-(1 / 2 : ℝ)) := by
  have hH : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  have hb : 0 < 𝒟.b := by linarith [hN.b_one]
  have h1 : 𝒟.b⁻¹ ≤ 4 * 𝒟.H'⁻¹ := by
    rw [inv_le_comm₀ hb (by positivity)]
    calc (4 * 𝒟.H'⁻¹)⁻¹ = 𝒟.H' / 4 := by field_simp
      _ ≤ _ := by linarith [hN.b_ge]
  have h2 : (𝒟.H' ^ (-(1 / 2 : ℝ))) ^ 2 = 𝒟.H'⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le, ← Real.rpow_neg_one]
    congr 1; norm_num
  refine Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans (le_of_eq ?_)⟩
  rw [mul_pow, h2]; norm_num

lemma vacx_g_pos {𝒟 : VacData M σ} (hN : 𝒟.Nums) : 0 < 𝒟.g :=
  Real.sqrt_pos.mpr (inv_pos.mpr (by linarith [hN.b_one]))

/-- The input cutoff is at least `p / (2 √H')`. -/
lemma vacx_t_ge {𝒟 : VacData M σ} (hN : 𝒟.Nums) (hP : 0 ≤ 𝒟.P) : 𝒟.H' ^ (-(1 / 2 : ℝ)) * 𝒟.pn / 2 ≤ 𝒟.t := by
  have hH : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  have hH2 : 0 < 𝒟.H := by linarith [hN.H'_le]
  have h1 : 𝒟.H' ^ (-(1 / 2 : ℝ)) / 2 ≤ 𝒟.H ^ (-(1 / 2 : ℝ)) := by
    have h2 : (4 * 𝒟.H') ^ (-(1 / 2 : ℝ)) ≤ 𝒟.H ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hH2 (by linarith [hN.H_le]) (by norm_num)
    have h3 : (4 * 𝒟.H') ^ (-(1 / 2 : ℝ)) = 𝒟.H' ^ (-(1 / 2 : ℝ)) / 2 := by
      rw [Real.mul_rpow (by norm_num) hH.le, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      rw [show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]; ring
    rwa [h3] at h2
  have h4 : 𝒟.pn ≤ Real.log 𝒟.H ^ 𝒟.P :=
    Real.rpow_le_rpow (by linarith [hN.one_le_log]) (Real.log_le_log hH hN.H'_le) hP
  have hp0 : 0 ≤ 𝒟.pn := by linarith [hN.one_le_pn]
  calc 𝒟.H' ^ (-(1 / 2 : ℝ)) * 𝒟.pn / 2 = 𝒟.H' ^ (-(1 / 2 : ℝ)) / 2 * 𝒟.pn := by ring
    _ ≤ 𝒟.H ^ (-(1 / 2 : ℝ)) * Real.log 𝒟.H ^ 𝒟.P := mul_le_mul h1 h4 hp0 (Real.rpow_nonneg hH2.le _)

/-! ### 2. Cut kernels against complete kernels -/

/-- The field and the scale of the window at a small field. -/
lemma vacx_window_point {𝒟 : VacData M σ} {m : ℕ} [NeZero m] (hb : 0 < 𝒟.b) (hp : 0 < 𝒟.pn)
    (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) (Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) :
    cfgE 𝒟.T (𝒟.g • (𝒟.embL m y + 𝒟.embC m 𝒟.pn)) = 𝒟.torV m y ∧
      𝒟.fldE m (𝒟.pn⁻¹ • Z) (𝒟.g • (𝒟.embL m y + 𝒟.embC m 𝒟.pn)) = Z := by
  have hsq : Real.sqrt 𝒟.b * 𝒟.g = 1 := by
    unfold VacData.g
    rw [← Real.sqrt_mul hb.le, mul_inv_cancel₀ hb.ne', Real.sqrt_one]
  constructor
  · funext x
    unfold cfgE VacData.torV
    refine congrArg (expG M 𝒟.T) (funext fun a => ?_)
    change 𝒟.g * (𝒟.embL m y (some x) a + 0) = 𝒟.g * 𝒟.torY m y x a
    rw [add_zero, vacx_embL_some]
  · have h4 : scaleE (𝒟.g • (𝒟.embL m y + 𝒟.embC m 𝒟.pn)) = 𝒟.g * 𝒟.pn := by
      change 𝒟.g * ((0 : ℝ) + 𝒟.pn) = _
      rw [zero_add]
    unfold VacData.fldE
    rw [h4, smul_smul, ← mul_assoc, hsq, one_mul, mul_inv_cancel₀ hp.ne', one_smul]

/-- **Cut kernels against complete kernels at small fields.** -/
theorem vacx_short_full_proof (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    CoefRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m →
      ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, (∀ x a, |y x a| ≤ 1) →
      ∀ Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim), (∀ p, |Z p| ≤ 𝒟.pn) → ∀ O : TorusSite m,
        |anchorAt m 𝒟.model 𝒟.b (𝒟.torV m y) Z O - anchorAt m 𝒟.full 𝒟.b (𝒟.torV m y) Z O| ≤
          𝒟.H' ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨r₁, cw, Cw, hpos, hwin⟩ := vacx_window hT
  refine ⟨9600, fun fr hfr β hβ τ B r H hB hr hr1 hτσ => ⟨0, fun Cadm P hP => ?_⟩⟩
  have hTe : fr.T = T := hfr.T_eq
  obtain ⟨E, c, ρ, R₀, hE, hc, hρ, hcmp⟩ := vacx_cmpV_ok hσ H hβ
  obtain ⟨hr₁, hcw, hCw⟩ := hpos fr.L fr.fam fr.spec β
  set C : ℝ := Cw fr.L fr.fam fr.spec β with hC
  have hE0 : 0 < E := by linarith
  have hC0 : 0 < C := by linarith
  obtain ⟨r₂, hr₂⟩ := vacx_pow_exp (2 * E ^ 22 * ρ⁻¹) 44 hc
  obtain ⟨r₃, hr₃⟩ := vacx_pow_exp (456 * (fr.L : ℝ) ^ 2 * E ^ 341) 682 (half_pos hc)
  filter_upwards [vacx_frame_ok (σ := σ) hT hfr hβ Cadm hP,
    vacx_win_ok (σ := σ) hT hfr H hβ (C := C) hr₁ hcw Cadm hP,
    eventually_le_levelRad (max 1 (max R₀ (max r₂ r₃))),
    eventually_polylog_mul_le 8 1 P (show (-(1 / 2 : ℝ)) < -(2 / 5 : ℝ) by norm_num),
    eventually_polylog_mul_le (2 * E ^ 2 * 256 * C * ρ⁻¹) 8 0 (show (-(2 / 5 : ℝ)) < 0 by norm_num),
    vacx_H_exp (7 / 2) (half_pos hc), eventually_gt_atTop 1]
    with H' hF hW hR e4 e5 e6 hH1 h b lists lists' al ka hD V _
  have hF := hF h b lists lists' al ka hD
  have hW := hW h b lists lists' al ka hD
  have hN := hF.nums
  have hcmp := hcmp Cadm P H' h b lists lists' al ka hD.cap hN.b_one
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  refine ⟨0, fun m _ _ y hy Z hZ O => ?_⟩
  have eH : 𝒟.H' = H' := rfl
  have hH0 : 0 < H' := by linarith
  have hb0 : 0 < 𝒟.b := by linarith [hN.b_one]
  have hg0 := vacx_g_pos hN
  have hgH := vacx_g_le hN
  have hp1 := hN.one_le_pn
  have hp0 : 0 < 𝒟.pn := by linarith
  rw [eH] at hgH
  have hR'R : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hN.R'_le
  have hRR' : (𝒟.R : ℝ) ≤ 2 * 𝒟.R' := by exact_mod_cast hN.R_le
  have hR'1 : (1 : ℝ) ≤ 𝒟.R' := (le_max_left _ _).trans hR
  have hR₀ : R₀ ≤ 𝒟.R := (((le_max_left _ _).trans (le_max_right _ _)).trans hR).trans hR'R
  have hR₂ : r₂ ≤ 𝒟.R :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hR).trans hR'R
  have hR₃ : r₃ ≤ 𝒟.R :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hR).trans hR'R
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  -- the window
  set s : ℝ := H' ^ (-(2 / 5 : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hH0 _
  have hgs : 𝒟.g * (1 + 𝒟.pn) ≤ s / 2 := by
    rw [pow_one, pow_one] at e4
    have e4' : 8 * ((𝒟.R' : ℝ) * 𝒟.pn) * H' ^ (-(1 / 2 : ℝ)) ≤ s := e4
    have h0 : 0 < H' ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hH0 _
    have h1 : 𝒟.pn ≤ (𝒟.R' : ℝ) * 𝒟.pn := le_mul_of_one_le_left hp0.le hR'1
    calc 𝒟.g * (1 + 𝒟.pn) ≤ 2 * H' ^ (-(1 / 2 : ℝ)) * (2 * 𝒟.pn) :=
          mul_le_mul hgH (by linarith) (by linarith) (by positivity)
      _ = 4 * 𝒟.pn * H' ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ 4 * ((𝒟.R' : ℝ) * 𝒟.pn) * H' ^ (-(1 / 2 : ℝ)) := by gcongr
      _ ≤ s / 2 := by linarith
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1.le (by norm_num)
  have hg1 : 𝒟.g ≤ s := by nlinarith
  have hs40 : s ≤ H' ^ (-(1 / 40 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num)
  have hWin := hW s hg1 hs40
  have hz1 : ∀ p, |(𝒟.pn⁻¹ • Z) p| ≤ 1 := fun p => by
    change |𝒟.pn⁻¹ * Z p| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp0), inv_mul_le_iff₀ hp0, mul_one]; exact hZ p
  have hynorm : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => by rw [Real.norm_eq_abs]; exact hy x a
  have hw : ‖𝒟.g • (𝒟.embL m y + 𝒟.embC m 𝒟.pn)‖ < s := by
    rw [norm_smul, Real.norm_of_nonneg hg0.le]
    have h1 : ‖𝒟.embL m y + 𝒟.embC m 𝒟.pn‖ ≤ 1 + 𝒟.pn := (norm_add_le _ _).trans (add_le_add
      (((𝒟.embL m).le_opNorm y).trans ((mul_le_of_le_one_left (norm_nonneg y) vacx_embL_norm).trans hynorm))
      (vacx_embC_norm hp0.le))
    calc _ ≤ 𝒟.g * (1 + 𝒟.pn) := mul_le_mul_of_nonneg_left h1 hg0.le
      _ < s := by linarith
  obtain ⟨hcfg, hfld⟩ := vacx_window_point hb0 hp0 y Z
  have hang : ∀ x, ‖𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x‖ ≤ C * (𝒟.R : ℝ) ^ 4 * s := fun x => by
    have h1 := envv_jet_size ((hwin hσ.le 𝒟 hTe (by linarith : (0 : ℝ) ≤ β) hWin m (𝒟.pn⁻¹ • Z) hz1 _ hw).1 x)
    simp only [hcfg, hfld] at h1
    exact h1
  -- the comparison
  have hcmp := hcmp hR₀ m
  set A : ℝ := Real.exp (c * 𝒟.R) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set a : ℝ := E * (𝒟.R : ℝ) ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hZ1 : ∀ p, |Real.sqrt 𝒟.b⁻¹ * Z p| ≤ 1 := fun p => by
    change |𝒟.g * Z p| ≤ 1
    rw [abs_mul, abs_of_pos hg0]
    have h1 := mul_le_mul_of_nonneg_left (hZ p) hg0.le
    nlinarith
  have ha1 : a * (C * (𝒟.R : ℝ) ^ 4 * s) ≤ ρ / a / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    simp only [Real.rpow_zero, one_pow, mul_one] at e5
    have e5' : 2 * E ^ 2 * 256 * C * ρ⁻¹ * (𝒟.R' : ℝ) ^ 8 * s ≤ 1 := e5
    calc a * (C * (𝒟.R : ℝ) ^ 4 * s) * (a * 2) = 2 * E ^ 2 * C * (𝒟.R : ℝ) ^ 8 * s := by rw [ha]; ring
      _ ≤ 2 * E ^ 2 * C * (2 * (𝒟.R' : ℝ)) ^ 8 * s := by gcongr
      _ = ρ * (2 * E ^ 2 * 256 * C * ρ⁻¹ * (𝒟.R' : ℝ) ^ 8 * s) := by field_simp; ring
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left e5' hρ.le
      _ = ρ := mul_one ρ
  have ha2 : a * (a ^ 20 / A) ≤ ρ / a / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have h1 := hr₂ 𝒟.R hR₂
    calc a * (a ^ 20 / A) * (a * 2) = ρ * (2 * E ^ 22 * ρ⁻¹ * (𝒟.R : ℝ) ^ 44) / A := by rw [ha]; field_simp
      _ ≤ ρ * A / A := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hρ.le) hA0.le
      _ = ρ := by field_simp
  have hm1 : ∀ x, a * ‖𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x‖ ≤ ρ / a / 2 := fun x =>
    (mul_le_mul_of_nonneg_left (hang x) ha0.le).trans ha1
  have hra : 0 < ρ / a := div_pos hρ ha0
  have hm2 : ∀ x, a * ‖𝒟.full.angle m 𝒟.b (𝒟.torV m y) Z x‖ ≤ ρ / a := fun x => by
    have h1 := (hcmp.base.ang (𝒟.torV m y) hZ1 x).dist
    have h2 : ‖𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x - 𝒟.full.angle m 𝒟.b (𝒟.torV m y) Z x‖ ≤ a ^ 20 / A := by
      rw [le_div_iff₀ hA0, mul_comm]; exact h1
    have h3 := norm_sub_norm_le (𝒟.full.angle m 𝒟.b (𝒟.torV m y) Z x) (𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x)
    rw [norm_sub_rev] at h3
    calc a * ‖𝒟.full.angle m 𝒟.b (𝒟.torV m y) Z x‖
        ≤ a * (‖𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x‖ + a ^ 20 / A) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
      _ = a * ‖𝒟.model.angle m 𝒟.b (𝒟.torV m y) Z x‖ + a * (a ^ 20 / A) := mul_add _ _ _
      _ ≤ ρ / a / 2 + ρ / a / 2 := add_le_add (hm1 x) ha2
      _ = ρ / a := by ring
  have hv : ∀ i, |𝒟.model.vertex m 𝒟.b (𝒟.torV m y) Z i - 𝒟.full.vertex m 𝒟.b (𝒟.torV m y) Z i| ≤
      𝒟.b * a ^ 341 / A := fun i =>
    (hcmp.vertex (𝒟.torV m y) hZ1 (fun x => (hm1 x).trans (by linarith)) hm2 i).abs_sub hA0
  have hδ0 : 0 ≤ 𝒟.b * a ^ 341 / A := by positivity
  -- the sum over the vertices of the anchor
  have hsum : |anchorAt m 𝒟.model 𝒟.b (𝒟.torV m y) Z O - anchorAt m 𝒟.full 𝒟.b (𝒟.torV m y) Z O| ≤
      114 * (fr.L : ℝ) ^ 2 * (𝒟.b * a ^ 341 / A) := by
    unfold anchorAt
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i : StepModel.VacIdx m 𝒟.L, (if StepModel.vacAnchor m i = O then 𝒟.b * a ^ 341 / A else 0) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          split_ifs
          · exact hv i
          · rw [sub_self, abs_zero]
      _ = ((Finset.univ.filter fun i : StepModel.VacIdx m 𝒟.L => StepModel.vacAnchor m i = O).card : ℝ) *
          (𝒟.b * a ^ 341 / A) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ0
          have h1 := vacb_card_anchor (m := m) (L := 𝒟.L) O
          exact_mod_cast h1
  refine hsum.trans ?_
  -- the numbers
  set e : ℝ := Real.exp (c / 2 * 𝒟.R) with he
  have he0 : 0 < e := Real.exp_pos _
  have hAe : A = e * e := by rw [hA, he, ← Real.exp_add]; congr 1; ring
  have h1 : 456 * (fr.L : ℝ) ^ 2 * E ^ 341 * (𝒟.R : ℝ) ^ 682 ≤ e := hr₃ 𝒟.R hR₃
  have h2 : H' ^ (7 / 2 : ℝ) ≤ e := e6 𝒟.R (vacx_log_sq_le hN)
  have h3 : a ^ 341 = E ^ 341 * (𝒟.R : ℝ) ^ 682 := by rw [ha, mul_pow, ← pow_mul]
  have hb4 : 𝒟.b ≤ 4 * H' := hN.b_le
  have hE341 : 0 < E ^ 341 * (𝒟.R : ℝ) ^ 682 := by positivity
  have h72 : 0 < H' ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hH0 _
  calc 114 * (fr.L : ℝ) ^ 2 * (𝒟.b * a ^ 341 / A)
      ≤ 114 * (fr.L : ℝ) ^ 2 * (4 * H' * a ^ 341 / A) := by gcongr
    _ = H' * (456 * (fr.L : ℝ) ^ 2 * E ^ 341 * (𝒟.R : ℝ) ^ 682) / (e * e) := by rw [h3, hAe]; ring
    _ ≤ H' * e / (e * e) := by gcongr
    _ = H' / e := by field_simp
    _ ≤ H' / H' ^ (7 / 2 : ℝ) := div_le_div_of_nonneg_left hH0.le h72 h2
    _ = H' ^ (-(5 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hH0.le]
        nth_rewrite 1 [← Real.rpow_one H']
        rw [← Real.rpow_add hH0]; norm_num

/-! ### 3. The numbers -/

/-- The final inequality of `GoodNums`, for real numbers. `l` stands for `R' p`. -/
lemma vacx_good_final {H l g s j p b R C Nl C₆ B K₁ : ℝ} (hH : 1 < H) (hl : 1 ≤ l) (hs : s = H ^ (-(1 / 20 : ℝ)))
    (hg0 : 0 < g) (hg : g ≤ 2 * H ^ (-(1 / 2 : ℝ))) (hj : 1 ≤ j) (hjl : j ≤ l ^ 2) (hp : 1 ≤ p) (hpl : p ≤ l)
    (hb0 : 0 < b) (hb : b ≤ 4 * H) (hR0 : 0 < R) (hR : R ≤ 2 * l) (hC : 0 ≤ C) (hNl : 0 ≤ Nl) (hC₆ : 1 ≤ C₆) (hB : 0 ≤ B)
    (hK₁ : K₁ = 9 * Nl * C * 2 ^ 35)
    (h : (K₁ + C₆ * (K₁ + 1 + B * 2 ^ 12)) * l ^ 38 * H ^ (-(23 / 10 : ℝ)) ≤ H ^ (-(9 / 4 : ℝ))) :
    9 * (Nl * (C * R ^ 12 * (b * s ^ 3))) * ((2 * g / s) ^ 7 * (j + p) ^ 7) +
      C₆ * j ^ 6 * (9 * (Nl * (C * R ^ 12 * (b * s ^ 3))) * ((2 * g / s) ^ 7 * (j + p) ^ 7) + H ^ (-(5 / 2 : ℝ)) +
        B * (g ^ 5 * (1 + p) ^ 7)) ≤ H ^ (-(9 / 4 : ℝ)) := by
  have hH0 : 0 < H := by linarith
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hH0 _
  have h12 : 0 < H ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hH0 _
  have h920 : 0 < H ^ (-(9 / 20 : ℝ)) := Real.rpow_pos_of_pos hH0 _
  have hX : 0 < H ^ (-(23 / 10 : ℝ)) := Real.rpow_pos_of_pos hH0 _
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hjp0 : 0 ≤ j + p := by linarith
  have hjp : j + p ≤ 2 * l ^ 2 := by nlinarith
  have hgs : 2 * g / s ≤ 4 * H ^ (-(9 / 20 : ℝ)) := by
    rw [div_le_iff₀ hs0, hs, mul_assoc, ← Real.rpow_add hH0]
    rw [show (-(9 / 20 : ℝ)) + -(1 / 20) = -(1 / 2) by norm_num]
    linarith
  have hgs0 : 0 ≤ 2 * g / s := by positivity
  set T : ℝ := 9 * (Nl * (C * R ^ 12 * (b * s ^ 3))) * ((2 * g / s) ^ 7 * (j + p) ^ 7) with hT
  have hpow : H * s ^ 3 * (H ^ (-(9 / 20 : ℝ))) ^ 7 = H ^ (-(23 / 10 : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hH0.le, ← Real.rpow_mul hH0.le]
    nth_rewrite 1 [← Real.rpow_one H]
    rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]; norm_num
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hT1 : T ≤ K₁ * (l ^ 26 * H ^ (-(23 / 10 : ℝ))) := by
    have a1 : R ^ 12 ≤ (2 * l) ^ 12 := pow_le_pow_left₀ hR0.le hR 12
    have a2 : b * s ^ 3 ≤ 4 * H * s ^ 3 := mul_le_mul_of_nonneg_right hb (by positivity)
    have a3 : (2 * g / s) ^ 7 ≤ (4 * H ^ (-(9 / 20 : ℝ))) ^ 7 := pow_le_pow_left₀ hgs0 hgs 7
    have a4 : (j + p) ^ 7 ≤ (2 * l ^ 2) ^ 7 := pow_le_pow_left₀ hjp0 hjp 7
    have a5 : C * R ^ 12 * (b * s ^ 3) ≤ C * (2 * l) ^ 12 * (4 * H * s ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a1 hC) a2 (by positivity) (by positivity)
    have a6 : (2 * g / s) ^ 7 * (j + p) ^ 7 ≤ (4 * H ^ (-(9 / 20 : ℝ))) ^ 7 * (2 * l ^ 2) ^ 7 :=
      mul_le_mul a3 a4 (by positivity) (by positivity)
    have a7 : 9 * (Nl * (C * R ^ 12 * (b * s ^ 3))) ≤ 9 * (Nl * (C * (2 * l) ^ 12 * (4 * H * s ^ 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a5 hNl) (by norm_num)
    calc T ≤ 9 * (Nl * (C * (2 * l) ^ 12 * (4 * H * s ^ 3))) * ((4 * H ^ (-(9 / 20 : ℝ))) ^ 7 * (2 * l ^ 2) ^ 7) :=
          mul_le_mul a7 a6 (by positivity) (by positivity)
      _ = K₁ * (l ^ 26 * (H * s ^ 3 * (H ^ (-(9 / 20 : ℝ))) ^ 7)) := by rw [hK₁]; ring
      _ = _ := by rw [hpow]
  have h52 : H ^ (-(5 / 2 : ℝ)) ≤ H ^ (-(23 / 10 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hH.le (by norm_num)
  have h26 : (1 : ℝ) ≤ l ^ 26 := one_le_pow₀ hl
  have hT2 : H ^ (-(5 / 2 : ℝ)) ≤ l ^ 26 * H ^ (-(23 / 10 : ℝ)) := h52.trans (le_mul_of_one_le_left hX.le h26)
  have hT3 : g ^ 5 * (1 + p) ^ 7 ≤ 2 ^ 12 * (l ^ 26 * H ^ (-(23 / 10 : ℝ))) := by
    have h1 : (H ^ (-(1 / 2 : ℝ))) ^ 5 = H ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; norm_num
    have a1 : g ^ 5 ≤ (2 * H ^ (-(1 / 2 : ℝ))) ^ 5 := pow_le_pow_left₀ hg0.le hg 5
    have a2 : (1 + p) ^ 7 ≤ (2 * l) ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith) 7
    have a3 : l ^ 7 ≤ l ^ 26 := pow_le_pow_right₀ hl (by norm_num)
    calc g ^ 5 * (1 + p) ^ 7 ≤ (2 * H ^ (-(1 / 2 : ℝ))) ^ 5 * (2 * l) ^ 7 :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = 2 ^ 12 * (l ^ 7 * H ^ (-(5 / 2 : ℝ))) := by rw [mul_pow, h1]; ring
      _ ≤ 2 ^ 12 * (l ^ 26 * H ^ (-(23 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul a3 h52 (Real.rpow_nonneg hH0.le _) (by positivity)) (by norm_num)
  set X : ℝ := l ^ 26 * H ^ (-(23 / 10 : ℝ)) with hXd
  have hX0 : 0 < X := by positivity
  have hT3' : B * (g ^ 5 * (1 + p) ^ 7) ≤ B * 2 ^ 12 * X := by
    calc _ ≤ B * (2 ^ 12 * X) := mul_le_mul_of_nonneg_left hT3 hB
      _ = _ := by ring
  have h6 : j ^ 6 ≤ l ^ 12 := by
    calc j ^ 6 ≤ (l ^ 2) ^ 6 := pow_le_pow_left₀ (by linarith) hjl 6
      _ = l ^ 12 := by ring
  have hC60 : 0 ≤ C₆ := by linarith
  have hsum : T + H ^ (-(5 / 2 : ℝ)) + B * (g ^ 5 * (1 + p) ^ 7) ≤ (K₁ + 1 + B * 2 ^ 12) * X := by linarith
  have hsum0 : 0 ≤ T + H ^ (-(5 / 2 : ℝ)) + B * (g ^ 5 * (1 + p) ^ 7) := by
    have := Real.rpow_nonneg hH0.le (-(5 / 2 : ℝ))
    have h7 : 0 ≤ B * (g ^ 5 * (1 + p) ^ 7) := by positivity
    linarith
  have hl12 : (1 : ℝ) ≤ l ^ 12 := one_le_pow₀ hl
  calc _ ≤ K₁ * X + C₆ * l ^ 12 * ((K₁ + 1 + B * 2 ^ 12) * X) :=
        add_le_add hT1 (mul_le_mul (mul_le_mul_of_nonneg_left h6 hC60) hsum hsum0 (by positivity))
    _ ≤ l ^ 12 * (K₁ * X) + C₆ * l ^ 12 * ((K₁ + 1 + B * 2 ^ 12) * X) :=
        add_le_add_left (le_mul_of_one_le_left (by positivity) hl12) _
    _ = (K₁ + C₆ * (K₁ + 1 + B * 2 ^ 12)) * l ^ 38 * H ^ (-(23 / 10 : ℝ)) := by rw [hXd]; ring
    _ ≤ _ := h

/-- The numbers for the comparison on good fields, from four inequalities for large `H'`. -/
lemma vacx_good_nums {𝒟 : VacData M σ} (hN : 𝒟.Nums) (hP : 0 ≤ 𝒟.P) (hL : 9600 ≤ 𝒟.L) (hH1 : 1 < 𝒟.H') {B r C C₆ Nl K₁ : ℝ}
    (hB : 0 ≤ B) (hr : 0 < r) (hC : 0 ≤ C) (hC₆ : 1 ≤ C₆) (hNl : 0 ≤ Nl) (hK₁ : K₁ = 9 * Nl * C * 2 ^ 35)
    (e0 : 16 * ((M.dim : ℝ) + 1) ≤ 𝒟.R') (e1 : 8 * ((𝒟.R' : ℝ) * 𝒟.pn) ^ 2 * 𝒟.H' ^ (-(9 / 20 : ℝ)) ≤ 1)
    (e2 : 4 * r⁻¹ * ((𝒟.R' : ℝ) * 𝒟.pn) * 𝒟.H' ^ (-(1 / 2 : ℝ)) ≤ 1)
    (e3 : (K₁ + C₆ * (K₁ + 1 + B * 2 ^ 12)) * ((𝒟.R' : ℝ) * 𝒟.pn) ^ 38 * 𝒟.H' ^ (-(23 / 10 : ℝ)) ≤
      𝒟.H' ^ (-(9 / 4 : ℝ))) :
    GoodNums 𝒟 B r C C₆ Nl (𝒟.H' ^ (-(1 / 20 : ℝ))) ∧ 𝒟.g ≤ 𝒟.H' ^ (-(1 / 20 : ℝ)) := by
  have hH0 : 0 < 𝒟.H' := by linarith
  have hb0 : 0 < 𝒟.b := by linarith [hN.b_one]
  have hg0 := vacx_g_pos hN
  have hgH := vacx_g_le hN
  have hp1 := hN.one_le_pn
  have hp0 : 0 < 𝒟.pn := by linarith
  have hR'R : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hN.R'_le
  have hRR' : (𝒟.R : ℝ) ≤ 2 * 𝒟.R' := by exact_mod_cast hN.R_le
  have hdim : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hR'1 : (1 : ℝ) ≤ 𝒟.R' := by linarith
  have hR'16' : (16 : ℝ) ≤ 𝒟.R' := by linarith
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have hh0 : 0 < 𝒟.H' ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hH0 _
  set s : ℝ := 𝒟.H' ^ (-(1 / 20 : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hH0 _
  set l : ℝ := (𝒟.R' : ℝ) * 𝒟.pn with hl
  have hl1 : 1 ≤ l := one_le_mul_of_one_le_of_one_le hR'1 hp1
  have hpl : 𝒟.pn ≤ l := le_mul_of_one_le_left hp0.le hR'1
  have hRl : (𝒟.R' : ℝ) ≤ l := le_mul_of_one_le_right (by linarith) hp1
  have hrad : 𝒟.jetRad ≤ l ^ 2 := by
    change (𝒟.R' : ℝ) ^ 2 * 𝒟.pn ≤ ((𝒟.R' : ℝ) * 𝒟.pn) ^ 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hrad1 : 1 ≤ 𝒟.jetRad := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR'1) hp1
  have hradp : 𝒟.jetRad + 𝒟.pn ≤ 2 * l ^ 2 := by
    have : l ≤ l ^ 2 := by nlinarith
    linarith
  have hgs : 2 * 𝒟.g / s ≤ 4 * 𝒟.H' ^ (-(9 / 20 : ℝ)) := by
    rw [div_le_iff₀ hs0, hs, mul_assoc, ← Real.rpow_add hH0]
    rw [show (-(9 / 20 : ℝ)) + -(1 / 20) = -(1 / 2) by norm_num]
    linarith
  have hgs0 : 0 < 2 * 𝒟.g / s := by positivity
  have h920 : 0 < 𝒟.H' ^ (-(9 / 20 : ℝ)) := Real.rpow_pos_of_pos hH0 _
  have hstep' : 2 * 𝒟.g / s * (𝒟.jetRad + 𝒟.pn) ≤ 1 := by
    calc 2 * 𝒟.g / s * (𝒟.jetRad + 𝒟.pn) ≤ 4 * 𝒟.H' ^ (-(9 / 20 : ℝ)) * (2 * l ^ 2) :=
          mul_le_mul hgs hradp (by linarith) (by positivity)
      _ = 8 * l ^ 2 * 𝒟.H' ^ (-(9 / 20 : ℝ)) := by ring
      _ ≤ 1 := e1
  have hstep : 2 * 𝒟.g / s ≤ 1 := (le_mul_of_one_le_right hgs0.le (by linarith)).trans hstep'
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1.le (by norm_num)
  have hg_le_s : 𝒟.g ≤ s := by rw [div_le_iff₀ hs0] at hstep; linarith
  refine ⟨?_, hg_le_s⟩
  exact
    { s_pos := hs0
      g_pos := hg0
      g_le := hg_le_s.trans hs1
      g_sq := by
        unfold VacData.g
        rw [Real.sq_sqrt (inv_pos.mpr hb0).le, inv_inv]
      pn_one := hp1
      rad_one := hrad1
      step := hstep
      step' := hstep'
      gr := by
        calc 𝒟.g * (1 + 𝒟.pn) ≤ 2 * 𝒟.H' ^ (-(1 / 2 : ℝ)) * (2 * l) :=
              mul_le_mul hgH (by linarith) (by linarith) (by positivity)
          _ = r * (4 * r⁻¹ * l * 𝒟.H' ^ (-(1 / 2 : ℝ))) := by field_simp; ring
          _ ≤ r * 1 := mul_le_mul_of_nonneg_left e2 hr.le
          _ = r := mul_one r
      Nl_nonneg := hNl
      C_nonneg := hC
      noise := by
        have h1 := vacx_t_ge hN hP
        have h2 : 𝒟.g * 𝒟.pn ≤ 2 * 𝒟.H' ^ (-(1 / 2 : ℝ)) * 𝒟.pn := mul_le_mul_of_nonneg_right hgH hp0.le
        rw [le_div_iff₀ (by positivity)]
        calc 𝒟.g * 𝒟.pn * (2 * ((M.dim : ℝ) + 1)) ≤ 2 * 𝒟.H' ^ (-(1 / 2 : ℝ)) * 𝒟.pn * (2 * ((M.dim : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 8 * ((M.dim : ℝ) + 1) * (𝒟.H' ^ (-(1 / 2 : ℝ)) * 𝒟.pn / 2) := by ring
          _ ≤ 𝒟.R * 𝒟.t := mul_le_mul (by linarith) h1 (by positivity) hR0.le
      cut := by
        have h1 : 𝒟.R ≤ 2 * 𝒟.R' := hN.R_le
        have h2 : 16 ≤ 𝒟.R' := by exact_mod_cast hR'16'
        have h3 : 2 * 𝒟.R / 𝒟.L ≤ 2 * 𝒟.R / 9600 := Nat.div_le_div_left hL (by norm_num)
        omega
      final := vacx_good_final hH1 hl1 hs hg0 hgH hrad1 hrad hp1 hpl hb0 hN.b_le hR0 (by linarith) hC hNl hC₆ hB hK₁ e3 }

/-! ### 4. Good fields -/

/-- **Good fields, in the regime**, given the size of the predicted angles. -/
theorem vacx_good_regime (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hangle : CoefRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ y ∈ 𝒟.jetDom,
      ∀ O ∈ 𝒟.nearTor m, ∀ x ∈ 𝒟.regTor m O, ∀ a,
        |𝒟.model.predMean m (𝒟.torV m y) x a| ≤ 𝒟.R * 𝒟.t / (2 * (M.dim + 1))) :
    CoefRegime M hM T K d0 σ fun 𝒟 V => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ O ∈ 𝒟.nearTor m, ∀ Z ∈ 𝒟.goodZ m O,
      JetLe 𝒟.jetDom (𝒟.H' ^ (-(9 / 4 : ℝ))) fun y => 𝒟.cutAt m y O Z - 𝒟.polAt m V y O (𝒟.cutZ m O Z) := by
  obtain ⟨r₁, cw, Cw, hpos, hwin⟩ := vacx_window hT
  obtain ⟨C₆, hC₆1, hC₆⟩ := vacx_poly_jet 6
  obtain ⟨L₀, hreg⟩ := (vacx_short_full_proof M hM T hT K d0 hσ).and hangle
  refine ⟨max L₀ 9600, fun fr hfr' β hβ τ B r H hB hr hr1 hτσ => ?_⟩
  have hfr : fr.Ok hM T K d0 9600 := hfr'.mono (le_max_right _ _)
  obtain ⟨P₀, hreg⟩ := hreg fr (hfr'.mono (le_max_left _ _)) β hβ τ B r H hB hr hr1 hτσ
  refine ⟨max P₀ 0, fun Cadm P hP' => ?_⟩
  have hP : 0 ≤ P := (le_max_right _ _).trans hP'
  have hTe : fr.T = T := hfr.T_eq
  obtain ⟨hr₁, hcw, hCw⟩ := hpos fr.L fr.fam fr.spec β
  set C : ℝ := Cw fr.L fr.fam fr.spec β with hC
  set Nl : ℝ := 114 * (fr.L : ℝ) ^ 2 with hNl
  have hNl0 : 0 ≤ Nl := by positivity
  have hC0 : 0 ≤ C := by linarith
  set K₁ : ℝ := 9 * Nl * C * 2 ^ 35 with hK₁
  filter_upwards [vacx_frame_ok (σ := σ) hT hfr hβ Cadm hP, hreg Cadm P ((le_max_left _ _).trans hP'),
    vacx_win_ok (σ := σ) hT hfr H hβ (C := C) hr₁ hcw Cadm hP, eventually_le_levelRad (16 * (M.dim + 1)),
    eventually_polylog_mul_le 8 2 P (show (-(9 / 20 : ℝ)) < 0 by norm_num),
    eventually_polylog_mul_le (4 * r⁻¹) 1 P (show (-(1 / 2 : ℝ)) < 0 by norm_num),
    eventually_polylog_mul_le (K₁ + C₆ * (K₁ + 1 + B * 2 ^ 12)) 38 P
      (show (-(23 / 10 : ℝ)) < -(9 / 4 : ℝ) by norm_num), eventually_gt_atTop 1]
    with H' hF hreg hW hR e1 e2 e3 hH1 h b lists lists' al ka hD V hV
  have hF := hF h b lists lists' al ka hD
  have hW := hW h b lists lists' al ka hD
  obtain ⟨⟨m₂, hshort⟩, m₃, hang⟩ := hreg h b lists lists' al ka hD V hV
  have hN := hF.nums
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  rw [Real.rpow_zero, ← mul_pow] at e1
  rw [Real.rpow_zero, pow_one, pow_one] at e2
  rw [← mul_pow] at e3
  obtain ⟨hGN, hgs⟩ := vacx_good_nums (𝒟 := 𝒟) hN hP hfr.L_le hH1 hB hr hC0 hC₆1 hNl0 hK₁ hR e1 e2 e3
  have hWin := hW _ hgs (Real.rpow_le_rpow_of_exponent_le hH1.le (by norm_num))
  refine ⟨max (2 ^ 12 * (𝒟.R' + 1)) (max m₂ m₃), fun m _ hm O hO Z hZ => ?_⟩
  have hm1 : 2 ^ 12 * (𝒟.R' + 1) ≤ m := (le_max_left _ _).trans hm
  have hm2 : m₂ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm3 : m₃ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hcard : ∀ O : TorusSite m, ((Finset.univ.filter fun i : StepModel.VacIdx m 𝒟.L =>
      StepModel.vacAnchor m i = O).card : ℝ) ≤ Nl := fun O => by
    have h1 := vacb_card_anchor (m := m) (L := 𝒟.L) O
    change _ ≤ 114 * (fr.L : ℝ) ^ 2
    exact_mod_cast h1
  exact vacx_good_of hF hV H.τ_pos.le H.six hGN (fun z hz w hw i =>
    (hwin hσ.le 𝒟 hTe (by linarith : (0 : ℝ) ≤ β) hWin m z hz w hw).2 i) hC₆ hcard hm1
    (hshort m hm2) (hang m hm3) hO hZ

end PCMMassGap
