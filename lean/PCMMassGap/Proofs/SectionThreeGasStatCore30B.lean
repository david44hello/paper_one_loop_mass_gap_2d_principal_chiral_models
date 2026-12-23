-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasStatPat30B
public import PCMMassGap.Proofs.SectionThreeGasStatCalc30B
import Mathlib

/-!
# Section 3, the gas of one step: the rows at the prediction of the empty pattern

`stat_core`: size and eight derivatives of a row at the prediction, if the output spins within `statRange` of its
reference block are good and the directions bounded there. The linear part is `t'` times the size of the ratios
(`stat_lin`), the quadratic part is the square of this size, up to a power of `R`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Classical

variable {M : PCMGroupRep}

/-- Rescaling of the directions. -/
lemma stat_move_scale {S : Type*} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {r : ℕ} {B : ℝ}
    (hB : B ≠ 0) (v : Fin r → S → Fin M.dim → ℝ) (θ : Fin r → ℝ) (q : S → M.G) :
    moveCfg M T v θ q = moveCfg M T (fun k Y a => B⁻¹ * v k Y a) (B • θ) q := by
  funext x
  unfold moveCfg
  congr 2
  funext a
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp

namespace GasData

variable {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
  {K : O4Consts} {A : ℝ}

/-- The numbers behind the region of a row. -/
lemma stat_region (hF : 𝒟.StatFacts T K A) : 𝒟.statRange + 1 ≤ 𝒟.R' / 4 ∧ 32 * 𝒟.statRange ≤ 𝒟.R ∧
    2 * (kernelRange 𝒟.R : ℝ) + 2 * 𝒟.L ≤ 𝒟.R ∧ 5 * (kernelRange 𝒟.R : ℝ) + 11 * 𝒟.L ≤ 8 * 𝒟.R := by
  have hL := hF.nums.six_le
  obtain ⟨-, -, h1, -⟩ := stat_A_parts 𝒟.fam hL
  have h2 : 100 * 𝒟.L + 100 ≤ 𝒟.R := by exact_mod_cast h1.trans (hF.one_le.trans hF.nums.A_le_R)
  have h3 := hF.nums.R_le
  have h4 : kernelRange 𝒟.R / 𝒟.L ≤ 𝒟.R / 1000 / 6 := (Nat.div_le_div_left hL (by norm_num)).trans le_rfl
  have h5 : 2 * kernelRange 𝒟.R + 2 * 𝒟.L ≤ 𝒟.R := by unfold kernelRange; omega
  have h6 : 5 * kernelRange 𝒟.R + 11 * 𝒟.L ≤ 8 * 𝒟.R := by unfold kernelRange; omega
  refine ⟨?_, ?_, by exact_mod_cast h5, by exact_mod_cast h6⟩ <;> unfold statRange <;> omega

/-- The row along moved output spins as a sum over ratios. -/
lemma stat_row_fun (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (i : Row m 𝒟.L) {r : ℕ}
    (v : Fin r → TorusSite m → Fin M.dim → ℝ) (a : Fin M.dim) :
    (fun θ : Fin r → ℝ => 𝒟.statRow m ∅ (moveCfg M 𝒟.T v θ V) u i a) = fun θ => ∑ κ, 𝒟.statCoef m i κ *
      ratioVec 𝒟.T (moveCfg M 𝒟.T v θ V (𝒟.statSrc m i κ)) (moveCfg M 𝒟.T v θ V (𝒟.statRef m i κ)) a :=
  funext fun _ => 𝒟.stat_row_eq m _ u i a

/-- The row is smooth along every family of directions. -/
lemma stat_row_smooth (hT : IsLieFrame M 𝒟.T) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (i : Row m 𝒟.L)
    {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ) :
    ContDiff ℝ 8 (fun θ : Fin r → ℝ => 𝒟.statRow m ∅ (moveCfg M 𝒟.T v θ V) u i) := by
  refine contDiff_pi.mpr fun a => ?_
  rw [stat_row_fun V u i v a]
  refine ContDiff.sum fun κ _ => contDiff_const.mul ?_
  have h1 : ContDiff ℝ 8 (fun θ => ratioVec 𝒟.T (moveCfg M 𝒟.T v θ V (𝒟.statSrc m i κ))
      (moveCfg M 𝒟.T v θ V (𝒟.statRef m i κ))) := by
    rw [ratioVec_move hT]
    exact (contDiff_spinSand 𝒟.T _).comp (ContinuousLinearMap.contDiff _)
  exact (contDiff_pi.mp h1) a

/-- **Size and derivatives of a row at the prediction of the empty pattern.** -/
theorem stat_core (hT : IsLieFrame M T) (K : O4Consts) (σ : ℝ) : ∃ N : ℝ, ∀ (𝒟 : GasData M σ) (A : ℝ), N ≤ A →
    𝒟.StatFacts T K A → ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ (i : Row m 𝒟.L) (V : TorusConfig M m),
      (∀ (z : TorusSite m) (d : Bool), torusSiteDist m z (refRow i) ≤ 𝒟.statRange →
        torusBondChord M m V (z, d) ≤ 4 * 𝒟.t') →
      ∀ (u : TorusConfig M (m * 𝒟.L)) (B : ℝ), 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k Y, torusSiteDist m Y (refRow i) ≤ 𝒟.statRange → ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
          ContDiff ℝ 8 (fun θ : Fin r → ℝ => 𝒟.statRow m ∅ (moveCfg M 𝒟.T v θ V) u i) ∧
          (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
            𝒟.statRow m ∅ (moveCfg M 𝒟.T v θ V) u i) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 20 * 𝒟.t ^ 2)) := by
  obtain ⟨C₁, hC₁, hrel⟩ := stat_rel_sm hT
  obtain ⟨C₂, hC₂, hcomb⟩ := stat_combine hT
  refine ⟨4 * (C₁ + C₂ + 1), fun 𝒟 A hNA hF m _ hm i V hV u B hB r v hv => ?_⟩
  have hT' : IsLieFrame M 𝒟.T := by rw [hF.nums.T_eq]; exact hT
  refine ⟨stat_row_smooth hT' V u i v, fun hr j hj => ?_⟩
  have hB0 : 0 < B := by linarith
  have hR := hF.R_one
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have hAR := hNA.trans hF.nums.A_le_R
  have ht0 := hF.nums.t_pos
  have ht'0 := hF.nums.t'_pos
  have htt := hF.nums.t'_le
  obtain ⟨-, hreg, -, -⟩ := stat_region hF
  have hreg' : 32 * (𝒟.statRange : ℝ) ≤ 𝒟.R := by exact_mod_cast hreg
  -- the scales
  have hsmall : C₁ * 𝒟.t' ≤ 1 := by
    have h1 : 𝒟.t ≤ (𝒟.R : ℝ) ^ 6 * 𝒟.t := le_mul_of_one_le_left ht0.le (one_le_pow₀ hR)
    calc C₁ * 𝒟.t' ≤ C₁ * (2 * 𝒟.t) := by gcongr
      _ = 2 * C₁ * 𝒟.t := by ring
      _ ≤ A * ((𝒟.R : ℝ) ^ 6 * 𝒟.t) := mul_le_mul (by linarith) h1 ht0.le (by linarith)
      _ ≤ 1 := hF.nums.small
  set c : ℝ := 𝒟.R * 𝒟.t' with hc
  have hc0 : 0 ≤ c := by positivity
  -- unit directions
  set v' : Fin r → TorusSite m → Fin M.dim → ℝ := fun k Y a => B⁻¹ * v k Y a with hv'
  have hv'le : ∀ Y, torusSiteDist m Y (refRow i) ≤ 𝒟.statRange → ∀ k a, |v' k Y a| ≤ 𝒟.t' := fun Y hY k a => by
    have h1 := spin_abs_le (by positivity) (hv k Y hY) a
    rw [hv']
    simp only
    rw [abs_mul, abs_of_pos (inv_pos.mpr hB0), inv_mul_le_iff₀ hB0]
    linarith
  have hY₀ : torusSiteDist m (refRow i) (refRow i) ≤ 𝒟.statRange := by rw [torusSiteDist_self]; exact Nat.zero_le _
  have hsm : ∀ Y, torusSiteDist m Y (refRow i) ≤ 𝒟.statRange →
      (∀ a, OldSm (fun θ => ratioVec T (moveCfg M T v' θ V Y) (moveCfg M T v' θ V (refRow i)) a) 0 c) ∧
      ∀ k, OldSm (fun θ => statRel M (moveCfg M T v' θ V Y) (moveCfg M T v' θ V (refRow i)) k) 0 c := fun Y hY => by
    refine hrel hr v' V Y (refRow i) 𝒟.t' c ht'0.le hsmall (hv'le Y hY) (hv'le _ hY₀) ?_ ?_
    · refine (chord_path V (by positivity) (refRow i) 𝒟.statRange hV _ le_rfl Y hY).trans ?_
      calc (𝒟.statRange : ℝ) * (4 * 𝒟.t') = 4 * 𝒟.statRange * 𝒟.t' := by ring
        _ ≤ 𝒟.R * 𝒟.t' := mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg 𝒟.statRange : (0 : ℝ) ≤ 𝒟.statRange)]) ht'0.le
    · exact mul_le_mul_of_nonneg_right (by linarith) ht'0.le
  -- second order
  have hsum := hcomb (fun θ : Fin r → ℝ => moveCfg M T v' θ V) 0 (refRow i)
    (fun Y => torusSiteDist m Y (refRow i) ≤ 𝒟.statRange) (𝒟.statCoef m i) (𝒟.statSrc m i) (𝒟.statRef m i)
    ((𝒟.R : ℝ) ^ 8) 𝒟.t' c ht'0.le hc0 (stat_coef_sum hF i) (fun κ hκ => stat_coef_supp hF.nums.six_le hκ)
    (stat_lin hF hm i) hsm
  have hbound : 𝒟.t' * c + (𝒟.R : ℝ) ^ 8 * (C₂ * c ^ 2) ≤ 𝒟.R ^ 20 * 𝒟.t ^ 2 := by
    have h1 : 𝒟.t' ^ 2 ≤ 4 * 𝒟.t ^ 2 := by nlinarith
    have h2 : (𝒟.R : ℝ) ≤ 𝒟.R ^ 10 := le_self_pow₀ hR (by norm_num)
    have h3 : (𝒟.R : ℝ) ^ 11 ≤ 𝒟.R ^ 20 := pow_le_pow_right₀ hR (by norm_num)
    calc 𝒟.t' * c + (𝒟.R : ℝ) ^ 8 * (C₂ * c ^ 2) = (𝒟.R + C₂ * 𝒟.R ^ 10) * 𝒟.t' ^ 2 := by rw [hc]; ring
      _ ≤ ((𝒟.R : ℝ) ^ 10 + C₂ * 𝒟.R ^ 10) * (4 * 𝒟.t ^ 2) := by gcongr
      _ = (4 * (1 + C₂)) * 𝒟.R ^ 10 * 𝒟.t ^ 2 := by ring
      _ ≤ 𝒟.R * 𝒟.R ^ 10 * 𝒟.t ^ 2 := by gcongr; linarith
      _ = 𝒟.R ^ 11 * 𝒟.t ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hrow : OldSm (fun θ : Fin r → ℝ => 𝒟.statRow m ∅ (moveCfg M 𝒟.T v' θ V) u i) 0 (𝒟.R ^ 20 * 𝒟.t ^ 2) := by
    refine old_sm_pi (by positivity) fun a => ?_
    rw [stat_row_fun V u i v' a, hF.nums.T_eq]
    exact (hsum a).mono hbound
  -- back to the given directions
  let J : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := B • ContinuousLinearMap.id ℝ _
  have hJ : ‖J‖ ≤ B := by
    refine ContinuousLinearMap.opNorm_le_bound _ hB0.le fun θ => ?_
    change ‖B • θ‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hB0.le]
  have hform : (fun θ : Fin r → ℝ => 𝒟.statRow m ∅ (moveCfg M 𝒟.T v θ V) u i) =
      (fun θ : Fin r → ℝ => 𝒟.statRow m ∅ (moveCfg M 𝒟.T v' θ V) u i) ∘ J := by
    funext θ
    change _ = 𝒟.statRow m ∅ (moveCfg M 𝒟.T v' (B • θ) V) u i
    rw [stat_move_scale 𝒟.T hB0.ne' v θ V]
  rw [hform]
  refine (spin_comp_linear J (x := 0) (by rw [map_zero]; exact hrow.1) hj).trans ?_
  rw [map_zero]
  calc _ ≤ 𝒟.R ^ 20 * 𝒟.t ^ 2 * B ^ j := mul_le_mul (hrow.2 j hj) (pow_le_pow_left₀ (norm_nonneg _) hJ j)
        (by positivity) (by positivity)
    _ = B ^ j * (𝒟.R ^ 20 * 𝒟.t ^ 2) := mul_comm _ _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB0.le ?_ j) (by positivity)
        exact le_mul_of_one_le_left hB0.le hR

end GasData

end PCMMassGap
