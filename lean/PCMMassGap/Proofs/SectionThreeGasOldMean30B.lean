-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldLog30B
public import PCMMassGap.Proofs.SectionThreeGasOldResp30B
import Mathlib

/-!
# Section 3, the gas of one step: the fine spins near one block

`old_spins`: near a block `c` with good output bonds, along moved output spins, the fine spin at `x` is
`exp(a_x + g Z_x) exp(b_x) V_c`. The angles `a_x`, `b_x` are smooth in the parameters, and `a_x + b_x` is the
conditional mean `P_h` of an affine family, up to an error smaller than `t'` over any power of `R`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-! ### 1. Tools -/

section Tools

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A combination with small coefficients of functions with one common bound. -/
lemma old_sm_comb (s : Finset ι) {k : ι → ℝ} {f : ι → E → F} {x : E} {S C : ℝ} (hS : 0 ≤ S)
    (hf : ∀ j ∈ s, OldSm (f j) x S) (hC : ∑ j ∈ s, |k j| ≤ C) : OldSm (fun θ => ∑ j ∈ s, k j • f j θ) x (C * S) := by
  refine (old_sm_sum s fun j hj => (hf j hj).smul (k j)).mono ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hC hS

end Tools

lemma old_move_eq (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {S : Type*} {r : ℕ}
    (v : Fin r → S → Fin M.dim → ℝ) (θ : Fin r → ℝ) (V : S → M.G) (Y : S) :
    moveCfg M T v θ V Y = expG M T ((0 + ∑ i, θ i • (WithLp.toLp 2 (v i Y) : OldV M) : OldV M)) * V Y := by
  unfold moveCfg
  congr 2
  funext a
  rw [zero_add, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Spins near a block with good bonds. -/
lemma old_ball_path {V : TorusConfig M m} {c : TorusSite m} (h : 𝒟.OldBall m V c) (ht : 0 ≤ 𝒟.t')
    (hR : 8 ≤ 𝒟.R') {Y Y' : TorusSite m} (hY : torusSiteDist m c Y ≤ 𝒟.R' / 2) (hY' : torusSiteDist m c Y' ≤ 𝒟.R' / 2) :
    M.chordDist (V Y) (V Y') ≤ 16 * 𝒟.t' * torusSiteDist m Y Y' := by
  have hbond : ∀ (z : TorusSite m) (d : Bool), torusSiteDist m c z + 1 ≤ 𝒟.R' →
      torusBondChord M m V (z, d) ≤ 4 * 𝒟.t' := fun z d hz => by
    refine h (z, d) (le_trans (Nat.le_succ _) hz) ?_
    have h1 := torusSiteDist_triangle m c z (bondEnd2 (z, d))
    have h2 := spin_dist_step m z d
    rw [bondEnd2_eq]
    rw [bondEnd2_eq] at h1
    simp only at h1 ⊢
    omega
  have hnear : ∀ (A B : TorusSite m) (k : ℕ), torusSiteDist m c B + k + 1 ≤ 𝒟.R' → torusSiteDist m A B ≤ k →
      M.chordDist (V A) (V B) ≤ torusSiteDist m A B * (4 * 𝒟.t') := fun A B k hk hAB => by
    refine chord_path V (by positivity) B k (fun z d hz => hbond z d ?_) _ hAB A le_rfl
    have := torusSiteDist_triangle m c B z
    rw [torusSiteDist_symm m B z] at this
    omega
  by_cases hd : torusSiteDist m Y Y' ≤ 𝒟.R' / 4
  · refine (hnear Y Y' (𝒟.R' / 4) (by omega) hd).trans ?_
    have : (0 : ℝ) ≤ (torusSiteDist m Y Y' : ℝ) * 𝒟.t' := by positivity
    linarith
  · have h1 := hnear Y c (𝒟.R' / 2) (by rw [torusSiteDist_self]; omega) (by rw [torusSiteDist_symm]; exact hY)
    have h2 := hnear Y' c (𝒟.R' / 2) (by rw [torusSiteDist_self]; omega) (by rw [torusSiteDist_symm]; exact hY')
    have h3 := chordDist_triangle M (V Y) (V c) (V Y')
    rw [chordDist_symm M (V c) (V Y')] at h3
    have h4 : torusSiteDist m Y c + torusSiteDist m Y' c ≤ 4 * torusSiteDist m Y Y' := by
      rw [torusSiteDist_symm m Y c, torusSiteDist_symm m Y' c]; omega
    have h5 : ((torusSiteDist m Y c : ℕ) : ℝ) + (torusSiteDist m Y' c : ℕ) ≤ 4 * (torusSiteDist m Y Y' : ℕ) := by
      exact_mod_cast h4
    nlinarith [mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 4 * 𝒟.t')]

/-- Coefficients of block value plus linear response minus conditional mean. -/
noncomputable def oldLam (x : TorusSite (m * 𝒟.L)) (Y : TorusSite m) : ℝ :=
  (if blockOfFine m 𝒟.L x = Y then 1 else 0) +
    ∑ p, 𝒟.meanCoef m ∅ x p * (∑ k, if 𝒟.oldSite m p.2 k = Y then 𝒟.oldCoef m p.2 k else 0) -
    torusP 𝒟.fam 𝒟.h m x Y

lemma old_lam_apply {F : Type*} [AddCommGroup F] [Module ℝ F] (x : TorusSite (m * 𝒟.L)) (f : TorusSite m → F) :
    ∑ Y, 𝒟.oldLam m x Y • f Y = f (blockOfFine m 𝒟.L x) +
      ∑ p, 𝒟.meanCoef m ∅ x p • ∑ k, 𝒟.oldCoef m p.2 k • f (𝒟.oldSite m p.2 k) -
      ∑ Y, torusP 𝒟.fam 𝒟.h m x Y • f Y := by
  unfold oldLam
  simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1
  · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mul_smul, ← Finset.smul_sum]
    congr 1
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The coefficients are small in `ℓ¹`. -/
lemma old_lam_sum {x : TorusSite (m * 𝒟.L)} {η : ℝ}
    (h : ∀ w : TorusSite m → ℝ, (∀ Y, |w Y| ≤ 1) →
      |w (blockOfFine m 𝒟.L x) + 𝒟.oldResp m w x - ∑ Y, torusP 𝒟.fam 𝒟.h m x Y * w Y| ≤ η) :
    ∑ Y, |𝒟.oldLam m x Y| ≤ η := by
  let w : TorusSite m → ℝ := fun Y => if 0 ≤ 𝒟.oldLam m x Y then 1 else -1
  have h1 := h w fun Y => by simp only [w]; split_ifs <;> simp
  have h2 := 𝒟.old_lam_apply m x w
  simp only [smul_eq_mul] at h2
  have h3 : ∑ Y, |𝒟.oldLam m x Y| = ∑ Y, 𝒟.oldLam m x Y * w Y := Finset.sum_congr rfl fun Y _ => by
    simp only [w]
    split_ifs with h4
    · rw [abs_of_nonneg h4, mul_one]
    · rw [abs_of_neg (not_le.mp h4)]; ring
  rw [h3, h2]
  exact (le_abs_self _).trans h1

/-- Rows of the conditional mean on the torus. -/
lemma old_P_row {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (x : TorusSite (m * L)) : ∑ Y, |torusP fam h m x Y| ≤ fam.C0 :=
  foldT_abs_sum_le (n := m) (A := fam.P h (liftSite x))
    (AbsLe.of_exp fam.hm_op.le (fun Y => siteDistToCoarse_nonneg _ Y) ((fam.P_row_bounds h).1 (liftSite x)))

/-- Rate of the numerical tails. -/
noncomputable def oldRate {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ := fam.m_op / (1000 * L)

lemma old_tail_le {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (R : ℕ) :
    cutTail fam.m_op (kernelRange R) L ≤ Real.exp fam.m_op * Real.exp (-(oldRate fam * R)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hμ := fam.hm_op
  unfold cutTail oldRate
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (R : ℝ) / 1000 - 1 ≤ (kernelRange R : ℝ) := by
    have h2 : (R : ℝ) < 1000 * ((kernelRange R : ℝ) + 1) := by
      have : R < 1000 * (R / 1000 + 1) := by omega
      exact_mod_cast this
    linarith
  have h3 : fam.m_op * ((R : ℝ) / 1000 - 1) / L ≤ fam.m_op * (kernelRange R : ℝ) / L :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hμ.le) hL0.le
  have h4 : fam.m_op / L ≤ fam.m_op := div_le_self hμ.le hL1
  have h5 : fam.m_op * ((R : ℝ) / 1000 - 1) / L = fam.m_op / (1000 * L) * R - fam.m_op / L := by field_simp
  rw [← mul_div_assoc]
  linarith

/-- Size of the coefficients of a prediction, as a number over the fourth power of `R`. -/
noncomputable def oldMeanC {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  (holePrecLowerConst L / 2)⁻¹ * (32 * opC fam + 8)

lemma old_mean_coef (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hR : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2) (hR3 : 3 ≤ 𝒟.R) (x : TorusSite (m * 𝒟.L)) :
    ∑ p, |𝒟.meanCoef m ∅ x p| ≤ oldMeanC 𝒟.fam * (𝒟.R : ℝ) ^ 4 := by
  have h1 := 𝒟.spin_meanCoef_sum m hL hhist hR ∅ x
  have hc : 0 < (holePrecLowerConst 𝒟.L / 2)⁻¹ := inv_pos.mpr (half_pos (holePrecLowerConst_pos hL))
  have hR3' : (3 : ℝ) ≤ 𝒟.R := by exact_mod_cast hR3
  have h2 : 2 * (kernelRange 𝒟.R : ℝ) + 1 ≤ 𝒟.R := by
    have : 2 * kernelRange 𝒟.R + 1 ≤ 𝒟.R := by unfold kernelRange; omega
    exact_mod_cast this
  have h3 : (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 ≤ (𝒟.R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hC := (opC_pos 𝒟.fam).le
  have h4 : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  refine h1.trans ?_
  unfold oldMeanC
  calc _ ≤ (𝒟.R : ℝ) ^ 2 * ((holePrecLowerConst 𝒟.L / 2)⁻¹ * (32 * (𝒟.R : ℝ) ^ 2 * opC 𝒟.fam + 8 * (𝒟.R : ℝ) ^ 2)) := by
        refine mul_le_mul h3 (mul_le_mul_of_nonneg_left ?_ hc.le) (by positivity) (by positivity)
        have h5 : 32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam ≤ 32 * (𝒟.R : ℝ) ^ 2 * opC 𝒟.fam := by gcongr
        linarith
    _ = _ := by ring

end GasData

/-- Numbers of `old_spins`. -/
noncomputable def oldSpinA (Cl rl r4 C4 rr Cr τ : ℝ) {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  let Cop := opC fam + opC fam * opC fam
  100 + 16 * Cl + 16 / rl + 2 / r4 + 6 / rr + 2 * C4 + 6 + 6 * GasData.oldMeanC fam * Cop * (τ + 1) * Real.exp fam.m_op +
    108 * GasData.oldMeanC fam * Cop * Cr + 12 * (fam.C0 + 1) * C4

set_option maxHeartbeats 800000 in
/-- **The fine spins near one block.** -/
theorem old_spins (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ) : ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ n : ℕ,
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (c : TorusSite m) (V : TorusConfig M m), 𝒟.OldBall m V c → ∀ r : ℕ, r ≤ 8 →
      ∀ v : Fin r → TorusSite m → Fin M.dim → ℝ,
        (∀ i Y, torusSiteDist m c Y ≤ 𝒟.R' → ‖(WithLp.toLp 2 (v i Y) : OldV M)‖ ≤ (𝒟.R : ℝ) ^ 9 * 𝒟.t') → ∀ u,
      ∃ (w₀ : TorusSite m → OldV M) (a b : TorusSite (m * 𝒟.L) → (Fin r → ℝ) → OldV M), w₀ c = 0 ∧
        (∀ Y Y', torusSiteDist m c Y ≤ 𝒟.R' / 2 → torusSiteDist m c Y' ≤ 𝒟.R' / 2 →
          ‖w₀ Y - w₀ Y'‖ ≤ Cg * 𝒟.t' * torusSiteDist m Y Y') ∧
        ∀ x : TorusSite (m * 𝒟.L), torusSiteDist m c (blockOfFine m 𝒟.L x) ≤ 𝒟.R' / 4 →
          OldSm (a x) 0 ((𝒟.R : ℝ) ^ 20 * 𝒟.t') ∧ OldSm (b x) 0 ((𝒟.R : ℝ) ^ 20 * 𝒟.t') ∧
          (∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ Z : GasData.Field M m 𝒟.L,
            (∀ j, 𝒟.ang m ∅ (moveCfg M 𝒟.T v θ V) u Z x j = (a x θ + Real.sqrt 𝒟.b⁻¹ • oldZ Z x) j) ∧
            𝒟.spins m ∅ (moveCfg M 𝒟.T v θ V) u Z x =
              expG M 𝒟.T (a x θ + Real.sqrt 𝒟.b⁻¹ • oldZ Z x) * expG M 𝒟.T (b x θ) * V c) ∧
          OldSm (fun θ => a x θ + b x θ - ∑ Y, torusP 𝒟.fam 𝒟.h m x Y • 𝒟.oldField m c w₀ v θ Y) 0
            (((𝒟.R : ℝ) ^ n)⁻¹ * 𝒟.t') ∧
          ‖b x 0 - w₀ (blockOfFine m 𝒟.L x)‖ ≤ 𝒟.t' := by
  obtain ⟨rl, Cl, hrl, hCl, lg, hlg1, hlgexp, hlgLip⟩ := old_log hT
  obtain ⟨r4, C4, hr4, hr41, hC4, hfour⟩ := old_exp_four hT
  obtain ⟨rr, Cr, hrr, hrr1, hCr, hratio⟩ := old_ratio hT
  set t₁ : OldV M := WithLp.toLp 2 (ratioVec T 1 1) with ht₁
  refine ⟨16 * Cl, by linarith, fun n => ?_⟩
  have hF0 := old_facts M hM T ch K d0 σ (n + 40) (fun L fam => oldSpinA Cl rl r4 C4 rr Cr ‖t₁‖ fam)
    (fun L fam => GasData.oldRate fam) (fun L fam hL => by
      have h1 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have := fam.hm_op
      unfold GasData.oldRate; positivity) (fun _ => 0)
  refine (hF0.and (old_lin_resp M hM T ch K d0 σ (n + 40))).mono ?_
  rintro 𝒟 ⟨hF, hresp⟩ m _ hm c V hV r hr8 v hv u
  obtain rfl : 𝒟.T = T := hF.nums.T_eq
  have hL := hF.nums.six_le
  -- the numbers
  set A : ℝ := max 1 (oldSpinA Cl rl r4 C4 rr Cr ‖t₁‖ 𝒟.fam) with hAdef
  have hAge : oldSpinA Cl rl r4 C4 rr Cr ‖t₁‖ 𝒟.fam ≤ A := le_max_right _ _
  have hCopdef : opC 𝒟.fam + opC 𝒟.fam * opC 𝒟.fam = 𝒟.Cop := rfl
  unfold oldSpinA at hAge
  simp only [hCopdef] at hAge
  have hMc : 0 ≤ GasData.oldMeanC 𝒟.fam := by
    have := (opC_pos 𝒟.fam).le
    have := holePrecLowerConst_pos hL
    unfold GasData.oldMeanC; positivity
  have hCop := 𝒟.one_le_Cop
  have hC0 := 𝒟.fam.hC0
  have hnt := norm_nonneg t₁
  have q1 : 0 ≤ 16 / rl := by positivity
  have q2 : 0 ≤ 2 / r4 := by positivity
  have q3 : 0 ≤ 6 / rr := by positivity
  have q4 : 0 ≤ 6 * GasData.oldMeanC 𝒟.fam * 𝒟.Cop * (‖t₁‖ + 1) * Real.exp 𝒟.fam.m_op := by positivity
  have q5 : 0 ≤ 108 * GasData.oldMeanC 𝒟.fam * 𝒟.Cop * Cr := by positivity
  have q6 : 0 ≤ 12 * (𝒟.fam.C0 + 1) * C4 := by positivity
  have hA100 : 100 ≤ A := by linarith
  set R : ℝ := (𝒟.R : ℝ) with hRdef
  have hAR : A ≤ R := hF.nums.A_le_R
  have hAR' : A ≤ (𝒟.R' : ℝ) := hF.nums.A_le_R'
  have hR1 : 1 ≤ R := by linarith
  have hR'8 : 100 ≤ 𝒟.R' := by exact_mod_cast hA100.trans hAR'
  have hR3 : 3 ≤ 𝒟.R := by have := hF.nums.R'_le; omega
  set t' := 𝒟.t' with ht'def
  have ht' : 0 < t' := hF.nums.t'_pos
  have ht'2 : t' ≤ 2 * 𝒟.t := hF.nums.t'_le
  have hsmall : A * (R ^ (n + 40) * t') ≤ 2 := by
    have h1 := hF.nums.small
    calc A * (R ^ (n + 40) * t') ≤ A * (R ^ (n + 40) * (2 * 𝒟.t)) := by gcongr
      _ = 2 * (A * (R ^ (n + 40) * 𝒟.t)) := by ring
      _ ≤ 2 := by linarith
  have hpow : ∀ k : ℕ, k ≤ n + 40 → A * (R ^ k * t') ≤ 2 := fun k hk => by
    refine le_trans ?_ hsmall
    have := pow_le_pow_right₀ hR1 hk
    gcongr
  set S : ℝ := R ^ 11 * t' with hSdef
  have hS0 : 0 < S := by positivity
  have hAS : A * S ≤ 2 := hpow 11 (by omega)
  have hSle : ∀ {y : ℝ}, 0 < y → 2 / y ≤ A → S ≤ y := fun {y} hy h => by
    rw [div_le_iff₀ hy] at h
    by_contra hcon
    push Not at hcon
    have h1 : A * y < A * S := mul_lt_mul_of_pos_left hcon (by linarith)
    linarith
  have hS4 : S ≤ r4 := hSle hr4 (by linarith)
  have hS3r : 3 * S ≤ rr := by
    have := hSle (y := rr / 3) (by positivity) (by rw [show 2 / (rr / 3) = 6 / rr by field_simp; ring]; linarith)
    linarith
  have hC4S : C4 * S ≤ 1 := by
    have : S ≤ 1 / C4 := hSle (by positivity) (by rw [show 2 / (1 / C4) = 2 * C4 by field_simp]; linarith)
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hS1 : 3 * S ≤ 1 := by linarith
  -- the logarithms at the base point
  set w₀ : TorusSite m → OldV M := fun Y => lg (V Y * (V c)⁻¹) with hw₀
  have hchord : ∀ Y Y', torusSiteDist m c Y ≤ 𝒟.R' / 2 → torusSiteDist m c Y' ≤ 𝒟.R' / 2 →
      M.chordDist (V Y * (V c)⁻¹) (V Y' * (V c)⁻¹) ≤ 16 * t' * torusSiteDist m Y Y' := fun Y Y' hY hY' => by
    rw [chordDist_mul_right]
    exact 𝒟.old_ball_path m hV ht'.le (by omega) hY hY'
  have hcc : torusSiteDist m c c ≤ 𝒟.R' / 2 := by rw [torusSiteDist_self]; exact Nat.zero_le _
  have hR'R : (𝒟.R' : ℝ) ≤ R := Nat.cast_le.mpr hF.nums.R'_le
  have hsmallY : ∀ Y, torusSiteDist m c Y ≤ 𝒟.R' / 2 → 16 * t' * torusSiteDist m Y c ≤ 8 * (R * t') := fun Y hY => by
    have h1 : ((torusSiteDist m Y c : ℕ) : ℝ) ≤ 𝒟.R' / 2 := by
      rw [torusSiteDist_symm]
      exact (Nat.cast_le.mpr hY).trans Nat.cast_div_le
    nlinarith
  have hrlY : 8 * (R * t') ≤ rl := by
    have h1 := hpow 1 (by omega)
    rw [pow_one] at h1
    have h2 : 16 / rl ≤ A := by linarith
    rw [div_le_iff₀ hrl] at h2
    by_contra hcon
    push Not at hcon
    have h3 : A * rl < A * (8 * (R * t')) := mul_lt_mul_of_pos_left hcon (by linarith)
    nlinarith
  have hone : ∀ Y, torusSiteDist m c Y ≤ 𝒟.R' / 2 → M.chordDist (V Y * (V c)⁻¹) 1 ≤ rl := fun Y hY => by
    have h1 := hchord Y c hY hcc
    rw [mul_inv_cancel] at h1
    exact h1.trans ((hsmallY Y hY).trans hrlY)
  have hw₀c : w₀ c = 0 := by simp only [hw₀, mul_inv_cancel]; exact hlg1
  have hw₀L : ∀ Y Y', torusSiteDist m c Y ≤ 𝒟.R' / 2 → torusSiteDist m c Y' ≤ 𝒟.R' / 2 →
      ‖w₀ Y - w₀ Y'‖ ≤ 16 * Cl * t' * torusSiteDist m Y Y' := fun Y Y' hY hY' => by
    refine (hlgLip _ _ (hone Y hY) (hone Y' hY')).trans ?_
    calc Cl * _ ≤ Cl * (16 * t' * torusSiteDist m Y Y') :=
          mul_le_mul_of_nonneg_left (hchord Y Y' hY hY') (by linarith)
      _ = _ := by ring
  have hw₀n : ∀ Y, torusSiteDist m c Y ≤ 𝒟.R' / 2 → ‖w₀ Y‖ ≤ S := fun Y hY => by
    have h1 := hw₀L Y c hY hcc
    rw [hw₀c, sub_zero] at h1
    refine h1.trans ?_
    have h2 := hsmallY Y hY
    have h3 : 16 * Cl ≤ R := by linarith
    calc 16 * Cl * t' * torusSiteDist m Y c = Cl * (16 * t' * torusSiteDist m Y c) := by ring
      _ ≤ Cl * (8 * (R * t')) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ R * (R * t') := by nlinarith [mul_pos (by linarith : (0 : ℝ) < R) ht']
      _ = R ^ 2 * t' := by ring
      _ ≤ S := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 (by norm_num)) ht'.le
  -- the moved logarithms
  let α : TorusSite m → (Fin r → ℝ) → OldV M := fun Y θ => 0 + ∑ i, θ i • (WithLp.toLp 2 (v i Y) : OldV M)
  have hα : ∀ Y, torusSiteDist m c Y ≤ 𝒟.R' / 2 → OldSm (α Y) 0 S := fun Y hY => by
    refine (old_sm_affine hr8 0 (fun i => (WithLp.toLp 2 (v i Y) : OldV M)) (u := R ^ 9 * t')
      (by rw [norm_zero]; positivity) fun i => hv i Y (hY.trans (Nat.div_le_self _ _))).mono ?_
    calc 9 * (R ^ 9 * t') ≤ R ^ 2 * (R ^ 9 * t') := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = S := by rw [hSdef]; ring
  have hzero : OldSm (fun _ : Fin r → ℝ => (0 : OldV M)) 0 S := (old_sm_const 0).mono (by rw [norm_zero]; exact hS0.le)
  have hexW : ∀ Y, ∃ y : (Fin r → ℝ) → OldV M, torusSiteDist m c Y ≤ 𝒟.R' / 2 →
      OldSm (fun θ => y θ - (α Y θ + w₀ Y)) 0 (C4 * S ^ 2) ∧
      ∀ᶠ θ in 𝓝 0, moveCfg M 𝒟.T v θ V Y = expG M 𝒟.T (y θ) * V c := by
    intro Y
    by_cases hY : torusSiteDist m c Y ≤ 𝒟.R' / 2
    · obtain ⟨y, h1, -, h2⟩ := hfour (0 : Fin r → ℝ) (α Y) (fun _ => w₀ Y) (fun _ => 0) (fun _ => 0) S hS0 hS4 (hα Y hY)
        ((old_sm_const (w₀ Y)).mono (hw₀n Y hY)) hzero hzero
      refine ⟨y, fun _ => ⟨by simpa only [add_zero, sub_zero] using h1, ?_⟩⟩
      filter_upwards [h2] with θ hθ
      rw [old_expG_zero, inv_one, mul_one, mul_one] at hθ
      rw [old_move_eq, hθ, hw₀, hlgexp _ (hone Y hY)]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
      rfl
    · exact ⟨0, fun h => absurd h hY⟩
  choose W hW using hexW
  let Fl : TorusSite m → (Fin r → ℝ) → OldV M := fun Y θ => if torusSiteDist m c Y ≤ 𝒟.R' / 2 then W Y θ else 0
  have hdiff : ∀ Y, OldSm (fun θ => Fl Y θ - 𝒟.oldField m c w₀ v θ Y) 0 (C4 * S ^ 2) := fun Y => by
    by_cases hY : torusSiteDist m c Y ≤ 𝒟.R' / 2
    · refine (hW Y hY).1.congr (Eventually.of_forall fun θ => ?_)
      simp only [Fl, GasData.oldField, ite_eq_left hY, α, zero_add]
      rw [add_comm (w₀ Y)]
    · refine ((old_sm_const (0 : OldV M)).mono (by rw [norm_zero]; positivity)).congr (Eventually.of_forall fun θ => ?_)
      simp only [Fl, GasData.oldField, ite_eq_right hY, sub_zero]
  have hfield : ∀ Y, OldSm (fun θ => 𝒟.oldField m c w₀ v θ Y) 0 (2 * S) := fun Y => by
    by_cases hY : torusSiteDist m c Y ≤ 𝒟.R' / 2
    · refine (((old_sm_const (w₀ Y)).mono (hw₀n Y hY)).add (hα Y hY)).congr
        (Eventually.of_forall fun θ => ?_) |>.mono (by linarith)
      simp only [GasData.oldField, ite_eq_left hY, α, zero_add]
    · refine ((old_sm_const (0 : OldV M)).mono (by rw [norm_zero]; positivity)).congr (Eventually.of_forall fun θ => ?_)
      simp only [GasData.oldField, ite_eq_right hY]
  have hFl : ∀ Y, OldSm (Fl Y) 0 (3 * S) := fun Y => by
    refine ((hdiff Y).add (hfield Y)).congr (Eventually.of_forall fun θ => ?_) |>.mono ?_
    · simp only [sub_add_cancel]
    · nlinarith
  have hVθ : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ Y, torusSiteDist m c Y ≤ 𝒟.R' / 2 →
      moveCfg M 𝒟.T v θ V Y = expG M 𝒟.T (Fl Y θ) * V c := by
    refine Filter.eventually_all.mpr fun Y => ?_
    by_cases hY : torusSiteDist m c Y ≤ 𝒟.R' / 2
    · filter_upwards [(hW Y hY).2] with θ hθ _
      simp only [Fl, ite_eq_left hY]; exact hθ
    · exact Eventually.of_forall fun θ h => absurd h hY
  refine ⟨w₀, fun x θ => WithLp.toLp 2 (𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x), fun x => Fl (blockOfFine m 𝒟.L x), hw₀c,
    hw₀L, fun x hx => ?_⟩
  -- the prediction through the logarithms
  let E' : TorusSite (m * 𝒟.L) × GasData.Row m 𝒟.L → OldIdx m 𝒟.L → (Fin r → ℝ) → OldV M := fun p k θ =>
    (WithLp.toLp 2 (ratioVec 𝒟.T (expG M 𝒟.T (Fl (𝒟.oldSite m p.2 k) θ)) (expG M 𝒟.T (Fl (GasData.refRow p.2) θ))) :
      OldV M) - t₁ - (Fl (𝒟.oldSite m p.2 k) θ - Fl (GasData.refRow p.2) θ)
  have hE' : ∀ p k, OldSm (E' p k) 0 (Cr * (3 * S) ^ 2) := fun p k =>
    hratio 0 _ _ (3 * S) (by positivity) hS3r (hFl _) (hFl _)
  let err : TorusSite (m * 𝒟.L) × GasData.Row m 𝒟.L → (Fin r → ℝ) → OldV M := fun p θ =>
    (∑ k, 𝒟.oldCoef m p.2 k) • (t₁ - Fl (GasData.refRow p.2) θ) + ∑ k, 𝒟.oldCoef m p.2 k • E' p k θ
  set tl := cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L with htl
  have htl0 : 0 < tl := cutTail_pos _ _ _
  set eb : ℝ := 𝒟.Cop * tl * (‖t₁‖ + 1) + 𝒟.Cop * (Cr * (3 * S) ^ 2) with heb
  have heb0 : 0 ≤ eb := by positivity
  have herr : ∀ p, OldSm (err p) 0 eb := fun p => by
    obtain ⟨-, h2, h3, -⟩ := 𝒟.old_row_rep m p.2
    refine (OldSm.add ?_ (old_sm_comb Finset.univ (by positivity) (fun k _ => hE' p k) h2))
    have h4 := (((old_sm_const (E := Fin r → ℝ) (x := 0) t₁).sub (hFl (GasData.refRow p.2)))).smul
      (∑ k, 𝒟.oldCoef m p.2 k)
    exact h4.mono (mul_le_mul h3 (by linarith) (by positivity) (by positivity))
  have hmean : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), (WithLp.toLp 2 (𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) : OldV M) =
      ∑ p, 𝒟.meanCoef m ∅ x p • ∑ k, 𝒟.oldCoef m p.2 k • Fl (𝒟.oldSite m p.2 k) θ +
        ∑ p, 𝒟.meanCoef m ∅ x p • err p θ := by
    filter_upwards [hVθ] with θ hθ
    have hrow : ∀ p, 𝒟.meanCoef m ∅ x p ≠ 0 → (WithLp.toLp 2 (𝒟.affRow m (moveCfg M 𝒟.T v θ V) p.2) : OldV M) =
        ∑ k, 𝒟.oldCoef m p.2 k • Fl (𝒟.oldSite m p.2 k) θ + err p θ := by
      intro p hp
      obtain ⟨h1, -, -, h4⟩ := 𝒟.old_row_rep m p.2
      have hkr : 1000 * kernelRange 𝒟.R ≤ 𝒟.R := by unfold kernelRange; exact Nat.mul_div_le _ _
      have hR2 := hF.nums.R_le
      have hdr := 𝒟.meanCoef_supp m hL hp
      have hcr : torusSiteDist m c (GasData.refRow p.2) ≤ 𝒟.R' / 2 := by
        have := torusSiteDist_triangle m c (blockOfFine m 𝒟.L x) (GasData.refRow p.2)
        omega
      have hsum : ∑ k, 𝒟.oldCoef m p.2 k • Fl (𝒟.oldSite m p.2 k) θ + err p θ =
          ∑ k, 𝒟.oldCoef m p.2 k • (WithLp.toLp 2 (ratioVec 𝒟.T (expG M 𝒟.T (Fl (𝒟.oldSite m p.2 k) θ))
            (expG M 𝒟.T (Fl (GasData.refRow p.2) θ))) : OldV M) := by
        simp only [err, E', Finset.sum_smul, ← Finset.sum_add_distrib, ← smul_add]
        exact Finset.sum_congr rfl fun k _ => by congr 1; abel
      rw [hsum]
      ext j
      have h5 := h1 (moveCfg M 𝒟.T v θ V) j
      change 𝒟.affRow m (moveCfg M 𝒟.T v θ V) p.2 j = _
      rw [h5, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : 𝒟.oldCoef m p.2 k = 0
      · simp [hk]
      · have hdk := h4 k hk
        have hck : torusSiteDist m c (𝒟.oldSite m p.2 k) ≤ 𝒟.R' / 2 := by
          have h6 := torusSiteDist_triangle m c (GasData.refRow p.2) (𝒟.oldSite m p.2 k)
          have h7 := torusSiteDist_triangle m c (blockOfFine m 𝒟.L x) (GasData.refRow p.2)
          rw [torusSiteDist_symm m (GasData.refRow p.2)] at h6
          have h8 : kernelRange 𝒟.R / 𝒟.L ≤ kernelRange 𝒟.R := Nat.div_le_self _ _
          omega
        rw [hθ _ hck, hθ _ hcr]
        change _ = 𝒟.oldCoef m p.2 k * ratioVec 𝒟.T _ _ j
        congr 1
        unfold ratioVec
        rw [Extract.rho_rel, Extract.rho_rel]
        congr 2
        group
    have h1 : ∀ p, 𝒟.meanCoef m ∅ x p • (WithLp.toLp 2 (𝒟.affRow m (moveCfg M 𝒟.T v θ V) p.2) : OldV M) =
        𝒟.meanCoef m ∅ x p • ∑ k, 𝒟.oldCoef m p.2 k • Fl (𝒟.oldSite m p.2 k) θ + 𝒟.meanCoef m ∅ x p • err p θ := by
      intro p
      by_cases hp : 𝒟.meanCoef m ∅ x p = 0
      · simp [hp]
      · rw [hrow p hp, smul_add]
    rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun p _ => h1 p]
    ext j
    change 𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x j = _
    rw [𝒟.mean_eq, Finset.sum_filter_of_ne (p := fun p => 𝒟.meanCoef m ∅ x p ≠ 0) fun p _ h h0 => h (by
      rw [h0, zero_mul]), WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hs : 𝒟.selRow m ∅ p.2 := fun s hs => absurd hs (Finset.notMem_empty s)
    rw [ite_eq_left hs, 𝒟.holeAngle_empty, 𝒟.linRow_zero, add_zero]
    rfl
  -- the remainder
  have hN := 𝒟.old_mean_coef m hL hF.nums.hist hF.nums.prec hR3 x
  have hlam : ∑ Y, |𝒟.oldLam m x Y| ≤ (R ^ (n + 40))⁻¹ * t' := 𝒟.old_lam_sum m fun w hw => by
    have h1 := hresp m hm w 1 hw x
    rwa [mul_one] at h1
  have hrem : OldSm (fun θ => (WithLp.toLp 2 (𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) : OldV M) +
      Fl (blockOfFine m 𝒟.L x) θ - ∑ Y, torusP 𝒟.fam 𝒟.h m x Y • 𝒟.oldField m c w₀ v θ Y) 0
        ((R ^ n)⁻¹ * t') := by
    have k1 := old_sm_comb Finset.univ (by positivity) (fun Y _ => hFl Y) hlam
    have k2 := old_sm_comb Finset.univ heb0 (fun p _ => herr p) hN
    have k3 := old_sm_comb Finset.univ (by positivity) (fun Y _ => hdiff Y) (GasData.old_P_row m 𝒟.fam 𝒟.h x)
    refine (((k1.add k2).add k3).congr ?_).mono ?_
    · filter_upwards [hmean] with θ hθ
      rw [hθ, 𝒟.old_lam_apply m x fun Y => Fl Y θ]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    · -- arithmetic of the scales
      set X : ℝ := (R ^ n)⁻¹ with hX
      have hX0 : 0 < X := by positivity
      have hRn : 0 < R ^ n := by positivity
      have hXR : X * R ^ n = 1 := inv_mul_cancel₀ hRn.ne'
      have hεX : ∀ k : ℕ, k ≤ 40 → A * (R ^ k * t') ≤ 2 * X := fun k hk => by
        have h1 := hpow (n + k) (by omega)
        rw [pow_add] at h1
        calc A * (R ^ k * t') = X * (A * (R ^ n * R ^ k * t')) := by linear_combination -(A * (R ^ k * t')) * hXR
          _ ≤ X * 2 := mul_le_mul_of_nonneg_left h1 hX0.le
          _ = _ := mul_comm _ _
      -- first term
      have b1 : (R ^ (n + 40))⁻¹ * t' * (3 * S) ≤ X * t' / 6 := by
        have h1 : 6 ≤ R ^ 40 := by
          calc (6 : ℝ) ≤ R := by linarith
            _ ≤ R ^ 40 := le_self_pow₀ hR1 (by norm_num)
        have h2 : (R ^ (n + 40))⁻¹ ≤ X / 6 := by
          rw [pow_add, mul_inv, ← hX, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h1) hX0.le
        calc (R ^ (n + 40))⁻¹ * t' * (3 * S) ≤ X / 6 * t' * 1 := by gcongr
          _ = _ := by ring
      -- tails
      have b2 : GasData.oldMeanC 𝒟.fam * R ^ 4 * (𝒟.Cop * tl * (‖t₁‖ + 1)) ≤ X * t' / 6 := by
        have h1 := GasData.old_tail_le hL 𝒟.fam 𝒟.R
        have h2 := hF.rate
        set ex := Real.exp (-(GasData.oldRate 𝒟.fam * 𝒟.R)) with hex
        set em := Real.exp 𝒟.fam.m_op with hem
        have h3 : 6 * GasData.oldMeanC 𝒟.fam * 𝒟.Cop * (‖t₁‖ + 1) * em ≤ A := by linarith
        have h4 : R ^ 4 * R ^ n ≤ R ^ (n + 40) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hR1 (by omega)
        have hex0 : 0 < ex := Real.exp_pos _
        have h5 : 6 * (GasData.oldMeanC 𝒟.fam * R ^ 4 * (𝒟.Cop * tl * (‖t₁‖ + 1))) * R ^ n ≤ t' := by
          calc _ ≤ 6 * (GasData.oldMeanC 𝒟.fam * R ^ 4 * (𝒟.Cop * (em * ex) * (‖t₁‖ + 1))) * R ^ n := by gcongr
            _ = 6 * GasData.oldMeanC 𝒟.fam * 𝒟.Cop * (‖t₁‖ + 1) * em * (R ^ 4 * R ^ n) * ex := by ring
            _ ≤ A * R ^ (n + 40) * ex := by gcongr
            _ ≤ t' := h2
        calc _ = X * (6 * (GasData.oldMeanC 𝒟.fam * R ^ 4 * (𝒟.Cop * tl * (‖t₁‖ + 1))) * R ^ n) / 6 := by
              linear_combination -(GasData.oldMeanC 𝒟.fam * R ^ 4 * (𝒟.Cop * tl * (‖t₁‖ + 1))) * hXR
          _ ≤ X * t' / 6 := by gcongr
      -- quadratic terms
      have hquad : ∀ {k : ℕ} {y : ℝ}, k ≤ 40 → 0 ≤ y → 12 * y ≤ A → y * (R ^ k * t' ^ 2) ≤ X * t' / 6 :=
        fun {k y} hk hy hyA => by
        have h1 := hεX k hk
        calc y * (R ^ k * t' ^ 2) = 12 * y * (R ^ k * t') * t' / 12 := by ring
          _ ≤ A * (R ^ k * t') * t' / 12 := by gcongr
          _ ≤ 2 * X * t' / 12 := by gcongr
          _ = _ := by ring
      have b3 : GasData.oldMeanC 𝒟.fam * R ^ 4 * (𝒟.Cop * (Cr * (3 * S) ^ 2)) ≤ X * t' / 6 := by
        have h1 := hquad (k := 26) (y := 9 * GasData.oldMeanC 𝒟.fam * 𝒟.Cop * Cr) (by norm_num) (by positivity)
          (by linarith)
        refine le_trans (le_of_eq ?_) h1
        rw [hSdef]; ring
      have b4 : 𝒟.fam.C0 * (C4 * S ^ 2) ≤ X * t' / 6 := by
        have h1 := hquad (k := 22) (y := (𝒟.fam.C0 + 1) * C4) (by norm_num) (by positivity) (by linarith)
        refine le_trans ?_ h1
        calc 𝒟.fam.C0 * (C4 * S ^ 2) = 𝒟.fam.C0 * C4 * (R ^ 22 * t' ^ 2) := by rw [hSdef]; ring
          _ ≤ (𝒟.fam.C0 + 1) * C4 * (R ^ 22 * t' ^ 2) := by gcongr; linarith
      have hXt : 0 ≤ X * t' := by positivity
      rw [heb, mul_add]
      linarith
  have hb20 : ∀ {y : ℝ}, y ≤ R → y * S ≤ R ^ 20 * t' := fun {y} hy => by
    calc y * S ≤ R * S := mul_le_mul_of_nonneg_right hy hS0.le
      _ = R ^ 12 * t' := by rw [hSdef]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 (by norm_num)) ht'.le
  refine ⟨?_, (hFl _).mono (hb20 (by linarith)), ?_, hrem, ?_⟩
  · -- size of the prediction
    have k1 := old_sm_comb Finset.univ (by positivity) (fun Y _ => hfield Y) (GasData.old_P_row m 𝒟.fam 𝒟.h x)
    refine (((hrem.sub (hFl (blockOfFine m 𝒟.L x))).add k1).congr (Eventually.of_forall fun θ => ?_)).mono ?_
    · simp only; abel
    · have h1 : (R ^ n)⁻¹ * t' ≤ S := by
        have h2 : (R ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR1)
        have h3 : (1 : ℝ) ≤ R ^ 11 := one_le_pow₀ hR1
        rw [hSdef]
        exact mul_le_mul_of_nonneg_right (h2.trans h3) ht'.le
      have h4 : 4 + 2 * 𝒟.fam.C0 ≤ R := by nlinarith
      have := hb20 h4
      linarith
  · filter_upwards [hVθ] with θ hθ Z
    have hang : 𝒟.ang m ∅ (moveCfg M 𝒟.T v θ V) u Z x =
        ((WithLp.toLp 2 (𝒟.mean m ∅ (moveCfg M 𝒟.T v θ V) u x) + Real.sqrt 𝒟.b⁻¹ • oldZ Z x : OldV M) :
          Fin M.dim → ℝ) := by
      funext j
      unfold GasData.ang
      rw [𝒟.hole_empty, ite_eq_right (Finset.notMem_empty x)]
      rfl
    refine ⟨fun j => congrFun hang j, ?_⟩
    unfold GasData.spins
    rw [𝒟.hole_empty, ite_eq_right (Finset.notMem_empty x), hang, hθ _ (hx.trans (by omega)), mul_assoc]
    rfl
  · have h1 := (hdiff (blockOfFine m 𝒟.L x)).norm_le
    simp only [GasData.oldField, ite_eq_left (hx.trans (by omega : 𝒟.R' / 4 ≤ 𝒟.R' / 2)), zero_smul,
      Finset.sum_const_zero, add_zero, Pi.zero_apply] at h1
    refine h1.trans ?_
    have h2 := hpow 22 (by omega)
    have h3 : 2 * C4 ≤ A := by linarith
    calc C4 * S ^ 2 = C4 * (R ^ 22 * t') * t' := by rw [hSdef]; ring
      _ ≤ 1 * t' := by
          refine mul_le_mul_of_nonneg_right ?_ ht'.le
          nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ R ^ 22 * t')]
      _ = t' := one_mul _

end PCMMassGap
