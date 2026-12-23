-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvDefaultAlg30B
public import PCMMassGap.Proofs.SectionThreeReserveCtx30B
public import PCMMassGap.Proofs.SectionThreeReserveFine30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAff30B
import Mathlib

/-!
# Section 3, the gas of one step: rows at a prediction determine chords and block means

`v1.tex` lines 1023-1066, `[SharpO4, (5.14)]`. All output bonds near one fine site are good, all others are arbitrary.

* `envd_nu_le`, `envd_w_le`: the row of `M_h X_{h+1} V` is at most `(C / L) τ`, the observation part at most `C τ`,
  with `C` independent of `L`.
* `envd_statF`, `envd_statO`: a direct row at angles `μ` is the difference of the predicted spins minus the row
  of `M_h X_{h+1} V`. The observation row is the block mean of `μ`.
* `envd_edge_abs`, `envd_mean_abs`: so small rows give small predicted chords, and predicted block means close to
  the block spin.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- All output bonds whose first block has its corner within `ρ` of the fine site `x` have chord at most `τ`. -/
def EnvdGood (M : PCMGroupRep) {m L : ℕ} [NeZero m] (V : TorusConfig M m) (τ : ℝ) (x : TorusSite (m * L)) (ρ : ℝ) :
    Prop :=
  ∀ e : TorusBond m, torusL1Dist (m * L) x (blockCorner m L e.1) ≤ ρ → torusBondChord M m V e ≤ τ

lemma EnvdGood.mono {M : PCMGroupRep} {m L : ℕ} [NeZero m] {V : TorusConfig M m} {τ : ℝ} {x : TorusSite (m * L)}
    {ρ ρ' : ℝ} (h : EnvdGood M V τ x ρ) (hρ : ρ' ≤ ρ) : EnvdGood M V τ x ρ' := fun e he => h e (he.trans hρ)

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-! ### 1. The row of `M_h X_{h+1} V` -/

section Rows

variable {r : ℝ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r) (hLr : (L : ℝ) ≤ r) {τ ρ : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ)
  {V : TorusConfig M m} (hdiam : 2 * Real.sqrt M.repDim ≤ τ * Real.exp (ρ / maskLen 𝒮.fam))

include hcut hLr hτ hρ hdiam

/-- Near good output bonds the coarse stack is neither clipped nor masked. -/
lemma envd_zeta_eq {ρ' : ℝ} {x : TorusSite (m * L)} (hgood : EnvdGood M V τ x (ρ' + L * (ρ + 1)))
    {E : Fin 4 × TorusSite m} (hE : torusL1Dist (m * L) x (blockCorner m L E.2) ≤ ρ') :
    𝒮.zeta m τ V (0, E) = 𝒮.coarseStack m V (0, E) := by
  have hL0 : (0 : ℝ) < L := L_pos
  obtain ⟨i, Z⟩ := E
  by_cases hi : (i : ℕ) < 2
  · obtain ⟨j, rfl⟩ := exists_direct hi
    have h1 : 𝒮.rowChord (𝒮.coarseStack m V (0, ⟨j.1, Nat.lt_add_right 2 j.2⟩, Z)) ≤ τ := by
      rw [𝒮.coarseStack_direct m (fun d hd => (hcut d).mpr (hd.trans hLr)) V 0 j Z, 𝒮.rowChord_direct]
      have h2 := hgood (Z, decide (j = 1)) (hE.trans (le_add_of_nonneg_right (by positivity)))
      rw [torusBondChord_eq, chordDist_symm_def] at h2
      rw [axisStep_eq]
      exact h2
    unfold zeta
    simp only [hi, ite_true, h1]
  · have hℓ : 0 < maskLen 𝒮.fam := by unfold maskLen; have := 𝒮.fam.hm_op; positivity
    have h1 : 𝒮.coarseMask m τ V (0, i, Z) := by
      unfold coarseMask printedBondMask
      refine decide_eq_true ?_
      intro f
      have hsy : (0 : ℝ) ≤ (symmBondDist m (Z, decide (i = 3)) f : ℝ) / maskLen 𝒮.fam := by positivity
      by_cases hd : torusL1Dist m Z f.1 ≤ ρ + 1
      · have h2 := hgood f (by
          have h3 := torusL1Dist_tri (m * L) x (blockCorner m L Z) (blockCorner m L f.1)
          have h4 := torusL1Dist_corner_corner (L := L) Z f.1
          have h5 := mul_le_mul_of_nonneg_left hd hL0.le
          simp only at hE
          linarith)
        exact h2.trans (le_mul_of_one_le_right hτ (Real.one_le_exp hsy))
      · have h2 := torusL1Dist_le_symmBondDist m (Z, decide (i = 3)) f
        simp only at h2
        have h3 : torusBondChord M m V f ≤ 2 * Real.sqrt M.repDim := chordDist_le_two_sqrt_repDim M _ _
        refine h3.trans (hdiam.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hτ))
        exact div_le_div_of_nonneg_right (by linarith [not_le.mp hd]) hℓ.le
    unfold zeta
    simp only [hi, ite_false, h1, ite_true]

/-- **The fine row of `M_h X_{h+1} V`** is at most `(C / L) τ`, with `C` independent of `L`. -/
theorem envd_nu_le (f : Fin 4 × TorusSite (m * L)) (hgood : EnvdGood M V τ f.2 (r + L + L * (ρ + 1))) :
    fnorm (𝒮.nuOf m (𝒮.coarseStack m V) (0, f)) ≤ opC 𝒮.fam / L * (opC 𝒮.fam * (τ + 𝒮.tailB r)) := by
  have h1 : 𝒮.nuOf m (𝒮.coarseStack m V) (0, f) = 𝒮.nuOf m (𝒮.zeta m τ V) (0, f) := by
    unfold nuOf
    refine Finset.sum_congr rfl fun E _ => ?_
    by_cases hk : 𝒮.kerMf m f E = 0
    · simp only [hk, Complex.ofReal_zero, zero_smul]
    · simp only
      rw [𝒮.envd_zeta_eq m hcut hLr hτ hρ hdiam hgood (𝒮.kerMf_supp m hcut hk)]
  rw [h1]
  exact 𝒮.fnorm_nuOf_le m (𝒮.zeta m τ V) (𝒮.fnorm_zeta_le m hcut hτ V)
    (mul_nonneg (opC_pos _).le (add_nonneg hτ (𝒮.tailB_nonneg r))) (0, f)

/-- **The observation row of `M_h X_{h+1} V`** is at most `C τ`, with `C` independent of `L`. -/
theorem envd_w_le (Y : TorusSite m) (hgood : EnvdGood M V τ (blockCorner m L Y) (r + L * (ρ + 1))) :
    fnorm (𝒮.wOf m (𝒮.coarseStack m V) (0, Y)) ≤ opC 𝒮.fam * (opC 𝒮.fam * (τ + 𝒮.tailB r)) := by
  have h1 : 𝒮.wOf m (𝒮.coarseStack m V) (0, Y) = 𝒮.wOf m (𝒮.zeta m τ V) (0, Y) := by
    unfold wOf
    refine Finset.sum_congr rfl fun E _ => ?_
    by_cases hk : 𝒮.kerMc m Y E = 0
    · simp only [hk, Complex.ofReal_zero, zero_smul]
    · simp only
      rw [𝒮.envd_zeta_eq m hcut hLr hτ hρ hdiam hgood]
      rw [kerMc_eq] at hk
      have h2 := 𝒮.kerX'_supp m hcut hk
      refine (torusL1Dist_corner_corner (L := L) Y E.2).trans ?_
      rwa [torusL1Dist_symm]
  rw [h1]
  exact 𝒮.fnorm_wOf_le m (𝒮.zeta m τ V) (𝒮.fnorm_zeta_le m hcut hτ V)
    (mul_nonneg (opC_pos _).le (add_nonneg hτ (𝒮.tailB_nonneg r))) (0, Y)

end Rows

/-! ### 2. The rows at given angles -/

/-- A direct row at the angles `μ`. -/
theorem envd_statF (hcut : ∀ d : ℝ, d ≤ 1 → 𝒮.cut d) (V : TorusConfig M m) (μ : TorusSite (m * L) → Fin M.dim → ℝ)
    (x : TorusSite (m * L)) (j : Fin 2) (a : Fin M.dim) :
    𝒮.linF m μ (0, ⟨j.1, by omega⟩, x) a + 𝒮.affF m V (0, ⟨j.1, by omega⟩, x) a =
      rowWeight * Real.sqrt 𝒮.fam.c0 * (μ (x + axisStep (m * L) j) a - μ x a +
        frobInner (𝒮.T a) ((M.ρ (V (blockOfFine m L (x + axisStep (m * L) j))) - M.ρ (V (blockOfFine m L x))) *
          (M.ρ (V (blockOfFine m L x)))ᴴ)) -
      frobInner (𝒮.T a) (𝒮.nuOf m (𝒮.coarseStack m V) (0, ⟨j.1, by omega⟩, x) * (M.ρ (V (blockOfFine m L x)))ᴴ) := by
  have h1 : 𝒮.linF m μ (0, ⟨j.1, by omega⟩, x) a =
      rowWeight * (Real.sqrt 𝒮.fam.c0 * (μ (x + axisStep (m * L) j) a - μ x a)) := by
    unfold linF
    simp_rw [𝒮.kerX_direct m hcut j x]
    congr 1
    simp only [mul_sub, sub_mul, mul_assoc, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have h2 : 𝒮.affF m V (0, ⟨j.1, by omega⟩, x) a = frobInner (𝒮.T a) ((𝒮.fineStack m (baseCfg m V) (0, ⟨j.1, by omega⟩, x) -
      𝒮.nuOf m (𝒮.coarseStack m V) (0, ⟨j.1, by omega⟩, x)) * (M.ρ (V (blockOfFine m L x)))ᴴ) := rfl
  rw [h1, h2, 𝒮.fineStack_direct m hcut (baseCfg m V) 0 j x, Matrix.sub_mul, frobInner_sub_right_t, Matrix.smul_mul,
    Matrix.smul_mul, frobInner_smul_right_t, frobInner_smul_right_t]
  change _ + (rowWeight * (Real.sqrt 𝒮.fam.c0 * frobInner (𝒮.T a) ((M.ρ (V (blockOfFine m L (x + axisStep (m * L) j))) -
    M.ρ (V (blockOfFine m L x))) * (M.ρ (V (blockOfFine m L x)))ᴴ)) - _) = _
  ring

/-- An observation row at the angles `μ`. -/
theorem envd_statO (hL : 6 ≤ L) (V : TorusConfig M m) (μ : TorusSite (m * L) → Fin M.dim → ℝ) (Y : TorusSite m)
    (a : Fin M.dim) :
    linO (M := M) (L := L) m μ (0, Y) a + 𝒮.affO m V (0, Y) a =
      -(rowWeight * ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * μ (blockPt m L Y p) a) -
      frobInner (𝒮.T a) (𝒮.wOf m (𝒮.coarseStack m V) (0, Y) * (M.ρ (V Y))ᴴ) := by
  have h1 : linO (M := M) (L := L) m μ (0, Y) a =
      -(rowWeight * ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * μ (blockPt m L Y p) a) := by
    unfold linO
    congr 2
    change ∑ x, torusQ smoothL5Profile1D L m Y x * μ x a = _
    simp_rw [torusQ_eq_sum hL, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (blockPt m L Y p)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  have h2 : 𝒮.affO m V (0, Y) a = -frobInner (𝒮.T a) (𝒮.wOf m (𝒮.coarseStack m V) (0, Y) * (M.ρ (V Y))ᴴ) := by
    change frobInner (𝒮.T a) ((((rowWeight : ℝ) : ℂ) • (M.ρ (V Y) -
      M.ρ (𝒮.spec.proj (𝒮.blockMean m (baseCfg m V) Y))) -
      𝒮.wOf m (𝒮.coarseStack m V) (0, Y)) * (M.ρ (V Y))ᴴ) = _
    rw [𝒮.obs_base m, sub_self, smul_zero, Matrix.sub_mul, frobInner_sub_right_t, Matrix.zero_mul]
    simp [frobInner]
  rw [h1, h2]; ring

end StepModel

/-! ### 3. Predicted chords and block means -/

section Abstract

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- A vector with small entries plus the coordinates of a matrix. -/
lemma envd_vec_le (hT : IsLieFrame M T) {s u : Fin M.dim → ℝ} {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {c ε : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε) (hs : ∀ a, |s a| ≤ ε) (hu : ∀ a, c * u a = s a + frobInner (T a) B) :
    Real.sqrt (∑ a, u a ^ 2) ≤ c⁻¹ * (M.dim * ε + fnorm B) := by
  have h1 : ∑ a, (u a : ℂ) • T a = ((c⁻¹ : ℝ) : ℂ) • (∑ a, (s a : ℂ) • T a + ∑ a, (frobInner (T a) B : ℂ) • T a) := by
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_smul, ← Complex.ofReal_add, ← hu a, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel_left₀ hc.ne']
  rw [← envd_fnorm_lin hT, h1, fnorm_smul, abs_of_pos (inv_pos.mpr hc)]
  refine mul_le_mul_of_nonneg_left ((fnorm_add_le _ _).trans (add_le_add ?_ (envd_fnorm_proj hT B))) (inv_pos.mpr hc).le
  rw [envd_fnorm_lin hT]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hd : (1 : ℝ) ≤ M.dim := by exact_mod_cast M.dim_pos
  calc ∑ a, s a ^ 2 ≤ ∑ _a : Fin M.dim, ε ^ 2 := Finset.sum_le_sum fun a _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hs a) 2
    _ = M.dim * ε ^ 2 := by simp
    _ ≤ (M.dim * ε) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg ε, mul_nonneg (by linarith : (0 : ℝ) ≤ M.dim) (sq_nonneg ε)]

lemma envd_fnorm_mul_star (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (v : M.G) : fnorm (B * (M.ρ v)ᴴ) = fnorm B := by
  unfold fnorm; rw [frobNormSq_mul_rho_conjTranspose]

/-- **Predicted chords.** If a direct row at the angles `μ` is at most `ε`, the chord of the spins at these angles is
at most the row of `M_h X_{h+1} V` plus terms of second order. -/
theorem envd_edge_abs (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ),
    𝒮.T = T → (∀ d : ℝ, d ≤ 1 → 𝒮.cut d) → ∀ {m : ℕ} [NeZero m] (V : TorusConfig M m)
      (μ : TorusSite (m * L) → Fin M.dim → ℝ) (x : TorusSite (m * L)) (j : Fin 2) (κ ε η : ℝ), 0 ≤ κ → κ ≤ 1 → 0 ≤ ε →
      ∑ a, μ x a ^ 2 ≤ κ ^ 2 → ∑ a, μ (x + axisStep (m * L) j) a ^ 2 ≤ κ ^ 2 →
      M.chordDist (V (blockOfFine m L (x + axisStep (m * L) j))) (V (blockOfFine m L x)) ≤ κ →
      (∀ a, |𝒮.linF m μ (0, ⟨j.1, by omega⟩, x) a + 𝒮.affF m V (0, ⟨j.1, by omega⟩, x) a| ≤ ε) →
      fnorm (𝒮.nuOf m (𝒮.coarseStack m V) (0, ⟨j.1, by omega⟩, x)) ≤ η →
      M.chordDist (expG M T (μ (x + axisStep (m * L) j)) * V (blockOfFine m L (x + axisStep (m * L) j)))
          (expG M T (μ x) * V (blockOfFine m L x)) ≤
        (StepModel.rowWeight * Real.sqrt 𝒮.fam.c0)⁻¹ * (M.dim * ε + η) + C * κ ^ 2 := by
  obtain ⟨C, hC, h⟩ := envd_second_order hT
  refine ⟨C, hC, fun {L} _ {σ} 𝒮 hST hcut {m} _ V μ x j κ ε η hκ0 hκ1 hε h1 h2 hv hs hη => ?_⟩
  have hc : 0 < StepModel.rowWeight * Real.sqrt 𝒮.fam.c0 :=
    mul_pos StepModel.rowWeight_pos (Real.sqrt_pos.mpr 𝒮.fam.hc0)
  refine (h (μ x) (μ (x + axisStep (m * L) j)) _ _ κ hκ0 hκ1 h1 h2 hv).trans (add_le_add ?_ le_rfl)
  have h3 := envd_vec_le hT (B := 𝒮.nuOf m (𝒮.coarseStack m V) (0, ⟨j.1, by omega⟩, x) * (M.ρ (V (blockOfFine m L x)))ᴴ)
    (u := fun a => μ (x + axisStep (m * L) j) a - μ x a +
      frobInner (T a) ((M.ρ (V (blockOfFine m L (x + axisStep (m * L) j))) - M.ρ (V (blockOfFine m L x))) *
        (M.ρ (V (blockOfFine m L x)))ᴴ)) hc hε hs (fun a => by
      rw [𝒮.envd_statF m hcut V μ x j a, hST]; ring)
  refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (inv_pos.mpr hc).le)
  rwa [envd_fnorm_mul_star]

/-- **Predicted block means.** If the observation row at the angles `μ` is at most `ε`, the block mean at these
angles is close to the block spin. -/
theorem envd_mean_abs (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ),
    𝒮.T = T → 6 ≤ L → ∀ {m : ℕ} [NeZero m] (V : TorusConfig M m)
      (μ : TorusSite (m * L) → Fin M.dim → ℝ) (Y : TorusSite m) (κ ε η : ℝ), 0 ≤ ε →
      (∀ p, ∑ a, μ (blockPt m L Y p) a ^ 2 ≤ κ ^ 2) →
      (∀ a, |StepModel.linO (M := M) (L := L) m μ (0, Y) a + 𝒮.affO m V (0, Y) a| ≤ ε) →
      fnorm (𝒮.wOf m (𝒮.coarseStack m V) (0, Y)) ≤ η →
      fnorm (∑ p : Fin L × Fin L, (smoothL5BumpWeight L p : ℂ) • M.ρ (expG M T (μ (blockPt m L Y p)) * V Y) - M.ρ (V Y)) ≤
        StepModel.rowWeight⁻¹ * (M.dim * ε + η) + C * κ ^ 2 := by
  obtain ⟨C, hC, h⟩ := envd_mean_second hT
  refine ⟨C, hC, fun {L} _ {σ} 𝒮 hST hL {m} _ V μ Y κ ε η hε h1 hs hη => ?_⟩
  refine (h (smoothL5BumpWeight L) (smoothL5BumpWeight_nonneg L hL) (smoothL5BumpWeight_sum L hL)
    (fun p => μ (blockPt m L Y p)) (V Y) κ h1).trans (add_le_add ?_ le_rfl)
  have h3 := envd_vec_le hT (B := -(𝒮.wOf m (𝒮.coarseStack m V) (0, Y) * (M.ρ (V Y))ᴴ))
    (s := fun a => -(StepModel.linO (M := M) (L := L) m μ (0, Y) a + 𝒮.affO m V (0, Y) a))
    (u := fun a => ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * μ (blockPt m L Y p) a) StepModel.rowWeight_pos hε
    (fun a => by rw [abs_neg]; exact hs a) (fun a => by
      rw [𝒮.envd_statO m hL V μ Y a, hST]
      have h4 : frobInner (T a) (-(𝒮.wOf m (𝒮.coarseStack m V) (0, Y) * (M.ρ (V Y))ᴴ)) =
          -frobInner (T a) (𝒮.wOf m (𝒮.coarseStack m V) (0, Y) * (M.ρ (V Y))ᴴ) := by
        simp [frobInner, Matrix.trace_neg]
      rw [h4]; ring)
  refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (inv_pos.mpr StepModel.rowWeight_pos).le)
  rwa [fnorm_neg, envd_fnorm_mul_star]

end Abstract

end PCMMassGap
