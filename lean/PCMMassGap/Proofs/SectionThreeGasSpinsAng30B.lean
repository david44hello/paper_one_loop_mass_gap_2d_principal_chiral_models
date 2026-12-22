-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsMean30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsFrz30B
import Mathlib

/-!
# Section 3, the gas of one step: rows, frozen angles and predictions along moved output spins

* `spin_aff`: size and eight derivatives of the affine rows.
* `spin_hole`: the same for the frozen angles.
* `spin_mean`: the same for the predictions of every pattern of seeds.

All regions are balls of coarse sites. The constants are chosen in the order of `GasRegime`: they depend on the
group, the chart, `L` and the operators only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter

variable {M : PCMGroupRep}

/-! ### 1. Tools -/

/-- The exponent of one moved spin as a linear map of the parameters. -/
noncomputable def spinMv {r : ℕ} (v : Fin r → Fin M.dim → ℝ) : (Fin r → ℝ) →L[ℝ] (Fin M.dim → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin M.dim → ℝ) (Fin M.dim → ℝ)).comp (Extract.dirL (M := M) v 0)

lemma spin_mv_apply {r : ℕ} (v : Fin r → Fin M.dim → ℝ) (θ : Fin r → ℝ) :
    spinMv v θ = fun a => ∑ i, θ i * v i a := rfl

lemma spin_mv_norm {r : ℕ} (v : Fin r → Fin M.dim → ℝ) {S : ℝ} (hS : 0 ≤ S) (hv : ∀ i a, |v i a| ≤ S) :
    ‖spinMv v‖ ≤ r * S := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := spin_dirL_le (M := M) v 0 hS hv fun i a => by simpa using hS
  exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans h1

lemma spin_abs_le {d : ℕ} {v : Fin d → ℝ} {S : ℝ} (hS : 0 ≤ S) (h : ∑ a, v a ^ 2 ≤ S ^ 2) (a : Fin d) : |v a| ≤ S :=
  abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun a => v a ^ 2) (fun a _ => sq_nonneg _)
    (Finset.mem_univ a)).trans h) hS

lemma spin_moveCfg_apply {S : Type*} {r : ℕ} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (v : Fin r → S → Fin M.dim → ℝ) (θ : Fin r → ℝ) (q : S → M.G) (x : S) :
    moveCfg M T v θ q x = expG M T (spinMv (fun i => v i x) θ) * q x := rfl

/-- Finite sums of smooth functions with coefficients. Terms with coefficient zero need no condition. -/
lemma spin_sum_deriv {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ι → ℝ) (f : ι → E → F) {x : E}
    (hf : ∀ k, c k ≠ 0 → ContDiffAt ℝ 8 (f k) x) :
    ContDiffAt ℝ 8 (fun θ => ∑ k, c k • f k θ) x ∧ ∀ j ≤ 8, ∀ S K : ℝ, ∑ k, |c k| ≤ S → 0 ≤ K →
      (∀ k, c k ≠ 0 → ‖iteratedFDeriv ℝ j (f k) x‖ ≤ K) →
      ‖iteratedFDeriv ℝ j (fun θ => ∑ k, c k • f k θ) x‖ ≤ S * K := by
  set s := Finset.univ.filter fun k => c k ≠ 0 with hs
  have hform : (fun θ => ∑ k, c k • f k θ) = fun θ => ∑ k ∈ s, c k • f k θ := by
    funext θ
    exact (Finset.sum_filter_of_ne (p := fun k => c k ≠ 0) fun k _ h h0 => h (by rw [h0, zero_smul])).symm
  have hsm : ∀ k ∈ s, ContDiffAt ℝ 8 (fun θ => c k • f k θ) x := fun k hk =>
    contDiffAt_const.smul (hf k (Finset.mem_filter.mp hk).2)
  rw [hform]
  refine ⟨ContDiffAt.sum hsm, fun j hj S K hS hK hD => ?_⟩
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
  rw [iteratedFDeriv_fun_sum_apply fun k hk => (hsm k hk).of_le hj']
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ k ∈ s, |c k| * K := Finset.sum_le_sum fun k hk => by
        have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := j) (a := c k) (x := x) (f := f k)
          ((hf k (Finset.mem_filter.mp hk).2).of_le hj')
        change ‖iteratedFDeriv ℝ j (c k • f k) x‖ ≤ _
        rw [h1, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hD k (Finset.mem_filter.mp hk).2) (abs_nonneg _)
    _ = (∑ k ∈ s, |c k|) * K := (Finset.sum_mul _ _ _).symm
    _ ≤ S * K := mul_le_mul_of_nonneg_right ((Finset.sum_le_univ_sum_of_nonneg fun k => abs_nonneg _).trans hS) hK

lemma spin_sum_size {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ι → ℝ) (f : ι → F)
    {S K : ℝ} (hS : ∑ k, |c k| ≤ S) (hK : 0 ≤ K) (hf : ∀ k, c k ≠ 0 → ‖f k‖ ≤ K) : ‖∑ k, c k • f k‖ ≤ S * K := by
  calc _ ≤ ∑ k, |c k| * K := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hk : c k = 0
        · rw [hk, abs_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hf k hk) (abs_nonneg _))
    _ = (∑ k, |c k|) * K := (Finset.sum_mul _ _ _).symm
    _ ≤ S * K := mul_le_mul_of_nonneg_right hS hK

namespace GasData

variable {σ : ℝ}

/-- The relations between the scales hold for every smaller number. -/
lemma Nums.spin_anti {𝒟 : GasData M σ} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts}
    {A A' : ℝ} {n : ℕ} (h : 𝒟.Nums T K A n) (h1 : 1 ≤ A') (hA : A' ≤ A) : 𝒟.Nums T K A' n where
  T_eq := h.T_eq
  fam_for := h.fam_for
  six_le := h.six_le
  hist := h.hist
  one_le_A := h1
  A_le_R := hA.trans h.A_le_R
  A_le_R' := hA.trans h.A_le_R'
  R'_le := h.R'_le
  R_le := h.R_le
  t_pos := h.t_pos
  t'_pos := h.t'_pos
  t'_le := h.t'_le
  t_le := h.t_le
  small := (mul_le_mul_of_nonneg_right hA (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) h.t_pos.le)).trans h.small
  tail := (mul_le_mul_of_nonneg_right hA (cutTail_pos _ _ _).le).trans h.tail
  prec := h.prec
  b_pos := h.b_pos
  p_pos := h.p_pos
  noise := h.noise

/-- The scales are below one. -/
lemma Nums.spin_t_small {𝒟 : GasData M σ} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts}
    {A : ℝ} (h : 𝒟.Nums T K A 1) : A * (𝒟.R * 𝒟.t) ≤ 1 ∧ A * 𝒟.t ≤ 1 := by
  have h1 := h.small
  rw [pow_one] at h1
  have hR : (1 : ℝ) ≤ 𝒟.R := h.one_le_A.trans h.A_le_R
  have hA := h.one_le_A
  refine ⟨h1, le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h1⟩
  exact le_mul_of_one_le_left h.t_pos.le hR

/-- Coarse range of the affine rows. -/
noncomputable def spinAffRange (𝒟 : GasData M σ) : ℕ := 2 * (kernelRange 𝒟.R / 𝒟.L) + 3

/-! ### 2. The affine rows -/

/-- **Size and derivatives of the affine rows.** -/
theorem spin_aff {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) (K : O4Consts)
    (σ : ℝ) : ∃ A : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ,
    ∀ 𝒟 : GasData M σ, 𝒟.Nums T K (max 1 (A 𝒟.L 𝒟.fam)) 1 → ∀ (m : ℕ) [NeZero m] (i : Row m 𝒟.L)
      (V : TorusConfig M m),
      (∀ (z : TorusSite m) (d : Bool), torusSiteDist m z (refRow i) ≤ 𝒟.spinAffRange →
        torusBondChord M m V (z, d) ≤ 4 * 𝒟.t') →
      ‖𝒟.affRow m V i‖ ≤ 𝒟.R ^ 2 * 𝒟.t' ∧
      ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k Y, torusSiteDist m Y (refRow i) ≤ 𝒟.spinAffRange → ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
          ContDiff ℝ 8 (fun θ : Fin r → ℝ => 𝒟.affRow m (moveCfg M 𝒟.T v θ V) i) ∧
          (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
            𝒟.affRow m (moveCfg M 𝒟.T v θ V) i) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 2 * 𝒟.t')) := by
  obtain ⟨C₁, hC₁1, halong⟩ := ShortRow.exists_along (M := M) hT
  set N := Real.sqrt M.repDim with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  refine ⟨fun L fam => 2 + 8 * C₁ + (4 * (opC fam + opC fam * opC fam) + 1) +
    (opC fam + opC fam * opC fam) * N, fun 𝒟 hD m _ i V hV => ?_⟩
  change 𝒟.Nums T K (max 1 (2 + 8 * C₁ + (4 * 𝒟.Cop + 1) + 𝒟.Cop * N)) 1 at hD
  have hCop1 := 𝒟.one_le_Cop
  have hCN : 0 ≤ 𝒟.Cop * N := mul_nonneg (by linarith) hN0
  set A := max 1 (2 + 8 * C₁ + (4 * 𝒟.Cop + 1) + 𝒟.Cop * N) with hA
  have hA' : 2 + 8 * C₁ + (4 * 𝒟.Cop + 1) + 𝒟.Cop * N ≤ A := le_max_right _ _
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hD.one_le_A.trans hD.A_le_R
  have hAR := hD.A_le_R
  have ht'0 := hD.t'_pos
  have ht1 : 𝒟.t' ≤ 1 := by
    have h1 := hD.spin_t_small.2
    have h2 := hD.t'_le
    have h3 : 2 * 𝒟.t ≤ A * 𝒟.t := mul_le_mul_of_nonneg_right (by linarith) hD.t_pos.le
    linarith
  have hshort := 𝒟.affRow_short m i
  rw [hD.T_eq] at hshort ⊢
  have hk : ((2 * (kernelRange 𝒟.R / 𝒟.L) + 3 : ℕ) : ℝ) ≤ 𝒟.R := by
    have h1 : (5 : ℝ) ≤ 𝒟.R := by linarith
    have h2 : 5 ≤ 𝒟.R := by exact_mod_cast h1
    have h3 : kernelRange 𝒟.R / 𝒟.L ≤ 𝒟.R / 1000 := Nat.div_le_self _ _
    exact_mod_cast (by omega : 2 * (kernelRange 𝒟.R / 𝒟.L) + 3 ≤ 𝒟.R)
  have htail : 𝒟.Cop * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L * N ≤ 𝒟.t' := by
    have h1 := hD.tail
    have h2 : 𝒟.Cop * N * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L ≤ A * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L :=
      mul_le_mul_of_nonneg_right (by linarith) (cutTail_pos _ _ _).le
    calc _ = 𝒟.Cop * N * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L := by ring
      _ ≤ _ := h2.trans h1
  have hsize : ‖𝒟.affRow m V i‖ ≤ 𝒟.R ^ 2 * 𝒟.t' := by
    obtain ⟨-, h1, -⟩ := halong hshort (4 * 𝒟.t') 0 (by positivity) le_rfl 0 (fun k => k.elim0) V hV fun k => k.elim0
    refine h1.trans ?_
    calc 𝒟.Cop * (((2 * (kernelRange 𝒟.R / 𝒟.L) + 3 : ℕ) : ℝ) * (4 * 𝒟.t')) +
          𝒟.Cop * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L * N ≤ 𝒟.Cop * (𝒟.R * (4 * 𝒟.t')) + 𝒟.t' := by gcongr
      _ ≤ (4 * 𝒟.Cop + 1) * (𝒟.R * 𝒟.t') := by nlinarith [mul_le_mul_of_nonneg_right hR1 ht'0.le]
      _ ≤ 𝒟.R * (𝒟.R * 𝒟.t') := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  refine ⟨hsize, fun B hB r v hv => ?_⟩
  have hs0 : 0 ≤ 𝒟.t' * B := by positivity
  obtain ⟨h1, -, h3⟩ := halong hshort (4 * 𝒟.t') (𝒟.t' * B) (by positivity) hs0 r v V hV
    fun k Y a hY => spin_abs_le hs0 (hv k Y hY) a
  refine ⟨h1, fun hr j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero, moveCfg_zero, pow_zero, one_mul]; exact hsize
  · refine (h3 j hj0 hj).trans ?_
    have hr' : (r : ℝ) ≤ 8 := by exact_mod_cast hr
    calc 𝒟.Cop * (C₁ * (r * (𝒟.t' * B))) ^ j ≤ 𝒟.Cop * ((8 * C₁ * B) * 𝒟.t') ^ j := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) (by linarith)
          have := mul_le_mul_of_nonneg_right hr' hs0
          nlinarith
      _ = 𝒟.Cop * ((8 * C₁ * B) ^ j * 𝒟.t' ^ j) := by rw [mul_pow]
      _ ≤ 𝒟.R ^ 2 * ((𝒟.R * B) ^ j * 𝒟.t') := by
          have h4 : 𝒟.t' ^ j ≤ 𝒟.t' := pow_le_of_le_one ht'0.le ht1 hj0.ne'
          have h5 : 𝒟.Cop ≤ 𝒟.R ^ 2 := (by linarith : 𝒟.Cop ≤ 𝒟.R).trans (le_self_pow₀ hR1 two_ne_zero)
          have h6 : 8 * C₁ ≤ 𝒟.R := by linarith
          gcongr
      _ = _ := by ring

/-! ### 3. The frozen angles -/

lemma spin_holeAngle_norm (𝒟 : GasData M σ) (hR : 0 < 𝒟.R * 𝒟.t) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) :
    ‖𝒟.holeAngle m Pt V u x‖ ≤ 𝒟.R * 𝒟.t := by
  by_cases hx : x ∈ 𝒟.hole m Pt
  · have h1 : 𝒟.holeAngle m Pt V u x =
        LogCurve.spinFrz 𝒟.chart (𝒟.R * 𝒟.t / 2) (u x * (V (blockOfFine m 𝒟.L x))⁻¹) := by
      funext a; unfold holeAngle; rw [ite_eq_left hx]; rfl
    rw [h1]
    exact (LogCurve.spin_frz_le 𝒟.chart (by positivity) _).trans (by linarith)
  · have h1 : 𝒟.holeAngle m Pt V u x = 0 := by funext a; unfold holeAngle; rw [ite_eq_right hx]; rfl
    rw [h1, norm_zero]; exact hR.le

/-- The chart of the data is the given chart. -/
def SpinChartEq (𝒟 : GasData M σ) {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ch : LieChart M T) : Prop :=
  ∀ ρ g, LogCurve.spinFrz 𝒟.chart ρ g = LogCurve.spinFrz ch ρ g

/-- **Derivatives of the frozen angles.** -/
theorem spin_hole {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (σ : ℝ) : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ 𝒟 : GasData M σ, 𝒟.Nums T K A₀ 1 → 𝒟.SpinChartEq ch →
    ∀ (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
      (x : TorusSite (m * 𝒟.L)) (B : ℝ), 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k, ∑ a, v k (blockOfFine m 𝒟.L x) a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
          ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.holeAngle m Pt (moveCfg M 𝒟.T v θ V) u x) 0 ∧
          (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
            𝒟.holeAngle m Pt (moveCfg M 𝒟.T v θ V) u x) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 2 * 𝒟.t)) := by
  obtain ⟨C, ρ₀, hC1, hρ₀, hfrz⟩ := LogCurve.spin_exists_frz_along hT ch
  refine ⟨32 * C + ρ₀⁻¹, by have := inv_pos.mpr hρ₀; linarith, fun 𝒟 hD hch m _ Pt V u x B hB r v hv => ?_⟩
  have hinv := inv_pos.mpr hρ₀
  have hAR := hD.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hD.one_le_A.trans hAR
  have ht0 := hD.t_pos
  have ht'0 := hD.t'_pos
  have hC0 : 0 < C := by linarith
  have hRt : 0 < (𝒟.R : ℝ) * 𝒟.t := by positivity
  set Y := blockOfFine m 𝒟.L x with hY
  rw [hD.T_eq]
  by_cases hx : x ∈ 𝒟.hole m Pt
  · have hform : (fun θ : Fin r → ℝ => 𝒟.holeAngle m Pt (moveCfg M T v θ V) u x) =
        fun θ => LogCurve.spinFrz ch (𝒟.R * 𝒟.t / 2) (u x * (V Y)⁻¹ * (expG M T (spinMv (fun k => v k Y) θ))⁻¹) := by
      funext θ
      have h1 : 𝒟.holeAngle m Pt (moveCfg M T v θ V) u x =
          LogCurve.spinFrz 𝒟.chart (𝒟.R * 𝒟.t / 2) (u x * (moveCfg M T v θ V Y)⁻¹) := by
        funext a; unfold holeAngle; rw [ite_eq_left hx]; rfl
      rw [h1, hch, spin_moveCfg_apply, mul_inv_rev, mul_assoc]
    have hρ : (𝒟.R : ℝ) * 𝒟.t / 2 ≤ ρ₀ := by
      have h1 := hD.spin_t_small.1
      have h2 : ρ₀⁻¹ * (𝒟.R * 𝒟.t) ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) hRt.le).trans h1
      rw [inv_mul_le_iff₀ hρ₀, mul_one] at h2
      linarith
    rw [hform]
    refine ⟨(hfrz (spinMv fun k => v k Y) (u x * (V Y)⁻¹) (𝒟.R * 𝒟.t / 2) (‖spinMv fun k => v k Y‖ / (𝒟.R * 𝒟.t / 2))
      (by positivity) hρ (by positivity) (le_of_eq (by field_simp))).1, fun hr j hj => ?_⟩
    have hs0 : 0 ≤ 𝒟.t' * B := by positivity
    have hr' : (r : ℝ) ≤ 8 := by exact_mod_cast hr
    have hJ : ‖spinMv fun k => v k Y‖ ≤ 32 * B * (𝒟.R * 𝒟.t / 2) := by
      refine (spin_mv_norm _ hs0 fun k a => spin_abs_le hs0 (hv k) a).trans ?_
      calc (r : ℝ) * (𝒟.t' * B) ≤ 8 * (2 * 𝒟.t * B) := by
            have := hD.t'_le
            gcongr
        _ = 16 * B * (1 * 𝒟.t) := by ring
        _ ≤ 16 * B * (𝒟.R * 𝒟.t) := by gcongr
        _ = _ := by ring
    refine ((hfrz (spinMv fun k => v k Y) (u x * (V Y)⁻¹) (𝒟.R * 𝒟.t / 2) (32 * B) (by positivity) hρ (by positivity)
      hJ).2 j hj).trans ?_
    have h1 : 32 * C ≤ 𝒟.R := by linarith
    have h2 : C ≤ 𝒟.R := by linarith
    calc (C * (32 * B)) ^ j * (C * (𝒟.R * 𝒟.t / 2)) = (32 * C * B) ^ j * (C * (𝒟.R * 𝒟.t) / 2) := by ring
      _ ≤ (𝒟.R * B) ^ j * (𝒟.R * (𝒟.R * 𝒟.t) / 2) := by gcongr
      _ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 2 * 𝒟.t) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_pos (by linarith : (0 : ℝ) < 𝒟.R) hRt]
  · have hform : (fun θ : Fin r → ℝ => 𝒟.holeAngle m Pt (moveCfg M T v θ V) u x) = fun _ => 0 := by
      funext θ a; unfold holeAngle; rw [ite_eq_right hx]; rfl
    rw [hform]
    refine ⟨contDiffAt_const, fun _ j _ => ?_⟩
    have h1 : iteratedFDeriv ℝ j (fun _ : Fin r → ℝ => (0 : Fin M.dim → ℝ)) 0 = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hi0
      · ext w; simp
      · rw [iteratedFDeriv_const_of_ne hi0.ne']; rfl
    rw [h1, norm_zero]
    positivity

/-! ### 4. The predictions -/

/-- One summand of the prediction. -/
noncomputable def spinRowTerm (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (i : Row m 𝒟.L) : Fin M.dim → ℝ :=
  if 𝒟.selRow m Pt i then 𝒟.affRow m V i + ∑ z, 𝒟.rowMat m i z • 𝒟.holeAngle m Pt V u z else 0

lemma spin_mean_sum (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) :
    𝒟.mean m Pt V u x = ∑ p, 𝒟.meanCoef m Pt x p • 𝒟.spinRowTerm m Pt V u p.2 := by
  funext a
  rw [𝒟.mean_eq m Pt V u x a, Finset.sum_filter_of_ne (p := fun p => 𝒟.meanCoef m Pt x p ≠ 0)
    fun p _ h h0 => h (by rw [h0, zero_mul]), Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  unfold spinRowTerm
  split_ifs
  · rw [Pi.add_apply, 𝒟.spin_linRow_eq m, Finset.sum_apply]; rfl
  · rfl

lemma spin_rowTerm_size (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (hL : 6 ≤ 𝒟.L) (hRt : 0 < 𝒟.R * 𝒟.t)
    (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (i : Row m 𝒟.L) {K₁ : ℝ}
    (hK₁ : 0 ≤ K₁) (h : 𝒟.selRow m Pt i → ‖𝒟.affRow m V i‖ ≤ K₁) :
    ‖𝒟.spinRowTerm m Pt V u i‖ ≤ K₁ + (opC 𝒟.fam + 1) * (𝒟.R * 𝒟.t) := by
  have hop := (opC_pos 𝒟.fam).le
  unfold spinRowTerm
  split_ifs with hsel
  · refine (norm_add_le _ _).trans (add_le_add (h hsel) ?_)
    exact spin_sum_size (fun z => 𝒟.rowMat m i z) (fun z => 𝒟.holeAngle m Pt V u z) (𝒟.spin_rowMat_row m hL i) hRt.le
      fun z _ => 𝒟.spin_holeAngle_norm hRt m Pt V u z
  · rw [norm_zero]; positivity

lemma spin_rowTerm_deriv (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (hL : 6 ≤ 𝒟.L) (Pt : Finset (Seed m 𝒟.L))
    (u : TorusConfig M (m * 𝒟.L)) (i : Row m 𝒟.L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : E → TorusConfig M m) (x : E) (h1 : ContDiffAt ℝ 8 (fun θ => 𝒟.affRow m (W θ) i) x)
    (h2 : ∀ z, 𝒟.rowMat m i z ≠ 0 → ContDiffAt ℝ 8 (fun θ => 𝒟.holeAngle m Pt (W θ) u z) x) :
    ContDiffAt ℝ 8 (fun θ => 𝒟.spinRowTerm m Pt (W θ) u i) x ∧ ∀ j ≤ 8, ∀ K₁ K₂ : ℝ, 0 ≤ K₂ →
      ‖iteratedFDeriv ℝ j (fun θ => 𝒟.affRow m (W θ) i) x‖ ≤ K₁ →
      (∀ z, 𝒟.rowMat m i z ≠ 0 → ‖iteratedFDeriv ℝ j (fun θ => 𝒟.holeAngle m Pt (W θ) u z) x‖ ≤ K₂) →
      ‖iteratedFDeriv ℝ j (fun θ => 𝒟.spinRowTerm m Pt (W θ) u i) x‖ ≤ K₁ + (opC 𝒟.fam + 1) * K₂ := by
  have hop := (opC_pos 𝒟.fam).le
  by_cases hsel : 𝒟.selRow m Pt i
  · have hform : (fun θ => 𝒟.spinRowTerm m Pt (W θ) u i) = (fun θ => 𝒟.affRow m (W θ) i) +
        fun θ => ∑ z, 𝒟.rowMat m i z • 𝒟.holeAngle m Pt (W θ) u z := by
      funext θ; unfold spinRowTerm; rw [ite_eq_left hsel]; rfl
    obtain ⟨h5, h6⟩ := spin_sum_deriv (fun z => 𝒟.rowMat m i z) (fun z θ => 𝒟.holeAngle m Pt (W θ) u z) h2
    rw [hform]
    refine ⟨h1.add h5, fun j hj K₁ K₂ hK₂ hK₁ hb => ?_⟩
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
    rw [iteratedFDeriv_add_apply (h1.of_le hj') (h5.of_le hj')]
    exact (norm_add_le _ _).trans (add_le_add hK₁ (h6 j hj _ K₂ (𝒟.spin_rowMat_row m hL i) hK₂ hb))
  · have hform : (fun θ => 𝒟.spinRowTerm m Pt (W θ) u i) = fun _ => 0 := by
      funext θ; unfold spinRowTerm; rw [ite_eq_right hsel]
    rw [hform]
    refine ⟨contDiffAt_const, fun j _ K₁ K₂ hK₂ hK₁ _ => ?_⟩
    have h1 : iteratedFDeriv ℝ j (fun _ : E => (0 : Fin M.dim → ℝ)) x = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hi0
      · ext w; simp
      · rw [iteratedFDeriv_const_of_ne hi0.ne']; rfl
    rw [h1, norm_zero]
    have := (norm_nonneg _).trans hK₁
    positivity

/-- The number that controls the predictions. -/
noncomputable def spinMeanC {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  4 + opC fam + (holePrecLowerConst L / 2)⁻¹ * (32 * opC fam + 8)

lemma spin_coef_total {𝒟 : GasData M σ} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {A : ℝ}
    {n : ℕ} (hD : 𝒟.Nums T K A n) (hA : spinMeanC 𝒟.fam ≤ A) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
    (x : TorusSite (m * 𝒟.L)) : ∑ p, |𝒟.meanCoef m Pt x p| ≤ 𝒟.R ^ 5 := by
  have hc : 0 < (holePrecLowerConst 𝒟.L / 2)⁻¹ := inv_pos.mpr (half_pos (holePrecLowerConst_pos hD.six_le))
  have hop := (opC_pos 𝒟.fam).le
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hD.one_le_A.trans hD.A_le_R
  have hk : 2 * (kernelRange 𝒟.R : ℝ) + 1 ≤ 𝒟.R := by
    have h1 : 1 ≤ 𝒟.R := by exact_mod_cast hR1
    have h2 : 2 * kernelRange 𝒟.R + 1 ≤ 𝒟.R := by unfold kernelRange; omega
    exact_mod_cast h2
  have hM : (holePrecLowerConst 𝒟.L / 2)⁻¹ * (32 * opC 𝒟.fam + 8) ≤ 𝒟.R := by
    have h1 := hA.trans hD.A_le_R
    unfold spinMeanC at h1
    linarith
  refine (𝒟.spin_meanCoef_sum m hD.six_le hD.hist hD.prec Pt x).trans ?_
  have hR2 : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 2 := one_le_pow₀ hR1
  calc _ ≤ (𝒟.R : ℝ) ^ 2 * ((holePrecLowerConst 𝒟.L / 2)⁻¹ * (32 * (𝒟.R : ℝ) ^ 2 * opC 𝒟.fam + 8 * (𝒟.R : ℝ) ^ 2)) := by
        have h1 : (8 : ℝ) ≤ 8 * (𝒟.R : ℝ) ^ 2 := by linarith
        gcongr
    _ = (𝒟.R : ℝ) ^ 4 * ((holePrecLowerConst 𝒟.L / 2)⁻¹ * (32 * opC 𝒟.fam + 8)) := by ring
    _ ≤ (𝒟.R : ℝ) ^ 4 * 𝒟.R := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

/-- **Derivatives of the predictions for every pattern of seeds**, if the output spins are good and the directions
bounded within the coarse distance `4 r_* + 4` of the block. -/
theorem spin_mean {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (σ : ℝ) : ∃ A : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ,
    ∀ 𝒟 : GasData M σ, 𝒟.Nums T K (max 1 (A 𝒟.L 𝒟.fam)) 1 → 𝒟.SpinChartEq ch → ∀ (m : ℕ) [NeZero m]
      (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)),
      ((∀ i : Row m 𝒟.L, 𝒟.selRow m Pt i →
          torusSiteDist m (blockOfFine m 𝒟.L x) (refRow i) ≤ 2 * kernelRange 𝒟.R → ∀ (z : TorusSite m) (d : Bool),
          torusSiteDist m z (refRow i) ≤ 𝒟.spinAffRange → torusBondChord M m V (z, d) ≤ 4 * 𝒟.t') →
        ‖𝒟.mean m Pt V u x‖ ≤ 𝒟.R ^ 9 * 𝒟.t) ∧
      ((∀ (z : TorusSite m) (d : Bool), torusSiteDist m (blockOfFine m 𝒟.L x) z ≤ 4 * kernelRange 𝒟.R + 4 →
          torusBondChord M m V (z, d) ≤ 4 * 𝒟.t') →
        ∀ B : ℝ, 1 ≤ B → ∀ (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
        (∀ k Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 4 * kernelRange 𝒟.R + 4 →
          ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2) →
          ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.mean m Pt (moveCfg M 𝒟.T v θ V) u x) 0 ∧
          (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
            𝒟.mean m Pt (moveCfg M 𝒟.T v θ V) u x) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 9 * 𝒟.t))) := by
  obtain ⟨A₁, haff⟩ := spin_aff hT K σ
  obtain ⟨A₂, hA₂1, hhole⟩ := spin_hole hT ch K σ
  refine ⟨fun L fam => |A₁ L fam| + A₂ + spinMeanC fam, fun 𝒟 hD hch m _ Pt x V u => ?_⟩
  have hop := (opC_pos 𝒟.fam).le
  have hmC : 4 + opC 𝒟.fam ≤ spinMeanC 𝒟.fam := by
    have hc : 0 < (holePrecLowerConst 𝒟.L / 2)⁻¹ := inv_pos.mpr (half_pos (holePrecLowerConst_pos hD.six_le))
    unfold spinMeanC
    exact le_add_of_nonneg_right (by positivity)
  have hA1' := abs_nonneg (A₁ 𝒟.L 𝒟.fam)
  have hAmax := le_max_right 1 (|A₁ 𝒟.L 𝒟.fam| + A₂ + spinMeanC 𝒟.fam)
  have hD₁ : 𝒟.Nums T K (max 1 (A₁ 𝒟.L 𝒟.fam)) 1 := hD.spin_anti (le_max_left _ _)
    (max_le (le_max_left _ _) (by have := le_abs_self (A₁ 𝒟.L 𝒟.fam); linarith))
  have hD₂ : 𝒟.Nums T K A₂ 1 := hD.spin_anti hA₂1 (by linarith)
  have hcoef := spin_coef_total hD (by linarith) m Pt x
  have hAR := hD.A_le_R
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hD.one_le_A.trans hAR
  have hopR : opC 𝒟.fam + 3 ≤ 𝒟.R := by linarith
  have ht0 := hD.t_pos
  have ht'0 := hD.t'_pos
  have hRt : 0 < (𝒟.R : ℝ) * 𝒟.t := by positivity
  have hRR : (𝒟.R : ℝ) * 𝒟.t ≤ 𝒟.R ^ 2 * 𝒟.t := by
    refine mul_le_mul_of_nonneg_right ?_ ht0.le
    exact le_self_pow₀ hR1 two_ne_zero
  have hterm : (𝒟.R : ℝ) ^ 2 * 𝒟.t' + (opC 𝒟.fam + 1) * (𝒟.R ^ 2 * 𝒟.t) ≤ 𝒟.R ^ 3 * 𝒟.t := by
    have h1 := mul_le_mul_of_nonneg_left hD.t'_le (by positivity : 0 ≤ (𝒟.R : ℝ) ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hopR (by positivity : 0 ≤ (𝒟.R : ℝ) ^ 2 * 𝒟.t)
    calc _ ≤ (opC 𝒟.fam + 3) * (𝒟.R ^ 2 * 𝒟.t) := by linarith
      _ ≤ _ := h2
      _ = _ := by ring
  have h85 : (𝒟.R : ℝ) ^ 5 * (𝒟.R ^ 3 * 𝒟.t) ≤ 𝒟.R ^ 9 * 𝒟.t := by
    calc _ = (𝒟.R : ℝ) ^ 8 * 𝒟.t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 (by norm_num)) ht0.le
  constructor
  · intro hV
    rw [𝒟.spin_mean_sum m Pt V u x]
    refine (spin_sum_size (fun p => 𝒟.meanCoef m Pt x p) (fun p => 𝒟.spinRowTerm m Pt V u p.2) hcoef
      (by positivity : 0 ≤ (𝒟.R : ℝ) ^ 3 * 𝒟.t) fun p hp => ?_).trans h85
    have hdist := 𝒟.meanCoef_supp m hD.six_le hp
    refine (𝒟.spin_rowTerm_size m hD.six_le hRt Pt V u p.2 (K₁ := 𝒟.R ^ 2 * 𝒟.t') (by positivity)
      fun hsel => (haff 𝒟 hD₁ m p.2 V (hV p.2 hsel hdist)).1).trans (le_trans ?_ hterm)
    gcongr
  · intro hV B hB r v hv
    have hk : 𝒟.spinAffRange ≤ 2 * kernelRange 𝒟.R + 3 := by
      have h3 : kernelRange 𝒟.R / 𝒟.L ≤ kernelRange 𝒟.R := Nat.div_le_self _ _
      unfold spinAffRange; omega
    have hrow : ∀ p : TorusSite (m * 𝒟.L) × Row m 𝒟.L, 𝒟.meanCoef m Pt x p ≠ 0 →
        ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => 𝒟.spinRowTerm m Pt (moveCfg M 𝒟.T v θ V) u p.2) 0 ∧
        (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ : Fin r → ℝ =>
          𝒟.spinRowTerm m Pt (moveCfg M 𝒟.T v θ V) u p.2) 0‖ ≤ (𝒟.R * B) ^ j * (𝒟.R ^ 3 * 𝒟.t)) := by
      intro p hp
      have hdist := 𝒟.meanCoef_supp m hD.six_le hp
      have hball : ∀ z, torusSiteDist m z (refRow p.2) ≤ 2 * kernelRange 𝒟.R + 3 →
          torusSiteDist m (blockOfFine m 𝒟.L x) z ≤ 4 * kernelRange 𝒟.R + 4 := fun z hz => by
        have h1 := torusSiteDist_triangle m (blockOfFine m 𝒟.L x) (refRow p.2) z
        rw [torusSiteDist_symm m (refRow p.2) z] at h1
        omega
      obtain ⟨-, h1⟩ := haff 𝒟 hD₁ m p.2 V fun z d hz => hV z d (hball z (hz.trans hk))
      obtain ⟨h2, h3⟩ := h1 B hB r v fun k Y hY => hv k Y (hball Y (hY.trans hk))
      have h4 := fun z (hz : 𝒟.rowMat m p.2 z ≠ 0) =>
        hhole 𝒟 hD₂ hch m Pt V u z B hB r v fun k => hv k _ (hball _ (by
          have := 𝒟.spin_rowMat_supp m hD.six_le hz; omega))
      obtain ⟨h5, h6⟩ := 𝒟.spin_rowTerm_deriv m hD.six_le Pt u p.2 (fun θ : Fin r → ℝ => moveCfg M 𝒟.T v θ V) 0
        h2.contDiffAt fun z hz => (h4 z hz).1
      refine ⟨h5, fun hr j hj => ?_⟩
      refine (h6 j hj _ ((𝒟.R * B) ^ j * (𝒟.R ^ 2 * 𝒟.t)) (by positivity) (h3 hr j hj)
        fun z hz => (h4 z hz).2 hr j hj).trans ?_
      calc _ = (𝒟.R * B) ^ j * (𝒟.R ^ 2 * 𝒟.t' + (opC 𝒟.fam + 1) * (𝒟.R ^ 2 * 𝒟.t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)
    have hform : (fun θ : Fin r → ℝ => 𝒟.mean m Pt (moveCfg M 𝒟.T v θ V) u x) =
        fun θ => ∑ p, 𝒟.meanCoef m Pt x p • 𝒟.spinRowTerm m Pt (moveCfg M 𝒟.T v θ V) u p.2 :=
      funext fun θ => 𝒟.spin_mean_sum m Pt _ u x
    obtain ⟨h1, h2⟩ := spin_sum_deriv (fun p => 𝒟.meanCoef m Pt x p)
      (fun p (θ : Fin r → ℝ) => 𝒟.spinRowTerm m Pt (moveCfg M 𝒟.T v θ V) u p.2) (x := 0) fun p hp => (hrow p hp).1
    rw [hform]
    refine ⟨h1, fun hr j hj => ?_⟩
    refine (h2 j hj _ ((𝒟.R * B) ^ j * (𝒟.R ^ 3 * 𝒟.t)) hcoef (by positivity)
      fun p hp => (hrow p hp).2 hr j hj).trans ?_
    calc _ = (𝒟.R * B) ^ j * (𝒟.R ^ 5 * (𝒟.R ^ 3 * 𝒟.t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h85 (by positivity)

end GasData

end PCMMassGap
