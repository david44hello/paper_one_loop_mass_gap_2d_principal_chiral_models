-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveSel30B
public import PCMMassGap.Proofs.SectionThreeGasData30B
public import PCMMassGap.Proofs.SectionThreeLogCurve30B
public import PCMMassGap.Proofs.SectionThreeExtractChart30B
public import PCMMassGap.Proofs.ConcreteJointScore
import Mathlib

/-!
# Section 3, the gas of one step: second order comparison of spins and their angles

`v1.tex` lines 1023-1066. Small angles and small ratios of spins may be replaced by their tangent coordinates, up to
errors of second order. All constants depend on the group and the frame only.

* `envd_tangent`: a group element near `1` is tangent to the group up to second order.
* `envd_second_order`: the chord of two spins with small angles.
* `envd_mean_second`: a mean of spins with small angles.
* `envd_exp_lip`: the spin moves at most by a multiple of the change of its angle.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- Two group elements with chord zero agree. -/
lemma envd_eq_of_chord {u v : M.G} (h : M.chordDist u v = 0) : u = v := by
  have h1 : fnorm (M.ρ u - M.ρ v) = 0 := h
  have h2 : frobNormSq (M.ρ u - M.ρ v) = 0 := by rw [← fnorm_sq, h1]; ring
  exact M.ρ_faithful (sub_eq_zero.mp (eq_zero_of_fnormSq_zero h2))

lemma envd_continuous_chord (M : PCMGroupRep) : Continuous fun g : M.G => M.chordDist g 1 := by
  have h1 : Continuous fun g : M.G => frobNormSq (M.ρ g - M.ρ 1) := by
    simp only [frobNormSq_eq_sum_normSq, Matrix.sub_apply]
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_
    exact Complex.continuous_normSq.comp
      (((continuous_apply j).comp ((continuous_apply i).comp M.ρ_continuous)).sub continuous_const)
  exact Real.continuous_sqrt.comp h1

/-- Elements close to `1` in the chord lie in a given neighborhood of `1`. -/
lemma envd_chord_nhds {U : Set M.G} (hU : U ∈ 𝓝 (1 : M.G)) : ∃ c : ℝ, 0 < c ∧ ∀ g : M.G, M.chordDist g 1 ≤ c → g ∈ U := by
  obtain ⟨O, hOU, hO, h1⟩ := mem_nhds_iff.mp hU
  by_cases hne : (Oᶜ).Nonempty
  · obtain ⟨g₀, hg₀, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn hne (envd_continuous_chord M).continuousOn
    have hpos : 0 < M.chordDist g₀ 1 := by
      refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => hg₀ ?_
      rw [envd_eq_of_chord h.symm]; exact h1
    refine ⟨M.chordDist g₀ 1 / 2, by linarith, fun g hg => ?_⟩
    by_contra hc
    have h2 : M.chordDist g₀ 1 ≤ M.chordDist g 1 := hmin fun h => hc (hOU h)
    linarith
  · refine ⟨1, one_pos, fun g _ => hOU ?_⟩
    by_contra hc
    exact hne ⟨g, hc⟩

lemma envd_fnorm_lin (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) :
    fnorm (∑ a, (y a : ℂ) • T a) = Real.sqrt (∑ a, y a ^ 2) := by
  unfold fnorm; rw [frobNormSq_linComb T hT.orth]

/-- The projection to the frame does not increase the norm. -/
lemma envd_fnorm_proj (hT : IsLieFrame M T) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    fnorm (∑ a, (frobInner (T a) A : ℂ) • T a) ≤ fnorm A := by
  rw [envd_fnorm_lin hT]
  exact Real.sqrt_le_sqrt (bessel_frame hT A)

/-- Near `1` the exponential has an inverse of linear size. -/
lemma envd_log_bound (hT : IsLieFrame M T) : ∃ c : ℝ, 0 < c ∧ ∀ g : M.G, M.chordDist g 1 ≤ c →
    ∃ y : Fin M.dim → ℝ, expG M T y = g ∧ Real.sqrt (∑ a, y a ^ 2) ≤ 2 * M.chordDist g 1 := by
  obtain ⟨ch⟩ := exists_lieChart hT
  obtain ⟨CE, hCE0, hCE⟩ := exists_expG_remainder hT
  have hpsi1 : ch.psi 1 = 0 := by
    have h1 := (ch.psi_exp 0 (Metric.mem_ball_self ch.r₀_pos)).2
    rwa [expG_zero] at h1
  have hc : ContinuousAt (fun g => Real.sqrt (∑ a, ch.psi g a ^ 2)) 1 := by
    have h1 := ch.psi_cont.continuousAt (ch.W₀_open.mem_nhds ch.one_mem)
    refine Real.continuous_sqrt.continuousAt.comp ?_
    refine tendsto_finsetSum _ fun a _ => ?_
    exact ((continuous_apply a).continuousAt.comp h1).pow 2
  have h0 : Real.sqrt (∑ a, ch.psi 1 a ^ 2) = 0 := by rw [hpsi1]; simp
  have hU : {g : M.G | g ∈ ch.W₀ ∧ Real.sqrt (∑ a, ch.psi g a ^ 2) < 1 / (2 * (CE + 1))} ∈ 𝓝 (1 : M.G) := by
    refine Filter.inter_mem (ch.W₀_open.mem_nhds ch.one_mem) (hc.eventually_lt continuousAt_const ?_)
    rw [h0]; positivity
  obtain ⟨c, hc0, hcU⟩ := envd_chord_nhds hU
  refine ⟨c, hc0, fun g hg => ⟨ch.psi g, (ch.exp_psi g (hcU g hg).1).2, ?_⟩⟩
  set s := Real.sqrt (∑ a, ch.psi g a ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 / (2 * (CE + 1)) := (hcU g hg).2
  have hs2 : s ^ 2 = ∑ a, ch.psi g a ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 := hCE (ch.psi g)
  rw [(ch.exp_psi g (hcU g hg).1).2, ← hs2] at h1
  set Y := ∑ a, (ch.psi g a : ℂ) • T a with hY
  have h2 : fnorm Y = s := envd_fnorm_lin hT _
  have h3 : Y = (M.ρ g - 1) - (M.ρ g - (1 + Y)) := by abel
  have h4 : fnorm Y ≤ fnorm (M.ρ g - 1) + fnorm (M.ρ g - (1 + Y)) := by
    conv_lhs => rw [h3]
    exact fnorm_sub_le _ _
  have h5 : fnorm (M.ρ g - 1) = M.chordDist g 1 := by rw [← fnorm_rho_sub, map_one]
  rw [h2, h5] at h4
  have h6 : CE * s ^ 2 ≤ s / 2 := by
    have h7 : (CE + 1) * s ≤ 1 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hs1; linarith
    nlinarith
  linarith

/-- **Tangents.** A ratio of two close spins is tangent to the group up to second order. -/
theorem envd_tangent (hT : IsLieFrame M T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v₁ v₂ : M.G) (κ : ℝ), M.chordDist v₂ v₁ ≤ κ →
    fnorm ((M.ρ v₂ - M.ρ v₁) * (M.ρ v₁)ᴴ -
      ∑ a, (frobInner (T a) ((M.ρ v₂ - M.ρ v₁) * (M.ρ v₁)ᴴ) : ℂ) • T a) ≤ C * κ ^ 2 := by
  obtain ⟨c, hc, hlog⟩ := envd_log_bound hT
  obtain ⟨CE, hCE0, hCE⟩ := exists_expG_remainder hT
  set sN := Real.sqrt (M.repDim : ℝ)
  have hsN : 0 ≤ sN := Real.sqrt_nonneg _
  refine ⟨8 * CE + 4 * sN / c ^ 2, by positivity, fun v₁ v₂ κ hκ => ?_⟩
  set A := (M.ρ v₂ - M.ρ v₁) * (M.ρ v₁)ᴴ with hA
  have hAn : fnorm A = M.chordDist v₂ v₁ := by
    unfold fnorm; rw [hA, frobNormSq_mul_rho_conjTranspose]; rfl
  have hκ0 : 0 ≤ κ := (Real.sqrt_nonneg _).trans hκ
  have hA1 : A = M.ρ (v₂ * v₁⁻¹) - 1 := by
    rw [hA, Matrix.sub_mul, rho_mul_conjTranspose, Extract.rho_rel]
  have hg : M.chordDist (v₂ * v₁⁻¹) 1 = M.chordDist v₂ v₁ := by
    rw [← hAn, hA1, ← fnorm_rho_sub, map_one]
  by_cases h1 : M.chordDist v₂ v₁ ≤ c
  · obtain ⟨y, hy, hyn⟩ := hlog _ (by rwa [hg])
    rw [hg] at hyn
    set Y := ∑ a, (y a : ℂ) • T a with hY
    have h2 := hCE y
    rw [hy] at h2
    set B := A - Y with hB
    have hBn : fnorm B ≤ 4 * CE * κ ^ 2 := by
      have h3 : B = M.ρ (v₂ * v₁⁻¹) - (1 + Y) := by rw [hB, hA1]; abel
      rw [h3]
      refine h2.trans ?_
      have h4 : ∑ a, y a ^ 2 ≤ (2 * κ) ^ 2 := by
        rw [← Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg (y a))]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hyn.trans (by linarith)) 2
      calc CE * ∑ a, y a ^ 2 ≤ CE * (2 * κ) ^ 2 := mul_le_mul_of_nonneg_left h4 hCE0
        _ = _ := by ring
    have h5 : A - ∑ a, (frobInner (T a) A : ℂ) • T a = B - ∑ a, (frobInner (T a) B : ℂ) • T a := by
      have h6 : ∀ a, frobInner (T a) A = y a + frobInner (T a) B := fun a => by
        have h7 : A = Y + B := by rw [hB]; abel
        conv_lhs => rw [h7]
        rw [frobInner_add_right_t, coord_lin hT]
      simp_rw [h6, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      rw [hB]; abel
    rw [h5]
    refine (fnorm_sub_le _ _).trans ?_
    have h6 := envd_fnorm_proj hT B
    have h7 : 0 ≤ 4 * sN / c ^ 2 * κ ^ 2 := by positivity
    linarith
  · have h2 : c ≤ κ := (not_le.mp h1).le.trans hκ
    refine (fnorm_sub_le _ _).trans ?_
    have h3 := envd_fnorm_proj hT A
    have h4 : fnorm A ≤ 2 * sN := by rw [hAn]; exact chordDist_le_two_sqrt_repDim M _ _
    have h5 : 4 * sN ≤ 4 * sN / c ^ 2 * κ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le h2 2) (by positivity)
    have h6 : 0 ≤ 8 * CE * κ ^ 2 := by positivity
    linarith

/-- **Chord of two spins with small angles.** -/
theorem envd_second_order (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (μ₁ μ₂ : Fin M.dim → ℝ) (v₁ v₂ : M.G) (κ : ℝ),
    0 ≤ κ → κ ≤ 1 → ∑ a, μ₁ a ^ 2 ≤ κ ^ 2 → ∑ a, μ₂ a ^ 2 ≤ κ ^ 2 → M.chordDist v₂ v₁ ≤ κ →
    M.chordDist (expG M T μ₂ * v₂) (expG M T μ₁ * v₁) ≤
      Real.sqrt (∑ a, (μ₂ a - μ₁ a + frobInner (T a) ((M.ρ v₂ - M.ρ v₁) * (M.ρ v₁)ᴴ)) ^ 2) + C * κ ^ 2 := by
  obtain ⟨C₁, hC₁, htan⟩ := envd_tangent hT
  obtain ⟨CE, hCE0, hCE⟩ := exists_expG_remainder hT
  refine ⟨1 + C₁ + 3 * CE, by linarith, fun μ₁ μ₂ v₁ v₂ κ hκ0 hκ1 h1 h2 hv => ?_⟩
  set G₁ := M.ρ (expG M T μ₁) with hG₁
  set G₂ := M.ρ (expG M T μ₂) with hG₂
  set Y₁ := ∑ a, (μ₁ a : ℂ) • T a with hY₁
  set Y₂ := ∑ a, (μ₂ a : ℂ) • T a with hY₂
  set A := (M.ρ v₂ - M.ρ v₁) * (M.ρ v₁)ᴴ with hA
  set P := ∑ a, (frobInner (T a) A : ℂ) • T a with hP
  have hAn : fnorm A ≤ κ := by
    unfold fnorm; rw [hA, frobNormSq_mul_rho_conjTranspose]; exact hv
  have hκ2 : κ ^ 2 ≤ κ := by nlinarith
  have hr₁ : fnorm (G₁ - (1 + Y₁)) ≤ CE * κ ^ 2 := (hCE μ₁).trans (mul_le_mul_of_nonneg_left h1 hCE0)
  have hr₂ : fnorm (G₂ - (1 + Y₂)) ≤ CE * κ ^ 2 := (hCE μ₂).trans (mul_le_mul_of_nonneg_left h2 hCE0)
  have hYn : fnorm Y₂ ≤ κ := by
    rw [hY₂, envd_fnorm_lin hT]; exact Real.sqrt_le_iff.mpr ⟨hκ0, h2⟩
  have hGn : fnorm (G₂ - 1) ≤ (1 + CE) * κ := by
    have h3 : G₂ - 1 = (G₂ - (1 + Y₂)) + Y₂ := by abel
    rw [h3]
    refine (fnorm_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hκ2 hCE0
    linarith
  have hchord : M.chordDist (expG M T μ₂ * v₂) (expG M T μ₁ * v₁) =
      fnorm ((M.ρ (expG M T μ₂ * v₂) - M.ρ (expG M T μ₁ * v₁)) * (M.ρ v₁)ᴴ) := by
    unfold fnorm; rw [frobNormSq_mul_rho_conjTranspose]; rfl
  have hv1 := rho_mul_conjTranspose M v₁
  have hsplit : (M.ρ (expG M T μ₂ * v₂) - M.ρ (expG M T μ₁ * v₁)) * (M.ρ v₁)ᴴ =
      (Y₂ - Y₁ + P) + ((G₂ - 1) * A + ((A - P) + ((G₂ - (1 + Y₂)) - (G₁ - (1 + Y₁))))) := by
    have h3 : (M.ρ (expG M T μ₂ * v₂) - M.ρ (expG M T μ₁ * v₁)) * (M.ρ v₁)ᴴ = G₂ * (A + 1) - G₁ := by
      rw [map_mul, map_mul, ← hG₁, ← hG₂, hA, Matrix.sub_mul (M.ρ v₂), hv1, sub_add_cancel, Matrix.sub_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, hv1, Matrix.mul_one]
    rw [h3]; noncomm_ring
  have hlead : fnorm (Y₂ - Y₁ + P) =
      Real.sqrt (∑ a, (μ₂ a - μ₁ a + frobInner (T a) A) ^ 2) := by
    rw [← envd_fnorm_lin hT]
    congr 1
    simp_rw [hY₂, hY₁, hP, Complex.ofReal_add, Complex.ofReal_sub, add_smul, sub_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [hchord, hsplit]
  refine (fnorm_add_le _ _).trans ?_
  rw [hlead]
  refine add_le_add le_rfl ?_
  have h3 : fnorm ((G₂ - 1) * A) ≤ (1 + CE) * κ ^ 2 := by
    refine (fnorm_mul_le _ _).trans ((mul_le_mul hGn hAn (fnorm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    ring
  have h4 := fnorm_add_le ((G₂ - 1) * A) ((A - P) + ((G₂ - (1 + Y₂)) - (G₁ - (1 + Y₁))))
  have h5 := fnorm_add_le (A - P) ((G₂ - (1 + Y₂)) - (G₁ - (1 + Y₁)))
  have h6 := fnorm_sub_le (G₂ - (1 + Y₂)) (G₁ - (1 + Y₁))
  have h7 : fnorm (A - P) ≤ C₁ * κ ^ 2 := htan v₁ v₂ κ hv
  linarith

/-- **Mean of spins with small angles.** -/
theorem envd_mean_second (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (w : ι → ℝ),
    (∀ p, 0 ≤ w p) → ∑ p, w p = 1 → ∀ (μ : ι → Fin M.dim → ℝ) (v : M.G) (κ : ℝ), (∀ p, ∑ a, μ p a ^ 2 ≤ κ ^ 2) →
    fnorm (∑ p, (w p : ℂ) • M.ρ (expG M T (μ p) * v) - M.ρ v) ≤
      Real.sqrt (∑ a, (∑ p, w p * μ p a) ^ 2) + C * κ ^ 2 := by
  obtain ⟨CE, hCE0, hCE⟩ := exists_expG_remainder hT
  refine ⟨1 + CE, by linarith, fun {ι} _ w hw hw1 μ v κ hμ => ?_⟩
  have hv1 := rho_mul_conjTranspose M v
  have h0 : fnorm (∑ p, (w p : ℂ) • M.ρ (expG M T (μ p) * v) - M.ρ v) =
      fnorm ((∑ p, (w p : ℂ) • M.ρ (expG M T (μ p) * v) - M.ρ v) * (M.ρ v)ᴴ) := by
    unfold fnorm; rw [frobNormSq_mul_rho_conjTranspose]
  have h1 : (∑ p, (w p : ℂ) • M.ρ (expG M T (μ p) * v) - M.ρ v) * (M.ρ v)ᴴ =
      (∑ a, ((∑ p, w p * μ p a : ℝ) : ℂ) • T a) +
        ∑ p, (w p : ℂ) • (M.ρ (expG M T (μ p)) - (1 + ∑ a, (μ p a : ℂ) • T a)) := by
    have h2 : (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = ∑ p, (w p : ℂ) • 1 := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
    have h3 : ∑ a, ((∑ p, w p * μ p a : ℝ) : ℂ) • T a = ∑ p, (w p : ℂ) • ∑ a, (μ p a : ℂ) • T a := by
      simp_rw [Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
      exact Finset.sum_comm
    rw [Matrix.sub_mul, hv1, Finset.sum_mul, h3, ← Finset.sum_add_distrib]
    conv_lhs => rw [h2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, map_mul, Matrix.mul_assoc, hv1, Matrix.mul_one, ← smul_sub, ← smul_add]
    congr 1; abel
  rw [h0, h1]
  refine (fnorm_add_le _ _).trans (add_le_add (envd_fnorm_lin hT _).le ?_)
  refine (fnorm_sum_smul_le _ _ _).trans ?_
  have h4 : ∀ p, |w p| * fnorm (M.ρ (expG M T (μ p)) - (1 + ∑ a, (μ p a : ℂ) • T a)) ≤ w p * (CE * κ ^ 2) := fun p => by
    rw [abs_of_nonneg (hw p)]
    exact mul_le_mul_of_nonneg_left ((hCE _).trans (mul_le_mul_of_nonneg_left (hμ p) hCE0)) (hw p)
  refine (Finset.sum_le_sum fun p _ => h4 p).trans ?_
  rw [← Finset.sum_mul, hw1, one_mul]
  nlinarith [sq_nonneg κ]

section Lip

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The Hilbert-Schmidt norm is at most a multiple of the operator norm. -/
lemma envd_fnorm_le_norm (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Matrix (Fin N) (Fin N) ℂ, fnorm A ≤ C * ‖A‖ := by
  refine ⟨N, Nat.cast_nonneg N, fun A => ?_⟩
  have h1 : ∀ i j, ‖A i j‖ ≤ ‖A‖ := fun i j => by
    rw [Matrix.linfty_opNorm_def]
    have h2 : ‖A i j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ :=
      (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
    exact_mod_cast h2
  refine fnorm_le_of_sq_le (by positivity) ?_
  rw [frobNormSq_eq_sum_normSq]
  calc ∑ j, ∑ i, Complex.normSq (A i j) ≤ ∑ _j : Fin N, ∑ _i : Fin N, ‖A‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (h1 i j) 2
    _ = (N * ‖A‖) ^ 2 := by simp; ring

/-- **A spin moves at most by a multiple of the change of its angle.** -/
theorem envd_exp_lip (hT : IsLieFrame M T) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (μ ζ : Fin M.dim → ℝ) (v : M.G), ‖μ‖ ≤ 1 →
    M.chordDist (expG M T (fun a => μ a + ζ a) * v) (expG M T μ * v) ≤ C * Real.sqrt (∑ a, ζ a ^ 2) := by
  obtain ⟨C₁, hC₁, hnorm⟩ := envd_fnorm_le_norm M.repDim
  let f : (Fin M.dim → ℝ) → LogCurve.Mat M := fun y => NormedSpace.exp (LogCurve.lieL T y)
  have hf : ContDiff ℝ 8 f := (LogCurve.contDiff_expMat.of_le le_top).comp (LogCurve.lieL T).contDiff
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin M.dim → ℝ) 2).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Metric.mem_closedBall_self (by norm_num)))
  set sN := Real.sqrt (M.repDim : ℝ)
  have hsN : 0 ≤ sN := Real.sqrt_nonneg _
  refine ⟨1 + C₁ * K + 2 * sN, by nlinarith [mul_nonneg hC₁ hK0], fun μ ζ v hμ => ?_⟩
  set s := Real.sqrt (∑ a, ζ a ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hζ : ‖ζ‖ ≤ s := (pi_norm_le_iff_of_nonneg hs0).mpr fun a => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg (ζ b)) (Finset.mem_univ a))
  rw [chordDist_mul_right]
  by_cases h1 : s ≤ 1
  · have h2 : ‖f (μ + ζ) - f μ‖ ≤ K * ‖(μ + ζ) - μ‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
        (fun x _ => (hf.differentiable (by norm_num)).differentiableAt) (fun x hx => hK x hx)
        (convex_closedBall (0 : Fin M.dim → ℝ) 2) ?_ ?_
      · rw [mem_closedBall_zero_iff]; linarith
      · rw [mem_closedBall_zero_iff]; exact (norm_add_le _ _).trans (by linarith)
    rw [add_sub_cancel_left] at h2
    have h3 : M.chordDist (expG M T (fun a => μ a + ζ a)) (expG M T μ) = fnorm (f (μ + ζ) - f μ) := by
      rw [← fnorm_rho_sub, LogCurve.rho_expG hT, LogCurve.rho_expG hT]; rfl
    rw [h3]
    calc fnorm (f (μ + ζ) - f μ) ≤ C₁ * (K * s) :=
          (hnorm _).trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hζ hK0)) hC₁)
      _ ≤ _ := by nlinarith [mul_nonneg hsN hs0]
  · have h2 : 1 ≤ s := (not_le.mp h1).le
    refine (chordDist_le_two_sqrt_repDim M _ _).trans ?_
    nlinarith [mul_nonneg hC₁ hK0, mul_nonneg (mul_nonneg hC₁ hK0) hs0, mul_nonneg hsN hs0]

end Lip

end PCMMassGap
