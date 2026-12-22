-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasNums30B
public import PCMMassGap.Proofs.SectionThreeReserveExp30B
public import PCMMassGap.Proofs.ConcreteJointScore
import Mathlib

/-!
# Sector identity: the chart near the identity, and the scales for large `H`

* `secg_chart`: a spin with a small chord to the identity lies in the chart, and its angle is at most twice the
  chord.
* `secg_scales`: relations between the cutoff and the radius for large `x = log H`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ComplexOrder
open Filter Classical

lemma secg_eq_zero_of_frob {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (h : frobNormSq A = 0) : A = 0 := by
  have h1 : (Aᴴ * A).trace = 0 := by
    have h2 : (Aᴴ * A).trace.im = 0 := by
      have h3 : star (Aᴴ * A).trace = (Aᴴ * A).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      exact Complex.conj_eq_iff_im.mp h3
    exact Complex.ext h h2
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1

lemma secg_continuous_chord (M : PCMGroupRep) : Continuous fun g : M.G => M.chordDist g 1 := by
  unfold PCMGroupRep.chordDist frobNormSq frobInner
  have h1 : Continuous fun g : M.G => M.ρ g - M.ρ 1 := M.ρ_continuous.sub continuous_const
  exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((h1.matrix_conjTranspose.matrix_mul h1).matrix_trace))

lemma secg_eq_one_of_chord {M : PCMGroupRep} {g : M.G} (h : M.chordDist g 1 = 0) : g = 1 := by
  apply M.ρ_faithful
  have h1 : frobNormSq (M.ρ g - M.ρ 1) = 0 := by
    rw [← chordDist_sq_def, h]; ring
  exact sub_eq_zero.mp (secg_eq_zero_of_frob h1)

/-- Close to the identity the chart is defined, and the angle is at most twice the chord. -/
lemma secg_chart {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) (ch : LieChart M T) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : M.G, M.chordDist g 1 ≤ η →
      g ∈ ch.W₀ ∧ ∑ a, ch.psi g a ^ 2 ≤ (2 * M.chordDist g 1) ^ 2 := by
  obtain ⟨CE, hCE, hrem⟩ := exists_expG_remainder hT
  set r : ℝ := 1 / (2 * (CE + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hrC : CE * r ≤ 1 / 2 := by
    rw [hr, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- the neighborhood on which the angle is small
  set U : Set M.G := ch.W₀ ∩ ch.psi ⁻¹' {y | ∑ a, y a ^ 2 < r ^ 2} with hU
  have hUo : IsOpen U := ch.psi_cont.isOpen_inter_preimage ch.W₀_open
    (isOpen_lt (by fun_prop) continuous_const)
  have h1U : (1 : M.G) ∈ U := by
    refine ⟨ch.one_mem, ?_⟩
    have h := (ch.psi_exp 0 (Metric.mem_ball_self ch.r₀_pos)).2
    rw [expG_zero] at h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, Pi.zero_apply]
    simpa using pow_pos hr0 2
  have hcont := secg_continuous_chord M
  have hη : ∃ η : ℝ, 0 < η ∧ ∀ g : M.G, M.chordDist g 1 ≤ η → g ∈ U := by
    rcases (Uᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun g _ => by
        by_contra hg
        exact (Set.eq_empty_iff_forall_notMem.mp he g) hg⟩
    · obtain ⟨g₀, hg₀, hmin⟩ := hUo.isClosed_compl.isCompact.exists_isMinOn hne hcont.continuousOn
      have hpos : 0 < M.chordDist g₀ 1 := by
        refine lt_of_le_of_ne (chordDist_nonneg_def M _ _) fun h => hg₀ ?_
        rw [secg_eq_one_of_chord h.symm]; exact h1U
      refine ⟨M.chordDist g₀ 1 / 2, half_pos hpos, fun g hg => ?_⟩
      by_contra hgU
      have h := isMinOn_iff.mp hmin g hgU
      linarith
  obtain ⟨η, hη0, hηU⟩ := hη
  refine ⟨η, hη0, fun g hg => ?_⟩
  obtain ⟨hgW, hgs⟩ := hηU g hg
  refine ⟨hgW, ?_⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hgs
  set y := ch.psi g with hy
  set s := Real.sqrt (∑ a, y a ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ∑ a, y a ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsr : s ≤ r := by
    rw [← hs2] at hgs
    exact (lt_of_pow_lt_pow_left₀ 2 hr0.le hgs).le
  have h1 := hrem y
  rw [(ch.exp_psi g hgW).2, ← hs2] at h1
  have hX : fnorm (∑ a, (y a : ℂ) • T a) = s := by unfold fnorm; rw [frobNormSq_linComb T hT.orth]
  have h2 : s ≤ M.chordDist g 1 + CE * s ^ 2 := by
    calc s = fnorm ((M.ρ g - M.ρ 1) - (M.ρ g - (1 + ∑ a, (y a : ℂ) • T a))) := by
          rw [← hX, map_one]; congr 1; abel
      _ ≤ fnorm (M.ρ g - M.ρ 1) + fnorm (M.ρ g - (1 + ∑ a, (y a : ℂ) • T a)) := fnorm_sub_le _ _
      _ ≤ _ := add_le_add (le_of_eq (fnorm_rho_sub M g 1)) h1
  have h3 : CE * s ^ 2 ≤ s / 2 := by
    calc CE * s ^ 2 = CE * s * s := by ring
      _ ≤ CE * r * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr hCE) hs0
      _ ≤ 1 / 2 * s := mul_le_mul_of_nonneg_right hrC hs0
      _ = s / 2 := by ring
  rw [← hs2]
  exact pow_le_pow_left₀ hs0 (by linarith) 2

/-- For large `x` the cutoff is small against `1 / R`, the radius is large, and `exp(-c R)` is small against the
cutoff. -/
lemma secg_scales {P c A : ℝ} (hP : 0 ≤ P) (hc : 0 < c) (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, A * (radX x * cutX P x) ≤ 1 ∧ A * cutX P x ≤ 1 ∧ A ≤ radX x ∧
      A * Real.exp (-(c * radX x)) ≤ cutX P x := by
  filter_upwards [eventually_rad_pow P A hA 1, eventually_rad_pow P A hA 0, eventually_rad_ge A,
    eventually_rad_tail P A hP hA hc, eventually_rad_pow P 1 zero_le_one 0, eventually_ge_atTop 1]
    with x h1 h2 h3 h4 h5 h6
  have hx0 : 0 < x := by linarith
  have hcut := cutX_pos (P := P) hx0
  rw [pow_one] at h1
  rw [pow_zero, one_mul] at h2 h5
  rw [one_mul] at h5
  refine ⟨h1, h2, h3, ?_⟩
  have hR : 1 ≤ (radX x : ℝ) := by have := le_radX x; nlinarith
  calc A * Real.exp (-(c * radX x)) ≤ A * ((radX x : ℝ) ^ 2 * Real.exp (-(c * x ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hR))
        exact neg_le_neg (mul_le_mul_of_nonneg_left (le_radX x) hc.le)
    _ ≤ cutX P x ^ 2 := h4
    _ ≤ cutX P x := by rw [sq]; exact mul_le_of_le_one_left hcut.le h5

end PCMMassGap
