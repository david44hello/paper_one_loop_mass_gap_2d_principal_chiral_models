-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorGood30B
import Mathlib

/-!
# Sector identity: defaults and cutoffs

`[SharpO4, Appendix C.1, C.2]`. The defaults of the core and the defaults of the letters together are the full
partition function of the sector. On a full sector every smooth cutoff of the angles is `1`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] {Pt : Finset (Seed m 𝒟.L)}
  {V : TorusConfig M m} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L}

/-! ### The defaults -/

/-- The profiles of the core: seeds with their tests, and defaults within `14 R`. -/
noncomputable def secCoreDef (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
    (cb : Finset (TorusBond (m * 𝒟.L))) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (q : TorusConfig M (m * 𝒟.L)) : ℝ :=
  (∏ e : TorusBond (m * 𝒟.L), if 𝒟.inSeed m Pt e then
      (1 - edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) *
        (if e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e then 1 else 0)
    else if 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) then edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e) else 1) *
  ∏ Y : TorusSite m, if (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt then 1 - obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y)
    else if 𝒟.near m Pt 14 (blockSites m 𝒟.L Y) then obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y) else 1

/-- The defaults of the letters. -/
noncomputable def secLetDef (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (q : TorusConfig M (m * 𝒟.L)) : ℝ :=
  (∏ e : TorusBond (m * 𝒟.L), if 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) then 1 else
      edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) *
    ∏ Y : TorusSite m, if 𝒟.near m Pt 14 (blockSites m 𝒟.L Y) then 1 else 𝒟.freeNoise m V q Y

lemma sec_near_self {s : Seed m 𝒟.L} (hs : s ∈ Pt) {r : ℝ} (hr : 0 ≤ r) :
    𝒟.near m Pt r (seedSites m 𝒟.L s) := by
  have hne : (seedSites m 𝒟.L s).Nonempty := by
    rcases s with e | Y | e
    · exact ⟨bondEnd1 e, by simp [seedSites]⟩
    · exact ⟨blockCorner m 𝒟.L Y, corner_mem_blockSites Y⟩
    · exact ⟨blockCorner m 𝒟.L (bondEnd1 e), Finset.mem_union_left _ (corner_mem_blockSites _)⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨s, hs, x, hx, x, hx, by rw [torusL1Dist_self]; exact mul_nonneg hr (Nat.cast_nonneg _)⟩

/-- Away from the seeds the free observation default is the actual one. -/
lemma sec_freeNoise (h : 𝒟.SecOK) {q : TorusConfig M (m * 𝒟.L)}
    (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2) {Y : TorusSite m}
    (hY : ¬𝒟.near m Pt 14 (blockSites m 𝒟.L Y)) :
    𝒟.freeNoise m V q Y = obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y) := by
  have hY' : ¬𝒟.near m Pt (1 / 4) (blockSites m 𝒟.L Y) := fun hn => hY (sec_near_mono (by norm_num) hn)
  obtain ⟨h1, h2⟩ := SecGood.tube h hg hY'
  have hδ := 𝒟.spec.hδ_pos
  unfold freeNoise secGap
  rw [ite_eq_left h1, sec_obsCenter h hg hY', Real.smoothTransition.one_of_one_le, one_mul]
  have h3 : frobNormSq (𝒟.model.projError m q Y) / 𝒟.spec.δ ^ 2 ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    refine h2.trans (le_of_eq ?_)
    ring
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- **The defaults.** The profiles of the core times those of the letters are the profile of the sector with its
inventory test. -/
theorem sec_defaults (h : 𝒟.SecOK) (cb : Finset (TorusBond (m * 𝒟.L))) (q : TorusConfig M (m * 𝒟.L)) :
    𝒟.secCoreDef m Pt cb V tag q * 𝒟.secLetDef m Pt V q =
      𝒟.secProf m Pt V tag q * if 𝒟.SecTest m Pt cb q then 1 else 0 := by
  have hE : (∏ e : TorusBond (m * 𝒟.L), if 𝒟.inSeed m Pt e then
      (1 - edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) *
        (if e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e then (1 : ℝ) else 0)
      else if 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) then edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)
        else 1) *
      (∏ e : TorusBond (m * 𝒟.L), if 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) then 1 else
        edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) =
      (∏ e : TorusBond (m * 𝒟.L), if 𝒟.inSeed m Pt e then
        1 - edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e) else edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) *
        if 𝒟.SecTest m Pt cb q then 1 else 0 := by
    have hT : (if 𝒟.SecTest m Pt cb q then (1 : ℝ) else 0) = ∏ e : TorusBond (m * 𝒟.L),
        if 𝒟.inSeed m Pt e then (if e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e then (1 : ℝ) else 0) else 1 := by
      by_cases ht : 𝒟.SecTest m Pt cb q
      · rw [ite_eq_left ht]
        refine (Finset.prod_eq_one fun e _ => ?_).symm
        by_cases he : 𝒟.inSeed m Pt e
        · rw [ite_eq_left he, ite_eq_left (ht e he)]
        · rw [ite_eq_right he]
      · rw [ite_eq_right ht]
        unfold SecTest at ht
        push Not at ht
        obtain ⟨e, he, hne⟩ := ht
        refine (Finset.prod_eq_zero (Finset.mem_univ e) ?_).symm
        rw [ite_eq_left he, ite_eq_right]
        intro hiff
        rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (hiff.1 h1) (not_lt.2 h2)
        · exact h1 (hiff.2 h2)
    rw [hT, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : 𝒟.inSeed m Pt e
    · have hn : 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) := sec_near_self he (by norm_num)
      rw [ite_eq_left he, ite_eq_left hn, ite_eq_left he, ite_eq_left he, mul_one]
    · by_cases hn : 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e))
      · rw [ite_eq_right he, ite_eq_left hn, ite_eq_left hn, ite_eq_right he, ite_eq_right he]
      · rw [ite_eq_right he, ite_eq_right hn, ite_eq_right hn, ite_eq_right he, ite_eq_right he, one_mul, mul_one]
  by_cases hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2
  · have hN : (∏ Y : TorusSite m, if (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt then
        1 - obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y)
        else if 𝒟.near m Pt 14 (blockSites m 𝒟.L Y) then obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y) else 1) *
        (∏ Y : TorusSite m, if 𝒟.near m Pt 14 (blockSites m 𝒟.L Y) then 1 else 𝒟.freeNoise m V q Y) =
        ∏ Y : TorusSite m, if (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt then
          1 - obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y) else obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun Y _ => ?_
      by_cases hs : (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt
      · have hn : 𝒟.near m Pt 14 (blockSites m 𝒟.L Y) := sec_near_self hs (by norm_num)
        rw [ite_eq_left hs, ite_eq_left hn, ite_eq_left hs, mul_one]
      · by_cases hn : 𝒟.near m Pt 14 (blockSites m 𝒟.L Y)
        · rw [ite_eq_right hs, ite_eq_left hn, ite_eq_left hn, ite_eq_right hs, mul_one]
        · rw [ite_eq_right hs, ite_eq_right hn, ite_eq_right hn, ite_eq_right hs, one_mul]
          exact sec_freeNoise h hg hn
    unfold secCoreDef secLetDef secProf
    rw [mul_mul_mul_comm, hE, hN]
    ring
  · push Not at hg
    obtain ⟨e, he, hlt⟩ := hg
    have h0 : (∏ e : TorusBond (m * 𝒟.L), if 𝒟.inSeed m Pt e then
        1 - edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e) else
          edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      rw [ite_eq_right he]
      exact sec_edgeProf_zero h.t_pos hlt
    unfold secCoreDef secLetDef secProf
    rw [mul_mul_mul_comm, hE, h0]
    ring

/-! ### The cutoffs of the angles -/

lemma sec_angleCut_one {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (h : ∑ a, ξ a ^ 2 ≤ ρ ^ 2) :
    StepModel.angleCut ρ ξ = 1 := by
  unfold StepModel.angleCut
  refine Real.smoothTransition.one_of_one_le ?_
  have : (∑ a, ξ a ^ 2) / ρ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h
  linarith

lemma sec_angleCut_lt {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (h : StepModel.angleCut ρ ξ ≠ 0) :
    ∑ a, ξ a ^ 2 < 2 * ρ ^ 2 := by
  by_contra hc
  refine h ?_
  unfold StepModel.angleCut
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ (∑ a, ξ a ^ 2) / ρ ^ 2 := (le_div_iff₀ (by positivity)).2 (not_lt.1 hc)
  linarith

/-- If the chart cutoff does not vanish, the angle is inside the ball of the chart. -/
lemma sec_mem_ball {ξ : Fin M.dim → ℝ} (h : StepModel.angleCut (𝒟.chart.r₀ / 2) ξ ≠ 0) :
    ξ ∈ Metric.ball (0 : Fin M.dim → ℝ) 𝒟.chart.r₀ := by
  have hr := 𝒟.chart.r₀_pos
  have h1 := sec_angleCut_lt (by positivity) h
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
  intro a
  have h2 : ξ a ^ 2 ≤ ∑ b, ξ b ^ 2 := Finset.single_le_sum (fun b _ => sq_nonneg (ξ b)) (Finset.mem_univ a)
  rw [Real.norm_eq_abs]
  refine abs_lt_of_sq_lt_sq ?_ hr.le
  nlinarith

/-- Angles far below both cutoffs away from the seeds. -/
def SecSmall (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
    (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) : Prop :=
  ∀ x, ¬𝒟.near m Pt (1 / 2) {x} → ∑ a, ξ x a ^ 2 ≤ (min (𝒟.R * 𝒟.t) 𝒟.chart.r₀ / 2) ^ 2

lemma SecOK.min_pos (h : 𝒟.SecOK) : 0 < min (𝒟.R * 𝒟.t) 𝒟.chart.r₀ :=
  lt_min (mul_pos h.R_pos h.t_pos) 𝒟.chart.r₀_pos

/-- On a full sector with all charts inside, all angles away from the seeds are small. -/
theorem sec_small (h : 𝒟.SecOK) {u : TorusConfig M (m * 𝒟.L)} {Z : Field M m 𝒟.L}
    (hg : 𝒟.SecGood m Pt V tag (𝒟.spins m Pt V u Z))
    (hc : ∀ x ∉ 𝒟.hole m Pt, StepModel.angleCut (𝒟.chart.r₀ / 2) (𝒟.ang m Pt V u Z x) ≠ 0) :
    𝒟.SecSmall m Pt (𝒟.ang m Pt V u Z) := by
  intro x hx
  obtain ⟨h1, h2⟩ := h.angle _ (hg.close h hx)
  by_cases hh : x ∈ 𝒟.hole m Pt
  · have hs : 𝒟.spins m Pt V u Z x = u x := by unfold spins; exact ite_eq_left hh
    rw [hs] at h1 h2
    have hmin := h.min_pos
    have hang : 𝒟.ang m Pt V u Z x = 𝒟.chart.psi (u x * (V (blockOfFine m 𝒟.L x))⁻¹) := by
      funext a
      unfold ang holeAngle frzAngle
      rw [ite_eq_left hh, ite_eq_left hh, ite_eq_left h1, sec_angleCut_one, one_mul]
      · have := mul_pos h.R_pos h.t_pos; positivity
      · refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
        linarith [min_le_left ((𝒟.R : ℝ) * 𝒟.t) 𝒟.chart.r₀]
    rw [hang]
    exact h2
  · have hs : 𝒟.spins m Pt V u Z x * (V (blockOfFine m 𝒟.L x))⁻¹ = expG M 𝒟.T (𝒟.ang m Pt V u Z x) := by
      unfold spins
      rw [ite_eq_right hh, mul_inv_cancel_right]
    rw [hs, (𝒟.chart.psi_exp _ (sec_mem_ball (hc x hh))).2] at h2
    exact h2

lemma sec_cutOn_one (h : 𝒟.SecOK) {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hξ : 𝒟.SecSmall m Pt ξ)
    {B : Finset (TorusSite (m * 𝒟.L))} (hB : ∀ x ∈ B, ¬𝒟.near m Pt (1 / 2) {x}) : 𝒟.cutOn m B ξ = 1 := by
  unfold cutOn
  refine Finset.prod_eq_one fun x hx => sec_angleCut_one (mul_pos h.R_pos h.t_pos) ?_
  have h0 := h.min_pos
  refine (hξ x (hB x hx)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  linarith [min_le_left ((𝒟.R : ℝ) * 𝒟.t) 𝒟.chart.r₀]

lemma sec_not_hole {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt) : ¬𝒟.near m Pt 3 {x} := fun hn =>
  hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩)

/-- Every attached profile is `1`. -/
lemma sec_attach_one (h : 𝒟.SecOK) {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hξ : 𝒟.SecSmall m Pt ξ)
    (B : Finset (TorusSite (m * 𝒟.L))) : 𝒟.attach m Pt ξ B = 1 :=
  sec_cutOn_one h hξ fun x hx hn => sec_not_hole (Finset.mem_sdiff.1 hx).2 (sec_near_mono (by norm_num) hn)

/-- The cutoff around a block that contains a site away from the seeds. -/
lemma sec_blockBall_one (h : 𝒟.SecOK) {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hξ : 𝒟.SecSmall m Pt ξ)
    {y : TorusSite (m * 𝒟.L)} (hy : ¬𝒟.near m Pt 3 {y}) :
    𝒟.cutOn m (𝒟.blockBall m (blockOfFine m 𝒟.L y) (2 * 𝒟.R)) ξ = 1 := by
  refine sec_cutOn_one h hξ fun x hx hn => hy ?_
  obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.1 hx).2
  have hR := h.R_ge
  have hd' : torusL1Dist (m * 𝒟.L) x z ≤ 2 * 𝒟.R := by
    rw [torusL1Dist_symm, torusL1Dist_eq_cast]; exact_mod_cast hd
  have h1 := sec_block_dist hz
  have h2 : NearC Pt (5 / 2 * 𝒟.R) z := (sec_near_site.1 hn).step hd' (by linarith)
  exact h2.step h1 (by linarith [h.L_pos])

end GasData

end PCMMassGap
