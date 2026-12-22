-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGeom30B
public import PCMMassGap.Proofs.SectionThreeGasSeededOff30B
public import PCMMassGap.Proofs.SectionThreeGasSeededTests30B
public import PCMMassGap.Proofs.SectionThreeGasSectorRegimeChart30B
import Mathlib

/-!
# Section 3, families with seeds: angles near the pattern

`v1.tex` lines 957-1011. In a block between `2 R` and `6 R` from the pattern all bonds pass their default test, so its
spins are within `L t` of each other. Its observation passes the default test as well, so they are within
`(3 L + 2 W) t` of the block spin. Close to the identity the angle is at most twice the chord.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]
  {τ : ℝ} {Pt : Finset (Seed m 𝒟.L)} {V : TorusConfig M m} {q : TorusConfig M (m * 𝒟.L)}
  {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ}

/-- The radius is much larger than a block. -/
lemma seec_R_ge (h : SeeReg K 𝒟) : 1000 * (𝒟.L : ℝ) ≤ 𝒟.R := by
  have h1 := h.R_lo
  have h2 := h.ell_big
  have h3 := h.L_le
  nlinarith

/-- A site of a bond close to a site that is between `2 R` and `6 R` from the pattern passes the default test. -/
lemma seec_bond_test (h : SeeReg K 𝒟) (ht : 𝒟.SeeCoreTests m τ Pt V q tag ξ) {x : TorusSite (m * 𝒟.L)}
    (h6 : 𝒟.near m Pt 6 {x}) (h2 : ¬𝒟.near m Pt 2 {x}) {z : TorusSite (m * 𝒟.L)}
    (hz : torusL1Dist (m * 𝒟.L) x z ≤ 4 * 𝒟.L) (d : Bool) : torusBondChord M (m * 𝒟.L) q (z, d) ≤ 𝒟.t / 2 := by
  have hR := seec_R_ge h
  have hL0 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  have hzs : z ∈ seedSites m 𝒟.L (.inl (z, d) : Seed m 𝒟.L) := by simp [seedSites, bondEnd1]
  have hns : (.inl (z, d) : Seed m 𝒟.L) ∉ Pt := fun hs => h2 <| by
    have h3 : NearC Pt 0 z := nearC_of_mem hs hzs le_rfl
    exact h3.step (ρ' := 2 * 𝒟.R) (by rwa [torusL1Dist_symm]) (by linarith)
  have hnear : NearC Pt (14 * 𝒟.R) z := NearC.step (ρ := 6 * 𝒟.R) h6 hz (by linarith)
  obtain ⟨s', hs', z', hz', hd⟩ := nearC_iff.mp hnear
  exact ht.1.2.2.2 (.inl (z, d)) hns ⟨s', hs', z, hzs, z', hz', hd⟩

/-- Spins of one block between `2 R` and `6 R` from the pattern. -/
lemma seec_corner_close (h : SeeReg K 𝒟) (ht : 𝒟.SeeCoreTests m τ Pt V q tag ξ) {x : TorusSite (m * 𝒟.L)}
    (h6 : 𝒟.near m Pt 6 {x}) (h2 : ¬𝒟.near m Pt 2 {x}) {y : TorusSite (m * 𝒟.L)}
    (hy : blockOfFine m 𝒟.L y = blockOfFine m 𝒟.L x) :
    M.chordDist (q y) (q (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x))) ≤ 𝒟.L * 𝒟.t := by
  have ht0 := seeh_t_pos h
  set c := blockCorner m 𝒟.L (blockOfFine m 𝒟.L x) with hc
  have hxc : torusL1Dist (m * 𝒟.L) x c ≤ 2 * 𝒟.L := torusL1Dist_corner x
  refine (chord_path q (t := 𝒟.t / 2) (by linarith) c (2 * 𝒟.L) (fun z d hz => ?_) (2 * 𝒟.L) le_rfl y ?_).trans
    (le_of_eq (by push_cast; ring))
  · refine seec_bond_test h ht h6 h2 ?_ d
    have h3 : torusL1Dist (m * 𝒟.L) z c ≤ 2 * 𝒟.L := by rw [torusL1Dist_eq_cast]; exact_mod_cast hz
    have h4 := torusL1Dist_tri (m * 𝒟.L) x c z
    rw [torusL1Dist_symm (m * 𝒟.L) c z] at h4
    linarith
  · have h3 := torusL1Dist_corner (m := m) (L := 𝒟.L) y
    rw [hy, torusL1Dist_eq_cast] at h3
    exact_mod_cast h3

/-- The block mean is close to the spin of the corner. -/
lemma seec_mean_close (h : SeeReg K 𝒟) (ht : 𝒟.SeeCoreTests m τ Pt V q tag ξ) {x : TorusSite (m * 𝒟.L)}
    (h6 : 𝒟.near m Pt 6 {x}) (h2 : ¬𝒟.near m Pt 2 {x}) :
    fnorm (𝒟.model.blockMean m q (blockOfFine m 𝒟.L x) -
      M.ρ (q (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x)))) ≤ 𝒟.L * 𝒟.t := by
  set Y := blockOfFine m 𝒟.L x with hY
  have hsum : ∑ p : Fin 𝒟.L × Fin 𝒟.L, 𝒟.spec.b_wt p = 1 := 𝒟.spec.hb_sum
  have h1 : 𝒟.model.blockMean m q Y - M.ρ (q (blockCorner m 𝒟.L Y)) =
      ∑ p : Fin 𝒟.L × Fin 𝒟.L, (𝒟.spec.b_wt p : ℂ) •
        (M.ρ (q (blockPt m 𝒟.L Y p)) - M.ρ (q (blockCorner m 𝒟.L Y))) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
    rfl
  rw [h1]
  refine (fnorm_sum_smul_le _ _ _).trans ?_
  calc ∑ p : Fin 𝒟.L × Fin 𝒟.L, |𝒟.spec.b_wt p| *
        fnorm (M.ρ (q (blockPt m 𝒟.L Y p)) - M.ρ (q (blockCorner m 𝒟.L Y)))
      ≤ ∑ p : Fin 𝒟.L × Fin 𝒟.L, 𝒟.spec.b_wt p * (𝒟.L * 𝒟.t) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_of_nonneg (𝒟.spec.hb_nonneg p), fnorm_rho_sub]
        exact mul_le_mul_of_nonneg_left (seec_corner_close h ht h6 h2 (blockOf_blockPt Y p)) (𝒟.spec.hb_nonneg p)
    _ = 𝒟.L * 𝒟.t := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The center of the observation is close to the spin of the corner, inside the tube and outside. -/
lemma seec_center_close (h : SeeReg K 𝒟) (ht : 𝒟.SeeCoreTests m τ Pt V q tag ξ) {x : TorusSite (m * 𝒟.L)}
    (h6 : 𝒟.near m Pt 6 {x}) (h2 : ¬𝒟.near m Pt 2 {x}) :
    M.chordDist (q (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x))) (𝒟.model.obsCenter m q tag (blockOfFine m 𝒟.L x)) ≤
      2 * 𝒟.L * 𝒟.t := by
  have ht0 := seeh_t_pos h
  have hLt : 0 ≤ (𝒟.L : ℝ) * 𝒟.t := by positivity
  set Y := blockOfFine m 𝒟.L x with hY
  unfold StepModel.obsCenter
  split_ifs with htube
  · have h1 := seec_mean_close h ht h6 h2
    have h3 : fnorm (𝒟.model.projError m q Y) ≤ 𝒟.L * 𝒟.t := by
      refine fnorm_le_of_sq_le hLt ((𝒟.spec.proj_nearest _ htube (q (blockCorner m 𝒟.L Y))).trans ?_)
      rw [← fnorm_sq]
      exact pow_le_pow_left₀ (fnorm_nonneg _) h1 2
    change M.chordDist (q (blockCorner m 𝒟.L Y)) (𝒟.spec.proj (𝒟.model.blockMean m q Y)) ≤ _
    rw [← fnorm_rho_sub]
    have h4 : M.ρ (q (blockCorner m 𝒟.L Y)) - M.ρ (𝒟.spec.proj (𝒟.model.blockMean m q Y)) =
        -(𝒟.model.blockMean m q Y - M.ρ (q (blockCorner m 𝒟.L Y))) + 𝒟.model.projError m q Y := by
      unfold StepModel.projError
      change _ = -(𝒟.model.blockMean m q Y - _) + (𝒟.model.blockMean m q Y -
        M.ρ (𝒟.spec.proj (𝒟.model.blockMean m q Y)))
      abel
    rw [h4]
    refine (fnorm_add_le _ _).trans ?_
    rw [fnorm_neg]
    linarith
  · rw [chordDist_symm_def]
    have h3 := seec_corner_close h ht h6 h2 (y := blockPt m 𝒟.L Y (tag Y)) (blockOf_blockPt Y (tag Y))
    have h4 : readTorusBlock m 𝒟.L Y q (tag Y) = q (blockPt m 𝒟.L Y (tag Y)) := rfl
    rw [h4]
    linarith

/-- **Spins between `2 R` and `6 R` from the pattern are close to their block spin.** -/
theorem seec_spin_close (h : SeeReg K 𝒟) (ht : 𝒟.SeeCoreTests m τ Pt V q tag ξ) {x : TorusSite (m * 𝒟.L)}
    (h6 : 𝒟.near m Pt 6 {x}) (h2 : ¬𝒟.near m Pt 2 {x}) :
    M.chordDist (q x * (V (blockOfFine m 𝒟.L x))⁻¹) 1 ≤ (3 * (𝒟.L : ℝ) + 2 * 𝒟.W) * 𝒟.t := by
  have hR := seec_R_ge h
  have hR0 := seeh_R_pos h
  set Y := blockOfFine m 𝒟.L x with hY
  have hxY : x ∈ blockSites m 𝒟.L Y := mem_blockSites.2 rfl
  have hns : (.inr (.inl Y) : Seed m 𝒟.L) ∉ Pt := fun hs =>
    h2 (nearC_of_mem hs (show x ∈ seedSites m 𝒟.L (.inr (.inl Y)) from hxY) (by positivity))
  have hgap : M.chordDist (V Y) (𝒟.model.obsCenter m q tag Y) ≤ 2 * 𝒟.W * 𝒟.t := by
    obtain ⟨s', hs', z', hz', hd⟩ := nearC_iff.mp (NearC.mono (by linarith : 6 * (𝒟.R : ℝ) ≤ 14 * 𝒟.R) h6)
    exact ht.1.2.2.2 (.inr (.inl Y)) hns ⟨s', hs', x, hxY, z', hz', hd⟩
  have h5 : M.chordDist (q x * (V Y)⁻¹) 1 = M.chordDist (q x) (V Y) := by
    have := chordDist_mul_right M (q x) (V Y) (V Y)⁻¹
    rwa [mul_inv_cancel] at this
  have h7 := seec_corner_close h ht h6 h2 (y := x) rfl
  have h8 := seec_center_close h ht h6 h2
  have t1 := chordDist_triangle M (q x) (q (blockCorner m 𝒟.L Y)) (V Y)
  have t2 := chordDist_triangle M (q (blockCorner m 𝒟.L Y)) (𝒟.model.obsCenter m q tag Y) (V Y)
  rw [chordDist_symm_def M (V Y)] at hgap
  rw [h5]
  linarith

end GasData

/-- The radius of the chart on which angles are at most twice the chords, inverted. -/
noncomputable def seecChart {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) : ℝ :=
  if h : IsLieFrame M 𝒟.T then (secg_chart h 𝒟.chart).choose⁻¹ else 0

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16)

include hT hd0 hd0_lt in
/-- **Angles near the pattern.** Where the closed tests hold, a site between `2 R` and `6 R` from the pattern has a spin
close to its block spin: the bonds of its block are short and the observation of the block is close. So its angle is at
most `16 (L + W) t`, which is the hypothesis of `core_reserve`. -/
theorem see_core_angles : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
      (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L),
      𝒟.SeeCoreTests m τ Pt V (𝒟.spins m Pt V u Z) tag (𝒟.ang m Pt V u Z) →
      ∀ x, 𝒟.near m Pt 6 {x} → ¬𝒟.near m Pt 2 {x} →
        𝒟.spins m Pt V u Z x = expG M 𝒟.T (𝒟.ang m Pt V u Z x) * V (blockOfFine m 𝒟.L x) ∧
          ∑ a, 𝒟.ang m Pt V u Z x a ^ 2 ≤ (16 * (𝒟.L + 𝒟.W) * 𝒟.t) ^ 2 := by
  refine ((see_reg hT).and ((see_const (fun 𝒟 => seecChart 𝒟) fun _ _ _ _ _ _ _ => rfl).and
    (seeh_reg_extra M hM T ch K d0 σ))).mono ?_
  rintro 𝒟 ⟨h, h3, -, hr⟩ m _ hm τ Pt V u tag Z ht x h6 h2
  have hl := h.ell_big
  have h0 : 0 < 𝒟.ell := by linarith
  have ht0 := seeh_t_pos h
  have hL0 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  have hW0 : 0 ≤ 𝒟.W := by linarith [h.W_ge]
  unfold seecChart at h3
  rw [dite_eq_left h.frame] at h3
  obtain ⟨hη0, hη⟩ := (secg_chart h.frame 𝒟.chart).choose_spec
  set η := (secg_chart h.frame 𝒟.chart).choose
  set Y := blockOfFine m 𝒟.L x with hY
  set g := 𝒟.spins m Pt V u Z x * (V Y)⁻¹ with hg
  -- the chord is below the radius of the chart
  have hchord : M.chordDist g 1 ≤ (3 * (𝒟.L : ℝ) + 2 * 𝒟.W) * 𝒟.t := GasData.seec_spin_close h ht h6 h2
  have hκ : (3 * (𝒟.L : ℝ) + 2 * 𝒟.W) * 𝒟.t ≤ 5 * 𝒟.ell * 𝒟.t :=
    mul_le_mul_of_nonneg_right (by linarith [h.L_le, h.W_le]) ht0.le
  have hsmall : 5 * 𝒟.ell * 𝒟.t * 𝒟.ell ≤ 1 := by
    have hp1 : 𝒟.ell ^ 3 ≤ 𝒟.p := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h.p_lo
    have hp0 : 1 ≤ 𝒟.p := (one_le_pow₀ (by linarith)).trans hp1
    have hp2 : 𝒟.p ^ 2 ≤ Real.exp (𝒟.ell / 100) := (pow_le_pow_right₀ hp0 (by norm_num)).trans h.p_hi
    have h4 : 5 * 𝒟.ell ^ 2 ≤ 𝒟.p := by
      refine le_trans ?_ hp1
      calc 5 * 𝒟.ell ^ 2 ≤ 𝒟.ell * 𝒟.ell ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have hE0 := Real.exp_pos (-(𝒟.ell / 2))
    calc 5 * 𝒟.ell * 𝒟.t * 𝒟.ell = Real.exp (-(𝒟.ell / 2)) * (5 * 𝒟.ell ^ 2 * 𝒟.p) := by rw [h.t_eq]; ring
      _ ≤ Real.exp (-(𝒟.ell / 2)) * (𝒟.p * 𝒟.p) := by gcongr
      _ = Real.exp (-(𝒟.ell / 2)) * 𝒟.p ^ 2 := by ring
      _ ≤ Real.exp (-(𝒟.ell / 2)) * Real.exp (𝒟.ell / 100) := by gcongr
      _ = Real.exp (-(𝒟.ell / 2) + 𝒟.ell / 100) := (Real.exp_add _ _).symm
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hηl : 1 ≤ 𝒟.ell * η := by
    have := mul_le_mul_of_nonneg_right h3 hη0.le
    rwa [inv_mul_cancel₀ hη0.ne'] at this
  have hle : 5 * 𝒟.ell * 𝒟.t ≤ η := by
    refine le_of_mul_le_mul_right (a := 𝒟.ell) ?_ h0
    linarith
  obtain ⟨hgW, hpsi⟩ := hη g (hchord.trans (hκ.trans hle))
  have hc0 := chordDist_nonneg_def M g 1
  have hbound : ∑ a, 𝒟.chart.psi g a ^ 2 ≤ (16 * (𝒟.L + 𝒟.W) * 𝒟.t) ^ 2 := by
    refine hpsi.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    nlinarith [mul_nonneg hL0 ht0.le, mul_nonneg hW0 ht0.le]
  have hexp : expG M 𝒟.T (𝒟.chart.psi g) = g := (𝒟.chart.exp_psi g hgW).2
  have hang : 𝒟.ang m Pt V u Z x = 𝒟.chart.psi g := by
    by_cases hx : x ∈ 𝒟.hole m Pt
    · have hsp : 𝒟.spins m Pt V u Z x = u x := by unfold GasData.spins; exact ite_eq_left hx
      have hcut : StepModel.angleCut (𝒟.R * 𝒟.t / 2) (𝒟.chart.psi g) = 1 := by
        have hR0 := seeh_R_pos h
        refine Real.smoothTransition.one_of_one_le ?_
        have h7 : ∑ a, 𝒟.chart.psi g a ^ 2 ≤ (𝒟.R * 𝒟.t / 2) ^ 2 := by
          refine hpsi.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
          have h8 : 20 * 𝒟.ell ≤ 𝒟.R := by nlinarith [h.R_lo]
          nlinarith [mul_le_mul_of_nonneg_right h8 ht0.le]
        have h9 : (∑ a, 𝒟.chart.psi g a ^ 2) / (𝒟.R * 𝒟.t / 2) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact h7
        linarith
      rw [hsp] at hg
      funext a
      unfold GasData.ang GasData.holeAngle GasData.frzAngle
      rw [ite_eq_left hx, ite_eq_left hx, ← hY, ← hg, ite_eq_left hgW, hcut, one_mul]
    · have hsp : g = expG M 𝒟.T (𝒟.ang m Pt V u Z x) := by
        rw [hg]
        unfold GasData.spins
        rw [ite_eq_right hx, ← hY, mul_inv_cancel_right]
      have h24 : 𝒟.near m Pt 24 {x} :=
        NearC.mono (by nlinarith [seeh_R_pos h] : 6 * (𝒟.R : ℝ) ≤ 24 * 𝒟.R) h6
      have hball := seeh_mem_ball 𝒟.chart.r₀_pos (seeh_chart_small h hr) (ht.2 x h24 hx)
      rw [hsp, (𝒟.chart.psi_exp _ hball).2]
  rw [hang]
  exact ⟨by rw [hexp, hg, inv_mul_cancel_right], hbound⟩

end

end PCMMassGap
