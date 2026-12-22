-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
public import PCMMassGap.Proofs.SectionThreeReserveSel30B
import Mathlib

/-!
# Sector identity: the geometry of a sector

`[SharpO4, Appendix C.1, C.2]`. On a full sector all chords away from the seeds are at most `t / 2`, all fine spins
are close to their output spins, all block means are inside the tube, and all masks hold. So the rows away from the
seeds are full squares.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- A configuration on which no profile of the sector `Pt` vanishes. -/
structure SecGood (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (q : TorusConfig M (m * 𝒟.L)) : Prop where
  out : ∀ e : TorusBond m, (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → torusBondChord M m V e ≤ 𝒟.t'
  edge : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2
  noise : ∀ Y : TorusSite m, (.inr (.inl Y) : Seed m 𝒟.L) ∉ Pt → 𝒟.secGap m V tag q Y ≤ 2 * 𝒟.W * 𝒟.t

/-! ### Scales and distances -/

namespace SecOK

variable (h : 𝒟.SecOK)

include h

lemma L_pos : (0 : ℝ) < 𝒟.L := by exact_mod_cast NeZero.pos 𝒟.L

lemma L_ge : (6 : ℝ) ≤ 𝒟.L := by exact_mod_cast h.hL

omit h in
lemma range_le : 1000 * (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R := by
  have : 1000 * kernelRange 𝒟.R ≤ 𝒟.R := Nat.mul_div_le 𝒟.R 1000
  exact_mod_cast this

lemma R_ge : 10000 * (𝒟.L : ℝ) ≤ 𝒟.R := by linarith [h.rng, range_le (𝒟 := 𝒟)]

lemma R_pos : (0 : ℝ) < 𝒟.R := by linarith [h.R_ge, h.L_pos]

omit h in
lemma cut_iff (d : ℝ) : 𝒟.model.cut d ↔ d ≤ (kernelRange 𝒟.R : ℝ) := Iff.rfl

lemma cut_L : ∀ d : ℝ, d ≤ 𝒟.L → 𝒟.model.cut d := fun d hd => by
  rw [cut_iff]; linarith [h.rng, h.L_pos]

lemma cut_one : ∀ d : ℝ, d ≤ 1 → 𝒟.model.cut d := fun d hd => h.cut_L d (by linarith [h.L_ge])

lemma len_pos : 0 < maskLen 𝒟.fam := by unfold maskLen; have := 𝒟.fam.hm_op; positivity

/-- The witness of a failed mask is close: chords are at most the diameter of the group. -/
lemma witness_near {n : ℕ} [NeZero n] {s : ℝ} (hs : min 𝒟.t 𝒟.t' ≤ s) (q' : TorusConfig M n) {e f : TorusBond n}
    (hb : s * Real.exp ((symmBondDist n e f : ℝ) / maskLen 𝒟.fam) < torusBondChord M n q' f) :
    (symmBondDist n e f : ℝ) < 𝒟.R / (1000 * 𝒟.L) := by
  by_contra hc
  have h0 : 0 < min 𝒟.t 𝒟.t' := lt_min h.t_pos h.t'_pos
  have h1 : 2 * Real.sqrt M.repDim ≤
      min 𝒟.t 𝒟.t' * Real.exp ((symmBondDist n e f : ℝ) / maskLen 𝒟.fam) :=
    h.mask.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (not_lt.mp hc) h.len_pos.le)) h0.le)
  have h2 : torusBondChord M n q' f ≤ 2 * Real.sqrt M.repDim := chordDist_le_two_sqrt_repDim M _ _
  have h3 := mul_le_mul_of_nonneg_right hs (Real.exp_pos ((symmBondDist n e f : ℝ) / maskLen 𝒟.fam)).le
  linarith

lemma R_div_le : (𝒟.R : ℝ) / (1000 * 𝒟.L) ≤ 𝒟.R / 6000 :=
  div_le_div_of_nonneg_left h.R_pos.le (by norm_num) (by linarith [h.L_ge])

lemma R_div_mul : (𝒟.L : ℝ) * (𝒟.R / (1000 * 𝒟.L)) = 𝒟.R / 1000 := by
  have := h.L_pos
  field_simp

end SecOK

variable {Pt : Finset (Seed m 𝒟.L)}

lemma sec_near_site {r : ℝ} {x : TorusSite (m * 𝒟.L)} : 𝒟.near m Pt r {x} ↔ NearC Pt (r * 𝒟.R) x := Iff.rfl

lemma sec_near_block {r : ℝ} {Y : TorusSite m} :
    𝒟.near m Pt r (blockSites m 𝒟.L Y) ↔ NearB Pt (r * 𝒟.R) Y := Iff.rfl

lemma sec_near_mono {r r' : ℝ} (hr : r ≤ r') {B : Finset (TorusSite (m * 𝒟.L))} (hB : 𝒟.near m Pt r B) :
    𝒟.near m Pt r' B := by
  obtain ⟨s, hs, y, hy, z, hz, hd⟩ := hB
  exact ⟨s, hs, y, hy, z, hz, hd.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))⟩

/-- A bond that starts away from the seeds is not a seed. -/
lemma sec_not_seed {e : TorusBond (m * 𝒟.L)} (he : ¬NearC Pt 0 e.1) : ¬𝒟.inSeed m Pt e := fun hs =>
  he (nearC_of_mem hs (by simp [seedSites, bondEnd1]) le_rfl)

/-- Two sites of one block. -/
lemma sec_block_dist {x y : TorusSite (m * 𝒟.L)} (hxy : blockOfFine m 𝒟.L x = blockOfFine m 𝒟.L y) :
    torusL1Dist (m * 𝒟.L) x y ≤ 4 * 𝒟.L := by
  have h1 := torusL1Dist_corner (m := m) (L := 𝒟.L) x
  have h2 := torusL1Dist_corner (m := m) (L := 𝒟.L) y
  have h3 := torusL1Dist_tri (m * 𝒟.L) x (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x)) y
  rw [torusL1Dist_symm] at h2
  rw [hxy] at h1 h3
  linarith

variable {V : TorusConfig M m} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {q : TorusConfig M (m * 𝒟.L)}

/-! ### The profiles -/

lemma sec_edgeProf_zero {t r : ℝ} (ht : 0 < t) (hr : t / 2 < r) : edgeProf t r = 0 := by
  unfold edgeProf
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  have h1 : 1 / 4 ≤ r ^ 2 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

lemma sec_obsProf_zero {W t r : ℝ} (hW : 0 < W) (ht : 0 < t) (hr : 2 * W * t < r) : obsProf W t r = 0 := by
  unfold obsProf
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  have h0 : 0 < W * t := mul_pos hW ht
  have h1 : 4 ≤ r ^ 2 / (W * t) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem SecGood.of_prof (h : 𝒟.SecOK) (hout : 𝒟.secOut m Pt = badBonds M m 𝒟.t' V)
    (hp : 𝒟.secProf m Pt V tag q ≠ 0) : 𝒟.SecGood m Pt V tag q := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp
  rw [Finset.prod_ne_zero_iff] at h1 h2
  refine ⟨fun e he => ?_, fun e he => ?_, fun Y hY => ?_⟩
  · by_contra hc
    have : e ∈ badBonds M m 𝒟.t' V := Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hc⟩
    rw [← hout] at this
    exact he (Finset.mem_filter.1 this).2
  · by_contra hc
    refine h1 e (Finset.mem_univ e) ?_
    rw [ite_eq_right he]
    exact sec_edgeProf_zero h.t_pos (not_le.1 hc)
  · by_contra hc
    refine h2 Y (Finset.mem_univ Y) ?_
    rw [ite_eq_right hY]
    exact sec_obsProf_zero h.W_pos h.t_pos (not_le.1 hc)

/-! ### Block means and spins -/

/-- In a block away from the seeds every spin is close to the spin of the corner. -/
lemma sec_corner_close (h : 𝒟.SecOK)
    (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2) {Y : TorusSite m}
    (hY : ¬𝒟.near m Pt (1 / 4) (blockSites m 𝒟.L Y)) {x : TorusSite (m * 𝒟.L)} (hx : blockOfFine m 𝒟.L x = Y) :
    M.chordDist (q x) (q (blockCorner m 𝒟.L Y)) ≤ 𝒟.L * 𝒟.t := by
  have hR := h.R_ge
  have hLp := h.L_pos
  have hpath := chord_path q (t := 𝒟.t / 2) (by linarith [h.t_pos]) (blockCorner m 𝒟.L Y) (2 * 𝒟.L)
    (fun z d hz => hg (z, d) (sec_not_seed fun hn => hY ?_)) (2 * 𝒟.L) le_rfl x ?_
  · refine hpath.trans (le_of_eq ?_)
    push_cast; ring
  · have hd : torusL1Dist (m * 𝒟.L) z (blockCorner m 𝒟.L Y) ≤ 2 * 𝒟.L := by
      rw [torusL1Dist_eq_cast]; exact_mod_cast hz
    exact (hn.step hd (ρ' := 1 / 4 * 𝒟.R) (by linarith)).nearB'
  · have := torusL1Dist_corner (m := m) (L := 𝒟.L) x
    rw [hx, torusL1Dist_eq_cast] at this
    exact_mod_cast this

/-- The block mean is close to the spin of the corner. -/
lemma sec_mean_close (h : 𝒟.SecOK)
    (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2) {Y : TorusSite m}
    (hY : ¬𝒟.near m Pt (1 / 4) (blockSites m 𝒟.L Y)) :
    fnorm (𝒟.model.blockMean m q Y - M.ρ (q (blockCorner m 𝒟.L Y))) ≤ 𝒟.L * 𝒟.t := by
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
        exact mul_le_mul_of_nonneg_left (sec_corner_close h hg hY (blockOf_blockPt Y p)) (𝒟.spec.hb_nonneg p)
    _ = 𝒟.L * 𝒟.t := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Away from the seeds the block mean is close to the group. -/
lemma sec_proj_close (h : 𝒟.SecOK)
    (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2) {Y : TorusSite m}
    (hY : ¬𝒟.near m Pt (1 / 4) (blockSites m 𝒟.L Y)) :
    inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q) ∧ fnorm (𝒟.model.projError m q Y) ≤ 𝒟.L * 𝒟.t := by
  have h1 := sec_mean_close h hg hY
  have hLt : 0 ≤ (𝒟.L : ℝ) * 𝒟.t := mul_nonneg h.L_pos.le h.t_pos.le
  have hδ := 𝒟.spec.hδ_pos
  have hsq : frobNormSq (𝒟.model.blockMean m q Y - M.ρ (q (blockCorner m 𝒟.L Y))) ≤ (𝒟.L * 𝒟.t) ^ 2 := by
    rw [← fnorm_sq]; exact pow_le_pow_left₀ (fnorm_nonneg _) h1 2
  have hlt : 𝒟.L * 𝒟.t < 𝒟.spec.δ := by nlinarith [h.tube, h.t_pos, h.L_pos]
  have htube : ∃ g : M.G, frobNormSq (𝒟.model.blockMean m q Y - M.ρ g) < 𝒟.spec.δ ^ 2 :=
    ⟨_, hsq.trans_lt (pow_lt_pow_left₀ hlt hLt two_ne_zero)⟩
  refine ⟨htube, fnorm_le_of_sq_le hLt ?_⟩
  exact (𝒟.spec.proj_nearest _ htube (q (blockCorner m 𝒟.L Y))).trans hsq

/-- Away from the seeds the block mean is close to the spins of the block and inside the tube. -/
theorem SecGood.tube (h : 𝒟.SecOK) (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2)
    {Y : TorusSite m} (hY : ¬𝒟.near m Pt (1 / 4) (blockSites m 𝒟.L Y)) :
    inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q) ∧ frobNormSq (𝒟.model.projError m q Y) ≤ (𝒟.spec.δ / 4) ^ 2 := by
  obtain ⟨h1, h2⟩ := sec_proj_close h hg hY
  refine ⟨h1, ?_⟩
  rw [← fnorm_sq]
  exact pow_le_pow_left₀ (fnorm_nonneg _) (h2.trans (by nlinarith [h.tube, h.t_pos, h.L_pos])) 2

/-- The center of the observation is the projected mean. -/
lemma sec_obsCenter (h : 𝒟.SecOK)
    (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2) {Y : TorusSite m}
    (hY : ¬𝒟.near m Pt (1 / 4) (blockSites m 𝒟.L Y)) :
    𝒟.model.obsCenter m q tag Y = 𝒟.spec.proj (𝒟.model.blockMean m q Y) := by
  unfold StepModel.obsCenter
  exact ite_eq_left (sec_proj_close h hg hY).1

/-- The block of a site away from the seeds is away from the seeds. -/
lemma sec_block_far (h : 𝒟.SecOK) {r r' : ℝ} (hr : r + 1 / 4 ≤ r') {x : TorusSite (m * 𝒟.L)}
    (hx : ¬𝒟.near m Pt r' {x}) : ¬𝒟.near m Pt r (blockSites m 𝒟.L (blockOfFine m 𝒟.L x)) := fun hn => by
  have hR := h.R_ge
  have hRp := h.R_pos
  refine hx (sec_near_site.2 ((sec_near_block.1 hn).nearC ?_ (mem_blockSites.2 rfl)))
  nlinarith [h.L_pos, mul_le_mul_of_nonneg_right hr hRp.le]

/-- Away from the seeds every fine spin is close to its output spin. -/
theorem SecGood.close (h : 𝒟.SecOK) (hg : 𝒟.SecGood m Pt V tag q) {x : TorusSite (m * 𝒟.L)}
    (hx : ¬𝒟.near m Pt (1 / 2) {x}) :
    M.chordDist (q x * (V (blockOfFine m 𝒟.L x))⁻¹) 1 ≤ (4 * (𝒟.L : ℝ) + 2 * 𝒟.W + 2) * 𝒟.t := by
  set Y := blockOfFine m 𝒟.L x with hYdef
  have hY : ¬𝒟.near m Pt (1 / 4) (blockSites m 𝒟.L Y) := sec_block_far h (by norm_num) hx
  have hnoise : (.inr (.inl Y) : Seed m 𝒟.L) ∉ Pt := fun hs => hY
    ⟨_, hs, blockCorner m 𝒟.L Y, corner_mem_blockSites Y, blockCorner m 𝒟.L Y, corner_mem_blockSites Y, by
      rw [torusL1Dist_self]; have := h.R_pos; positivity⟩
  have h1 := sec_corner_close h hg.edge hY hYdef.symm
  have h2 := sec_mean_close h hg.edge hY
  have h3 := (sec_proj_close h hg.edge hY).2
  have h4 := hg.noise Y hnoise
  unfold secGap at h4
  rw [sec_obsCenter h hg.edge hY] at h4
  have h5 : M.chordDist (q x * (V Y)⁻¹) 1 = M.chordDist (q x) (V Y) := by
    have := chordDist_mul_right M (q x) (V Y) (V Y)⁻¹
    rwa [mul_inv_cancel] at this
  have h6 : M.chordDist (q (blockCorner m 𝒟.L Y)) (𝒟.spec.proj (𝒟.model.blockMean m q Y)) ≤
      𝒟.L * 𝒟.t + 𝒟.L * 𝒟.t := by
    rw [← fnorm_rho_sub]
    have : M.ρ (q (blockCorner m 𝒟.L Y)) - M.ρ (𝒟.spec.proj (𝒟.model.blockMean m q Y)) =
        -(𝒟.model.blockMean m q Y - M.ρ (q (blockCorner m 𝒟.L Y))) + 𝒟.model.projError m q Y := by
      unfold StepModel.projError
      change _ = -(𝒟.model.blockMean m q Y - _) + (𝒟.model.blockMean m q Y -
        M.ρ (𝒟.spec.proj (𝒟.model.blockMean m q Y)))
      abel
    rw [this]
    refine (fnorm_add_le _ _).trans (add_le_add ?_ h3)
    rwa [fnorm_neg]
  have t1 := chordDist_triangle M (q x) (q (blockCorner m 𝒟.L Y)) (V Y)
  have t2 := chordDist_triangle M (q (blockCorner m 𝒟.L Y)) (𝒟.spec.proj (𝒟.model.blockMean m q Y)) (V Y)
  rw [chordDist_symm_def M (V Y)] at h4
  rw [h5]
  nlinarith [h.t_pos, h.L_pos]

/-! ### Masks -/

/-- The mask of a fine row holds if no input seed is within `R`. -/
theorem SecGood.fine_mask (h : 𝒟.SecOK)
    (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2) {f : FineRow m 𝒟.L}
    (hf : ¬∃ e, 𝒟.inSeed m Pt e ∧ SeedWithin m 𝒟.L 𝒟.R {fineTurn m 𝒟.L f.1 f.2.2} (.inl e)) :
    𝒟.model.fineMask m 𝒟.t q f := by
  have ht := h.t_pos
  by_contra hc
  unfold StepModel.fineMask printedBondMask at hc
  simp only [decide_eq_true_eq, not_forall, not_le] at hc
  obtain ⟨b, hb⟩ := hc
  have h1 := h.witness_near (min_le_left _ _) _ hb
  have h2 := torusL1Dist_le_symmBondDist (m * 𝒟.L) (f.2.2, decide (f.2.1 = 3)) b
  have hR := h.R_ge
  have hLg := h.L_ge
  have h3 : torusL1Dist (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) (fBond m 𝒟.L f.1 b).1 ≤ 𝒟.R := by
    have h4 := torusL1Dist_tri (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) (fineTurn m 𝒟.L f.1 b.1)
      (fBond m 𝒟.L f.1 b).1
    rw [torusL1Dist_fineTurn] at h4
    have h5 := fBond_dist (m := m) (L := 𝒟.L) f.1 b
    have h6 := h.R_div_le
    simp only at h2
    linarith
  have hs : ¬𝒟.inSeed m Pt (fBond m 𝒟.L f.1 b) := fun hs => hf ⟨_, hs, _, Finset.mem_singleton_self _,
    (fBond m 𝒟.L f.1 b).1, by simp [seedSites, bondEnd1], h3⟩
  have h7 := hg _ hs
  rw [fBond_chord] at h7
  have h8 : 𝒟.t ≤ 𝒟.t * Real.exp ((symmBondDist (m * 𝒟.L) (f.2.2, decide (f.2.1 = 3)) b : ℝ) / maskLen 𝒟.fam) :=
    le_mul_of_one_le_right ht.le (Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) h.len_pos.le))
  have h9 : 𝒟.model.fam = 𝒟.fam := rfl
  rw [h9] at hb
  linarith

/-- A coarse bond close to a coarse site away from the seeds is good. -/
lemma sec_coarse_short (h : 𝒟.SecOK) (hg : 𝒟.SecGood m Pt V tag q) {g : Fin 8} {Y : TorusSite m}
    (hY : ¬𝒟.near m Pt 3 (blockSites m 𝒟.L (coarseTurn m g Y))) {b : TorusBond m}
    (hd : torusL1Dist m Y b.1 ≤ 𝒟.R / (1000 * 𝒟.L) + 1) :
    torusBondChord M m V (cBond m g b) ≤ 𝒟.t' := by
  refine hg.out _ fun hs => hY ?_
  have hR := h.R_ge
  have hLp := h.L_pos
  refine ⟨_, hs, blockCorner m 𝒟.L (coarseTurn m g Y), corner_mem_blockSites _,
    blockCorner m 𝒟.L (cBond m g b).1, ?_, ?_⟩
  · simp only [seedSites, Finset.mem_union]
    exact Or.inl (corner_mem_blockSites _)
  · refine (torusL1Dist_corner_corner _ _).trans ?_
    have h4 := torusL1Dist_tri m (coarseTurn m g Y) (coarseTurn m g b.1) (cBond m g b).1
    rw [torusL1Dist_coarseTurn] at h4
    have h5 := cBond_dist (m := m) g b
    have h6 : (𝒟.L : ℝ) * torusL1Dist m (coarseTurn m g Y) (cBond m g b).1 ≤
        𝒟.L * (𝒟.R / (1000 * 𝒟.L) + 2) := mul_le_mul_of_nonneg_left (by linarith) hLp.le
    refine h6.trans ?_
    rw [mul_add, h.R_div_mul]
    linarith

/-- The mask of a coarse row holds if no seed is within `3 R`. -/
theorem SecGood.coarse_mask (h : 𝒟.SecOK) (hg : 𝒟.SecGood m Pt V tag q) {E : CoarseRow m}
    (hE : ¬𝒟.near m Pt 3 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2))) :
    𝒟.model.coarseMask m 𝒟.t' V E := by
  have ht := h.t'_pos
  by_contra hc
  unfold StepModel.coarseMask printedBondMask at hc
  simp only [decide_eq_true_eq, not_forall, not_le] at hc
  obtain ⟨b, hb⟩ := hc
  have h1 := h.witness_near (min_le_right _ _) _ hb
  have h2 := torusL1Dist_le_symmBondDist m (E.2.2, decide (E.2.1 = 3)) b
  have h3 := sec_coarse_short h hg hE (b := b) (by simp only at h2; linarith)
  rw [cBond_chord] at h3
  have h8 : 𝒟.t' ≤ 𝒟.t' * Real.exp ((symmBondDist m (E.2.2, decide (E.2.1 = 3)) b : ℝ) / maskLen 𝒟.fam) :=
    le_mul_of_one_le_right ht.le (Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) h.len_pos.le))
  have h9 : 𝒟.model.fam = 𝒟.fam := rfl
  rw [h9] at hb
  linarith

/-! ### Rows -/

/-- The chord read by `rowChord` on a direct fine row. -/
lemma sec_rowChord_fine (h : 𝒟.SecOK) (g : Fin 8) (b : Bool) (x : TorusSite (m * 𝒟.L)) :
    𝒟.model.rowChord (𝒟.model.fineStack m q (g, dirIdx b, x)) =
      torusBondChord M (m * 𝒟.L) q (fBond m 𝒟.L g (x, b)) := by
  have h1 : 𝒟.model.rowChord (𝒟.model.fineStack m q (g, ⟨(dirFin b).1, by omega⟩, x)) =
      torusBondChord M (m * 𝒟.L) (fun y => q (fineTurn m 𝒟.L g y)) (x, b) := by
    rw [𝒟.model.fineStack_direct m h.cut_one q g (dirFin b) x, 𝒟.model.rowChord_direct, torusBondChord_eq,
      axisStep_eq, chordDist_symm_def]
    cases b <;> rfl
  rw [fBond_chord, ← h1]
  cases b <;> rfl

/-- The chord read by `rowChord` on a direct output row. -/
lemma sec_rowChord_coarse (h : 𝒟.SecOK) (g : Fin 8) (b : Bool) (x : TorusSite m) :
    𝒟.model.rowChord (𝒟.model.coarseStack m V (g, dirIdx b, x)) = torusBondChord M m V (cBond m g (x, b)) := by
  have h1 : 𝒟.model.rowChord (𝒟.model.coarseStack m V (g, ⟨(dirFin b).1, by omega⟩, x)) =
      torusBondChord M m (fun y => V (coarseTurn m g y)) (x, b) := by
    rw [𝒟.model.coarseStack_direct m h.cut_L V g (dirFin b) x, 𝒟.model.rowChord_direct, torusBondChord_eq,
      axisStep_eq, chordDist_symm_def]
    cases b <;> rfl
  rw [cBond_chord, ← h1]
  cases b <;> rfl

lemma sec_dirIdx {i : Fin 4} (hi : (i : ℕ) < 2) : i = dirIdx (decide (i = 1)) := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> decide

/-- Away from the seeds the stack is neither clipped nor masked. -/
lemma sec_zeta (h : 𝒟.SecOK) (hg : 𝒟.SecGood m Pt V tag q) {E : CoarseRow m}
    (hE : ¬𝒟.near m Pt 3 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2))) :
    𝒟.model.zeta m 𝒟.t' V E = 𝒟.model.coarseStack m V E := by
  have hmask := hg.coarse_mask h hE
  obtain ⟨g, i, Y⟩ := E
  unfold StepModel.zeta
  by_cases hi : (i : ℕ) < 2
  · simp only [hi, ite_true]
    rw [ite_eq_left]
    have h1 := sec_rowChord_coarse (V := V) h g (decide (i = 1)) Y
    rw [← sec_dirIdx hi] at h1
    rw [h1]
    refine sec_coarse_short h hg hE ?_
    rw [torusL1Dist_self]
    have := h.R_pos
    have := h.L_pos
    positivity
  · simp only [hi, ite_false]
    exact ite_eq_left hmask

/-- Away from the seeds the row `F` is the square of the residual row. -/
theorem SecGood.rowF_eq (h : 𝒟.SecOK) (hg : 𝒟.SecGood m Pt V tag q) {f : FineRow m 𝒟.L}
    (hf : ¬𝒟.near m Pt 5 {fineTurn m 𝒟.L f.1 f.2.2}) :
    𝒟.model.rowF m 𝒟.d0 𝒟.t 𝒟.t' V q f = frobNormSq (𝒟.model.resF m V q f) / 2 := by
  have hR := h.R_ge
  have hRp := h.R_pos
  have hLp := h.L_pos
  have hr := SecOK.range_le (𝒟 := 𝒟)
  have hmask : 𝒟.model.fineMask m 𝒟.t q f := by
    refine SecGood.fine_mask h hg.edge ?_
    rintro ⟨e, he, y, hy, z, hz, hd⟩
    exact hf ⟨_, he, y, hy, z, hz, hd.trans (by linarith)⟩
  have hnu : 𝒟.model.nuOf m (𝒟.model.zeta m 𝒟.t' V) f = 𝒟.model.nuOf m (𝒟.model.coarseStack m V) f := by
    unfold StepModel.nuOf
    refine Finset.sum_congr rfl fun E _ => ?_
    by_cases hk : 𝒟.model.kerMf m f.2 E = 0
    · rw [hk]; simp
    · congr 1
      have h1 := 𝒟.model.kerMf_supp m SecOK.cut_iff hk
      have h2 : torusL1Dist (m * 𝒟.L) (blockCorner m 𝒟.L (coarseTurn m f.1 E.2)) (fineTurn m 𝒟.L f.1 f.2.2) ≤
          (kernelRange 𝒟.R : ℝ) + 3 * 𝒟.L := by
        have h3 := torusL1Dist_tri (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2)
          (fineTurn m 𝒟.L f.1 (blockCorner m 𝒟.L E.2)) (blockCorner m 𝒟.L (coarseTurn m f.1 E.2))
        rw [torusL1Dist_fineTurn] at h3
        rw [torusL1Dist_symm]
        linarith [torusL1Dist_turn_corner (m := m) (L := 𝒟.L) f.1 E.2]
      refine sec_zeta (E := (f.1, E)) h hg fun hn => hf ?_
      exact ((sec_near_block.1 hn).corner (ρ' := 4 * 𝒟.R) (by linarith)).step h2 (by linarith)
  have hrow : 𝒟.model.rowEnergy 𝒟.d0 𝒟.t ((f.2.1 : ℕ) < 2) (𝒟.model.fineMask m 𝒟.t q f)
      (𝒟.model.fineStack m q f) = frobNormSq (𝒟.model.fineStack m q f) / 2 := by
    obtain ⟨g, i, x⟩ := f
    unfold StepModel.rowEnergy
    by_cases hi : (i : ℕ) < 2
    · simp only [hi, ite_true]
      refine ite_eq_left ?_
      have h1 := sec_rowChord_fine (q := q) h g (decide (i = 1)) x
      rw [← sec_dirIdx hi] at h1
      rw [h1]
      refine (hg.edge _ (sec_not_seed fun hn => hf ?_)).trans (by linarith [h.t_pos])
      have h2 := fBond_dist (m := m) (L := 𝒟.L) g (x, decide (i = 1))
      rw [torusL1Dist_symm] at h2
      exact hn.step h2 (by linarith [h.L_ge])
    · simp only [hi, ite_false]
      exact ite_eq_left hmask
  unfold StepModel.rowF
  simp only
  rw [hrow, hnu]
  unfold StepModel.resF
  rw [frobNormSq_mul_rho_conjTranspose, frobNormSq_sub_t]
  ring

/-- Away from the seeds the row `B` is the square of the residual row. -/
theorem SecGood.rowB_eq (h : 𝒟.SecOK) (hg : 𝒟.SecGood m Pt V tag q) {o : ObsRow m}
    (ho : ¬𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m o.1 o.2))) :
    𝒟.model.rowB m 𝒟.t' V q tag o = frobNormSq (𝒟.model.resO m V q o) / 2 := by
  have hR := h.R_ge
  have hRp := h.R_pos
  have hLp := h.L_pos
  have hr := SecOK.range_le (𝒟 := 𝒟)
  have hw : 𝒟.model.wOf m (𝒟.model.zeta m 𝒟.t' V) o = 𝒟.model.wOf m (𝒟.model.coarseStack m V) o := by
    unfold StepModel.wOf
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [StepModel.kerMc_eq]
    by_cases hk : 𝒟.model.kerX' m E o.2 = 0
    · rw [hk]; simp
    · congr 1
      have h1 := 𝒟.model.kerX'_supp m SecOK.cut_iff hk
      have h2 : torusL1Dist (m * 𝒟.L) (blockCorner m 𝒟.L (coarseTurn m o.1 E.2))
          (blockCorner m 𝒟.L (coarseTurn m o.1 o.2)) ≤ (kernelRange 𝒟.R : ℝ) := by
        refine (torusL1Dist_corner_corner _ _).trans ?_
        rw [torusL1Dist_coarseTurn]; exact h1
      refine sec_zeta (E := (o.1, E)) h hg fun hn => ho ?_
      exact (((sec_near_block.1 hn).corner (ρ' := 4 * 𝒟.R) (by linarith)).step h2
        (ρ' := 5 * 𝒟.R) (by linarith)).nearB'
  have hc : 𝒟.model.obsCenter m q tag (coarseTurn m o.1 o.2) =
      𝒟.spec.proj (𝒟.model.blockMean m q (coarseTurn m o.1 o.2)) :=
    sec_obsCenter h hg.edge fun hn => ho (sec_near_mono (by norm_num) hn)
  unfold StepModel.rowB StepModel.resO StepModel.obsStack
  rw [frobNormSq_mul_rho_conjTranspose, hw, hc]
  rfl

end GasData

end PCMMassGap
