-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumSpin30B
public import PCMMassGap.Proofs.SectionThreeVacuumMeas30B
public import PCMMassGap.Proofs.SectionThreeVacuumLoc30B
public import PCMMassGap.Proofs.SectionThreeGasExactPos30B
import Mathlib

/-!
# Section 3, the vacuum part: means of vertices are invariant under multiplications of the spins

* `vac_exists_tube`: small angles in a block keep its mean inside the tube of the projection.
* `kerMc_dist`, `pt_dist`: the coarse rows read block means near their cell only.
* `gauss_color`: a Gaussian law with independent colors is invariant under the adjoint action.
* `letter_spin`: means of families of vertices are invariant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep}

/-! ### 1. The tube -/

/-- The square norm is convex. -/
lemma frobNormSq_mean_le {κ : Type*} {N : ℕ} (s : Finset κ) (w : κ → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (h1 : ∑ k ∈ s, w k = 1)
    (A : κ → Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (∑ k ∈ s, (w k : ℂ) • A k) ≤ ∑ k ∈ s, w k * frobNormSq (A k) := by
  set S := ∑ k ∈ s, (w k : ℂ) • A k with hS
  have h2 : 0 ≤ ∑ k ∈ s, w k * frobNormSq (A k - S) :=
    Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (frobNormSq_nonneg_oc _)
  have h3 : ∑ k ∈ s, w k * frobInner (A k) S = frobNormSq S := by
    have h4 : frobInner S S = ∑ k ∈ s, frobInner ((w k : ℂ) • A k) S := by
      conv_lhs => rw [hS]
      rw [frobInner_sum_left_oc]
    change _ = frobInner S S
    rw [h4]
    exact Finset.sum_congr rfl fun k _ => (frobInner_smul_left_oc _ _ _).symm
  have h5 : ∑ k ∈ s, w k * frobNormSq (A k - S) =
      ∑ k ∈ s, w k * frobNormSq (A k) - 2 * ∑ k ∈ s, w k * frobInner (A k) S + (∑ k ∈ s, w k) * frobNormSq S := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [frobNormSq_sub_oc, frobInner_comm_oc S (A k)]; ring
  rw [h5, h3, h1] at h2
  linarith

section Tube

variable {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- **Small angles keep the block means inside the tube.** -/
lemma vac_exists_tube {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ), 𝒮.T = T → 𝒮.spec.δ = δ →
      ∀ (m : ℕ) [NeZero m] (b : ℝ) (V : TorusConfig M m) Z (Y : TorusSite m),
        (∀ x, blockOfFine m L x = Y → ∀ a, |𝒮.angle m b V Z x a| ≤ ρ) → InTube 𝒮 m (𝒮.spin m b V Z) Y := by
  have hc : Continuous fun ξ : Fin M.dim → ℝ => frobNormSq (M.ρ (expG M T ξ) - 1) :=
    continuous_frobNormSq_vac.comp ((M.ρ_continuous.comp (continuous_expG hT)).sub continuous_const)
  have h0 : frobNormSq (M.ρ (expG M T 0) - 1) < δ ^ 2 / 2 := by
    rw [expG_zero, map_one, sub_self]
    have : frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 0 := by simp [frobNormSq, frobInner]
    rw [this]; positivity
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff_ball.mp (hc.continuousAt.eventually (gt_mem_nhds h0))
  refine ⟨ρ / 2, half_pos hρ, fun {L} _ {σ} 𝒮 hST hSδ m _ b V Z Y hY => ⟨V Y, ?_⟩⟩
  have h2 : 𝒮.blockMean m (𝒮.spin m b V Z) Y - M.ρ (V Y) = (∑ p : Fin L × Fin L, (𝒮.spec.b_wt p : ℂ) •
      (M.ρ (expG M T (𝒮.angle m b V Z (vac_pt m L Y p))) - 1)) * M.ρ (V Y) := by
    have h3 : 𝒮.blockMean m (𝒮.spin m b V Z) Y = ∑ p : Fin L × Fin L, (𝒮.spec.b_wt p : ℂ) •
        (M.ρ (expG M T (𝒮.angle m b V Z (vac_pt m L Y p))) * M.ρ (V Y)) := by
      unfold StepModel.blockMean blockMatrixMean readTorusBlock
      refine Finset.sum_congr rfl fun p _ => ?_
      change (𝒮.spec.b_wt p : ℂ) • M.ρ (𝒮.spin m b V Z (vac_pt m L Y p)) = _
      unfold StepModel.spin
      rw [map_mul, vac_blockOf_pt, hST]
    have h4 : ∑ p : Fin L × Fin L, (𝒮.spec.b_wt p : ℂ) • M.ρ (V Y) = M.ρ (V Y) := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, 𝒮.spec.hb_sum, Complex.ofReal_one, one_smul]
    refine (congrArg₂ (· - ·) h3 h4.symm).trans ?_
    beta_reduce
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, sub_mul, one_mul, smul_sub]
  have h5 : M.ρ (V Y) * (M.ρ (V Y))ᴴ = 1 := mul_rho_conjTranspose_oc M _
  have h6 := frobNormSq_two_sided (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (M.ρ (V Y))
    (∑ p : Fin L × Fin L, (𝒮.spec.b_wt p : ℂ) • (M.ρ (expG M T (𝒮.angle m b V Z (vac_pt m L Y p))) - 1)) (by simp) h5
  rw [one_mul] at h6
  rw [h2, h6, hSδ]
  refine (frobNormSq_mean_le _ _ (fun p _ => 𝒮.spec.hb_nonneg p) 𝒮.spec.hb_sum _).trans_lt ?_
  have h7 : ∑ p : Fin L × Fin L, 𝒮.spec.b_wt p * frobNormSq (M.ρ (expG M T (𝒮.angle m b V Z (vac_pt m L Y p))) - 1) ≤
      ∑ p : Fin L × Fin L, 𝒮.spec.b_wt p * (δ ^ 2 / 2) := by
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h1 _ ?_).le (𝒮.spec.hb_nonneg p)
    rw [mem_ball_zero_iff]
    exact ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => hY _ (vac_blockOf_pt Y p) a).trans_lt
      (by linarith)
  refine h7.trans_lt ?_
  rw [← Finset.sum_mul, 𝒮.spec.hb_sum, one_mul]
  have : 0 < δ ^ 2 := by positivity
  linarith

/-- The coarse part of the row matrix reads coarse sites within the cut only. -/
lemma kerMc_dist {r : ℕ} (hcut : ∀ d, 𝒮.cut d → d ≤ r) {W : TorusSite m} {e : Fin 4 × TorusSite m}
    (h : 𝒮.kerMc m W e ≠ 0) : L * torusSiteDist m W e.2 ≤ r := by
  unfold StepModel.kerMc at h
  have h1 : ∃ k : LatticeSite, 𝒮.cut (L * latDist (liftSite W) (latAdd (liftSite e.2) (latScale (m : ℤ) k))) := by
    by_contra h2
    push Not at h2
    refine h ?_
    simp only [h2, ite_false]
    exact tsum_zero
  obtain ⟨k, hk⟩ := h1
  have h3 := torusL1Dist_proj_le (n := m) (liftSite W) (latAdd (liftSite e.2) (latScale (m : ℤ) k))
  rw [projTorus_lift, proj_period, projTorus_lift] at h3
  have h4 : (torusSiteDist m W e.2 : ℝ) ≤ latDist (liftSite W) (latAdd (liftSite e.2) (latScale (m : ℤ) k)) := by
    refine le_trans (le_of_eq ?_) h3
    unfold torusSiteDist torusL1Dist; push_cast; rfl
  have h5 : (L : ℝ) * torusSiteDist m W e.2 ≤ r :=
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans (hcut _ hk)
  exact_mod_cast h5

/-- Points with the same offset in two blocks. -/
lemma pt_torMap (Y : TorusSite m) (a : LatticeSite) (p : Fin L × Fin L) :
    vac_pt m L (torMap Y a) p = vac_pt m L Y p + projTorus (m * L) (latScale (L : ℤ) a) := by
  have key : ∀ (y : ZMod m) (c : ℤ) (r : ℕ), (((y + (c : ZMod m)).val * L + r : ℕ) : ZMod (m * L)) =
      ((y.val * L + r : ℕ) : ZMod (m * L)) + (((L : ℤ) * c : ℤ) : ZMod (m * L)) := fun y c r => by
    have h1 : (((y + (c : ZMod m)).val : ℤ) : ZMod m) = ((y.val + c : ℤ) : ZMod m) := by
      push_cast
      rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id, ZMod.cast_id]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp h1
    have h2 : (((y + (c : ZMod m)).val * L + r : ℕ) : ℤ) = ((y.val * L + r : ℕ) : ℤ) + (L : ℤ) * c -
        ((m * L : ℕ) : ℤ) * k := by
      push_cast
      have : ((y + (c : ZMod m)).val : ℤ) = y.val + c - m * k := by linarith
      rw [this]; ring
    have h3 := congrArg (Int.cast : ℤ → ZMod (m * L)) h2
    push_cast at h3 ⊢
    rw [h3]
    have h4 : ((m : ZMod (m * L)) * (L : ZMod (m * L))) = 0 := by
      have := ZMod.natCast_self (m * L)
      push_cast at this; exact this
    rw [h4]; ring
  exact Prod.ext (key Y.1 a.1 p.1) (key Y.2 a.2 p.2)

lemma pt_dist (Y Y' : TorusSite m) (p : Fin L × Fin L) :
    torusSiteDist (m * L) (vac_pt m L Y p) (vac_pt m L Y' p) ≤ L * torusSiteDist m Y Y' := by
  obtain ⟨a, ha, hd⟩ := exists_torMap_eq Y Y'
  rw [← ha, pt_torMap]
  have h1 := torusSiteDist_proj_le (vac_pt m L Y p) (0, 0) (latScale (L : ℤ) a)
  have h2 : vac_pt m L Y p + projTorus (m * L) (0, 0) = vac_pt m L Y p := torMap_zero _
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ha, ← hd]
  unfold latDistNat latScale
  simp only [zero_sub, sub_zero, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  ring

/-- **The cutoffs of a vertex keep the block means that it reads inside the tube.** -/
lemma tube_of_reach {R : ℕ} (hR : ∀ d, 𝒮.cut d → d ≤ (2 * R : ℕ)) {i : StepModel.VacIdx m L}
    {Y : TorusSite m} (h : NeedTube 𝒮 m i Y) {x : TorusSite (m * L)} (hx : blockOfFine m L x = Y) :
    x ∈ reachS (L := L) m R i := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases i with ((f | o) | E | (f | o) | y | y)
  · exact absurd h not_false
  · have hY : Y = coarseTurn m o.1 o.2 := h
    refine ⟨x, ?_, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩
    rw [hx, hY]; exact (vac_blockOf_corner _).symm
  · obtain ⟨W, hW, hY⟩ := h
    obtain ⟨p, hp⟩ := vac_exists_pt x
    refine ⟨vac_pt m L (coarseTurn m E.1 E.2.2) p, ?_, ?_⟩
    · rw [vac_blockOf_pt]; exact (vac_blockOf_corner _).symm
    · rw [hp, hx, hY]
      refine (pt_dist m _ _ p).trans ?_
      have h1 := kerMc_dist 𝒮 m hR hW
      have h2 : torusSiteDist m (coarseTurn m E.1 E.2.2) (coarseTurn m E.1 W) = torusSiteDist m W E.2.2 := by
        rw [torusSiteDist_symm]; exact vac_torusSiteDist_turn (0 : ZMod m) E.1 _ _
      rw [h2]; exact h1
  · exact absurd h not_false
  · exact absurd h not_false
  · exact absurd h not_false
  · exact absurd h not_false

end Tube

/-! ### 2. The law -/

/-- **A Gaussian law with independent colors is invariant under the adjoint action.** -/
lemma gauss_color {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T) (u : M.G)
    {S : Type} [Fintype S] [DecidableEq S] (c : S → S → ℝ)
    (hS : (Matrix.of fun p p' : S × Fin M.dim => if p.2 = p'.2 then c p.1 p'.1 else 0).PosSemidef) :
    (multivariateGaussian 0 (Matrix.of fun p p' : S × Fin M.dim => if p.2 = p'.2 then c p.1 p'.1 else 0)).map
      (rotZ T u) = multivariateGaussian 0 (Matrix.of fun p p' : S × Fin M.dim =>
        if p.2 = p'.2 then c p.1 p'.1 else 0) := by
  set Sg := Matrix.of fun p p' : S × Fin M.dim => if p.2 = p'.2 then c p.1 p'.1 else 0 with hSg
  have hmeas : Measurable (rotZ (S := S) T u) := by unfold rotZ adAct; fun_prop
  have : IsProbabilityMeasure ((multivariateGaussian 0 Sg).map (rotZ T u)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun ?_
  funext t
  let s : EuclideanSpace ℝ (S × Fin M.dim) := WithLp.toLp 2 fun p => adAct T u⁻¹ (fun a => t (p.1, a)) p.2
  have hin : ∀ Z : EuclideanSpace ℝ (S × Fin M.dim), inner ℝ (rotZ T u Z) t = inner ℝ Z s := by
    intro Z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, s, rotZ, adAct]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, adCoord_inv]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have h1 : charFun ((multivariateGaussian 0 Sg).map (rotZ T u)) t = charFun (multivariateGaussian 0 Sg) s := by
    rw [charFun_apply, charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp only [hin]
  rw [h1, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS]
  have h2 : s.ofLp ⬝ᵥ Sg *ᵥ s.ofLp = t.ofLp ⬝ᵥ Sg *ᵥ t.ofLp := by
    have key : ∀ w : EuclideanSpace ℝ (S × Fin M.dim), w.ofLp ⬝ᵥ Sg *ᵥ w.ofLp =
        ∑ x, ∑ y, c x y * ∑ a, w (x, a) * w (y, a) := fun w => by
      simp only [dotProduct, Matrix.mulVec, hSg, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring
    rw [key, key]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    exact sum_adAct_mul hT u⁻¹ (fun a => t (x, a)) fun a => t (y, a)
  rw [h2]
  simp

/-! ### 3. The regime -/

/-- The law of the field has a positive semidefinite covariance in the regime. -/
theorem law_psd (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts) (d0 : ℝ) {σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∀ (m : ℕ) [NeZero m],
      (Matrix.of fun p p' : TorusSite (m * 𝒟.L) × Fin M.dim =>
        if p.2 = p'.2 then 𝒟.model.cov m p.1 p'.1 else 0).PosSemidef := by
  have hm := K.m_op_pos
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (1350 * K.C_hist / K.m_op ^ 2)
  refine VacRegime.of_frame L₀ fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  have hTe : fr.T = T := hfr.T_eq
  obtain ⟨ch⟩ := exists_lieChart (hTe ▸ hT : IsLieFrame M fr.T)
  have hK := hfr.consts
  have hop : fr.fam.m_op = K.m_op := hK.1
  have hhc : fr.fam.C_hist = K.C_hist := hK.2.2.2.2.2.1
  have hLpos : (0 : ℝ) < fr.L := Nat.cast_pos.mpr (NeZero.pos fr.L)
  have hL : 6 ≤ fr.L := le_trans (by norm_num) hfr.L_16
  have hhist : fr.fam.C_hist / (fr.fam.m_op ^ 2 * (fr.L : ℝ)) ≤ 1 / 1350 := by
    rw [hop, hhc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 1350 * K.C_hist / K.m_op ^ 2 ≤ fr.L := hL₀.trans (by exact_mod_cast hfr.L_le)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (exa_rangeMin fr.fam)
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP, eventually_le_levelRad (1000 * n₀ : ℕ)] with
    H' hnum hrad h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  intro m _
  have hr : 1000 * n₀ ≤ 𝒟.R := (by exact_mod_cast hrad : 1000 * n₀ ≤ 𝒟.R').trans hN.R'_le
  have h1 : exa_rangeMin fr.fam ≤ (kernelRange 𝒟.R : ℝ) := by
    refine hn₀.trans ?_
    have : n₀ ≤ kernelRange 𝒟.R := by unfold kernelRange; omega
    exact_mod_cast this
  have h2 := exa_colCov_psd (𝒟.gas ch) m (Pt := ∅) (GasData.exa_winCov_psd (𝒟.gas ch) m hL hhist h1 ∅)
  have h3 : (Matrix.of fun p p' : TorusSite (m * 𝒟.L) × Fin M.dim =>
      if p.2 = p'.2 then 𝒟.model.cov m p.1 p'.1 else 0) = exa_colCov (𝒟.gas ch) m ∅ := by
    refine Matrix.ext fun p p' => ?_
    change (if p.2 = p'.2 then 𝒟.model.cov m p.1 p'.1 else 0) =
      if p.2 = p'.2 then (𝒟.gas ch).winCov m ∅ p.1 p'.1 else 0
    split_ifs
    · exact GasData.model_cov (𝒟.gas ch) m p.1 p'.1
    · rfl
  rw [h3]
  exact h2

/-- In the regime a vertex with its cutoffs does not change when the spins are multiplied and the field is turned. -/
theorem cutV_two (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts) (d0 : ℝ) {σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => 𝒟.T = T ∧
      ∀ (m : ℕ) [NeZero m] (u v : M.G) (V : TorusConfig M m) (i : StepModel.VacIdx m 𝒟.L) Z,
        𝒟.cutV m (fun x => u * V x * v) i (rotZ 𝒟.T u Z) = 𝒟.cutV m V i Z := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  have hTe : fr.T = T := hfr.T_eq
  have hTf : IsLieFrame M fr.T := hTe ▸ hT
  obtain ⟨ρ, hρ, htube⟩ := vac_exists_tube hTf fr.spec.hδ_pos
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP, eventually_cut_small (blockGamma M fr.L) P hρ] with
    H' hnum hsmall h b lists lists' al ka hD
  have hN := hnum h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka
  refine ⟨hTe, fun m _ u v V i Z => ?_⟩
  have hR := hN.one_le_R'.trans hN.R'_le
  have hRt : 0 < 𝒟.R * 𝒟.t := mul_pos (by exact_mod_cast hR) hN.t_pos
  have hcut : ∀ d, 𝒟.model.cut d → d ≤ (2 * 𝒟.R : ℕ) := fun d hd => by
    have h1 : d ≤ (kernelRange 𝒟.R : ℝ) := hd
    refine h1.trans ?_
    have h2 : kernelRange 𝒟.R ≤ 2 * 𝒟.R := (Nat.div_le_self _ _).trans (by omega)
    exact_mod_cast h2
  refine cutVertex_two 𝒟.model m u v V hTf 𝒟.b Z hRt (fun q => ?_) i fun hang Y hY => ?_
  · exact (listsAt_exact hTf hD.inv hR b (Extract.goodMask_const (M := M) 𝒟.R)).2.2.1 u v q
  · exact htube 𝒟.model rfl rfl m 𝒟.b V Z Y fun x hx a =>
      (hang x (tube_of_reach 𝒟.model m hcut hY hx) a).trans hsmall

/-- **Means of families of vertices do not change when the spins are multiplied.** The Gaussian law is invariant under
the adjoint action. -/
theorem letter_spin (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      ∀ (m : ℕ) [NeZero m] (u v : M.G) (V : TorusConfig M m) (lam : StepModel.VacIdx m 𝒟.L → ℝ)
        (A : Finset (StepModel.VacIdx m 𝒟.L)),
        famMean (𝒟.model.law m) (𝒟.cutV m fun x => u * V x * v) lam A = famMean (𝒟.model.law m) (𝒟.cutV m V) lam A := by
  refine ((letter_meas M hM T hT K d0 hσ).and ((law_psd M hM T hT K d0).and (cutV_two M hM T hT K d0))).mono ?_
  rintro 𝒟 ε - ⟨hmeas, hpsd, hTe, htwo⟩ m _ u v V lam A
  have hTf : IsLieFrame M 𝒟.T := by rw [hTe]; exact hT
  have h1 : (𝒟.model.law m).map (rotZ 𝒟.T u) = 𝒟.model.law m := gauss_color hTf u (𝒟.model.cov m) (hpsd m)
  have hF : Measurable fun Z => ∏ i ∈ A, (Real.exp (-(lam i * 𝒟.cutV m (fun x => u * V x * v) i Z)) - 1) :=
    Finset.measurable_prod _ fun i _ => ((((hmeas m i).comp measurable_prodMk_left).const_mul _).neg.exp).sub_const _
  have hrot : Measurable (rotZ (S := TorusSite (m * 𝒟.L)) 𝒟.T u) := by unfold rotZ adAct; fun_prop
  unfold famMean
  conv_lhs => rw [← h1]
  rw [integral_map hrot.aemeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun Z => Finset.prod_congr rfl fun i _ => by rw [htwo])

end PCMMassGap
