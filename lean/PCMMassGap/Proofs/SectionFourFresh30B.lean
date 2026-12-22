-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourBase30B
public import PCMMassGap.Proofs.SectionFourFreshNorm30B
public import PCMMassGap.Proofs.SectionFourFreshCompare30B
public import PCMMassGap.Proofs.SectionFourFreshLayer30B
import Mathlib

/-!
# Section 4: the fresh quadratic list

Norm and history bounds for `S2_fresh_coeff`, and the comparison of its evaluation on the torus with the
exact quadratic term `stepSchurFreshQuad` of one integration step (`v1.tex` lines 1488-1520).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- The fresh quadratic list has finite weighted norm at a quarter of the operator rate. -/
theorem S2_fresh_summable (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    Summable (fun uu : LatticeSite × LatticeSite =>
      |S2_fresh_coeff M T fam h uu| * quadPacketWeight (fam.m_op / 4) uu) := by
  obtain ⟨A, B, hAB⟩ := S2_fresh_good hL fam M T
  have hμ := fam.hm_op
  exact ((hAB.1 h).of_le (fun uu => (quadPacketWeight_pos _ uu).le)
    (quadWtExpConst_nonneg (half_pos hμ)) fun uu =>
      (mul_le_mul_of_nonneg_left (quadPacketWeight_le_freshWt2 hμ uu) (abs_nonneg _)).trans_eq
        (by ring)).1

/-- The fresh quadratic list as an element of the weighted coefficient space. -/
noncomputable def S2_fresh (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    FullQuadCoeffSpace (fam.m_op / 4) :=
  ⟨S2_fresh_coeff M T fam h, S2_fresh_summable M T hL fam h⟩

/-- Bound on the fresh quadratic list, uniform in the history. -/
theorem S2_fresh_norm_le_uniform (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℕ, weightedL1Norm (S2_fresh M T hL fam h) ≤ B := by
  obtain ⟨A, B, hAB⟩ := S2_fresh_good hL fam M T
  have hμ := fam.hm_op
  have hQ := quadWtExpConst_nonneg (half_pos hμ)
  exact ⟨quadWtExpConst (fam.m_op / 2) * A,
    mul_nonneg hQ ((hAB.1 0).nonneg fun uu => (freshWt2_pos _ uu).le), fun h =>
    ((hAB.1 h).of_le (g := S2_fresh_coeff M T fam h) (fun uu => (quadPacketWeight_pos _ uu).le) hQ
      fun uu => (mul_le_mul_of_nonneg_left (quadPacketWeight_le_freshWt2 hμ uu)
        (abs_nonneg _)).trans_eq (by ring)).2⟩

/-- History differences of the fresh quadratic list decay like `L^(-h)`. -/
theorem S2_fresh_history_le (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h hbar : ℕ, h ≤ hbar →
      weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 4) rs).le)
        (S2_fresh M T hL fam hbar) (S2_fresh M T hL fam h)) ≤ B * (L : ℝ) ^ (-(h : ℤ)) := by
  obtain ⟨A, B, hAB⟩ := S2_fresh_good hL fam M T
  have hμ := fam.hm_op
  have hQ := quadWtExpConst_nonneg (half_pos hμ)
  have hB : 0 ≤ B := by
    have h0 := (hAB.2 0 0 le_rfl).nonneg fun uu => (freshWt2_pos _ uu).le
    simpa [histScale] using h0
  refine ⟨quadWtExpConst (fam.m_op / 2) * B, mul_nonneg hQ hB, fun h hbar hh => ?_⟩
  have h1 := ((hAB.2 h hbar hh).of_le (fun uu => (quadPacketWeight_pos (fam.m_op / 4) uu).le) hQ fun uu =>
    (mul_le_mul_of_nonneg_left (quadPacketWeight_le_freshWt2 hμ uu) (abs_nonneg _)).trans_eq
      (by ring)).2
  exact h1.trans_eq (by unfold histScale; ring)

/-- In expectation, the quadratic term of one integration step equals the raw torus evaluation of the
fresh list in every color, up to an error exponentially small in the coarse period. -/
theorem stepSchurFreshQuad_expect_cmp (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op / 4)
    (m : ℕ) [NeZero m] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) {D : ℕ}
      (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin s),
      let Q := multiLayerFullMatrix spec m s eIdx
      let m_c := torusDim m L r.castSucc.val
      let h := s - 1 - r.val
      let f : (Fin D → ℝ) → TorusSite m_c → Fin M.dim → ℝ :=
        fun z Y a => extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc Y
      let V : (Fin D → ℝ) → TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun z Y => ∑ a : Fin M.dim, (f z Y a : ℂ) • T a
      |(∫ z, stepSchurFreshQuad M T fam m s r (V z) ∂(centeredGaussProb Q)) -
        ∑ a : Fin M.dim, ∫ z, evalTorusQuadRaw m_c (S2_fresh M T hL fam h) (fun Y => f z Y a)
          ∂(centeredGaussProb Q)| ≤
        C * (m_c : ℝ) ^ 2 * ((max 2 fam.C0) ^ 2) ^ (r.val + 1) * Real.exp (-lam * (m_c : ℝ)) := by
  let C_base : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam
  have hCb : 0 ≤ C_base := add_nonneg (by positivity) (covEnvConst_nonneg fam)
  let J : ℝ := lieCasimirSqNorm T
  let W : ℝ := lieAnticommSqSum T
  have hCc : 0 ≤ freshCmpConst fam J W lam := freshCmpConst_nonneg fam J W lam
  refine ⟨freshCmpConst fam J W lam * C_base, mul_nonneg hCc hCb, fun s D eIdx r => ?_⟩
  intro Q m_c h f V
  have hR1 : (1 : ℝ) ≤ (max 2 fam.C0) ^ 2 := by nlinarith [le_max_left 2 fam.C0]
  rcases Nat.eq_zero_or_pos M.dim with hd | hd
  · -- without colors both sides vanish
    have hem : IsEmpty (Fin M.dim) := by rw [hd]; infer_instance
    have h1 := (hasE_stepSchurFreshQuad_sff M T fam m s r (μ := centeredGaussProb Q) f
      (fun _ => (0 : ℝ)) fun _ _ a => isEmptyElim a).2
    have h2 : torusFreshQuadForm fam h m_c J W (fun _ => (0 : ℝ)) = 0 := by
      simp [torusFreshQuadForm, torD, torAvg, torY]
    have h3 : (∫ z, stepSchurFreshQuad M T fam m s r (V z) ∂(centeredGaussProb Q)) = 0 := h1.trans h2
    rw [h3, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, abs_zero]
    positivity
  obtain ⟨F, hF⟩ := multiLayer_gram_sff spec m s eIdx r.castSucc ⟨0, hd⟩
  have hcov : ∀ y z (a b : Fin M.dim), HasE (centeredGaussProb Q) (fun ω => f ω y a * f ω z b)
      (if a = b then inner ℝ (F y) (F z) else 0) := hF
  let v : ℝ := C_base * ((max 2 fam.C0) ^ 2) ^ r.val
  have hv : 0 ≤ v := mul_nonneg hCb (by positivity)
  have hFv : ∀ y, ‖F y‖ ^ 2 ≤ v := fun y => by
    have h1 := (hcov y y ⟨0, hd⟩ ⟨0, hd⟩).2
    simp only [ite_true] at h1
    have h2 := multilayer_layer_cov_bound M hL fam hL_hist spec hbwt m s eIdx r.castSucc y y ⟨0, hd⟩ ⟨0, hd⟩
    rw [← real_inner_self_eq_norm_sq, ← h1]
    exact (le_abs_self _).trans h2
  have hFs : ∀ y, ‖F y‖ ≤ Real.sqrt v := fun y => Real.le_sqrt_of_sq_le (hFv y)
  -- the exact term
  have hE1 : (∫ z, stepSchurFreshQuad M T fam m s r (V z) ∂(centeredGaussProb Q)) =
      torusFreshQuadForm fam h m_c J W F := (hasE_stepSchurFreshQuad_sff M T fam m s r f F hcov).2
  -- the raw evaluation, in every color
  let core : ℝ → ℝ → TorusSite m_c → ℝ := fun c₁ c₂ O =>
    freshCore (blockAnchorSites L (0, 0)) c₁ c₂
      (blockAvgKernel smoothL5Profile1D L (0, 0)) (bulkA fam h) (fun i => fam.P h i (0, 0))
      (bulkT fam h) (bulkU fam h) (bulkX fam h m_c F O)
      (fun o => torD fam h m_c F (blkSite L m_c O o))
      (fun o => inner ℝ (torY fam h m_c F (blkSite L m_c O o) - torAvg fam h m_c F O)
        (torY fam h m_c F (blkSite L m_c O o) - torAvg fam h m_c F O))
      (fun o => inner ℝ (F O - torAvg fam h m_c F O)
        (torY fam h m_c F (blkSite L m_c O o) - torAvg fam h m_c F O))
      (inner ℝ (F O - torAvg fam h m_c F O) (F O - torAvg fam h m_c F O))
  have hE2 : ∀ a : Fin M.dim, (∫ z, evalTorusQuadRaw m_c (S2_fresh M T hL fam h) (fun Y => f z Y a)
      ∂(centeredGaussProb Q)) =
      ∑ O : TorusSite m_c, core (J / (4 * (M.dim : ℝ))) (W / (16 * (M.dim : ℝ))) O := fun a => by
    have h1 := (evalTorusQuadRaw_layer_expect M hL fam hL_hist spec hbwt m s eIdx r.castSucc a
      (σ := fam.m_op / 4) (by linarith [fam.hm_op]) (S2_fresh M T hL fam h)).2.2
    refine h1.trans (Finset.sum_congr rfl fun O _ => ?_)
    refine Eq.trans (tsum_congr fun uu => ?_) (qrep_S2_fresh_sff fam h m_c hL M T hFs O).tsum_eq
    have h2 : ∀ x y : TorusSite m_c, HasE (centeredGaussProb Q) (fun ω => f ω x a * f ω y a)
        (inner ℝ (F x) (F y)) := fun x y => by simpa using hcov x y a a
    have h3 : HasE (centeredGaussProb Q) (fun ω => (f ω (O + projTorus m_c uu.1) a - f ω O a) *
        (f ω (O + projTorus m_c uu.2) a - f ω O a))
        (inner ℝ (F (O + projTorus m_c uu.1) - F O) (F (O + projTorus m_c uu.2) - F O)) :=
      (((h2 (O + projTorus m_c uu.1) (O + projTorus m_c uu.2)).sub
        (h2 (O + projTorus m_c uu.1) O)).sub ((h2 O (O + projTorus m_c uu.2)).sub (h2 O O))).congr
        (fun ω => by ring) (by rw [inner_sub_left, inner_sub_right, inner_sub_right])
    exact congrArg (fun q => S2_fresh_coeff M T fam h uu * q) h3.2
  have hdR : (M.dim : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hE3 : ∑ a : Fin M.dim, (∫ z, evalTorusQuadRaw m_c (S2_fresh M T hL fam h) (fun Y => f z Y a)
      ∂(centeredGaussProb Q)) = ∑ O : TorusSite m_c, core (J / 4) (W / 16) O := by
    rw [Finset.sum_congr rfl fun a _ => hE2 a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun O _ => ?_
    dsimp only [core, freshCore]
    have e1 : J / (4 * (M.dim : ℝ)) = (J / 4) / (M.dim : ℝ) := by rw [div_div]
    have e2 : W / (16 * (M.dim : ℝ)) = (W / 16) / (M.dim : ℝ) := by rw [div_div]
    rw [e1, e2, mul_sub, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hdR, mul_div_cancel₀ _ hdR]
  rw [hE1, hE3]
  have hcmp := torusFreshQuad_cmp_sff hL fam h m_c hlam_pos hlam_C
    (hlam_op.trans (by linarith [fam.hm_op])) J W F hv hFv
  refine hcmp.trans ?_
  have hpow : ((max 2 fam.C0) ^ 2) ^ r.val ≤ ((max 2 fam.C0) ^ 2) ^ (r.val + 1) :=
    pow_le_pow_right₀ hR1 (Nat.le_succ _)
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc freshCmpConst fam J W lam * (m_c : ℝ) ^ 2 * v =
        freshCmpConst fam J W lam * C_base * (m_c : ℝ) ^ 2 * ((max 2 fam.C0) ^ 2) ^ r.val := by
        dsimp only [v]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end PCMMassGap
