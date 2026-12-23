-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourFresh30B
public import PCMMassGap.Proofs.SectionFourScalar30B
public import PCMMassGap.Proofs.SectionFourKinetic30B
public import PCMMassGap.Proofs.SectionFourGrowth30B
public import PCMMassGap.Proofs.SectionFourQuad30B
import Mathlib

/-!
# Section 4: the doubled comparison

Assembles the layers of the pinned torus into the comparison
`4 A(m L^s) - A(2 m L^s) = (3 d / 2) ∑_{h < s} α_h + O(1)` (`v1.tex` lines 1465-1535), where `α_h` is the
affine coefficient of the quadratic source of step `h`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- Quadratic source of step `h`: the fresh list plus the contraction of the incoming quartic list. -/
noncomputable def sectionFourSource (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    FullQuadCoeffSpace (fam.m_op / 2 / 2) :=
  weightedL1Add (fun rs => (quadPacketWeight_pos (fam.m_op / 2 / 2) rs).le)
    ((S2_fresh M T hL fam h).relax (by linarith [fam.hm_op]))
    ((quarticToQuadContr M T hL fam h (V4_bulk hL fam h)).relax (by linarith [fam.hm_op]))

/-- The coefficient `α_h` of Proposition 3.1: the affine Hessian of the quadratic source of step `h`. -/
noncomputable def sectionFourAlpha (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) : ℝ :=
  fullQuadRawAffineCoeff (sectionFourSource M T hL fam h)

/-- The operator family of Section 4 with its rate lowered to half: same kernels, larger room. -/
noncomputable abbrev halfRateFamily {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) :
    ScalarBlockOperatorFamily smoothL5Profile1D L :=
  fam.withRate (fam.m_op / 2) (half_pos fam.hm_op) (half_le_self fam.hm_op.le)

/-- The full kinetic compensator list of history `h`. -/
noncomputable def sectionFourKin {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    FullQuadCoeffSpace (fam.m_op / 2 / 2) :=
  (kineticCompList_limit_in_FullQuadCoeffSpace (halfRateFamily fam) h).choose

/-- The quadratic list before compensation: the substituted old list plus the source. -/
noncomputable def sectionFourRaw (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (c : FullQuadCoeffSpace (fam.m_op / 2 / 2)) : FullQuadCoeffSpace (fam.m_op / 2 / 2) :=
  weightedL1Add (fun rs => (quadPacketWeight_pos (fam.m_op / 2 / 2) rs).le)
    (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => c)) (sectionFourSource M T hL fam h)

/-- The compensated quadratic list of history `h`: start at zero, substitute, add the source, and add the
affine coefficient times the kinetic compensator of the next history. -/
noncomputable def sectionFourQuad (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) :
    ℕ → FullQuadCoeffSpace (fam.m_op / 2 / 2) :=
  Nat.rec weightedL1Zero (fun h Qh =>
    weightedL1Add (fun rs => (quadPacketWeight_pos (fam.m_op / 2 / 2) rs).le)
      (sectionFourRaw M T hL fam h Qh)
      (weightedL1Smul (fullQuadRawAffineCoeff (sectionFourRaw M T hL fam h Qh)) (sectionFourKin fam (h + 1))))

/-- The history constant is small at the full rate too. -/
lemma SectionFourRates.hist_small_full {L : ℕ} [NeZero L]
    {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} (hrates : SectionFourRates fam) :
    fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 := by
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hm := fam.hm_op
  refine (div_le_div_of_nonneg_left fam.hC_hist (by positivity) ?_).trans hrates.hist_small
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg fam.m_op]) hLp.le

/-- The sources of Section 4 are bounded, and they converge like `2^(-h)`. -/
theorem sectionFourSource_bounds (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hrates : SectionFourRates fam) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ h : ℕ, weightedL1Norm (sectionFourSource M T hL fam h) ≤ B) ∧
      ∀ h hbar : ℕ, h ≤ hbar →
        weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2 / 2) rs).le)
          (sectionFourSource M T hL fam hbar) (sectionFourSource M T hL fam h)) ≤ B * (1 / 2 : ℝ) ^ h := by
  obtain ⟨B₁, hB₁, hn₁⟩ := S2_fresh_norm_le_uniform M T hL fam
  obtain ⟨B₂, hB₂, hd₁⟩ := S2_fresh_history_le M T hL fam
  obtain ⟨hn₂, hd₂⟩ := quarticToQuadContr_V4_bulk_norm_and_hist_le M T hL fam hrates.quartic_step
  set B₃ : ℝ := 2 * S4FreshNormConst fam * quarticContrNormConst M T fam
  set B₄ : ℝ := quarticContrNormConst M T fam * V4BulkHistConst fam +
    2 * S4FreshNormConst fam * quarticContrHistConst M T fam
  have hB₃ : 0 ≤ B₃ :=
    (weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le) _).trans (hn₂ 0)
  have hB₄ : 0 ≤ B₄ := by
    have h := (weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le) _).trans
      (hd₂ 0 0 le_rfl)
    simpa using h
  refine ⟨B₁ + B₂ + B₃ + B₄, by positivity, fun h => ?_, fun h hbar hh => ?_⟩
  · refine (weightedL1Norm_add_le _ _ _).trans ?_
    have h1 := (FullQuadCoeffSpace.relax_norm_le (by linarith [fam.hm_op] : fam.m_op / 2 / 2 ≤ fam.m_op / 4)
      (S2_fresh M T hL fam h)).trans (hn₁ h)
    have h2 := (FullQuadCoeffSpace.relax_norm_le (by linarith [fam.hm_op] : fam.m_op / 2 / 2 ≤ fam.m_op / 2)
      (quarticToQuadContr M T hL fam h (V4_bulk hL fam h))).trans (hn₂ h)
    linarith
  · have heq : weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2 / 2) rs).le)
          (sectionFourSource M T hL fam hbar) (sectionFourSource M T hL fam h) =
        weightedL1Add (fun rs => (quadPacketWeight_pos (fam.m_op / 2 / 2) rs).le)
          (FullQuadCoeffSpace.relax (by linarith [fam.hm_op])
            (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 4) rs).le)
              (S2_fresh M T hL fam hbar) (S2_fresh M T hL fam h)))
          (FullQuadCoeffSpace.relax (by linarith [fam.hm_op])
            (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
              (quarticToQuadContr M T hL fam hbar (V4_bulk hL fam hbar))
              (quarticToQuadContr M T hL fam h (V4_bulk hL fam h)))) := by
      refine WeightedL1.ext (funext fun rs => ?_)
      change ((S2_fresh M T hL fam hbar).coeff rs +
          (quarticToQuadContr M T hL fam hbar (V4_bulk hL fam hbar)).coeff rs) +
          -((S2_fresh M T hL fam h).coeff rs + (quarticToQuadContr M T hL fam h (V4_bulk hL fam h)).coeff rs) =
        ((S2_fresh M T hL fam hbar).coeff rs + -(S2_fresh M T hL fam h).coeff rs) +
          ((quarticToQuadContr M T hL fam hbar (V4_bulk hL fam hbar)).coeff rs +
            -(quarticToQuadContr M T hL fam h (V4_bulk hL fam h)).coeff rs)
      ring
    rw [heq]
    refine (weightedL1Norm_add_le _ _ _).trans ?_
    have h1 := (FullQuadCoeffSpace.relax_norm_le (by linarith [fam.hm_op] : fam.m_op / 2 / 2 ≤ fam.m_op / 4) _).trans
      (hd₁ h hbar hh)
    have h2 := (FullQuadCoeffSpace.relax_norm_le (by linarith [fam.hm_op] : fam.m_op / 2 / 2 ≤ fam.m_op / 2) _).trans
      (hd₂ h hbar hh)
    have hpow : (L : ℝ) ^ (-(h : ℤ)) ≤ (1 / 2 : ℝ) ^ h := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
      refine pow_le_pow_left₀ (by positivity) ?_ h
      rw [one_div]
      exact inv_anti₀ (by norm_num) hL2
    have h3 := mul_le_mul_of_nonneg_left hpow hB₂
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ h := by positivity
    nlinarith [mul_nonneg hB₁ hp, mul_nonneg hB₃ hp]

/-- The quadratic recursion of Section 4: the affine coefficient of the list before compensation is `α_h`,
the compensated lists are uniformly bounded, and `α_h` converges exponentially. -/
theorem sectionFour_recursion (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hrates : SectionFourRates fam) :
    (∀ h : ℕ, fullQuadRawAffineCoeff (sectionFourRaw M T hL fam h (sectionFourQuad M T hL fam h)) =
      sectionFourAlpha M T hL fam h) ∧
    (∃ U : ℝ, 0 ≤ U ∧ ∀ h : ℕ, weightedL1Norm (sectionFourQuad M T hL fam h) ≤ U) ∧
    (∃ α_lim B : ℝ, 0 ≤ B ∧ ∀ h : ℕ, |sectionFourAlpha M T hL fam h - α_lim| ≤ B * (1 / 2 : ℝ) ^ h) := by
  obtain ⟨B, hB, hn, hd⟩ := sectionFourSource_bounds M T hL fam hrates
  have hrec := order2_canonical_recursion hL (halfRateFamily fam)
    (fun h O c₁ c₂ A hA hc => (hrates.quadratic_step h O c₁ c₂ A hA hc).2.2)
    (fun h O c => hrates.affine_trace_zero h O c)
    (sectionFourKin fam)
    (fun h => (kineticCompList_limit_in_FullQuadCoeffSpace (halfRateFamily fam) h).choose_spec.1)
    (fun h R => (kineticCompList_limit_in_FullQuadCoeffSpace (halfRateFamily fam) h).choose_spec.2 R)
    (sectionFourSource M T hL fam) hB hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hn hd
  obtain ⟨hα, -, hU, α_lim, hlim⟩ := hrec
  have hw3 : 0 < pathWeight (fam.m_op / 2 / 2) 3 := by unfold pathWeight; positivity
  refine ⟨fun h => hα h, ⟨_, ?_, fun h => hU h⟩, α_lim, (pathWeight (fam.m_op / 2 / 2) 3)⁻¹ * B,
    mul_nonneg (inv_nonneg.mpr hw3.le) hB, fun h => ?_⟩
  · exact (weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos (fam.m_op / 2 / 2) rs).le) _).trans (hU 0)
  · have h1 := hlim h
    rw [hα h] at h1
    exact h1

/-- The coefficients `α_h` are bounded and converge exponentially. -/
theorem sectionFourAlpha_converges (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hrates : SectionFourRates fam) :
    ∃ α_lim B : ℝ, 0 ≤ B ∧ ∀ h : ℕ,
      |sectionFourAlpha M T hL fam h| ≤ B ∧
      |sectionFourAlpha M T hL fam h - α_lim| ≤ B * (1 / 2 : ℝ) ^ h := by
  obtain ⟨-, -, α_lim, B, hB, h⟩ := sectionFour_recursion M T hL fam hrates
  refine ⟨α_lim, |α_lim| + B, by positivity, fun n => ⟨?_, (h n).trans ?_⟩⟩
  · have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 := (h n).trans (mul_le_of_le_one_right hB hp)
    have h2 := abs_add_le (sectionFourAlpha M T hL fam n - α_lim) α_lim
    rw [sub_add_cancel] at h2
    linarith
  · exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg α_lim]) (by positivity)

/-- A compensated quadratic list on the last layer has expectation bounded uniformly in the depth. -/
theorem evalTorusQuadComp_top_expect_bound (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) {D : ℕ}
      (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (a : Fin M.dim)
      (c : FullQuadCoeffSpace (fam.m_op / 2)),
      let Q := multiLayerFullMatrix spec m s eIdx
      let f : (Fin D → ℝ) → TorusSite m → ℝ := fun z y => extendPinnedScalar (fun p => z (eIdx (p, a))) 0 y
      Integrable (fun z => evalTorusQuadComp m c (f z)) (centeredGaussProb Q) ∧
      |∫ z, evalTorusQuadComp m c (f z) ∂(centeredGaussProb Q)| ≤ C * weightedL1Norm c := by
  have hσ : 0 ≤ fam.m_op / 2 := (half_pos fam.hm_op).le
  have hH : 0 ≤ covEnvConst fam := covEnvConst_nonneg fam
  have hw3 : 0 < pathWeight (fam.m_op / 2) 3 := by unfold pathWeight; positivity
  set K : ℝ := 4 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹) * (m : ℝ) ^ 4 with hK
  set Cb : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam with hCb
  have hK_nn : 0 ≤ K := by positivity
  have hCb_nn : 0 ≤ Cb := by positivity
  refine ⟨K * ((m : ℝ) ^ 2 * Cb), by positivity, ?_⟩
  intro s D eIdx a c Q f
  obtain ⟨c_min, hc, hlo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hherm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hcov := multilayer_layer_cov_bound M hL fam hL_hist spec hbwt m s eIdx
  have hN : 0 ≤ weightedL1Norm c :=
    weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le) c
  have hfg : ∀ x : TorusSite m, PolyGrowth 1 (fun z : Fin D → ℝ => f z x) := fun x => by
    dsimp only [f]; unfold extendPinnedScalar
    split_ifs with h
    · exact PolyGrowth.const 1 0
    · exact PolyGrowth.coord _
  have hsq : ∀ x : TorusSite m, Integrable (fun z => f z x ^ 2) (centeredGaussProb Q) := fun x => by
    refine PolyGrowth.integrable hherm hc hlo ?_
    simpa only [pow_two] using ((hfg x).mul (hfg x)).mono (by norm_num : 1 + 1 ≤ 4)
  have hdom : Integrable (fun z => K * (∑ o : TorusSite m, f z o ^ 2) * weightedL1Norm c)
      (centeredGaussProb Q) :=
    ((integrable_finsetSum _ fun x _ => hsq x).const_mul K).mul_const _
  have hpt : ∀ z, ‖evalTorusQuadComp m c (f z)‖ ≤ K * (∑ o : TorusSite m, f z o ^ 2) * weightedL1Norm c :=
    fun z => evalTorusQuadComp_abs_le_sfq hσ m c (f z)
  refine ⟨hdom.mono' (evalTorusQuadComp_aestronglyMeasurable_sfq hσ m c f fun x => (hfg x).1.measurable)
    (Filter.Eventually.of_forall hpt), ?_⟩
  have hvar : ∀ x : TorusSite m, ∫ z, f z x ^ 2 ∂(centeredGaussProb Q) ≤ Cb := fun x => by
    have h := (le_abs_self _).trans (hcov 0 x x a a)
    simp only [Fin.val_zero, pow_zero, mul_one] at h
    simpa only [pow_two] using h
  have hcard : (Fintype.card (TorusSite m) : ℝ) = (m : ℝ) ^ 2 := by
    simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_mul_const, integral_const_mul, integral_finsetSum _ fun x _ => hsq x]
  have hs : ∑ x : TorusSite m, ∫ z, f z x ^ 2 ∂(centeredGaussProb Q) ≤ (m : ℝ) ^ 2 * Cb := by
    refine (Finset.sum_le_sum fun x _ => hvar x).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK_nn) hN

lemma frobNormSq_nonneg_sfc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]

/-- Expected value, on one layer, of the lifted quartic list and of the compensated quadratic list of
history `h`, the latter summed over the colors. -/
noncomputable def layerPotential (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin (s + 1)) (h : ℕ) : ℝ :=
  (∫ z, evalTorusQuart (torusDim m L r.val) (liftColorQuart T (V4_bulk hL fam h))
      (fun x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r x)
        ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx))) +
    ∑ a : Fin M.dim, ∫ z, evalTorusQuadComp (torusDim m L r.val) (sectionFourQuad M T hL fam h)
      (fun x => extendPinnedScalar (fun p => z (eIdx (p, a))) r x)
        ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx))

/-- Expected kinetic energy of one color on one layer, with the precision of history `h`. -/
noncomputable def layerKinetic (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin (s + 1)) (h : ℕ) (a : Fin M.dim) : ℝ :=
  ∫ z, (∑ x : TorusSite (torusDim m L r.val), ∑ y : TorusSite (torusDim m L r.val),
      extendPinnedScalar (fun p => z (eIdx (p, a))) r x * torusK fam h (torusDim m L r.val) x y *
        extendPinnedScalar (fun p => z (eIdx (p, a))) r y)
    ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx))

/-- The raw list of history `h` splits into the substituted list, the fresh list and the contraction. -/
lemma sectionFourRaw_eval (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (c : FullQuadCoeffSpace (fam.m_op / 2 / 2)) (n : ℕ) [NeZero n] (v : TorusSite n → ℝ) :
    evalTorusQuadRaw n (sectionFourRaw M T hL fam h c) v =
      evalTorusQuadRaw n (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => c)) v +
        (evalTorusQuadRaw n (S2_fresh M T hL fam h) v +
          evalTorusQuadRaw n (quarticToQuadContr M T hL fam h (V4_bulk hL fam h)) v) := by
  have hm := fam.hm_op
  rw [evalTorusQuadRaw_add_sfq (by linarith) (by linarith) n (sectionFourRaw M T hL fam h c)
    (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => c)) (sectionFourSource M T hL fam h) (fun _ => rfl) v,
    evalTorusQuadRaw_add_sfq (by linarith) (by linarith) n (sectionFourSource M T hL fam h)
      (S2_fresh M T hL fam h) (quarticToQuadContr M T hL fam h (V4_bulk hL fam h)) (fun _ => rfl) v]

lemma integral_add_three_sfc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ ω, (f ω + (g ω + h ω)) ∂μ = (∫ ω, f ω ∂μ) + ((∫ ω, g ω ∂μ) + ∫ ω, h ω ∂μ) := by
  have hgh : Integrable (fun ω => g ω + h ω) μ := hg.add hh
  rw [integral_add hf hgh, integral_add hg hh]

/-- One integration step in the quadratic terms, in one color: the compensated list on the fine layer plus
the raw source on the coarse layer is the next compensated list plus half `α_h` times the kinetic energy. -/
theorem layer_step_quad (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hrates : SectionFourRates fam) (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin (s + 1)) (h : ℕ) (a : Fin M.dim) :
    let μ := centeredGaussProb (multiLayerFullMatrix spec m s eIdx)
    let n := torusDim m L r.val
    let f : (Fin D → ℝ) → TorusSite n → ℝ := fun z x => extendPinnedScalar (fun p => z (eIdx (p, a))) r x
    (∫ z, evalTorusQuadComp n (sectionFourQuad M T hL fam (h + 1)) (f z) ∂μ) =
      ((∫ z, evalTorusQuadRaw n
          (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => sectionFourQuad M T hL fam h)) (f z) ∂μ) +
        ((∫ z, evalTorusQuadRaw n (S2_fresh M T hL fam h) (f z) ∂μ) +
          ∫ z, evalTorusQuadRaw n (quarticToQuadContr M T hL fam h (V4_bulk hL fam h)) (f z) ∂μ)) -
      (sectionFourAlpha M T hL fam h / 2) * layerKinetic M fam spec m s eIdx r (h + 1) a := by
  intro μ n f
  have hm := fam.hm_op
  have hhist := hrates.hist_small_full
  have hkin := evalTorusQuadComp_add_c_kin_expect_eq M hL (halfRateFamily fam) spec hbwt m s eIdx r a (h + 1)
    (sectionFourRaw M T hL fam h (sectionFourQuad M T hL fam h)) (sectionFourKin fam (h + 1))
    (fun R => (kineticCompList_limit_in_FullQuadCoeffSpace (halfRateFamily fam) (h + 1)).choose_spec.2 R)
  have hα := (sectionFour_recursion M T hL fam hrates).1 h
  have hi1 := (evalTorusQuadRaw_layer_expect M hL fam hhist spec hbwt m s eIdx r a
    (by linarith : (0 : ℝ) ≤ fam.m_op / 2 / 2)
    (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => sectionFourQuad M T hL fam h))).1
  have hi2 := (evalTorusQuadRaw_layer_expect M hL fam hhist spec hbwt m s eIdx r a
    (by linarith : (0 : ℝ) ≤ fam.m_op / 4) (S2_fresh M T hL fam h)).1
  have hi3 := (evalTorusQuadRaw_layer_expect M hL fam hhist spec hbwt m s eIdx r a
    (by linarith : (0 : ℝ) ≤ fam.m_op / 2) (quarticToQuadContr M T hL fam h (V4_bulk hL fam h))).1
  have hraw : (∫ z, evalTorusQuadRaw n (sectionFourRaw M T hL fam h (sectionFourQuad M T hL fam h)) (f z) ∂μ) =
      (∫ z, evalTorusQuadRaw n
          (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => sectionFourQuad M T hL fam h)) (f z) ∂μ) +
        ((∫ z, evalTorusQuadRaw n (S2_fresh M T hL fam h) (f z) ∂μ) +
          ∫ z, evalTorusQuadRaw n (quarticToQuadContr M T hL fam h (V4_bulk hL fam h)) (f z) ∂μ) := by
    simp_rw [sectionFourRaw_eval]
    exact integral_add_three_sfc hi1 hi2 hi3
  rw [← hraw, ← hα]
  exact hkin

/-- The quartic list of the next history is the substituted list plus the fresh quartic of the step. -/
theorem layer_step_quart (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hskew : ∀ a, (T a)ᴴ = -T a)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hrates : SectionFourRates fam) (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin s) :
    let μ := centeredGaussProb (multiLayerFullMatrix spec m s eIdx)
    let n := torusDim m L r.castSucc.val
    let h := s - 1 - r.val
    let f : (Fin D → ℝ) → TorusSite n → Fin M.dim → ℝ :=
      fun z x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc x
    (∫ z, evalTorusQuart n (liftColorQuart T (V4_bulk hL fam (h + 1))) (f z) ∂μ) =
      (∫ z, evalTorusQuart n (liftColorQuart T
          (fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => V4_bulk hL fam h))) (f z) ∂μ) +
        ∫ z, stepSchurFreshQuart M fam m s r (fun y => ∑ a : Fin M.dim, (f z y a : ℂ) • T a) ∂μ := by
  intro μ n h f
  have hm := fam.hm_op
  have hσ : 0 ≤ fam.m_op / 4 := by linarith
  have hhist := hrates.hist_small_full
  have hi1 := (evalTorusQuart_liftColor_layer_expect_bound M hL fam hhist spec hbwt T hskew m s eIdx
    r.castSucc hσ (fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => V4_bulk hL fam h))).1
  have hi2 := (evalTorusQuart_liftColor_layer_expect_bound M hL fam hhist spec hbwt T hskew m s eIdx
    r.castSucc hσ (S4_fresh hL fam h)).1
  have hfr : ∀ z, stepSchurFreshQuart M fam m s r (fun y => ∑ a : Fin M.dim, (f z y a : ℂ) • T a) =
      evalTorusQuart n (liftColorQuart T (S4_fresh hL fam h)) (f z) := fun z =>
    stepSchurFreshQuart_eq_evalTorusQuart_S4_fresh M T hL fam m s r (f z)
  have hadd : ∀ z, evalTorusQuart n (liftColorQuart T (V4_bulk hL fam (h + 1))) (f z) =
      evalTorusQuart n (liftColorQuart T
          (fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => V4_bulk hL fam h))) (f z) +
        evalTorusQuart n (liftColorQuart T (S4_fresh hL fam h)) (f z) := fun z =>
    evalTorusQuart_lift_add_sfq hσ T n _ _ _ (fun _ => rfl) (f z)
  simp_rw [hfr, hadd]
  exact integral_add hi1 hi2

/-- Winding error of the quartic step, written with the coarse period. -/
lemma quart_error_le_sfc {n ℓ F H Cb R N S lam : ℝ} (hℓ : 1 ≤ ℓ) (hn : 0 ≤ n) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hCb : 0 ≤ Cb) (hR : 1 ≤ R) (hN : 0 ≤ N) (hNS : N ≤ S) (hlam : 0 ≤ lam) :
    (n * ℓ) ^ 2 * (8 * F * H * (4 * H + 4 * (Cb * R))) * N * Real.exp (-lam * (n * ℓ)) ≤
      (ℓ ^ 2 * (8 * F * H * (4 * H + 4 * Cb)) * S) * (n ^ 2 * R * Real.exp (-lam * n)) := by
  have he : Real.exp (-lam * (n * ℓ)) ≤ Real.exp (-lam * n) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hlam (mul_nonneg hn (sub_nonneg.mpr hℓ))])
  have h1 : 4 * H + 4 * (Cb * R) ≤ (4 * H + 4 * Cb) * R := by nlinarith
  have hS : 0 ≤ S := hN.trans hNS
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  calc (n * ℓ) ^ 2 * (8 * F * H * (4 * H + 4 * (Cb * R))) * N * Real.exp (-lam * (n * ℓ))
      ≤ (n * ℓ) ^ 2 * (8 * F * H * ((4 * H + 4 * Cb) * R)) * S * Real.exp (-lam * n) := by
        gcongr
    _ = _ := by ring

/-- Bookkeeping of one step: after the exact identities, four differences remain. -/
lemma step_algebra_sfc {d : ℕ} {X₀ X₁ X₂ E4f E4c E4n v A₁ K₄ A₂ α : ℝ} {P S F C N K : Fin d → ℝ}
    (h4 : E4n = E4c + X₂) (hN : ∀ a, N a = (S a + (F a + C a)) - α / 2 * K a)
    {e₀ e₁ e₂ e₃ : ℝ} (h₀ : |X₀ - v * A₁| ≤ e₀) (h₁ : |X₁ - ∑ a, F a| ≤ e₁)
    (h₂ : |E4f - E4c - (v * K₄ + ∑ a, C a)| ≤ e₂) (h₃ : ∀ a, |P a - S a - v * A₂| ≤ e₃) :
    |X₀ + X₁ + X₂ + (E4f + ∑ a, P a) - (E4n + ∑ a, N a) - v * (A₁ + K₄ + (d : ℝ) * A₂) -
      α / 2 * ∑ a, K a| ≤ e₀ + e₁ + e₂ + (d : ℝ) * e₃ := by
  have hsum : |∑ a, (P a - S a - v * A₂)| ≤ (d : ℝ) * e₃ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => h₃ a).trans_eq ?_)
    simp
  have hNs : ∑ a, N a = (∑ a, S a + (∑ a, F a + ∑ a, C a)) - α / 2 * ∑ a, K a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => hN a
  have hPs : ∑ a, (P a - S a - v * A₂) = ∑ a, P a - ∑ a, S a - (d : ℝ) * (v * A₂) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; simp
  have heq : X₀ + X₁ + X₂ + (E4f + ∑ a, P a) - (E4n + ∑ a, N a) - v * (A₁ + K₄ + (d : ℝ) * A₂) -
      α / 2 * ∑ a, K a =
      (X₀ - v * A₁) + (X₁ - ∑ a, F a) + (E4f - E4c - (v * K₄ + ∑ a, C a)) + ∑ a, (P a - S a - v * A₂) := by
    rw [hNs, hPs, h4]; ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h₀ h₁)) h₂)) hsum)

/-- **One integration step.** The terms of one step plus the lists on the fine layer equal the lists of the
next history on the coarse layer, plus the coarse volume times a number that depends only on the history,
plus half `α_h` times the kinetic energy of the coarse layer, up to a winding error. -/
theorem section_four_layer_step (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (hrates : SectionFourRates fam)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op / 4) :
    ∃ Abar : ℕ → ℝ, ∀ (m : ℕ) [NeZero m], ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) {D : ℕ}
      (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin s),
      let μ := centeredGaussProb (multiLayerFullMatrix spec m s eIdx)
      let n := torusDim m L r.castSucc.val
      let h := s - 1 - r.val
      let V : (Fin D → ℝ) → TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun z y => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc y : ℂ) • T a
      |stepSchurConst M T fam m s r + (∫ z, stepSchurFreshQuad M T fam m s r (V z) ∂μ) +
          (∫ z, stepSchurFreshQuart M fam m s r (V z) ∂μ) +
          layerPotential M T hL fam spec m s eIdx r.succ h -
          layerPotential M T hL fam spec m s eIdx r.castSucc (h + 1) - (n : ℝ) ^ 2 * Abar h -
          sectionFourAlpha M T hL fam h / 2 *
            ∑ a : Fin M.dim, layerKinetic M fam spec m s eIdx r.castSucc (h + 1) a| ≤
        C * ((n : ℝ) ^ 2 * ((max 2 fam.C0) ^ 2) ^ (r.val + 1) * Real.exp (-lam * (n : ℝ))) := by
  have hhist := hrates.hist_small_full
  have hm := fam.hm_op
  obtain ⟨A₁, C₁, hC₁, h₁⟩ := stepSchurConst_bulk_cmp M hL fam hhist T hlam_pos hlam_C hlam_op
  obtain ⟨A₂, C₂, hC₂, h₂⟩ := evalTorusQuadComp_schur_step_cmp M hL (halfRateFamily fam) hrates.hist_small
    spec hbwt hlam_pos hlam_C (by change lam ≤ fam.m_op / 2 / 2; linarith)
  obtain ⟨-, ⟨U, hU, hUn⟩, -⟩ := sectionFour_recursion M T hL fam hrates
  refine ⟨fun h => A₁ h + quarticToConst M T fam h (V4_bulk hL fam h) +
    (M.dim : ℝ) * A₂ h (sectionFourQuad M T hL fam h), fun m _ => ?_⟩
  obtain ⟨C₃, hC₃, h₃⟩ := stepSchurFreshQuad_expect_cmp M hL fam hhist spec hbwt T hskew horth
    hlam_pos hlam_C hlam_op m
  have hH : 0 ≤ covEnvConst fam := covEnvConst_nonneg fam
  have hF : 0 ≤ lieCasimirSqNorm T + lieAnticommSqSum T / 2 := by
    have h1 : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_sfc _
    have h2 : 0 ≤ lieAnticommSqSum T := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      frobNormSq_nonneg_sfc _
    linarith
  set Cb : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam with hCb
  have hCb_nn : 0 ≤ Cb := by positivity
  have hV4 : ∀ h, weightedL1Norm (V4_bulk hL fam h) ≤ 2 * S4FreshNormConst fam :=
    V4_bulk_norm_le hL fam hrates.quartic_step
  have hV4_nn : ∀ h, 0 ≤ weightedL1Norm (V4_bulk hL fam h) := fun h =>
    weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos (fam.m_op / 4) r).le) _
  have hS4 : 0 ≤ 2 * S4FreshNormConst fam := (hV4_nn 0).trans (hV4 0)
  set C₄ : ℝ := (L : ℝ) ^ 2 * (8 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) * covEnvConst fam *
    (4 * covEnvConst fam + 4 * Cb)) * (2 * S4FreshNormConst fam) with hC₄
  have hC₄_nn : 0 ≤ C₄ := by positivity
  refine ⟨C₁ + C₃ + C₄ + (M.dim : ℝ) * (C₂ * U), by positivity, ?_⟩
  intro s D eIdx r μ n h V
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set R : ℝ := ((max 2 fam.C0) ^ 2) ^ (r.val + 1) with hR
  have hR1 : 1 ≤ R := by
    have h2 : (2 : ℝ) ≤ max 2 fam.C0 := le_max_left _ _
    exact one_le_pow₀ (by nlinarith)
  set e : ℝ := Real.exp (-lam * (n : ℝ)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hE : (n : ℝ) ^ 2 * e ≤ (n : ℝ) ^ 2 * R * e := by
    have := mul_le_mul_of_nonneg_left hR1 (mul_nonneg (sq_nonneg (n : ℝ)) he0)
    linarith
  have hquad := hrates.quadratic_step h (0, 0) (fun _ => sectionFourQuad M T hL fam h)
    (fun _ => sectionFourQuad M T hL fam h) _
    (weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos (fam.m_op / 2 / 2) rs).le) _) (fun _ _ => le_rfl)
  have hquart := hrates.quartic_step h (0, 0) (fun _ => V4_bulk hL fam h) (fun _ => V4_bulk hL fam h) _
    (weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos (fam.m_op / 4) r).le) _) (fun _ _ => le_rfl)
  have hq4 := (evalTorusQuart_schur_step_bulk_cmp M hL fam hhist spec hbwt T hskew m s eIdx r
    (V4_bulk hL fam h) hquart.1 hlam_pos hlam_C hlam_op).2.2.2
  have hq2 := fun a : Fin M.dim =>
    (h₂ m s eIdx r a (sectionFourQuad M T hL fam h) hquad.1).2.2
  have hst4 := layer_step_quart M T hskew hL fam hrates spec hbwt m s eIdx r
  have hst2 := fun a : Fin M.dim => layer_step_quad M T hL fam hrates spec hbwt m s eIdx r.castSucc h a
  have hfin := step_algebra_sfc hst4 hst2 (h₁ m s r) (h₃ s eIdx r) hq4 hq2
  refine le_trans ?_ (hfin.trans ?_)
  · exact le_of_eq rfl
  have b₂ := quart_error_le_sfc (n := (n : ℝ)) (ℓ := (L : ℝ)) (R := R) (N := weightedL1Norm (V4_bulk hL fam h))
    (S := 2 * S4FreshNormConst fam) (by exact_mod_cast (by omega : 1 ≤ L)) hn hF hH hCb_nn hR1 (hV4_nn h) (hV4 h)
    hlam_pos.le
  have b₁ : C₁ * (n : ℝ) ^ 2 * e ≤ C₁ * ((n : ℝ) ^ 2 * R * e) := by
    have := mul_le_mul_of_nonneg_left hE hC₁
    linarith
  have b₃ : C₂ * weightedL1Norm (sectionFourQuad M T hL fam h) * (n : ℝ) ^ 2 * e ≤
      C₂ * U * ((n : ℝ) ^ 2 * R * e) := by
    have h1 := mul_le_mul_of_nonneg_left (hUn h) hC₂
    have h2 := mul_le_mul h1 hE (by positivity) (by positivity)
    linarith
  have b₃' := mul_le_mul_of_nonneg_left b₃ (Nat.cast_nonneg M.dim : (0 : ℝ) ≤ (M.dim : ℝ))
  have b₂' : (((n * L : ℕ) : ℝ) ^ 2) * (8 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) * covEnvConst fam *
      (4 * covEnvConst fam + 4 * (Cb * R))) * weightedL1Norm (V4_bulk hL fam h) *
        Real.exp (-lam * ((n * L : ℕ) : ℝ)) ≤ C₄ * ((n : ℝ) ^ 2 * R * e) := by
    rw [Nat.cast_mul]; exact b₂
  have hexp : (C₁ + C₃ + C₄ + (M.dim : ℝ) * (C₂ * U)) * ((n : ℝ) ^ 2 * R * e) =
      C₁ * ((n : ℝ) ^ 2 * R * e) + C₃ * (n : ℝ) ^ 2 * R * e + C₄ * ((n : ℝ) ^ 2 * R * e) +
        (M.dim : ℝ) * (C₂ * U * ((n : ℝ) ^ 2 * R * e)) := by ring
  rw [hexp]
  exact add_le_add (add_le_add (add_le_add b₁ le_rfl) b₂') b₃'

/-- At history zero both lists vanish, so the finest layer carries no list. -/
lemma layerPotential_zero (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin (s + 1)) :
    layerPotential M T hL fam spec m s eIdx r 0 = 0 := by
  have h4 : ∀ f : TorusSite (torusDim m L r.val) → Fin M.dim → ℝ,
      evalTorusQuart (torusDim m L r.val) (liftColorQuart T (V4_bulk hL fam 0)) f = 0 := fun f => by
    simp [evalTorusQuart, liftColorQuart, V4_bulk, weightedL1Smul, weightedL1Zero]
  have h2 : ∀ f : TorusSite (torusDim m L r.val) → ℝ,
      evalTorusQuadComp (torusDim m L r.val) (sectionFourQuad M T hL fam 0) f = 0 := fun f => by
    simp [evalTorusQuadComp, sectionFourQuad, weightedL1Zero]
  unfold layerPotential
  simp [h4, h2]

/-- The lists on the coarsest layer have expectation bounded uniformly in the depth. -/
theorem layerPotential_top_bound (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (hrates : SectionFourRates fam)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a) (m : ℕ) [NeZero m] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) {D : ℕ}
      (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (h : ℕ),
      |layerPotential M T hL fam spec m s eIdx 0 h| ≤ C := by
  have hm := fam.hm_op
  obtain ⟨-, ⟨U, hU, hUn⟩, -⟩ := sectionFour_recursion M T hL fam hrates
  obtain ⟨Cq, hCq, hq⟩ := evalTorusQuadComp_top_expect_bound M hL (halfRateFamily fam) hrates.hist_small spec hbwt m
  have hH : 0 ≤ covEnvConst fam := covEnvConst_nonneg fam
  have hF : 0 ≤ lieCasimirSqNorm T + lieAnticommSqSum T / 2 := by
    have h1 : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_sfc _
    have h2 : 0 ≤ lieAnticommSqSum T := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      frobNormSq_nonneg_sfc _
    linarith
  have hV4 : ∀ h, weightedL1Norm (V4_bulk hL fam h) ≤ 2 * S4FreshNormConst fam :=
    V4_bulk_norm_le hL fam hrates.quartic_step
  have hS4 : 0 ≤ 2 * S4FreshNormConst fam :=
    (weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos (fam.m_op / 4) r).le) _).trans (hV4 0)
  set K : ℝ := (m : ℝ) ^ 2 * (4 * (4 * (5400 * (m : ℝ) ^ 4 + covEnvConst fam)) ^ 2 *
    (lieCasimirSqNorm T + lieAnticommSqSum T / 2)) with hK
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K * (2 * S4FreshNormConst fam) + (M.dim : ℝ) * (Cq * U), by positivity, fun s D eIdx h => ?_⟩
  have h1 := (evalTorusQuart_liftColor_layer_expect_bound M hL fam hrates.hist_small_full spec hbwt T hskew
    m s eIdx 0 (by linarith : (0 : ℝ) ≤ fam.m_op / 4) (V4_bulk hL fam h)).2
  simp only [Fin.val_zero, pow_zero, mul_one] at h1
  have h1' := h1.trans (mul_le_mul_of_nonneg_left (hV4 h) hK_nn)
  have h2 : |∑ a : Fin M.dim, ∫ z, evalTorusQuadComp (torusDim m L (0 : Fin (s + 1)).val)
      (sectionFourQuad M T hL fam h) (fun x => extendPinnedScalar (fun p => z (eIdx (p, a))) 0 x)
        ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx))| ≤ (M.dim : ℝ) * (Cq * U) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ =>
      ((hq s eIdx a (sectionFourQuad M T hL fam h)).2.trans
        (mul_le_mul_of_nonneg_left (hUn h) hCq))).trans_eq ?_)
    simp
  unfold layerPotential
  exact (abs_add_le _ _).trans (add_le_add h1' h2)

/-- Bookkeeping of the telescope over the layers. -/
lemma telescope_algebra_sfc {s : ℕ} {E top T₀ : ℝ} {t w e : Fin s → ℝ} {G : Fin (s + 1) → ℝ}
    (hE : E = -(top + ∑ r, t r)) (hlast : G (Fin.last s) = 0)
    (hstep : ∀ r : Fin s, |t r + G r.succ - G r.castSucc - w r| ≤ e r) (hT : |top| + |G 0| ≤ T₀) :
    |E + ∑ r, w r| ≤ T₀ + ∑ r, e r := by
  have htel : ∑ r : Fin s, (G r.succ - G r.castSucc) = -G 0 := by
    have h1 := Fin.sum_univ_succ G
    have h2 := Fin.sum_univ_castSucc G
    rw [Finset.sum_sub_distrib]
    linarith
  have hsum : ∑ r : Fin s, (t r + G r.succ - G r.castSucc - w r) = ∑ r, t r - G 0 - ∑ r, w r := by
    have h3 : ∀ r : Fin s, t r + G r.succ - G r.castSucc - w r = t r + (G r.succ - G r.castSucc) - w r :=
      fun r => by ring
    simp_rw [h3]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, htel]; ring
  have hb : |∑ r : Fin s, (t r + G r.succ - G r.castSucc - w r)| ≤ ∑ r, e r :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => hstep r)
  rw [hsum] at hb
  have heq : E + ∑ r, w r = -(top + G 0) - (∑ r, t r - G 0 - ∑ r, w r) := by rw [hE]; ring
  rw [heq]
  have h5 := abs_sub (-(top + G 0)) (∑ r, t r - G 0 - ∑ r, w r)
  rw [abs_neg] at h5
  linarith [abs_add_le top (G 0)]

/-- **One period.** At any period, `E[J₂] - E[V₄] / 2` plus the volume terms and the kinetic terms of all
layers is bounded, up to the winding errors. The volume coefficients do not depend on the period. -/
theorem section_four_period (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (hrates : SectionFourRates fam)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op / 4) :
    ∃ Abar : ℕ → ℝ, ∀ (m : ℕ) [NeZero m], ∃ T₀ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) {D : ℕ}
      (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D),
      let μ := centeredGaussProb (multiLayerFullMatrix spec m s eIdx)
      let X : (Fin D → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
          Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x : ℂ) • T a
      |((∫ z, -(M.cG / 24) * ∑ i : Fin D, z i ^ 2 ∂μ) -
          (1 / 2 : ℝ) * (∫ z, multiLayerQuarticPoly M spec m s (X z) ∂μ)) +
        ∑ r : Fin s, ((torusDim m L r.val : ℝ) ^ 2 * Abar (s - 1 - r.val) +
          sectionFourAlpha M T hL fam (s - 1 - r.val) / 2 *
            ∑ a : Fin M.dim, layerKinetic M fam spec m s eIdx r.castSucc (s - r.val) a)| ≤
        T₀ + ∑ r : Fin s, C * ((torusDim m L r.val : ℝ) ^ 2 * ((max 2 fam.C0) ^ 2) ^ (r.val + 1) *
          Real.exp (-lam * (torusDim m L r.val : ℝ))) := by
  obtain ⟨Abar, hA⟩ := section_four_layer_step M hL fam hrates spec hbwt T hskew horth hlam_pos hlam_C hlam_op
  refine ⟨Abar, fun m _ => ?_⟩
  obtain ⟨C, hC, hstep⟩ := hA m
  obtain ⟨C₁, -, htop⟩ := multilayer_top_boundary_bound M hL fam hrates.hist_small_full spec hbwt T horth m
  obtain ⟨C₂, -, hpot⟩ := layerPotential_top_bound M hL fam hrates spec hbwt T hskew m
  refine ⟨C₁ + C₂, C, hC, fun s D eIdx => ?_⟩
  intro μ X
  have hE := J2_sub_half_V4_expect_eq M hL fam hrates.hist_small_full spec hbwt T hskew horth hclosed hsimple
    hcas m s eIdx
  refine telescope_algebra_sfc (G := fun ρ : Fin (s + 1) => layerPotential M T hL fam spec m s eIdx ρ (s - ρ.val))
    hE ?_ (fun r => ?_) (add_le_add (htop s eIdx) (hpot s eIdx _))
  · have h0 : s - (Fin.last s).val = 0 := by simp
    change layerPotential M T hL fam spec m s eIdx (Fin.last s) (s - (Fin.last s).val) = 0
    rw [h0]; exact layerPotential_zero M T hL fam spec m s eIdx _
  · have h1 : s - r.succ.val = s - 1 - r.val := by simp only [Fin.val_succ]; omega
    have h2 : s - r.castSucc.val = s - 1 - r.val + 1 := by
      have := r.isLt; simp only [Fin.val_castSucc]; omega
    have h3 : s - r.val = s - 1 - r.val + 1 := by have := r.isLt; omega
    have h := hstep s eIdx r
    dsimp only
    rw [h1, h2, h3, ← sub_sub]
    exact h

/-- The kinetic energies of all colors, under one integral. -/
lemma layerKinetic_sum_eq (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin (s + 1)) (h : ℕ) :
    ∑ a : Fin M.dim, layerKinetic M fam spec m s eIdx r h a =
      ∫ z, (∑ a : Fin M.dim, ∑ x : TorusSite (torusDim m L r.val), ∑ y : TorusSite (torusDim m L r.val),
        extendPinnedScalar (fun p => z (eIdx (p, a))) r x * torusK fam h (torusDim m L r.val) x y *
          extendPinnedScalar (fun p => z (eIdx (p, a))) r y)
      ∂(centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) := by
  obtain ⟨c_min, hc, hlo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hherm := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hf : ∀ (a : Fin M.dim) (x : TorusSite (torusDim m L r.val)),
      PolyGrowth 1 (fun z : Fin D → ℝ => extendPinnedScalar (fun p => z (eIdx (p, a))) r x) := fun a x => by
    unfold extendPinnedScalar
    split_ifs with h
    · exact PolyGrowth.const 1 0
    · exact PolyGrowth.coord _
  unfold layerKinetic
  refine (integral_finsetSum _ fun a _ => PolyGrowth.integrable hherm hc hlo
    (PolyGrowth.sum _ fun x => PolyGrowth.sum _ fun y => ?_)).symm
  exact (((hf a x).mul (PolyGrowth.const 0 _)).mul (hf a y)).mono (by norm_num)

lemma torusDim_cast_sfc (m L j : ℕ) : (torusDim m L j : ℝ) = (m : ℝ) * (L : ℝ) ^ j := by
  induction j with
  | zero => simp [torusDim]
  | succ j ih => simp only [torusDim, Nat.cast_mul, ih, pow_succ]; ring

/-- One winding error at period `m` or `2 m`, in the shape of the final series. -/
lemma winding_term_le_sfc {x y R lam : ℝ} (j : ℕ) (hx : 0 ≤ x) (hy1 : x ≤ y) (hy2 : y ≤ 2 * x) (hR : 0 ≤ R)
    (hlam : 0 ≤ lam) :
    y ^ 2 * R * Real.exp (-lam * y) ≤ 4 * ((1 + (j : ℝ)) ^ 2 * x ^ 2 * R * Real.exp (-lam * x)) := by
  have he : Real.exp (-lam * y) ≤ Real.exp (-lam * x) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hlam (sub_nonneg.mpr hy1)])
  have hj : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have h2 : y ^ 2 ≤ 4 * ((1 + (j : ℝ)) ^ 2 * x ^ 2) := by
    have h3 : y ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (hx.trans hy1) hy2 2
    nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg x)]
  calc y ^ 2 * R * Real.exp (-lam * y) ≤ (4 * ((1 + (j : ℝ)) ^ 2 * x ^ 2)) * R * Real.exp (-lam * x) := by
        gcongr
    _ = _ := by ring

/-- Bookkeeping of the doubling. -/
lemma doubling_algebra_sfc {s : ℕ} {E₁ E₂ T₁ T₂ C₁ C₂ d : ℝ} {n A α k₁ k₂ : Fin s → ℝ} {e₁ e₂ : Fin s → ℝ}
    {S W : ℝ} (hα : ∑ r, α r = S) (hk : ∀ r, 4 * k₁ r - k₂ r = -3 * d)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (he₁ : ∑ r, e₁ r ≤ 4 * W) (he₂ : ∑ r, e₂ r ≤ 4 * W)
    (h₁ : |E₁ + ∑ r, (n r ^ 2 * A r + α r / 2 * k₁ r)| ≤ T₁ + ∑ r, C₁ * e₁ r)
    (h₂ : |E₂ + ∑ r, ((2 * n r) ^ 2 * A r + α r / 2 * k₂ r)| ≤ T₂ + ∑ r, C₂ * e₂ r) :
    |(4 * E₁ - E₂) - 3 * d / 2 * S| ≤ (4 * T₁ + T₂) + (16 * C₁ + 4 * C₂) * W := by
  have hsum : 4 * ∑ r, (n r ^ 2 * A r + α r / 2 * k₁ r) - ∑ r, ((2 * n r) ^ 2 * A r + α r / 2 * k₂ r) =
      -(3 * d / 2 * S) := by
    rw [← hα, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    linear_combination (α r / 2) * hk r
  have heq : (4 * E₁ - E₂) - 3 * d / 2 * S =
      4 * (E₁ + ∑ r, (n r ^ 2 * A r + α r / 2 * k₁ r)) -
        (E₂ + ∑ r, ((2 * n r) ^ 2 * A r + α r / 2 * k₂ r)) := by linear_combination (-1 : ℝ) * hsum
  rw [← Finset.mul_sum] at h₁ h₂
  have b₁ := mul_le_mul_of_nonneg_left he₁ hC₁
  have b₂ := mul_le_mul_of_nonneg_left he₂ hC₂
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- The doubled Gaussian comparison: the hypothesis `hgauss_cmp` of
`drift_of_one_frame_multilayer_gauss_winding`, for the coefficients `sectionFourAlpha`. -/
theorem section_four_gauss_cmp (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (hrates : SectionFourRates fam)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    (m : ℕ) [NeZero m] (hm : 4 ≤ m) :
    ∃ C_last C_prop c_wind C_w : ℝ, 0 ≤ C_prop ∧ 0 < c_wind ∧ 1 ≤ C_w ∧ ∀ s : ℕ,
      let eIdx_m := Fintype.equivFin (MultiLayerUnpinnedSite m L s × Fin M.dim)
      let eIdx_2m := Fintype.equivFin (MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim)
      let Qm := multiLayerFullMatrix spec m s eIdx_m
      let Q2m := multiLayerFullMatrix spec (2 * m) s eIdx_2m
      let Xm : (Fin (Fintype.card (MultiLayerUnpinnedSite m L s × Fin M.dim)) → ℝ) →
          ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_m (p, a))) r x : ℂ) • T a
      let X2m : (Fin (Fintype.card (MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim)) → ℝ) →
          ∀ r : Fin (s + 1), TorusSite (torusDim (2 * m) L r.val) →
            Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_2m (p, a))) r x : ℂ) • T a
      let J2m := fun z : Fin (Fintype.card (MultiLayerUnpinnedSite m L s × Fin M.dim)) → ℝ =>
        -(M.cG / 24) * ∑ i, z i ^ 2
      let J22m := fun z : Fin (Fintype.card (MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim)) → ℝ =>
        -(M.cG / 24) * ∑ i, z i ^ 2
      let V4m := fun z => multiLayerQuarticPoly M spec m s (Xm z)
      let V42m := fun z => multiLayerQuarticPoly M spec (2 * m) s (X2m z)
      |(4 * ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm))) -
        ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)))) -
        (3 * (M.dim : ℝ) / 2) * (∑ h ∈ Finset.range s, sectionFourAlpha M T hL fam h)| ≤
      C_last + C_prop * (∑ j ∈ Finset.range s,
        (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
          Real.exp (-c_wind * (m : ℝ) * (L : ℝ) ^ j)) := by
  have hmo := fam.hm_op
  have hmC := fam.hm_C
  set lam : ℝ := min (fam.m_C / 2) (fam.m_op / 4) with hlam
  have hlam_pos : 0 < lam := lt_min (by linarith) (by linarith)
  obtain ⟨Abar, hA⟩ := section_four_period M hL fam hrates spec hbwt T hskew horth hclosed hsimple hcas
    hlam_pos (min_le_left _ _) (min_le_right _ _)
  obtain ⟨T₁, C₁, hC₁, h₁⟩ := hA m
  obtain ⟨T₂, C₂, hC₂, h₂⟩ := hA (2 * m)
  have hR1 : (1 : ℝ) ≤ (max 2 fam.C0) ^ 2 := by
    have h2 : (2 : ℝ) ≤ max 2 fam.C0 := le_max_left _ _
    nlinarith
  have hR0 : (0 : ℝ) ≤ (max 2 fam.C0) ^ 2 := zero_le_one.trans hR1
  refine ⟨4 * T₁ + T₂, 16 * C₁ + 4 * C₂, lam, (max 2 fam.C0) ^ 2, by positivity, hlam_pos, hR1, fun s => ?_⟩
  intro eIdx_m eIdx_2m Qm Q2m Xm X2m J2m J22m V4m V42m
  have hx : ∀ j : ℕ, (0 : ℝ) ≤ (m : ℝ) * (L : ℝ) ^ j := fun j => by positivity
  have hdim2 : ∀ j : ℕ, (torusDim (2 * m) L j : ℝ) = 2 * (torusDim m L j : ℝ) := fun j => by
    rw [torusDim_cast_sfc, torusDim_cast_sfc]; push_cast; ring
  have hα : ∑ r : Fin s, sectionFourAlpha M T hL fam (s - 1 - r.val) =
      ∑ h ∈ Finset.range s, sectionFourAlpha M T hL fam h := by
    rw [Fin.sum_univ_eq_sum_range (fun j => sectionFourAlpha M T hL fam (s - 1 - j)) s]
    exact Finset.sum_range_reflect (sectionFourAlpha M T hL fam) s
  have hkin := doubled_layer_kinetic_expect_of_frame M T horth hL fam spec hbwt m s eIdx_m eIdx_2m
  have hk : ∀ r : Fin s,
      4 * (∑ a : Fin M.dim, layerKinetic M fam spec m s eIdx_m r.castSucc (s - r.val) a) -
        (∑ a : Fin M.dim, layerKinetic M fam spec (2 * m) s eIdx_2m r.castSucc (s - r.val) a) =
      -3 * (M.dim : ℝ) := fun r => by
    rw [layerKinetic_sum_eq, layerKinetic_sum_eq]
    exact hkin r.castSucc
  have herr : ∀ (y : ℕ → ℝ), (∀ j, (m : ℝ) * (L : ℝ) ^ j ≤ y j) → (∀ j, y j ≤ 2 * ((m : ℝ) * (L : ℝ) ^ j)) →
      ∑ r : Fin s, (y r.val ^ 2 * ((max 2 fam.C0) ^ 2) ^ (r.val + 1) * Real.exp (-lam * y r.val)) ≤
        4 * ∑ j ∈ Finset.range s, (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 *
          ((max 2 fam.C0) ^ 2) ^ (j + 1) * Real.exp (-lam * (m : ℝ) * (L : ℝ) ^ j) := fun y hy1 hy2 => by
    rw [Fin.sum_univ_eq_sum_range
      (fun j => y j ^ 2 * ((max 2 fam.C0) ^ 2) ^ (j + 1) * Real.exp (-lam * y j)) s, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := winding_term_le_sfc j (hx j) (hy1 j) (hy2 j) (pow_nonneg hR0 (j + 1)) hlam_pos.le
    rw [show -lam * (m : ℝ) * (L : ℝ) ^ j = -lam * ((m : ℝ) * (L : ℝ) ^ j) by ring]
    exact h
  have hE₁ := herr (fun j => (torusDim m L j : ℝ)) (fun j => (torusDim_cast_sfc m L j).ge)
    (fun j => by rw [torusDim_cast_sfc]; linarith [hx j])
  have hE₂ := herr (fun j => (torusDim (2 * m) L j : ℝ))
    (fun j => by rw [hdim2, torusDim_cast_sfc]; linarith [hx j])
    (fun j => by rw [hdim2, torusDim_cast_sfc])
  have hb₂ := h₂ s eIdx_2m
  dsimp only at hb₂
  simp_rw [hdim2] at hb₂ hE₂
  exact doubling_algebra_sfc hα hk hC₁ hC₂ hE₁ hE₂ (h₁ s eIdx_m) hb₂

end PCMMassGap
