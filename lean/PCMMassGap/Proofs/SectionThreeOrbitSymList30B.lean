-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSym30B
import Mathlib

/-!
# Section 3, the canonical orbit: spin symmetry of the lists and of the anchored vertex

A list whose color tensors are invariant has the same value on two configurations that differ by fixed factors. With the rows
this gives `parts_two_sided`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

lemma tsum_fin_prod {α β : Type} [Fintype α] {f : α × β → ℝ} (hs : Summable f) :
    ∑' p, f p = ∑' b, ∑ a, f (a, b) := by
  rw [← (Equiv.prodComm β α).tsum_eq f]
  have h1 : Summable fun p : β × α => f ((Equiv.prodComm β α) p) := (Equiv.prodComm β α).summable_iff.mpr hs
  rw [h1.tsum_prod]
  exact tsum_congr fun b => by rw [tsum_fintype]; rfl

section Lists

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {u w : M.G}
  {q q' : LatticeSite → M.G}

lemma tsRel (hT : IsLieFrame M T) (hq : ∀ y, M.ρ (q' y) = M.ρ u * M.ρ (q y) * M.ρ w) (z : LatticeSite)
    (a : Fin M.dim) : relCoord M T q' z a = adAct T u (relCoord M T q z) a := by
  have h1 : M.ρ (q' z) * (M.ρ (q' (0, 0)))ᴴ - 1 =
      M.ρ u * (M.ρ (q z) * (M.ρ (q (0, 0)))ᴴ - 1) * (M.ρ u)ᴴ := by
    rw [hq, hq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      orb_rho_mul_star u]
    congr 1
    calc _ = M.ρ u * M.ρ (q z) * (M.ρ w * (M.ρ w)ᴴ) * (M.ρ (q (0, 0)))ᴴ * (M.ρ u)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [orb_rho_mul_star w, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold relCoord
  rw [h1, frobInner_conj hT]

/-- Terms of a list are summable on every configuration. -/
lemma evalColor_summable (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (c : ColorList M n σ)
    (q : LatticeSite → M.G) : Summable fun p : (Fin n → Fin M.dim) × (Fin n → LatticeSite) =>
      c.coeff p * ∏ i, relCoord M T q (p.2 i) (p.1 i) := by
  have hs : Summable fun p => |c.coeff p| := summable_of_sum_le (fun _ => abs_nonneg _) (colorList_sum_le hσ c)
  refine Summable.of_norm_bounded (hs.mul_right ((2 * (M.repDim : ℝ) + 2) ^ n)) fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ ∏ _i : Fin n, (2 * (M.repDim : ℝ) + 2) := by
        gcongr with i _
        exact relCoord_bdd hT _ _ _
    _ = _ := by simp

lemma tsEvalColor (hT : IsLieFrame M T) {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} {c : ColorList M n σ} (hc : c.IsInvariant T)
    (hq : ∀ y, M.ρ (q' y) = M.ρ u * M.ρ (q y) * M.ρ w) :
    evalColor T c (fun _ => True) q' = evalColor T c (fun _ => True) q := by
  unfold evalColor
  simp only [ite_true]
  rw [tsum_fin_prod (evalColor_summable hT hσ c q'), tsum_fin_prod (evalColor_summable hT hσ c q)]
  refine tsum_congr fun r => ?_
  simp only [tsRel hT hq]
  have h1 : ∀ a : Fin n → Fin M.dim, ∏ i, adAct T u (relCoord M T q (r i)) (a i) =
      ∑ b : Fin n → Fin M.dim, ∏ i, adCoord M T u (a i) (b i) * relCoord M T q (r i) (b i) := fun a => by
    unfold adAct
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h2 := hc.1 u⁻¹ r b
  simp only [adCoord_inv] at h2
  rw [← h2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.prod_mul_distrib]; ring

lemma tsQuadPacket (hT : IsLieFrame M T) (hq : ∀ y, M.ρ (q' y) = M.ρ u * M.ρ (q y) * M.ρ w)
    (p : LatticeSite × LatticeSite) : quadPacket M T q' p = quadPacket M T q p := by
  have h1 : ∀ z, relCoord M T q' z = adAct T u (relCoord M T q z) := fun z => funext (tsRel hT hq z)
  unfold quadPacket compS
  simp only [h1, sum_adAct_mul hT, sq]

lemma tsEvalQuad (hT : IsLieFrame M T) {σ : ℝ} (c : FullQuadCoeffSpace σ)
    (hq : ∀ y, M.ρ (q' y) = M.ρ u * M.ρ (q y) * M.ρ w) :
    evalQuad T c (fun _ => True) q' = evalQuad T c (fun _ => True) q := by
  unfold evalQuad
  exact tsum_congr fun p => by rw [tsQuadPacket hT hq p]

end Lists

section Vertex

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ} (h : ℕ)
  {u w : M.G} {ζ ζ' : Leg M.dim → ℝ}

/-- **Spin symmetry of the three parts of the anchored vertex.** -/
theorem parts_two_sided (H₀ : StepCtx M T L fam spec τ) (H : TwoSided T u w ζ ζ') (hζ : ∃ R : ℝ, ∀ x, |ζ x| ≤ R)
    (htube : ∀ Y, ∃ g : M.G, frobNormSq (pMean M spec (pQ M T fam spec h ζ) Y - M.ρ g) < spec.δ ^ 2)
    {σ : ℝ} (hσ : 0 ≤ σ) {l : CanonLists M σ} (hl : l.IsInvariant T) :
    pE M T fam spec h l ζ' = pE M T fam spec h l ζ ∧ pI M T fam spec h l ζ' = pI M T fam spec h l ζ ∧
      pJ M T fam spec h l ζ' = pJ M T fam spec h l ζ := by
  have hT := H₀.frame
  have hcfg : ∀ x z, M.ρ (pCfg M T fam spec h ζ' x z) =
      M.ρ u * M.ρ (pCfg M T fam spec h ζ x z) * M.ρ w := fun x z => by
    unfold pCfg
    rw [pG_rho h hT, pG_rho h hT]
    exact tsQ h H₀ H _
  obtain ⟨h4, h5, h3, h6, h4'⟩ := hl
  have hlog : ∀ x, logHaar M T (pAng M T fam spec h ζ' x) = logHaar M T (pAng M T fam spec h ζ x) := fun x => by
    rw [tsAng h H₀ H, logHaar_adAct hT]
  refine ⟨?_, ?_, ?_⟩
  · unfold pE
    simp only [tsEF h H₀ H hζ, tsEO h H₀ H htube, tsEC h H₀ H htube, tsEvalColor hT hσ h4 (hcfg _),
      tsEvalColor hT hσ h5 (hcfg _), tsEvalColor hT hσ h6 (hcfg _)]
  · unfold pI
    simp only [tsEvalQuad hT _ (hcfg _), tsEvalColor hT hσ h3 (hcfg _), tsEvalColor hT hσ h4' (hcfg _), hlog]
  · unfold pJ
    simp only [tsEvalQuad hT _ (hcfg _)]

/-- At small fields the block means lie in the tube. -/
lemma exists_tube (H₀ : StepCtx M T L fam spec τ) : ∃ r : ℝ, 0 < r ∧ ∀ ζ : Leg M.dim → ℝ, (∀ l, |ζ l| ≤ r) → ∀ Y,
    ∃ g : M.G, frobNormSq (pMean M spec (pQ M T fam spec h ζ) Y - M.ρ g) < spec.δ ^ 2 := by
  obtain ⟨r, hr, h1⟩ := (tanProj (spec := spec) (D := fun _ => True) H₀.frame (tanQ h H₀)).2.1
  exact ⟨r, hr, fun ζ hζ Y => h1 Y ζ trivial hζ⟩

end Vertex

end PCMMassGap
