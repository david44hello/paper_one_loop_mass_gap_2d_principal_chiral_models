-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.CellSqrtAndNoise
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.ConcreteEqDerivAndCellBounds29
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29
public import PCMMassGap.Proofs.ConcreteCellHigherDerivs29
public import PCMMassGap.Proofs.ConcreteHessianOrder1AndRes29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcreteHigherOrderRes29
public import PCMMassGap.Proofs.ConcreteHessianOrder2AndRes29
public import PCMMassGap.Proofs.ScreeningAnalysisV8

/-!
# Section 2.1–2.2 Second-Order Sylvester Square-Root Residual & `t = 2` `eq:res1` Bounds

Proves directly in Lean (pure standard axioms) on `jointCellMeasure M C`:
1. **`subcellSqrtDeriv_frob_le_of_liu_5_1`:** Uniform `r = 1` Sylvester bound on `‖∂_v C_c‖_HS`.
2. **`subcellSqrtResidual_deriv_frob_le_of_liu_5_1`:** Uniform `r = 2` Sylvester bound on
   `‖∂_v E_c(u)‖_HS` (`E_c(u) = ∂_u C_c - [A_{u,c}, C_c]`) across ALL `L²` subcells (interior via
   the `Q_c(u) = ∂_{u - u_anc} H_c` identity before differentiating along `v`; boundary-touching via
   `subcell_u_bdry_le_grad`), preserving the full `L⁻¹ N₁_c(d_S u)` gain!
3. **`abs_jointDeriv_jointDeriv_jointDerivRDet_le_of_liu_5_1`:** Exact pointwise `t = 2` bound on
   `|D_w D_v R_det(u, F)|` retaining the subcell oscillation in both bilinear discrepancy terms.
4. **`abs_integral_jointDeriv_jointDeriv_jointDerivRNoise_le_of_liu_5_1`:** Exact `t = 2` bound on
   the **signed noise expectation** `|E[D_w D_v R_noise(u, F)]|` (distinct from the full `L²` bound
   of `v1.tex:409–411`; usable directly where only the integrated expectation enters `B_3_err`,
   `B_4_err`, and `B_5`!).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Shared Matrix-Norm & `r = 1` Raw Square-Root Derivative Helpers -/

private lemma basisPair_norm_le_one (M : PCMGroupRep) {R : ℕ}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (i : Fin (2 * M.dim)) :
    staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
      (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) ≤ 1 := by
  unfold staggeredCellC1Norm basisPair
  have hTa : Real.sqrt (frobNormSq (T (finProdFinEquiv.symm i).2)) = 1 := by
    unfold frobNormSq; simp only [horth _ _, ↓reduceIte, Real.sqrt_one]
  have h0 : Real.sqrt (frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by
    simp [frobNormSq, frobInner]
  have hdiff0 : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (s : Finset LatticeSite),
      finsetSupNonneg s (fun _ => Real.sqrt (frobNormSq (A - A))) = 0 := fun A s => by
    simp_rw [sub_self, h0]; unfold finsetSupNonneg; split_ifs with h
    · exact max_eq_left (Finset.sup'_le h _ fun _ _ => le_rfl)
    · rfl
  rw [hdiff0, hdiff0, hdiff0, hdiff0]
  have hle_const : ∀ (s : Finset LatticeSite) (r : ℝ), 0 ≤ r → finsetSupNonneg s (fun _ => r) ≤ r := by
    intro s r hr; unfold finsetSupNonneg; split_ifs with h
    · exact max_le hr (Finset.sup'_le h _ fun _ _ => le_rfl)
    · exact hr
  split_ifs <;> simp only [hTa, h0]
  · linarith only [hle_const (cellHorizEdges R) 1 (by norm_num), hle_const (cellVertEdges R) 0 (by norm_num)]
  · linarith only [hle_const (cellHorizEdges R) 0 (by norm_num), hle_const (cellVertEdges R) 1 (by norm_num)]

private lemma frob_le_of_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hent : ∀ i j, |A i j| ≤ B) :
    Real.sqrt (realFrobNormSq A) ≤ (n : ℝ) * B := by
  have hle : realFrobNormSq A ≤ ((n : ℝ) * B) ^ 2 := by
    unfold realFrobNormSq realFrobInner
    calc (∑ i : Fin n, ∑ j : Fin n, A i j * A i j)
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
          rw [sq_abs] at h1; linarith only [h1, show A i j * A i j = A i j ^ 2 by ring]
      _ = ((n : ℝ) * B) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hs := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (by positivity)] at hs

private lemma adMatrix_frob_le (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Real.sqrt (realFrobNormSq (adMatrix M T X)) ≤
      2 * (2 * (M.dim : ℝ)) * Real.sqrt (frobNormSq X) := by
  have hX_nn : 0 ≤ Real.sqrt (frobNormSq X) := Real.sqrt_nonneg _
  have hent : ∀ i j : Fin (2 * M.dim), |adMatrix M T X i j| ≤ 2 * Real.sqrt (frobNormSq X) := by
    intro i j; unfold adMatrix; simp only [Matrix.of_apply]
    split_ifs
    · have hTa : Real.sqrt (frobNormSq (T (finProdFinEquiv.symm i).2)) = 1 := by
        unfold frobNormSq; simp only [horth _ _, ↓reduceIte, Real.sqrt_one]
      have hTb : Real.sqrt (frobNormSq (T (finProdFinEquiv.symm j).2)) = 1 := by
        unfold frobNormSq; simp only [horth _ _, ↓reduceIte, Real.sqrt_one]
      have h1 := abs_frobInner_le_sqrt_mul (T (finProdFinEquiv.symm i).2) (matAd X (T (finProdFinEquiv.symm j).2))
      have h2 := sqrt_frobNormSq_matAd_le X (T (finProdFinEquiv.symm j).2)
      rw [hTa, one_mul] at h1; rw [hTb, mul_one] at h2
      exact le_trans h1 h2
    · rw [abs_zero]; positivity
  have hf := frob_le_of_entry_bound (adMatrix M T X) (by positivity) hent
  push_cast at hf
  linarith only [hf]

private lemma ringSmooth_subcellHessianDeriv (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (c : Fin L × Fin L) (i j : Fin (2 * M.dim)) :
    RingSmooth M R L (fun ω => subcellHessianDeriv M C T u hu ω c i j) :=
  ringSmooth_ringDeriv M u hu (ringSmooth_cellHessianMat M C T c i j)

/-- Exact directional ring derivative `∂_v E_c(u)` of `E_c(u) = ∂_u C_c - [A_{u,c}, C_c]`. -/
noncomputable def subcellSqrtResidualDeriv (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x)) (hv : ∀ x, IsInLieAlg M (v x))
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L) :
    Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
  Matrix.of fun i j =>
    ringDeriv M v hv (fun ω =>
      (subcellSqrtDeriv M C h T u hu ω c -
        (adMatrix M T (u_anc c) * subcellSqrtMat M C h T ω c -
         subcellSqrtMat M C h T ω c * adMatrix M T (u_anc c))) i j) ω_ring

/-- Uniform `r = 1` Sylvester bound on raw `‖∂_v C_c‖_HS` (`v1.tex:472–477`). -/
public theorem subcellSqrtDeriv_frob_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_8 : ℝ, 0 < C_8 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hskew : ∀ a, (T a)ᴴ = -T a)
        (_horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (_hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (_hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (_hsup : concretePinnedHessianSup M β R ≤ h)
        (v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hv : ∀ x, IsInLieAlg M (v x))
        (_hv_bdry : ∀ x ∈ cellBoundary (R * L), v x = 0)
        (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L),
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        let V : ℝ := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
        Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T v hv ω_ring c)) ≤
          (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2) * V := by
  obtain ⟨C_8, hC8_pos, hd1_bd⟩ := abs_subcellFieldHessianBilin_deriv_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  refine ⟨C_8, hC8_pos, fun β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup v hv hv_bdry ω_ring c => ?_⟩
  set L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
  set V : ℝ := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
    (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
    (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith)
  have hM_nn : 0 ≤ M_sc := by positivity
  have hV_nn : 0 ≤ V := add_nonneg (subcellSiteSup_nonneg R L c v)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _))
  have hspec := subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  have hsylv := subcellSqrtDeriv_sylvester_eq M hM hβ hh hR C T hskew horth hexp hsup v hv ω_ring c
  have hCge : ∀ x : Fin (2 * M.dim) → ℝ,
      (∑ i : Fin (2 * M.dim), x i ^ 2) ≤
        ∑ i : Fin (2 * M.dim), x i * ((subcellSqrtMat M C h T ω_ring c).mulVec x i) := fun x => by
    simpa only [dotProduct, sq] using hspec.2.2.1 ω_ring x
  have h4 := sylvester_sqrt_deriv_bound (subcellSqrtMat M C h T ω_ring c)
    (subcellSqrtDeriv M C h T v hv ω_ring c) (-subcellHessianDeriv M C T v hv ω_ring c)
    (hspec.1 ω_ring) hCge hsylv
  have hneg : realFrobNormSq (-subcellHessianDeriv M C T v hv ω_ring c) =
      realFrobNormSq (subcellHessianDeriv M C T v hv ω_ring c) := by
    unfold realFrobNormSq realFrobInner
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Matrix.neg_apply]; ring
  rw [hneg] at h4
  have h2C : 2 * Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T v hv ω_ring c)) ≤
      Real.sqrt (realFrobNormSq (subcellHessianDeriv M C T v hv ω_ring c)) := by
    have hs := Real.sqrt_le_sqrt h4
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hs
    have h4s : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4s] at hs
  have hlie_add : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (X + Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.add_mem _ (hspan X hX.1 hX.2) (hspan Y hY.1 hY.2))
  have hlie_sub : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (X - Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.sub_mem _ (hspan X hX.1 hX.2) (hspan Y hY.1 hY.2))
  have hlie_smul : ∀ (r : ℝ) X, IsInLieAlg M X → IsInLieAlg M ((r : ℂ) • X) := fun r X hX =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.smul_mem _ r (hspan X hX.1 hX.2))
  have hlie_ad : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (matAd X Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (matAd_mem_span_of_closed T hclosed (hspan X hX.1 hX.2) (hspan Y hY.1 hY.2))
  have hbasis_lie : ∀ i : Fin (2 * M.dim),
      IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).1 ∧
      IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).2 := fun i => by
    unfold basisPair
    have hT : IsInLieAlg M (T (finProdFinEquiv.symm i).2) := ⟨hskew _, hexp _⟩
    have h0 : IsInLieAlg M 0 := mem_span_isInLieAlg M T hskew horth hexp (Submodule.zero_mem _)
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hent : ∀ i j : Fin (2 * M.dim), |subcellHessianDeriv M C T v hv ω_ring c i j| ≤
      32 * M_sc * (1 + M_sc ^ 2) * V := by
    intro i j
    have hmatch := subcell_hmatch_of_bdry hR hL c v hv_bdry
    have hcell_eq : (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) =
        fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
          (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) := by
      funext ω; simp only [cellHessianMat, Matrix.of_apply]
      exact (pinnedCellFieldHessianBilin_const M _ _ _ _ _).symm
    unfold subcellHessianDeriv
    change |ringDeriv M v hv (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) ω_ring| ≤ _
    rw [hcell_eq]
    have hbd := hd1_bd β hβ R L hR hL C c v
      (fun _ => (basisPair T (finProdFinEquiv.symm i)).1) (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
      (fun _ => (basisPair T (finProdFinEquiv.symm j)).1) (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)
      hv hmatch (fun _ => (hbasis_lie i).1) (fun _ => (hbasis_lie i).2)
      (fun _ => (hbasis_lie j).1) (fun _ => (hbasis_lie j).2)
      (fun _ => hlie_ad _ _ (hbasis_lie i).1 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hbasis_lie i).2 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hbasis_lie j).1 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hbasis_lie j).2 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_smul _ _ (hlie_sub _ _ (hv _) (hv _)))
      (fun _ => hlie_smul _ _ (hlie_sub _ _ (hv _) (hv _))) ω_ring
    dsimp only at hbd
    have h1 : staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
        staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) ≤ 1 := by
      have hm := mul_le_mul (basisPair_norm_le_one M (R := R) T horth i)
        (basisPair_norm_le_one M (R := R) T horth j) (staggeredCellC1Norm_nonneg R _ _) (by norm_num)
      linarith only [hm]
    have h2 : 32 * M_sc * (1 + M_sc ^ 2) *
        staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
        staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) * V ≤
        32 * M_sc * (1 + M_sc ^ 2) * V := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * M_sc * (1 + M_sc ^ 2))
      have hm2 := mul_le_mul_of_nonneg_right hm hV_nn
      linarith only [hm2]
    exact le_trans hbd h2
  have hf := frob_le_of_entry_bound (subcellHessianDeriv M C T v hv ω_ring c) (by positivity) hent
  push_cast at hf
  dsimp only
  linarith only [h2C, hf]

/-! ### 2. Uniform `r = 2` Sylvester Bound on `‖∂_v E_c(u)‖_HS` Across ALL `L²` Subcells -/

/-- **UNIFORM `r = 2` Sylvester Square-Root Residual Derivative Bound (`v1.tex:472–477`):**
for ANY `u, v` vanishing on `cellBoundary (R * L)`, on EVERY subcell `c : Fin L × Fin L`
(interior via `Q_c(u) = ∂_{u - u_anc} H_c` before differentiating along `v`; boundary-touching via
`subcell_u_bdry_le_grad`),
`‖∂_v E_c(u)‖_HS ≤ E2_sc * (L⁻¹ * N₁_c(d_S u)) * (U_v + G_v)`! -/
public theorem subcellSqrtResidual_deriv_frob_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_8 C_2 : ℝ, 0 < C_8 ∧ 0 < C_2 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hskew : ∀ a, (T a)ᴴ = -T a)
        (_horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (_hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (_hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (_hsup : concretePinnedHessianSup M β R ≤ h)
        (u v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hu : ∀ x, IsInLieAlg M (u x)) (hv : ∀ x, IsInLieAlg M (v x))
        (_hu_bdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
        (_hv_bdry : ∀ x ∈ cellBoundary (R * L), v x = 0)
        (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L),
        let u_anc := fun c' : Fin L × Fin L => u (subcellShiftSite R c' (0, 0))
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        let E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
          (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) +
          16 * M_sc * (1 + M_sc ^ 2) * E_sc)
        let G_u : ℝ := (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
        let V : ℝ := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
        Real.sqrt (realFrobNormSq (subcellSqrtResidualDeriv M C h T u v hu hv u_anc ω_ring c)) ≤
          E2_sc * G_u * V := by
  obtain ⟨C_8a, hC8a_pos, hd2_bd⟩ := abs_subcellFieldHessianBilin_deriv2_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_8b, hC8b_pos, hd1_bd⟩ := abs_subcellFieldHessianBilin_deriv_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  obtain ⟨C_8c, hC8c_pos, hdC_bd⟩ := subcellSqrtDeriv_frob_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_8d, C_2, hC8d_pos, hC2_pos, hE_bd⟩ := subcellSqrtResidual_frob_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  set C_8 := max (max C_8a C_8b) (max C_8c C_8d)
  have hC8_pos : 0 < C_8 := lt_of_lt_of_le hC8a_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_8, C_2, hC8_pos, hC2_pos, fun β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup
      u v hu hv hu_bdry hv_bdry ω_ring c => ?_⟩
  set u_anc := fun c' : Fin L × Fin L => u (subcellShiftSite R c' (0, 0))
  set U₀ := u_anc c
  set Ac := adMatrix M T U₀
  set L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
  set H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
  set E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
  set G_u : ℝ := (L : ℝ)⁻¹ * staggeredCellC1Norm R
    (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
    (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
  set V : ℝ := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
    (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
    (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith)
  have hM_nn : 0 ≤ M_sc := by positivity
  have hGu_nn : 0 ≤ G_u := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _)
  have hV_nn : 0 ≤ V := add_nonneg (subcellSiteSup_nonneg R L c v)
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _))
  -- Monotonicity of `M_sc` wrt `C_8a, C_8b, C_8c, C_8d ≤ C_8`
  have hM_mono : ∀ c0 : ℝ, 0 ≤ c0 → c0 ≤ C_8 →
      let m0 := 4 * β * Real.sqrt (M.repDim : ℝ) + c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
      m0 ≤ M_sc ∧ m0 * (1 + m0 ^ 2) ≤ M_sc * (1 + M_sc ^ 2) ∧ m0 * (1 + m0 ^ 3) ≤ M_sc * (1 + M_sc ^ 3) := by
    intro c0 hc0 hle
    set m0 := 4 * β * Real.sqrt (M.repDim : ℝ) + c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    have hm0_nn : 0 ≤ m0 := by positivity
    have h1 : m0 ≤ M_sc := by
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + β * (M.repDim : ℝ))) hlog_nn
      dsimp only [m0, M_sc, L8]; linarith only [ha]
    refine ⟨h1,
      mul_le_mul h1 (by have := pow_le_pow_left₀ hm0_nn h1 2; linarith only [this]) (by positivity) hM_nn,
      mul_le_mul h1 (by have := pow_le_pow_left₀ hm0_nn h1 3; linarith only [this]) (by positivity) hM_nn⟩
  have hspec := subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  -- Step 1: Differentiate `C_c * E_c + E_c * C_c = -Q_c` along `ringRotFlow M v hv t ω_ring` at `t = 0`!
  let E_mat : ({x // x ∈ ringSites R L} → M.G) → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ := fun ω =>
    subcellSqrtDeriv M C h T u hu ω c - (Ac * subcellSqrtMat M C h T ω c - subcellSqrtMat M C h T ω c * Ac)
  let Q_mat : ({x // x ∈ ringSites R L} → M.G) → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ := fun ω =>
    subcellHessianDeriv M C T u hu ω c -
      (Ac * cellHessianMat M (restrictSubcell C ω c) T - cellHessianMat M (restrictSubcell C ω c) T * Ac)
  let dQ : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ := Matrix.of fun i j =>
    ringDeriv M v hv (fun ω => Q_mat ω i j) ω_ring
  have hC_sm : ∀ a b, RingSmooth M R L (fun ω => subcellSqrtMat M C h T ω c a b) :=
    fun a b => ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c a b
  have hE_sm : ∀ a b, RingSmooth M R L (fun ω => E_mat ω a b) := fun a b => by
    simp only [E_mat, Matrix.sub_apply, Matrix.mul_apply]
    exact ringSmooth_sub M R L (ringSmooth_ringDeriv M u hu (hC_sm a b))
      (ringSmooth_sub M R L
        (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (ringSmooth_const M R L _) (hC_sm k b))
        (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hC_sm a k) (ringSmooth_const M R L _)))
  have hQ_sm : ∀ a b, RingSmooth M R L (fun ω => Q_mat ω a b) := fun a b => by
    simp only [Q_mat, Matrix.sub_apply, Matrix.mul_apply]
    exact ringSmooth_sub M R L (ringSmooth_subcellHessianDeriv M C T u hu c a b)
      (ringSmooth_sub M R L
        (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (ringSmooth_const M R L _)
          (ringSmooth_cellHessianMat M C T c k b))
        (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L
          (ringSmooth_cellHessianMat M C T c a k) (ringSmooth_const M R L _)))
  have hCE_eq : ∀ ω, subcellSqrtMat M C h T ω c * E_mat ω + E_mat ω * subcellSqrtMat M C h T ω c = -Q_mat ω := fun ω =>
    (sqrt_deriv_comm_split (h + 1) (subcellSqrtMat M C h T ω c) (cellHessianMat M (restrictSubcell C ω c) T) Ac
      (subcellSqrtDeriv M C h T u hu ω c) (subcellHessianDeriv M C T u hu ω c)
      (hspec.1 ω) (fun x => by simpa only [dotProduct, sq] using hspec.2.2.1 ω x)
      (hspec.2.1 ω) (subcellSqrtDeriv_sylvester_eq M hM hβ hh hR C T hskew horth hexp hsup u hu ω c)).1
  have hsylv2 :
      subcellSqrtMat M C h T ω_ring c * subcellSqrtResidualDeriv M C h T u v hu hv u_anc ω_ring c +
        subcellSqrtResidualDeriv M C h T u v hu hv u_anc ω_ring c * subcellSqrtMat M C h T ω_ring c =
      -(dQ + subcellSqrtDeriv M C h T v hv ω_ring c * E_mat ω_ring +
        E_mat ω_ring * subcellSqrtDeriv M C h T v hv ω_ring c) := by
    ext i j
    have hdC : ∀ a b, HasDerivAt (fun t : ℝ => subcellSqrtMat M C h T (ringRotFlow M v hv t ω_ring) c a b)
        (subcellSqrtDeriv M C h T v hv ω_ring c a b) 0 := fun a b => by
      have h1 := ringSmooth_hasDerivAt_ringRot M v hv (hC_sm a b) ω_ring 0
      simpa [ringRotFlow_zero, subcellSqrtDeriv, Matrix.of_apply] using h1
    have hdE : ∀ a b, HasDerivAt (fun t : ℝ => E_mat (ringRotFlow M v hv t ω_ring) a b)
        (subcellSqrtResidualDeriv M C h T u v hu hv u_anc ω_ring c a b) 0 := fun a b => by
      have h1 := ringSmooth_hasDerivAt_ringRot M v hv (hE_sm a b) ω_ring 0
      simpa [ringRotFlow_zero, subcellSqrtResidualDeriv, E_mat, Ac, Matrix.of_apply] using h1
    have hdQ_ij : HasDerivAt (fun t : ℝ => -Q_mat (ringRotFlow M v hv t ω_ring) i j) (-dQ i j) 0 := by
      have h1 := ringSmooth_hasDerivAt_ringRot M v hv (hQ_sm i j) ω_ring 0
      simpa [ringRotFlow_zero, dQ, Matrix.of_apply] using h1.fun_neg
    have hLHS : HasDerivAt (fun t : ℝ =>
        (subcellSqrtMat M C h T (ringRotFlow M v hv t ω_ring) c * E_mat (ringRotFlow M v hv t ω_ring) +
         E_mat (ringRotFlow M v hv t ω_ring) * subcellSqrtMat M C h T (ringRotFlow M v hv t ω_ring) c) i j)
        ((∑ k, (subcellSqrtDeriv M C h T v hv ω_ring c i k * E_mat ω_ring k j +
           subcellSqrtMat M C h T ω_ring c i k * subcellSqrtResidualDeriv M C h T u v hu hv u_anc ω_ring c k j)) +
         (∑ k, (subcellSqrtResidualDeriv M C h T u v hu hv u_anc ω_ring c i k * subcellSqrtMat M C h T ω_ring c k j +
           E_mat ω_ring i k * subcellSqrtDeriv M C h T v hv ω_ring c k j))) 0 := by
      simp only [Matrix.add_apply, Matrix.mul_apply]
      refine (HasDerivAt.fun_sum fun k _ => ?_).fun_add (HasDerivAt.fun_sum fun k _ => ?_)
      · simpa [ringRotFlow_zero] using (hdC i k).fun_mul (hdE k j)
      · simpa [ringRotFlow_zero] using (hdE i k).fun_mul (hdC k j)
    have hfun : (fun t : ℝ =>
        (subcellSqrtMat M C h T (ringRotFlow M v hv t ω_ring) c * E_mat (ringRotFlow M v hv t ω_ring) +
         E_mat (ringRotFlow M v hv t ω_ring) * subcellSqrtMat M C h T (ringRotFlow M v hv t ω_ring) c) i j) =
        fun t => -Q_mat (ringRotFlow M v hv t ω_ring) i j := funext fun t => by
      have h1 := congrFun (congrFun (hCE_eq (ringRotFlow M v hv t ω_ring)) i) j
      simpa [Matrix.neg_apply] using h1
    rw [hfun] at hLHS
    have heq := hLHS.unique hdQ_ij
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at heq
    linarith only [heq]
  -- Step 2: Apply `sylvester_sqrt_second_deriv_bound`!
  have hCge : ∀ x : Fin (2 * M.dim) → ℝ,
      (∑ i : Fin (2 * M.dim), x i ^ 2) ≤
        ∑ i : Fin (2 * M.dim), x i * ((subcellSqrtMat M C h T ω_ring c).mulVec x i) := fun x => by
    simpa only [dotProduct, sq] using hspec.2.2.1 ω_ring x
  have hsylv_bd := sylvester_sqrt_second_deriv_bound
    (subcellSqrtMat M C h T ω_ring c)
    (subcellSqrtResidualDeriv M C h T u v hu hv u_anc ω_ring c) dQ
    (subcellSqrtDeriv M C h T v hv ω_ring c) (E_mat ω_ring)
    (hspec.1 ω_ring) hCge hsylv2
  -- Step 3: Bound `‖∂_v C_c‖_HS * ‖E_c(u)‖_HS`!
  have hdC_le : Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T v hv ω_ring c)) ≤
      (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2) * V := by
    have hb := hdC_bd β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup v hv hv_bdry ω_ring c
    dsimp only at hb
    have hm := (hM_mono C_8c hC8c_pos.le (le_trans (le_max_left _ _) (le_max_right _ _))).2.1
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2 * (M.dim : ℝ)) * 16)) hV_nn
    linarith only [hb, hstep]
  have hE_le : Real.sqrt (realFrobNormSq (E_mat ω_ring)) ≤ E_sc * G_u := by
    have hb := hE_bd β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup u hu hu_bdry ω_ring c
    dsimp only at hb
    have hm := (hM_mono C_8d hC8d_pos.le (le_trans (le_max_right _ _) (le_max_right _ _))).2.1
    have hstep : (2 * (M.dim : ℝ)) * (48 * (4 * β * Real.sqrt (M.repDim : ℝ) +
        C_8d * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) *
        (1 + (4 * β * Real.sqrt (M.repDim : ℝ) + C_8d * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) +
        8 * (2 * (M.dim : ℝ)) * H_sc) ≤ E_sc := by
      dsimp only [E_sc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 48)]
    exact le_trans hb (mul_le_mul_of_nonneg_right hstep hGu_nn)
  -- Step 4: Bound `‖dQ‖_HS` uniformly across interior AND boundary-touching subcells!
  have hlie_add : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (X + Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.add_mem _ (hspan X hX.1 hX.2) (hspan Y hY.1 hY.2))
  have hlie_sub : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (X - Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.sub_mem _ (hspan X hX.1 hX.2) (hspan Y hY.1 hY.2))
  have hlie_smul : ∀ (r : ℝ) X, IsInLieAlg M X → IsInLieAlg M ((r : ℂ) • X) := fun r X hX =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.smul_mem _ r (hspan X hX.1 hX.2))
  have hlie_ad : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (matAd X Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (matAd_mem_span_of_closed T hclosed (hspan X hX.1 hX.2) (hspan Y hY.1 hY.2))
  have hbasis_lie : ∀ i : Fin (2 * M.dim),
      IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).1 ∧
      IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).2 := fun i => by
    unfold basisPair
    have hT : IsInLieAlg M (T (finProdFinEquiv.symm i).2) := ⟨hskew _, hexp _⟩
    have h0 : IsInLieAlg M 0 := mem_span_isInLieAlg M T hskew horth hexp (Submodule.zero_mem _)
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hd2_entry : ∀ (w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hw : ∀ x, IsInLieAlg M (w x)),
      (∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L → w (subcellShiftSite R c q) = 0) →
      discreteGradField (R * L) w = discreteGradField (R * L) u →
      subcellSiteSup R L c w ≤ 2 * G_u →
      ∀ i j : Fin (2 * M.dim),
        |ringDeriv M v hv (fun ω => subcellHessianDeriv M C T w hw ω c i j) ω_ring| ≤
          1920 * M_sc * (1 + M_sc ^ 3) * G_u * V := by
    intro w hw hmw hdw hsupw i j
    have hmv := subcell_hmatch_of_bdry hR hL c v hv_bdry
    have hcell_eq : (fun ω => subcellHessianDeriv M C T w hw ω c i j) =
        ringDeriv M w hw (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
          (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)) := by
      funext ω; unfold subcellHessianDeriv; simp only [Matrix.of_apply]
      congr 1; funext ω'; simp only [cellHessianMat, Matrix.of_apply]
      exact (pinnedCellFieldHessianBilin_const M _ _ _ _ _).symm
    rw [hcell_eq]
    have hbd := hd2_bd β hβ R L hR hL C c w v
      (fun _ => (basisPair T (finProdFinEquiv.symm i)).1) (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
      (fun _ => (basisPair T (finProdFinEquiv.symm j)).1) (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)
      hw hv hmw hmv (fun _ => (hbasis_lie i).1) (fun _ => (hbasis_lie i).2)
      (fun _ => (hbasis_lie j).1) (fun _ => (hbasis_lie j).2)
      (fun _ => hlie_ad _ _ (hbasis_lie i).1 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
      (fun _ => hlie_ad _ _ (hbasis_lie i).2 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
      (fun _ => hlie_ad _ _ (hbasis_lie j).1 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
      (fun _ => hlie_ad _ _ (hbasis_lie j).2 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
      (fun _ => hlie_ad _ _ (hbasis_lie i).1 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hbasis_lie i).2 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hbasis_lie j).1 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hbasis_lie j).2 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hlie_ad _ _ (hbasis_lie i).1 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
        (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hlie_ad _ _ (hbasis_lie i).2 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
        (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hlie_ad _ _ (hbasis_lie j).1 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
        (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hlie_ad _ _ (hbasis_lie j).2 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
        (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_smul _ _ (hlie_sub _ _ (hw _) (hw _)))
      (fun _ => hlie_smul _ _ (hlie_sub _ _ (hw _) (hw _)))
      (fun _ => hlie_smul _ _ (hlie_sub _ _ (hv _) (hv _)))
      (fun _ => hlie_smul _ _ (hlie_sub _ _ (hv _) (hv _)))
      (fun _ => hlie_ad _ _ (hlie_smul _ _ (hlie_sub _ _ (hw _) (hw _))) (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      (fun _ => hlie_ad _ _ (hlie_smul _ _ (hlie_sub _ _ (hw _) (hw _))) (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
      ω_ring
    dsimp only at hbd
    rw [hdw] at hbd
    have hm := (hM_mono C_8a hC8a_pos.le (le_trans (le_max_left _ _) (le_max_left _ _))).2.2
    have h1 : staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
        staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
          (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) ≤ 1 := by
      have hm1 := mul_le_mul (basisPair_norm_le_one M (R := R) T horth i)
        (basisPair_norm_le_one M (R := R) T horth j) (staggeredCellC1Norm_nonneg R _ _) (by norm_num)
      linarith only [hm1]
    have hsum3 : subcellSiteSup R L c w + G_u ≤ 3 * G_u := by linarith only [hsupw]
    have hm0_nn : 0 ≤ 640 * (4 * β * Real.sqrt (M.repDim : ℝ) +
        C_8a * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) *
        (1 + (4 * β * Real.sqrt (M.repDim : ℝ) + C_8a * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 3) := by positivity
    have hstep1 : 640 * (4 * β * Real.sqrt (M.repDim : ℝ) +
        C_8a * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) *
        (1 + (4 * β * Real.sqrt (M.repDim : ℝ) + C_8a * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 3) ≤
        640 * M_sc * (1 + M_sc ^ 3) := by
      have := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 640)
      linarith only [this]
    have hstep2 := mul_le_mul hstep1 h1 (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _)) (by positivity)
    have hstep3 := mul_le_mul hstep2 hsum3 (add_nonneg (subcellSiteSup_nonneg R L c w) hGu_nn) (by positivity)
    have hstep4 := mul_le_mul_of_nonneg_right hstep3 hV_nn
    linarith only [hbd, hstep4]
  have hdQ_le : Real.sqrt (realFrobNormSq dQ) ≤
      ((2 * (M.dim : ℝ)) * 1920 * M_sc * (1 + M_sc ^ 3) +
       (2 * (M.dim : ℝ)) ^ 2 * 512 * M_sc * (1 + M_sc ^ 2)) * G_u * V := by
    by_cases hc : interiorSubcell L c
    · -- Case 1: Interior subcell (`Q_mat ω = subcellHessianDeriv M C T (u - U₀) ... ω c` for ALL `ω`!)
      set w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x => u x - U₀
      have hw : ∀ x, IsInLieAlg M (w x) := fun x => hlie_sub _ _ (hu x) (hu _)
      have hQ_eq : ∀ ω, Q_mat ω = subcellHessianDeriv M C T w hw ω c := fun ω => by
        dsimp only [Q_mat, Ac]
        rw [← subcellHessianDeriv_constRot_eq_comm M hR C T hskew horth hexp hspan c hc U₀ (hu _) ω]
        ext i j; simp only [Matrix.sub_apply, subcellHessianDeriv, Matrix.of_apply]
        exact (ringDeriv_sub M u (fun _ => U₀) hu (fun _ => hu _) hw
          (ringSmooth_cellHessianMat M C T c i j) ω).symm
      have hdSw_eq : discreteGradField (R * L) w = discreteGradField (R * L) u := by
        unfold discreteGradField; ext p i j <;> simp [w]
      have hosc : subcellSiteSup R L c w ≤ 2 * G_u := by
        have h := subcell_u_osc_le_grad hR hL c u
        dsimp only [G_u, w]; linarith only [h]
      have hent : ∀ i j, |dQ i j| ≤ 1920 * M_sc * (1 + M_sc ^ 3) * G_u * V := fun i j => by
        have hfun : (fun ω => Q_mat ω i j) = fun ω => subcellHessianDeriv M C T w hw ω c i j :=
          funext fun ω => congrFun (congrFun (hQ_eq ω) i) j
        dsimp only [dQ]; simp only [Matrix.of_apply]; rw [hfun]
        exact hd2_entry w hw (subcell_hmatch_of_interior hR c hc w) hdSw_eq hosc i j
      have hf := frob_le_of_entry_bound dQ (by positivity) hent
      push_cast at hf
      have hextra : 0 ≤ (2 * (M.dim : ℝ)) ^ 2 * 512 * M_sc * (1 + M_sc ^ 2) * G_u * V := by positivity
      linarith only [hf, hextra]
    · -- Case 2: Boundary-touching subcell (`dQ = ∂_v ∂_u H_c - [A_c, ∂_v H_c]`)
      let d2H : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ := Matrix.of fun i j =>
        ringDeriv M v hv (fun ω => subcellHessianDeriv M C T u hu ω c i j) ω_ring
      let dH_v := subcellHessianDeriv M C T v hv ω_ring c
      have hdQ_eq : dQ = d2H - (Ac * dH_v - dH_v * Ac) := by
        ext i j; simp only [dQ, d2H, dH_v, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
        have hd1 := ringSmooth_hasDerivAt_ringRot M v hv (ringSmooth_subcellHessianDeriv M C T u hu c i j) ω_ring 0
        have hd2 : HasDerivAt (fun t : ℝ => ∑ k, Ac i k * cellHessianMat M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c) T k j)
            (∑ k, Ac i k * subcellHessianDeriv M C T v hv ω_ring c k j) 0 :=
          HasDerivAt.fun_sum fun k _ => by
            have h1 := ringSmooth_hasDerivAt_ringRot M v hv (ringSmooth_cellHessianMat M C T c k j) ω_ring 0
            simpa [ringRotFlow_zero, subcellHessianDeriv, Matrix.of_apply] using h1.const_mul (Ac i k)
        have hd3 : HasDerivAt (fun t : ℝ => ∑ k, cellHessianMat M (restrictSubcell C (ringRotFlow M v hv t ω_ring) c) T i k * Ac k j)
            (∑ k, subcellHessianDeriv M C T v hv ω_ring c i k * Ac k j) 0 :=
          HasDerivAt.fun_sum fun k _ => by
            have h1 := ringSmooth_hasDerivAt_ringRot M v hv (ringSmooth_cellHessianMat M C T c i k) ω_ring 0
            simpa [ringRotFlow_zero, subcellHessianDeriv, Matrix.of_apply] using h1.mul_const (Ac k j)
        simp only [ringRotFlow_zero] at hd1
        have htot := hd1.fun_sub (hd2.fun_sub hd3)
        exact htot.deriv
      have hbdry_u : subcellSiteSup R L c u ≤ 2 * G_u := by
        have h := subcell_u_bdry_le_grad hR hL c hc u hu_bdry
        dsimp only [G_u]; linarith only [h]
      have hd2H_le : Real.sqrt (realFrobNormSq d2H) ≤ (2 * (M.dim : ℝ)) * 1920 * M_sc * (1 + M_sc ^ 3) * G_u * V := by
        have hf := frob_le_of_entry_bound d2H (by positivity)
          (hd2_entry u hu (subcell_hmatch_of_bdry hR hL c u hu_bdry) rfl hbdry_u)
        push_cast at hf; linarith only [hf]
      have hAc_le : Real.sqrt (realFrobNormSq Ac) ≤ 4 * (2 * (M.dim : ℝ)) * G_u := by
        have h0 : Real.sqrt (frobNormSq U₀) ≤ subcellSiteSup R L c u :=
          le_subcellSiteSup (u := u) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
        have h1 := adMatrix_frob_le M T horth U₀
        have h2 := mul_le_mul_of_nonneg_left (le_trans h0 hbdry_u) (by positivity : 0 ≤ 2 * (2 * (M.dim : ℝ)))
        linarith only [h1, h2]
      have hdHv_le : Real.sqrt (realFrobNormSq dH_v) ≤ (2 * (M.dim : ℝ)) * 32 * M_sc * (1 + M_sc ^ 2) * V := by
        have hent_v : ∀ i j, |dH_v i j| ≤ 32 * M_sc * (1 + M_sc ^ 2) * V := by
          intro i j
          have hcell_eq : (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) =
              fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
                (fun _ => (basisPair T (finProdFinEquiv.symm i)).1) (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
                (fun _ => (basisPair T (finProdFinEquiv.symm j)).1) (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) := by
            funext ω; simp only [cellHessianMat, Matrix.of_apply]
            exact (pinnedCellFieldHessianBilin_const M _ _ _ _ _).symm
          dsimp only [dH_v]; unfold subcellHessianDeriv
          change |ringDeriv M v hv (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) ω_ring| ≤ _
          rw [hcell_eq]
          have hbd := hd1_bd β hβ R L hR hL C c v
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).1) (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).1) (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)
            hv (subcell_hmatch_of_bdry hR hL c v hv_bdry)
            (fun _ => (hbasis_lie i).1) (fun _ => (hbasis_lie i).2)
            (fun _ => (hbasis_lie j).1) (fun _ => (hbasis_lie j).2)
            (fun _ => hlie_ad _ _ (hbasis_lie i).1 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
            (fun _ => hlie_ad _ _ (hbasis_lie i).2 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
            (fun _ => hlie_ad _ _ (hbasis_lie j).1 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
            (fun _ => hlie_ad _ _ (hbasis_lie j).2 (hlie_smul _ _ (hlie_add _ _ (hv _) (hv _))))
            (fun _ => hlie_smul _ _ (hlie_sub _ _ (hv _) (hv _)))
            (fun _ => hlie_smul _ _ (hlie_sub _ _ (hv _) (hv _))) ω_ring
          dsimp only at hbd
          have hm := (hM_mono C_8b hC8b_pos.le (le_trans (le_max_right _ _) (le_max_left _ _))).2.1
          have h1 : staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
                (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
              staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
                (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) ≤ 1 := by
            have hm1 := mul_le_mul (basisPair_norm_le_one M (R := R) T horth i)
              (basisPair_norm_le_one M (R := R) T horth j) (staggeredCellC1Norm_nonneg R _ _) (by norm_num)
            linarith only [hm1]
          have hstep1 : 32 * (4 * β * Real.sqrt (M.repDim : ℝ) +
              C_8b * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) *
              (1 + (4 * β * Real.sqrt (M.repDim : ℝ) + C_8b * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) ≤
              32 * M_sc * (1 + M_sc ^ 2) := by
            have := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 32); linarith only [this]
          have hstep2 := mul_le_mul_of_nonneg_right
            (mul_le_mul hstep1 h1 (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _)) (by positivity)) hV_nn
          linarith only [hbd, hstep2]
        have hf := frob_le_of_entry_bound dH_v (by positivity) hent_v
        push_cast at hf; linarith only [hf]
      have hcomm_le : Real.sqrt (realFrobNormSq (Ac * dH_v - dH_v * Ac)) ≤
          (2 * (M.dim : ℝ)) ^ 2 * 256 * M_sc * (1 + M_sc ^ 2) * G_u * V := by
        have htri := sqrt_realFrobNormSq_sub_le (Ac * dH_v) (dH_v * Ac)
        have hm1 : Real.sqrt (realFrobNormSq (Ac * dH_v)) ≤ Real.sqrt (realFrobNormSq Ac) * Real.sqrt (realFrobNormSq dH_v) := by
          rw [← Real.sqrt_mul (realFrobNormSq_nonneg _)]; exact Real.sqrt_le_sqrt (realFrobNormSq_mul_le _ _)
        have hm2 : Real.sqrt (realFrobNormSq (dH_v * Ac)) ≤ Real.sqrt (realFrobNormSq Ac) * Real.sqrt (realFrobNormSq dH_v) := by
          rw [mul_comm (Real.sqrt (realFrobNormSq Ac)), ← Real.sqrt_mul (realFrobNormSq_nonneg _)]
          exact Real.sqrt_le_sqrt (realFrobNormSq_mul_le _ _)
        have hprod := mul_le_mul hAc_le hdHv_le (Real.sqrt_nonneg _) (by positivity)
        have h2p : 2 * (4 * (2 * (M.dim : ℝ)) * G_u * ((2 * (M.dim : ℝ)) * 32 * M_sc * (1 + M_sc ^ 2) * V)) =
            (2 * (M.dim : ℝ)) ^ 2 * 256 * M_sc * (1 + M_sc ^ 2) * G_u * V := by ring
        linarith only [htri, hm1, hm2, hprod, h2p]
      rw [hdQ_eq]
      have htri := sqrt_realFrobNormSq_sub_le d2H (Ac * dH_v - dH_v * Ac)
      have hextra : 0 ≤ (2 * (M.dim : ℝ)) ^ 2 * 256 * M_sc * (1 + M_sc ^ 2) * G_u * V := by positivity
      linarith only [htri, hd2H_le, hcomm_le, hextra]
  -- Step 5: Combine `2 ‖∂_v E_c‖ ≤ ‖dQ‖ + 2 ‖∂_v C_c‖ ‖E_c‖`!
  have hprod_CE : 2 * Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T v hv ω_ring c)) *
      Real.sqrt (realFrobNormSq (E_mat ω_ring)) ≤
      2 * ((2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2) * E_sc) * G_u * V := by
    have hp := mul_le_mul hdC_le hE_le (Real.sqrt_nonneg _) (by positivity)
    have hr : 2 * ((2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2) * V * (E_sc * G_u)) =
        2 * ((2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2) * E_sc) * G_u * V := by ring
    linarith only [hp, hr]
  dsimp only
  have hgoal_ring :
      2 * ((2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
        (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) +
        16 * M_sc * (1 + M_sc ^ 2) * E_sc) * G_u * V) =
      ((2 * (M.dim : ℝ)) * 1920 * M_sc * (1 + M_sc ^ 3) +
       (2 * (M.dim : ℝ)) ^ 2 * 512 * M_sc * (1 + M_sc ^ 2)) * G_u * V +
      2 * ((2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2) * E_sc) * G_u * V := by ring
  linarith only [hsylv_bd, hdQ_le, hprod_CE, hgoal_ring]

/-! ### 3. Concrete `t = 2` Pointwise Bound on `|D_w D_v R_det(u, F)|` (`v1.tex:492–505`) -/

/-- Exact `t = 2` deterministic bound (`eq:res1` at `t = 2`, needed for `B_3_err`, `B_4_err`, `B_5`):
`|D_w D_v R_det(u, F)(p)|` bounded pointwise in `ω_ring` from `abs_subcellFieldHessianBilin_deriv2_le_of_liu_5_1`,
retaining the subcell oscillation in BOTH bilinear discrepancy terms! -/
public theorem abs_jointDeriv_jointDeriv_jointDerivRDet_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_8 : ℝ, 0 < C_8 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L)) (h : ℝ)
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hskew : ∀ a, (T a)ᴴ = -T a)
        (_horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (_hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (_hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (u v w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hv : ∀ x, IsInLieAlg M (v x)) (hw : ∀ x, IsInLieAlg M (w x))
        (_hv_bdry : ∀ x ∈ cellBoundary (R * L), v x = 0)
        (_hw_bdry : ∀ x ∈ cellBoundary (R * L), w x = 0)
        (v_anc w_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (dSv_anc dSw_anc dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
        (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hdSu₁ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e))
        (_hdSu₂ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e))
        (_hF₁ : ∀ e, IsInLieAlg M (F₁ e)) (_hF₂ : ∀ e, IsInLieAlg M (F₂ e))
        (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)),
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        |jointDeriv M C h T w hw w_anc dSw_anc
          (jointDeriv M C h T v hv v_anc dSv_anc
            (fun q => jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ q.1)) p| ≤
          640 * M_sc * (1 + M_sc ^ 3) *
            (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (staggeredCellC1Norm R
                  (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
                  (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
               staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R
                  (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
                  (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
              (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
                (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
                (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) *
              (subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
                (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
                (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q)))) := by
  obtain ⟨C_8, hC8_pos, hd2_bd⟩ := abs_subcellFieldHessianBilin_deriv2_le_of_liu_5_1 M hM hLiu
  refine ⟨C_8, hC8_pos, fun β hβ R L hR hL C h T hskew horth hexp hspan hclosed
      u v w hv hw hv_bdry hw_bdry v_anc w_anc dSv_anc dSw_anc dSu_anc F_anc F₁ F₂ hdSu₁ hdSu₂ hF₁ hF₂ p => ?_⟩
  have hD1_ring : jointDeriv M C h T v hv v_anc dSv_anc
        (fun q => jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ q.1) =
      fun q => ringDeriv M v hv (jointDerivRDet M C T u dSu_anc F_anc F₁ F₂) q.1 :=
    funext fun q => jointDeriv_of_ringOnly M C h T v hv v_anc dSv_anc _ q
  rw [hD1_ring, jointDeriv_of_ringOnly]
  have hmem_span : ∀ X, IsInLieAlg M X → X ∈ Submodule.span ℝ (Set.range T) := fun X hX => hspan X hX.1 hX.2
  have hlie_add : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (X + Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.add_mem _ (hmem_span X hX) (hmem_span Y hY))
  have hlie_sub : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (X - Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.sub_mem _ (hmem_span X hX) (hmem_span Y hY))
  have hlie_smul : ∀ (r : ℝ) X, IsInLieAlg M X → IsInLieAlg M ((r : ℂ) • X) := fun r X hX =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.smul_mem _ r (hmem_span X hX))
  have hlie_ad : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (matAd X Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (matAd_mem_span_of_closed T hclosed (hmem_span X hX) (hmem_span Y hY))
  have hlc_lie : ∀ a : Fin 2 × Fin M.dim → ℝ,
      IsInLieAlg M (linCombPair T a).1 ∧ IsInLieAlg M (linCombPair T a).2 := fun a => by
    unfold linCombPair; constructor <;> dsimp only <;>
      refine mem_span_isInLieAlg M T hskew horth hexp (Submodule.sum_mem _ fun b _ => ?_)
    · change (a (0, b) : ℝ) • T b ∈ Submodule.span ℝ (Set.range T)
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))
    · change (a (1, b) : ℝ) • T b ∈ Submodule.span ℝ (Set.range T)
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))
  have hB_lie : ∀ (z : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (_hz : ∀ x, IsInLieAlg M (z x))
      (A₁ A₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ e, IsInLieAlg M (A₁ e)) → (∀ e, IsInLieAlg M (A₂ e)) →
      (∀ e, IsInLieAlg M ((endpointAvgBracketField z A₁ A₂).1 e)) ∧
      (∀ e, IsInLieAlg M ((endpointAvgBracketField z A₁ A₂).2 e)) := fun z hz A₁ A₂ hA₁ hA₂ => by
    unfold endpointAvgBracketField
    exact ⟨fun e => hlie_ad _ _ (hA₁ e) (hlie_smul _ _ (hlie_add _ _ (hz _) (hz _))),
           fun e => hlie_ad _ _ (hA₂ e) (hlie_smul _ _ (hlie_add _ _ (hz _) (hz _)))⟩
  have hdS_lie : ∀ (z : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (_hz : ∀ x, IsInLieAlg M (z x)),
      (∀ e, IsInLieAlg M ((discreteGradField (R * L) z).1 e)) ∧
      (∀ e, IsInLieAlg M ((discreteGradField (R * L) z).2 e)) := fun z hz => by
    unfold discreteGradField
    exact ⟨fun e => hlie_smul _ _ (hlie_sub _ _ (hz _) (hz _)),
           fun e => hlie_smul _ _ (hlie_sub _ _ (hz _) (hz _))⟩
  -- Split each subcell term of `jointDerivRDet` as sum of two bilinear forms (for EVERY `ω`)
  have hcell_split : ∀ (c : Fin L × Fin L) (ω : {x // x ∈ ringSites R L} → M.G),
      (pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) -
        dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
          ((cellHessianMat M (restrictSubcell C ω c) T).mulVec ((dSu_anc c) ∘ finProdFinEquiv.symm))) =
      pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
      pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
          (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2) := fun c ω => by
    rw [cellHessianMat_quad_eq_pinnedCellHessianBilin, ← pinnedCellFieldHessianBilin_const]
    have hL1 := pinnedCellFieldHessianBilin_sum_left M (restrictSubcell C ω c) (ι := Fin 2)
      (fun i => if i = 0 then (1 : ℝ) else -1)
      (fun i q => if i = 0 then (discreteGradField (R * L) u).1 (subcellShiftSite R c q) else (linCombPair T (dSu_anc c)).1)
      (fun i q => if i = 0 then (discreteGradField (R * L) u).2 (subcellShiftSite R c q) else (linCombPair T (dSu_anc c)).2)
      (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
    simp_rw [Fin.sum_univ_two] at hL1
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      one_mul, neg_mul, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at hL1
    have hR1 := pinnedCellFieldHessianBilin_sum_left M (restrictSubcell C ω c) (ι := Fin 2)
      (fun i => if i = 0 then (1 : ℝ) else -1)
      (fun i q => if i = 0 then F₁ (subcellShiftSite R c q) else (linCombPair T (F_anc c)).1)
      (fun i q => if i = 0 then F₂ (subcellShiftSite R c q) else (linCombPair T (F_anc c)).2)
      (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
    simp_rw [Fin.sum_univ_two] at hR1
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      one_mul, neg_mul, Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at hR1
    have hsym : ∀ A₁ A₂ B₁ B₂,
        pinnedCellFieldHessianBilin M (restrictSubcell C ω c) A₁ A₂ B₁ B₂ =
        pinnedCellFieldHessianBilin M (restrictSubcell C ω c) B₁ B₂ A₁ A₂ := fun A₁ A₂ B₁ B₂ => by
      simp_rw [pinnedCellFieldHessianBilin_eq_split]
      have hK : pinnedCellFieldContactBilin M (restrictSubcell C ω c) A₁ A₂ B₁ B₂ =
          pinnedCellFieldContactBilin M (restrictSubcell C ω c) B₁ B₂ A₁ A₂ := by
        funext ω'; unfold pinnedCellFieldContactBilin; congr 1; congr 1
        · refine Finset.sum_congr rfl fun e _ => by rw [add_comm (A₁ e * B₁ e)]
        · refine Finset.sum_congr rfl fun e _ => by rw [add_comm (A₂ e * B₂ e)]
      have hmul : (fun ω' => pinnedCellCurrentOfField M (restrictSubcell C ω c) A₁ A₂ ω' *
            pinnedCellCurrentOfField M (restrictSubcell C ω c) B₁ B₂ ω') =
          fun ω' => pinnedCellCurrentOfField M (restrictSubcell C ω c) B₁ B₂ ω' *
            pinnedCellCurrentOfField M (restrictSubcell C ω c) A₁ A₂ ω' := funext fun _ => mul_comm _ _
      rw [hK, hmul]; ring
    have hs1 := hsym (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
      (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
      (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)
    have hs2 := hsym (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
      (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
    have hs3 := hsym (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
      (fun _ => (linCombPair T (F_anc c)).1) (fun _ => (linCombPair T (F_anc c)).2)
    linarith only [hL1, hR1, hs1, hs2, hs3]
  -- Differentiability along `w` of `ringDeriv v (H_c(A, B))` via public `hasDerivAt_*` theorems
  have hdiff_H : ∀ (c : Fin L × Fin L) (A₁ A₂ B₁ B₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      HasDerivAt (fun t : ℝ => ringDeriv M v hv (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
          (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q))) (ringRotFlow M w hw t p.1))
        (ringDeriv M w hw (ringDeriv M v hv (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          (fun q => A₁ (subcellShiftSite R c q)) (fun q => A₂ (subcellShiftSite R c q))
          (fun q => B₁ (subcellShiftSite R c q)) (fun q => B₂ (subcellShiftSite R c q)))) p.1) 0 := by
    intro c A₁ A₂ B₁ B₂
    have hmv := subcell_hmatch_of_bdry hR hL c v hv_bdry
    have hmw := subcell_hmatch_of_bdry hR hL c w hw_bdry
    set A₁c := fun q => A₁ (subcellShiftSite R c q)
    set A₂c := fun q => A₂ (subcellShiftSite R c q)
    set B₁c := fun q => B₁ (subcellShiftSite R c q)
    set B₂c := fun q => B₂ (subcellShiftSite R c q)
    set dSv₁ := (discreteGradField (R * L) v).1
    set dSv₂ := (discreteGradField (R * L) v).2
    set dSv₁c := fun q => dSv₁ (subcellShiftSite R c q)
    set dSv₂c := fun q => dSv₂ (subcellShiftSite R c q)
    set BvA₁ := (endpointAvgBracketField v A₁ A₂).1
    set BvA₂ := (endpointAvgBracketField v A₁ A₂).2
    set BvB₁ := (endpointAvgBracketField v B₁ B₂).1
    set BvB₂ := (endpointAvgBracketField v B₁ B₂).2
    set BvA₁c := fun q => BvA₁ (subcellShiftSite R c q)
    set BvA₂c := fun q => BvA₂ (subcellShiftSite R c q)
    set BvB₁c := fun q => BvB₁ (subcellShiftSite R c q)
    set BvB₂c := fun q => BvB₂ (subcellShiftSite R c q)
    set KH := fun x => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (A₁c x * B₁c x + B₁c x * A₁c x)
    set KV := fun x => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (A₂c x * B₂c x + B₂c x * A₂c x)
    set K' := subcellBondSumRotDeriv R c v KH KV
    set KVA_H := fun x => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₁c x * A₁c x + A₁c x * dSv₁c x)
    set KVA_V := fun x => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₂c x * A₂c x + A₂c x * dSv₂c x)
    set KVB_H := fun x => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₁c x * B₁c x + B₁c x * dSv₁c x)
    set KVB_V := fun x => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSv₂c x * B₂c x + B₂c x * dSv₂c x)
    have hE_add : ∀ (Cω : PinnedCellData M β R) (f g : LatticeConfig M.G → ℝ),
        Continuous (fun η => f (Cω.extendConfig η)) → Continuous (fun η => g (Cω.extendConfig η)) →
        pinnedCellExpect M Cω (fun x => f x + g x) = pinnedCellExpect M Cω f + pinnedCellExpect M Cω g := by
      intro Cω f g hf hg
      have hB : Continuous (pinnedCellBoltzmann M Cω) := by
        refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => Cω) id
          (fun _ => continuous_const) (fun _ => continuous_const) fun q => by
          unfold PinnedCellData.extendConfig
          by_cases hq : q ∈ cellInterior R
          · simp only [hq, ↓reduceDIte]; exact continuous_apply (⟨q, hq⟩ : {x // x ∈ cellInterior R})
          · simp only [hq, ↓reduceDIte]; exact continuous_const
      unfold pinnedCellExpect
      have hrew : (fun η => pinnedCellBoltzmann M Cω η * (f (Cω.extendConfig η) + g (Cω.extendConfig η))) =
          fun η => pinnedCellBoltzmann M Cω η * f (Cω.extendConfig η) +
            pinnedCellBoltzmann M Cω η * g (Cω.extendConfig η) := funext fun _ => by ring
      have hI1 : Integrable (fun η => pinnedCellBoltzmann M Cω η * f (Cω.extendConfig η))
          (M.productHaar {x // x ∈ cellInterior R}) :=
        (hB.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun η => pinnedCellBoltzmann M Cω η * g (Cω.extendConfig η))
          (M.productHaar {x // x ∈ cellInterior R}) :=
        (hB.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hrew, integral_add hI1 hI2]; ring
    have hE_cmul : ∀ (Cω : PinnedCellData M β R) (a : ℝ) (f : LatticeConfig M.G → ℝ),
        pinnedCellExpect M Cω (fun x => a * f x) = a * pinnedCellExpect M Cω f := fun Cω a f => by
      unfold pinnedCellExpect
      have hrew : (fun η => pinnedCellBoltzmann M Cω η * (a * f (Cω.extendConfig η))) =
          fun η => a * (pinnedCellBoltzmann M Cω η * f (Cω.extendConfig η)) := funext fun _ => by ring
      rw [hrew, integral_const_mul]; ring
    have hfun : (fun t : ℝ => ringDeriv M v hv (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          A₁c A₂c B₁c B₂c) (ringRotFlow M w hw t p.1)) =
        fun t =>
          let Cω := restrictSubcell C (ringRotFlow M w hw t p.1) c
          let XA := pinnedCellCurrentOfField M Cω A₁c A₂c
          let XB := pinnedCellCurrentOfField M Cω B₁c B₂c
          let XV := pinnedCellCurrentOfField M Cω dSv₁c dSv₂c
          let XBvA := pinnedCellCurrentOfField M Cω BvA₁c BvA₂c
          let XBvB := pinnedCellCurrentOfField M Cω BvB₁c BvB₂c
          (pinnedCellExpect M Cω (pinnedCellBondSum M Cω K'.1 K'.2) -
            (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KH KV x * XV x) -
              pinnedCellExpect M Cω (pinnedCellBondSum M Cω KH KV) * pinnedCellExpect M Cω XV)) -
          ((pinnedCellExpect M Cω (fun x => XBvA x * XB x) +
            (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KVA_H KVA_V x * XB x) +
            pinnedCellExpect M Cω (fun x => XA x * XBvB x) +
            (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KVB_H KVB_V x * XA x)) -
            (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => (XA x * XB x) * XV x) -
              pinnedCellExpect M Cω (fun x => XA x * XB x) * pinnedCellExpect M Cω XV)) +
          (((pinnedCellExpect M Cω XBvA + (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KVA_H KVA_V)) -
            (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => XA x * XV x) -
              pinnedCellExpect M Cω XA * pinnedCellExpect M Cω XV)) * pinnedCellExpect M Cω XB +
           pinnedCellExpect M Cω XA * ((pinnedCellExpect M Cω XBvB +
            (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KVB_H KVB_V)) -
            (L : ℝ)⁻¹ * (pinnedCellExpect M Cω (fun x => XB x * XV x) -
              pinnedCellExpect M Cω XB * pinnedCellExpect M Cω XV))) := by
      funext t
      set Cω := restrictSubcell C (ringRotFlow M w hw t p.1) c
      have hd := (hasDerivAt_subcellFieldHessianBilin_ringRot_gen M hR hL C c v A₁ A₂ B₁ B₂ hv hmv (ringRotFlow M w hw t p.1)).deriv
      change deriv (fun s : ℝ => pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M v hv s (ringRotFlow M w hw t p.1)) c) A₁c A₂c B₁c B₂c) 0 = _
      rw [hd]
      have hKVA_e : pinnedCellFieldContactBilin M Cω dSv₁c dSv₂c A₁c A₂c = pinnedCellBondSum M Cω KVA_H KVA_V :=
        funext fun x => pinnedCellFieldContactBilin_eq_bondSum M Cω dSv₁c dSv₂c A₁c A₂c x
      have hKVB_e : pinnedCellFieldContactBilin M Cω dSv₁c dSv₂c B₁c B₂c = pinnedCellBondSum M Cω KVB_H KVB_V :=
        funext fun x => pinnedCellFieldContactBilin_eq_bondSum M Cω dSv₁c dSv₂c B₁c B₂c x
      have hcA := continuous_pinnedCellCurrentOfField_ext M Cω A₁c A₂c
      have hcB := continuous_pinnedCellCurrentOfField_ext M Cω B₁c B₂c
      have hcBvA := continuous_pinnedCellCurrentOfField_ext M Cω BvA₁c BvA₂c
      have hcBvB := continuous_pinnedCellCurrentOfField_ext M Cω BvB₁c BvB₂c
      have hcKVA := continuous_pinnedCellBondSum_ext M Cω KVA_H KVA_V
      have hcKVB := continuous_pinnedCellBondSum_ext M Cω KVB_H KVB_V
      have h1 : pinnedCellExpect M Cω (fun x =>
          (pinnedCellCurrentOfField M Cω BvA₁c BvA₂c x + (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M Cω dSv₁c dSv₂c A₁c A₂c x) *
            pinnedCellCurrentOfField M Cω B₁c B₂c x +
          pinnedCellCurrentOfField M Cω A₁c A₂c x *
            (pinnedCellCurrentOfField M Cω BvB₁c BvB₂c x + (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M Cω dSv₁c dSv₂c B₁c B₂c x)) =
          pinnedCellExpect M Cω (fun x => pinnedCellCurrentOfField M Cω BvA₁c BvA₂c x * pinnedCellCurrentOfField M Cω B₁c B₂c x) +
          (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KVA_H KVA_V x * pinnedCellCurrentOfField M Cω B₁c B₂c x) +
          pinnedCellExpect M Cω (fun x => pinnedCellCurrentOfField M Cω A₁c A₂c x * pinnedCellCurrentOfField M Cω BvB₁c BvB₂c x) +
          (L : ℝ)⁻¹ * pinnedCellExpect M Cω (fun x => pinnedCellBondSum M Cω KVB_H KVB_V x * pinnedCellCurrentOfField M Cω A₁c A₂c x) := by
        rw [hKVA_e, hKVB_e]
        have hrew : (fun x =>
              (pinnedCellCurrentOfField M Cω BvA₁c BvA₂c x + (L : ℝ)⁻¹ * pinnedCellBondSum M Cω KVA_H KVA_V x) *
                pinnedCellCurrentOfField M Cω B₁c B₂c x +
              pinnedCellCurrentOfField M Cω A₁c A₂c x *
                (pinnedCellCurrentOfField M Cω BvB₁c BvB₂c x + (L : ℝ)⁻¹ * pinnedCellBondSum M Cω KVB_H KVB_V x)) =
            fun x =>
              ((pinnedCellCurrentOfField M Cω BvA₁c BvA₂c x * pinnedCellCurrentOfField M Cω B₁c B₂c x +
                (L : ℝ)⁻¹ * (pinnedCellBondSum M Cω KVA_H KVA_V x * pinnedCellCurrentOfField M Cω B₁c B₂c x)) +
               pinnedCellCurrentOfField M Cω A₁c A₂c x * pinnedCellCurrentOfField M Cω BvB₁c BvB₂c x) +
              (L : ℝ)⁻¹ * (pinnedCellBondSum M Cω KVB_H KVB_V x * pinnedCellCurrentOfField M Cω A₁c A₂c x) := funext fun _ => by ring
        rw [hrew,
          hE_add Cω _ _ (((hcBvA.mul hcB).add (continuous_const.mul (hcKVA.mul hcB))).add (hcA.mul hcBvB)) (continuous_const.mul (hcKVB.mul hcA)),
          hE_add Cω _ _ ((hcBvA.mul hcB).add (continuous_const.mul (hcKVA.mul hcB))) (hcA.mul hcBvB),
          hE_add Cω _ _ (hcBvA.mul hcB) (continuous_const.mul (hcKVA.mul hcB)), hE_cmul, hE_cmul]
      have h2 : pinnedCellExpect M Cω (fun x => pinnedCellCurrentOfField M Cω BvA₁c BvA₂c x +
            (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M Cω dSv₁c dSv₂c A₁c A₂c x) =
          pinnedCellExpect M Cω (pinnedCellCurrentOfField M Cω BvA₁c BvA₂c) +
          (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KVA_H KVA_V) := by
        rw [hKVA_e, hE_add Cω _ _ hcBvA (continuous_const.mul hcKVA), hE_cmul]
      have h3 : pinnedCellExpect M Cω (fun x => pinnedCellCurrentOfField M Cω BvB₁c BvB₂c x +
            (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M Cω dSv₁c dSv₂c B₁c B₂c x) =
          pinnedCellExpect M Cω (pinnedCellCurrentOfField M Cω BvB₁c BvB₂c) +
          (L : ℝ)⁻¹ * pinnedCellExpect M Cω (pinnedCellBondSum M Cω KVB_H KVB_V) := by
        rw [hKVB_e, hE_add Cω _ _ hcBvB (continuous_const.mul hcKVB), hE_cmul]
      dsimp only; rw [h1, h2, h3]
    have hdK' := hasDerivAt_subcellBondSum_ringRot_gen M hR hL C c w hw hmw p.1 K'.1 K'.2
    have hdK := hasDerivAt_subcellBondSum_ringRot_gen M hR hL C c w hw hmw p.1 KH KV
    have hdKVA := hasDerivAt_subcellBondSum_ringRot_gen M hR hL C c w hw hmw p.1 KVA_H KVA_V
    have hdKVB := hasDerivAt_subcellBondSum_ringRot_gen M hR hL C c w hw hmw p.1 KVB_H KVB_V
    have hdKXV := hasDerivAt_subcellBondCurrentProd_ringRot_gen M hR hL C c w dSv₁ dSv₂ hw hmw p.1 KH KV
    have hdKVAB := hasDerivAt_subcellBondCurrentProd_ringRot_gen M hR hL C c w B₁ B₂ hw hmw p.1 KVA_H KVA_V
    have hdKVBA := hasDerivAt_subcellBondCurrentProd_ringRot_gen M hR hL C c w A₁ A₂ hw hmw p.1 KVB_H KVB_V
    have hdXA := hasDerivAt_subcellCurrent_ringRot_gen M hR hL C c w A₁ A₂ hw hmw p.1
    have hdXB := hasDerivAt_subcellCurrent_ringRot_gen M hR hL C c w B₁ B₂ hw hmw p.1
    have hdXV := hasDerivAt_subcellCurrent_ringRot_gen M hR hL C c w dSv₁ dSv₂ hw hmw p.1
    have hdXBvA := hasDerivAt_subcellCurrent_ringRot_gen M hR hL C c w BvA₁ BvA₂ hw hmw p.1
    have hdXBvB := hasDerivAt_subcellCurrent_ringRot_gen M hR hL C c w BvB₁ BvB₂ hw hmw p.1
    have hdXBvAB := hasDerivAt_subcellCurrentProd_ringRot_gen M hR hL C c w BvA₁ BvA₂ B₁ B₂ hw hmw p.1
    have hdXABvB := hasDerivAt_subcellCurrentProd_ringRot_gen M hR hL C c w A₁ A₂ BvB₁ BvB₂ hw hmw p.1
    have hdXAB := hasDerivAt_subcellCurrentProd_ringRot_gen M hR hL C c w A₁ A₂ B₁ B₂ hw hmw p.1
    have hdXAV := hasDerivAt_subcellCurrentProd_ringRot_gen M hR hL C c w A₁ A₂ dSv₁ dSv₂ hw hmw p.1
    have hdXBV := hasDerivAt_subcellCurrentProd_ringRot_gen M hR hL C c w B₁ B₂ dSv₁ dSv₂ hw hmw p.1
    have hdXABV := hasDerivAt_subcellCurrentProd3_ringRot_gen M hR hL C c w A₁ A₂ B₁ B₂ dSv₁ dSv₂ hw hmw p.1
    have hp1 := hdK'.fun_sub ((hdKXV.fun_sub (hdK.fun_mul hdXV)).const_mul (L : ℝ)⁻¹)
    have hp2 := (((hdXBvAB.fun_add (hdKVAB.const_mul (L : ℝ)⁻¹)).fun_add hdXABvB).fun_add (hdKVBA.const_mul (L : ℝ)⁻¹)).fun_sub
      ((hdXABV.fun_sub (hdXAB.fun_mul hdXV)).const_mul (L : ℝ)⁻¹)
    have hpL := ((hdXBvA.fun_add (hdKVA.const_mul (L : ℝ)⁻¹)).fun_sub ((hdXAV.fun_sub (hdXA.fun_mul hdXV)).const_mul (L : ℝ)⁻¹)).fun_mul hdXB
    have hpR := hdXA.fun_mul ((hdXBvB.fun_add (hdKVB.const_mul (L : ℝ)⁻¹)).fun_sub ((hdXBV.fun_sub (hdXB.fun_mul hdXV)).const_mul (L : ℝ)⁻¹))
    have htot := (hp1.fun_sub hp2).fun_add (hpL.fun_add hpR)
    rw [← hfun] at htot
    have hd_eq : deriv (fun t : ℝ => ringDeriv M v hv (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          A₁c A₂c B₁c B₂c) (ringRotFlow M w hw t p.1)) 0 = _ := htot.deriv
    change HasDerivAt _ (deriv (fun t : ℝ => ringDeriv M v hv (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
          A₁c A₂c B₁c B₂c) (ringRotFlow M w hw t p.1)) 0) 0
    rwa [hd_eq]
  -- Step 1: Express `ringDeriv v (jointDerivRDet)` for EVERY `ω` as sum of two bilinear `ringDeriv v`s per subcell!
  have hD1_eq : ∀ ω, ringDeriv M v hv (jointDerivRDet M C T u dSu_anc F_anc F₁ F₂) ω =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))) ω +
         ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
            (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
            (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
            (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) ω) := fun ω => by
    have hcell : ∀ c : Fin L × Fin L,
        HasDerivAt (fun t : ℝ =>
          pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M v hv t ω) c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
              (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) -
            dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
              ((cellHessianMat M (restrictSubcell C (ringRotFlow M v hv t ω) c) T).mulVec
                ((dSu_anc c) ∘ finProdFinEquiv.symm)))
          (ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
              (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))) ω +
           ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
              (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) ω) 0 := fun c => by
      have hmv := subcell_hmatch_of_bdry hR hL c v hv_bdry
      have hd1 := hasDerivAt_subcellFieldHessianBilin_ringRot_gen M hR hL C c v
        (fun x => (discreteGradField (R * L) u).1 x - (linCombPair T (dSu_anc c)).1)
        (fun x => (discreteGradField (R * L) u).2 x - (linCombPair T (dSu_anc c)).2) F₁ F₂ hv hmv ω
      have hd2 := hasDerivAt_subcellFieldHessianBilin_ringRot_gen M hR hL C c v
        (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
        (fun x => F₁ x - (linCombPair T (F_anc c)).1) (fun x => F₂ x - (linCombPair T (F_anc c)).2) hv hmv ω
      have hfun : (fun t : ℝ => _) = fun t => _ + _ := funext fun t => hcell_split c (ringRotFlow M v hv t ω)
      have hd1' : ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))) ω = _ := hd1.deriv
      have hd2' : ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
          (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
          (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) ω = _ := hd2.deriv
      rw [hfun, hd1', hd2']; exact hd1.fun_add hd2
    unfold ringDeriv jointDerivRDet
    exact ((HasDerivAt.fun_sum fun c _ => hcell c).const_mul ((L : ℝ) ^ 2)⁻¹).deriv
  -- Step 2: Differentiate `hD1_eq` along `w` at `p.1` using `hdiff_H`!
  have hD2_eq : ringDeriv M w hw (ringDeriv M v hv (jointDerivRDet M C T u dSu_anc F_anc F₁ F₂)) p.1 =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (ringDeriv M w hw (ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))) p.1 +
         ringDeriv M w hw (ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
            (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
            (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
            (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2))) p.1) := by
    have hfun : (fun t : ℝ => ringDeriv M v hv (jointDerivRDet M C T u dSu_anc F_anc F₁ F₂) (ringRotFlow M w hw t p.1)) =
        fun t => ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
              (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))) (ringRotFlow M w hw t p.1) +
           ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
              (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) (ringRotFlow M w hw t p.1)) :=
      funext fun t => hD1_eq (ringRotFlow M w hw t p.1)
    have htot := (HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) =>
      (hdiff_H c (fun x => (discreteGradField (R * L) u).1 x - (linCombPair T (dSu_anc c)).1)
        (fun x => (discreteGradField (R * L) u).2 x - (linCombPair T (dSu_anc c)).2) F₁ F₂).fun_add
      (hdiff_H c (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
        (fun x => F₁ x - (linCombPair T (F_anc c)).1) (fun x => F₂ x - (linCombPair T (F_anc c)).2))).const_mul ((L : ℝ) ^ 2)⁻¹
    change deriv (fun t : ℝ => ringDeriv M v hv (jointDerivRDet M C T u dSu_anc F_anc F₁ F₂) (ringRotFlow M w hw t p.1)) 0 = _
    rw [hfun]; exact htot.deriv
  -- Step 3: Bound each subcell pair via `abs_subcellFieldHessianBilin_deriv2_le_of_liu_5_1`!
  dsimp only
  rw [hD2_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)]
  set L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
  have hcell_bd : ∀ c : Fin L × Fin L,
      |ringDeriv M w hw (ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))) p.1 +
       ringDeriv M w hw (ringDeriv M v hv (fun ω' => pinnedCellFieldHessianBilin M (restrictSubcell C ω' c)
          (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
          (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
          (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2))) p.1| ≤
        640 * M_sc * (1 + M_sc ^ 3) *
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) *
          (subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q))) := by
    intro c
    have hmv := subcell_hmatch_of_bdry hR hL c v hv_bdry
    have hmw := subcell_hmatch_of_bdry hR hL c w hw_bdry
    have hd1_lie : (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e - (linCombPair T (dSu_anc c)).1)) ∧
        (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e - (linCombPair T (dSu_anc c)).2)) :=
      ⟨fun e => hlie_sub _ _ (hdSu₁ e) (hlc_lie (dSu_anc c)).1, fun e => hlie_sub _ _ (hdSu₂ e) (hlc_lie (dSu_anc c)).2⟩
    have hd2_lie : (∀ e, IsInLieAlg M (F₁ e - (linCombPair T (F_anc c)).1)) ∧
        (∀ e, IsInLieAlg M (F₂ e - (linCombPair T (F_anc c)).2)) :=
      ⟨fun e => hlie_sub _ _ (hF₁ e) (hlc_lie (F_anc c)).1, fun e => hlie_sub _ _ (hF₂ e) (hlc_lie (F_anc c)).2⟩
    have hb1 := hd2_bd β hβ R L hR hL C c v w
      (fun x => (discreteGradField (R * L) u).1 x - (linCombPair T (dSu_anc c)).1)
      (fun x => (discreteGradField (R * L) u).2 x - (linCombPair T (dSu_anc c)).2) F₁ F₂ hv hw hmv hmw
      hd1_lie.1 hd1_lie.2 hF₁ hF₂
      (hB_lie v hv _ _ hd1_lie.1 hd1_lie.2).1 (hB_lie v hv _ _ hd1_lie.1 hd1_lie.2).2
      (hB_lie v hv _ _ hF₁ hF₂).1 (hB_lie v hv _ _ hF₁ hF₂).2
      (hB_lie w hw _ _ hd1_lie.1 hd1_lie.2).1 (hB_lie w hw _ _ hd1_lie.1 hd1_lie.2).2
      (hB_lie w hw _ _ hF₁ hF₂).1 (hB_lie w hw _ _ hF₁ hF₂).2
      (hB_lie w hw _ _ (hB_lie v hv _ _ hd1_lie.1 hd1_lie.2).1 (hB_lie v hv _ _ hd1_lie.1 hd1_lie.2).2).1
      (hB_lie w hw _ _ (hB_lie v hv _ _ hd1_lie.1 hd1_lie.2).1 (hB_lie v hv _ _ hd1_lie.1 hd1_lie.2).2).2
      (hB_lie w hw _ _ (hB_lie v hv _ _ hF₁ hF₂).1 (hB_lie v hv _ _ hF₁ hF₂).2).1
      (hB_lie w hw _ _ (hB_lie v hv _ _ hF₁ hF₂).1 (hB_lie v hv _ _ hF₁ hF₂).2).2
      (hdS_lie v hv).1 (hdS_lie v hv).2 (hdS_lie w hw).1 (hdS_lie w hw).2
      (hB_lie w hw _ _ (hdS_lie v hv).1 (hdS_lie v hv).2).1 (hB_lie w hw _ _ (hdS_lie v hv).1 (hdS_lie v hv).2).2 p.1
    have hb2 := hd2_bd β hβ R L hR hL C c v w
      (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2)
      (fun x => F₁ x - (linCombPair T (F_anc c)).1) (fun x => F₂ x - (linCombPair T (F_anc c)).2) hv hw hmv hmw
      (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2) hd2_lie.1 hd2_lie.2
      (hB_lie v hv _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).1
      (hB_lie v hv _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).2
      (hB_lie v hv _ _ hd2_lie.1 hd2_lie.2).1 (hB_lie v hv _ _ hd2_lie.1 hd2_lie.2).2
      (hB_lie w hw _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).1
      (hB_lie w hw _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).2
      (hB_lie w hw _ _ hd2_lie.1 hd2_lie.2).1 (hB_lie w hw _ _ hd2_lie.1 hd2_lie.2).2
      (hB_lie w hw _ _ (hB_lie v hv _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).1
        (hB_lie v hv _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).2).1
      (hB_lie w hw _ _ (hB_lie v hv _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).1
        (hB_lie v hv _ _ (fun _ => (hlc_lie (dSu_anc c)).1) (fun _ => (hlc_lie (dSu_anc c)).2)).2).2
      (hB_lie w hw _ _ (hB_lie v hv _ _ hd2_lie.1 hd2_lie.2).1 (hB_lie v hv _ _ hd2_lie.1 hd2_lie.2).2).1
      (hB_lie w hw _ _ (hB_lie v hv _ _ hd2_lie.1 hd2_lie.2).1 (hB_lie v hv _ _ hd2_lie.1 hd2_lie.2).2).2
      (hdS_lie v hv).1 (hdS_lie v hv).2 (hdS_lie w hw).1 (hdS_lie w hw).2
      (hB_lie w hw _ _ (hdS_lie v hv).1 (hdS_lie v hv).2).1 (hB_lie w hw _ _ (hdS_lie v hv).1 (hdS_lie v hv).2).2 p.1
    dsimp only at hb1 hb2
    have htri := le_trans (abs_add_le _ _) (add_le_add hb1 hb2)
    have hr : 640 * M_sc * (1 + M_sc ^ 3) *
          staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) *
          (subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q))) +
        640 * M_sc * (1 + M_sc ^ 3) *
          staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
          staggeredCellC1Norm R
            (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
            (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) *
          (subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q))) =
        640 * M_sc * (1 + M_sc ^ 3) *
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) *
          (subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q))) := by ring
    linarith only [htri, hr]
  have hsum := le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcell_bd c)
  have hfactor :
      (∑ c : Fin L × Fin L,
        640 * M_sc * (1 + M_sc ^ 3) *
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) *
          (subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q)))) =
      640 * M_sc * (1 + M_sc ^ 3) * ∑ c : Fin L × Fin L,
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
            staggeredCellC1Norm R
              (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
              (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
          (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) *
          (subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
  rw [hfactor] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)
  linarith only [hmul]

/-! ### 4. Concrete `t = 2` Signed Noise Expectation Bound: `|E[D_w D_v R_noise(u, F)]|` -/

/-- Exact `t = 2` **signed expectation** bound (`|E[D_w D_v R_noise(u, F)]|`, needed directly for
`B_3_err`, `B_4_err`, and `B_5` after IBP; explicitly a mean bound, distinct from the full `L²` norm
of `v1.tex:409–411`), combining `integral_jointDeriv_jointDeriv_linearNoiseObs_eq` with
`subcellSqrtResidual_deriv_frob_le_of_liu_5_1`, `subcellSqrtDeriv_frob_le_of_liu_5_1`, and
`subcellSqrtResidual_frob_le_of_liu_5_1`! -/
public theorem abs_integral_jointDeriv_jointDeriv_jointDerivRNoise_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_8 C_2 : ℝ, 0 < C_8 ∧ 0 < C_2 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hskew : ∀ a, (T a)ᴴ = -T a)
        (_horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (_hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (_hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (_hsup : concretePinnedHessianSup M β R ≤ h)
        (u v w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hu : ∀ x, IsInLieAlg M (u x)) (hv : ∀ x, IsInLieAlg M (v x)) (hw : ∀ x, IsInLieAlg M (w x))
        (_hu_bdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
        (_hv_bdry : ∀ x ∈ cellBoundary (R * L), v x = 0)
        (_hw_bdry : ∀ x ∈ cellBoundary (R * L), w x = 0)
        (v_anc w_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (dSv_anc dSw_anc F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
        let u_anc := fun c : Fin L × Fin L => u (subcellShiftSite R c (0, 0))
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        let dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
        let E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
          (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) +
          16 * M_sc * (1 + M_sc ^ 2) * E_sc)
        let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
        |∫ p, jointDeriv M C h T w hw w_anc dSw_anc
          (jointDeriv M C h T v hv v_anc dSv_anc
            (jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc)) p ∂(jointCellMeasure M C)| ≤
          ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
            let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
            let dsvc : Fin (2 * M.dim) → ℝ := (dSv_anc c) ∘ finProdFinEquiv.symm
            let dswc : Fin (2 * M.dim) → ℝ := (dSw_anc c) ∘ finProdFinEquiv.symm
            let Ac := adMatrix M T (u_anc c)
            let dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            let V := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
            let W := subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q))
            let nf := Real.sqrt (dotProduct fc fc)
            let nd := Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc))
            let nsv := Real.sqrt (dotProduct dsvc dsvc)
            let nsw := Real.sqrt (dotProduct dswc dswc)
            let nr := E_sc * dSuc * nf + C_op * nd
            let nAv := 2 * (2 * (M.dim : ℝ)) * Real.sqrt (frobNormSq (v_anc c))
            ((E2_sc * dSuc * V * nf + dC_sc * V * nd + nAv * nr) * (C_op * nsw) +
             (E2_sc * dSuc * W * nf + dC_sc * W * nd) * (C_op * nsv) +
             nr * (dC_sc * W * nsv)) := by
  obtain ⟨C_8a, C_2a, hC8a_pos, hC2a_pos, hE2_bd⟩ := subcellSqrtResidual_deriv_frob_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_8b, hC8b_pos, hdC_bd⟩ := subcellSqrtDeriv_frob_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_8c, C_2b, hC8c_pos, hC2b_pos, hE_bd⟩ := subcellSqrtResidual_frob_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  obtain ⟨C_2c, hC2c_pos, hH_bd⟩ := abs_pinnedCellFieldHessianBilin_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  set C_8 := max (max C_8a C_8b) C_8c
  set C_2 := max (max C_2a C_2b) C_2c
  have hC8_pos : 0 < C_8 := lt_of_lt_of_le hC8a_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC2_pos : 0 < C_2 := lt_of_lt_of_le hC2a_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_8, C_2, hC8_pos, hC2_pos, fun β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup
      u v w hu hv hw hu_bdry hv_bdry hw_bdry v_anc w_anc dSv_anc dSw_anc F_anc BuF_anc => ?_⟩
  set u_anc := fun c : Fin L × Fin L => u (subcellShiftSite R c (0, 0))
  set L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
  set H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
  set E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
  set dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
  set E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
    (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) +
    16 * M_sc * (1 + M_sc ^ 2) * E_sc)
  set C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith)
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  -- Monotonicity helpers for `C_8a..c ≤ C_8` and `C_2a..c ≤ C_2`
  have hM_mono : ∀ c0 : ℝ, 0 ≤ c0 → c0 ≤ C_8 →
      let m0 := 4 * β * Real.sqrt (M.repDim : ℝ) + c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
      m0 * (1 + m0 ^ 2) ≤ M_sc * (1 + M_sc ^ 2) ∧ m0 * (1 + m0 ^ 3) ≤ M_sc * (1 + M_sc ^ 3) := by
    intro c0 hc0 hle
    set m0 := 4 * β * Real.sqrt (M.repDim : ℝ) + c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    have hm0_nn : 0 ≤ m0 := by positivity
    have h1 : m0 ≤ M_sc := by
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + β * (M.repDim : ℝ))) hlog_nn
      dsimp only [m0, M_sc, L8]; linarith only [ha]
    exact ⟨mul_le_mul h1 (by have := pow_le_pow_left₀ hm0_nn h1 2; linarith only [this]) (by positivity) hM_nn,
      mul_le_mul h1 (by have := pow_le_pow_left₀ hm0_nn h1 3; linarith only [this]) (by positivity) hM_nn⟩
  have hH_mono : ∀ c0 : ℝ, 0 ≤ c0 → c0 ≤ C_2 →
      β + (c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 ≤ H_sc := by
    intro c0 hc0 hle
    have h1 : c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) ≤
        C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hlog_nn
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    dsimp only [H_sc]; linarith only [hsq]
  -- Define `r_vec ω c := E_c(u)ᵀ fc + C_c (-(A_c fc) - bfc)` matching `jointDerivRNoise`
  let r_vec : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ := fun ω c =>
    let Cc := subcellSqrtMat M C h T ω c
    let Ac := adMatrix M T (u_anc c)
    let Ec := subcellSqrtDeriv M C h T u hu ω c - (Ac * Cc - Cc * Ac)
    let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
    let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
    Ec.transpose.mulVec fc + Cc.mulVec (-(Ac.mulVec fc) - bfc)
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  have hRNoise_eq : jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc = linearNoiseObs M R L r_vec := by
    funext p; unfold jointDerivRNoise linearNoiseObs
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [r_vec]; rw [add_dotProduct]; congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · have hsym : ∀ i j, subcellSqrtMat M C h T p.1 c i j = subcellSqrtMat M C h T p.1 c j i := fun i j => by
        have h1 := congrFun (congrFun ((hspec c).1 p.1).eq j) i
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]; ring
  have hC_sm : ∀ c a b, RingSmooth M R L (fun ω => subcellSqrtMat M C h T ω c a b) :=
    fun c a b => ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c a b
  have hEc_sm : ∀ c a b, RingSmooth M R L (fun ω =>
      (subcellSqrtDeriv M C h T u hu ω c -
        (adMatrix M T (u_anc c) * subcellSqrtMat M C h T ω c -
         subcellSqrtMat M C h T ω c * adMatrix M T (u_anc c))) a b) := fun c a b => by
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    exact ringSmooth_sub M R L (ringSmooth_ringDeriv M u hu (hC_sm c a b))
      (ringSmooth_sub M R L
        (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (ringSmooth_const M R L _) (hC_sm c k b))
        (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hC_sm c a k) (ringSmooth_const M R L _)))
  have hr_sm : ∀ c i, RingSmooth M R L (fun ω => r_vec ω c i) := fun c i => by
    dsimp only [r_vec]; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact ringSmooth_add M R L
      (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hEc_sm c k i) (ringSmooth_const M R L _))
      (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hC_sm c i k) (ringSmooth_const M R L _))
  dsimp only
  rw [hRNoise_eq,
    integral_jointDeriv_jointDeriv_linearNoiseObs_eq M hM hβ hh hR hL C T hskew horth hexp hsup
      v w hv hw v_anc w_anc dSv_anc dSw_anc r_vec hr_sm]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)]
  -- Euclidean Cauchy–Schwarz & triangle helpers on `Fin (2 * M.dim) → ℝ`
  have hdot_cs : ∀ (a b : Fin (2 * M.dim) → ℝ),
      |dotProduct a b| ≤ Real.sqrt (dotProduct a a) * Real.sqrt (dotProduct b b) := fun a b => by
    have h1 : |∑ i : Fin (2 * M.dim), a i * b i| ≤ ∑ i : Fin (2 * M.dim), |a i| * |b i| :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => by rw [abs_mul])
    have hsq : (∑ i : Fin (2 * M.dim), a i * b i) ^ 2 ≤ dotProduct a a * dotProduct b b := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin (2 * M.dim) => |a i|) (fun i => |b i|)
      simp_rw [sq_abs] at h3
      have hda : (∑ i : Fin (2 * M.dim), a i ^ 2) = dotProduct a a := Finset.sum_congr rfl fun _ _ => by ring
      have hdb : (∑ i : Fin (2 * M.dim), b i ^ 2) = dotProduct b b := Finset.sum_congr rfl fun _ _ => by ring
      rw [hda, hdb] at h3; rw [← sq_abs]; exact le_trans h2 h3
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (show 0 ≤ dotProduct a a from Finset.sum_nonneg fun _ _ => mul_self_nonneg _)] at hs
    exact hs
  have hdot_tri : ∀ (a b : Fin (2 * M.dim) → ℝ),
      Real.sqrt (dotProduct (a + b) (a + b)) ≤ Real.sqrt (dotProduct a a) + Real.sqrt (dotProduct b b) := fun a b => by
    have hda_nn : 0 ≤ dotProduct a a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hdb_nn : 0 ≤ dotProduct b b := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hexp : dotProduct (a + b) (a + b) = dotProduct a a + 2 * dotProduct a b + dotProduct b b := by
      unfold dotProduct; simp only [Pi.add_apply]
      have h1 : ∀ i, (a i + b i) * (a i + b i) = a i * a i + 2 * (a i * b i) + b i * b i := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs := le_trans (le_abs_self _) (hdot_cs a b)
    have hle : dotProduct (a + b) (a + b) ≤ (Real.sqrt (dotProduct a a) + Real.sqrt (dotProduct b b)) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt hda_nn, Real.sq_sqrt hdb_nn]; linarith only [hcs]
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by positivity)] at hs
  have hmat_vec : ∀ (A : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ) (x : Fin (2 * M.dim) → ℝ),
      Real.sqrt (dotProduct (A.mulVec x) (A.mulVec x)) ≤ Real.sqrt (realFrobNormSq A) * Real.sqrt (dotProduct x x) := fun A x => by
    have hs := Real.sqrt_le_sqrt (dotProduct_mulVec_sq_le_frob A x)
    rwa [Real.sqrt_mul (realFrobNormSq_nonneg A)] at hs
  have htr_frob : ∀ (A : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ), realFrobNormSq A.transpose = realFrobNormSq A := fun A => by
    unfold realFrobNormSq realFrobInner; simp only [Matrix.transpose_apply]; exact Finset.sum_comm
  -- Bound `‖C_c x‖ ≤ C_op * ‖x‖`
  have hC_vec : ∀ ω c (x : Fin (2 * M.dim) → ℝ),
      Real.sqrt (dotProduct ((subcellSqrtMat M C h T ω c).mulVec x) ((subcellSqrtMat M C h T ω c).mulVec x)) ≤
        C_op * Real.sqrt (dotProduct x x) := by
    intro ω c x
    have hbasis_lie : ∀ i : Fin (2 * M.dim),
        IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).1 ∧ IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).2 := fun i => by
      unfold basisPair
      have hT : IsInLieAlg M (T (finProdFinEquiv.symm i).2) := ⟨hskew _, hexp _⟩
      have h0 : IsInLieAlg M 0 := mem_span_isInLieAlg M T hskew horth hexp (Submodule.zero_mem _)
      split_ifs <;> exact ⟨by assumption, by assumption⟩
    have hH_frob : Real.sqrt (realFrobNormSq (cellHessianMat M (restrictSubcell C ω c) T)) ≤ 2 * (M.dim : ℝ) * H_sc := by
      have hent : ∀ i j : Fin (2 * M.dim), |cellHessianMat M (restrictSubcell C ω c) T i j| ≤ H_sc := fun i j => by
        have hEq : cellHessianMat M (restrictSubcell C ω c) T i j =
            pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
              (fun _ => (basisPair T (finProdFinEquiv.symm i)).1) (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
              (fun _ => (basisPair T (finProdFinEquiv.symm j)).1) (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) := by
          simp only [cellHessianMat, Matrix.of_apply, pinnedCellFieldHessianBilin_const]
        rw [hEq]
        have hb := hH_bd β hβ R hR (restrictSubcell C ω c) _ _ _ _
          (fun _ => (hbasis_lie i).1) (fun _ => (hbasis_lie i).2) (fun _ => (hbasis_lie j).1) (fun _ => (hbasis_lie j).2)
        have h1 : staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
              (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
            staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
              (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) ≤ 1 := by
          have hm := mul_le_mul (basisPair_norm_le_one M (R := R) T horth i)
            (basisPair_norm_le_one M (R := R) T horth j) (staggeredCellC1Norm_nonneg R _ _) (by norm_num)
          linarith only [hm]
        have hm := hH_mono C_2c hC2c_pos.le (le_max_right _ _)
        have h3 := mul_le_mul_of_nonneg_right hm
          (mul_nonneg (staggeredCellC1Norm_nonneg R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
              (fun _ => (basisPair T (finProdFinEquiv.symm i)).2))
            (staggeredCellC1Norm_nonneg R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
              (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)))
        have h2 := mul_le_mul_of_nonneg_left h1 hH_nn
        rw [mul_assoc] at hb; linarith only [hb, h2, h3]
      have hf := frob_le_of_entry_bound (cellHessianMat M (restrictSubcell C ω c) T) hH_nn hent
      push_cast at hf; linarith only [hf]
    have h0 := dotProduct_subcellSqrtMat_mulVec_sq_le M hM hβ hh hR C T hskew horth hexp hsup ω c x
    dsimp only at h0
    have hwnn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h1 : dotProduct ((subcellSqrtMat M C h T ω c).mulVec x) ((subcellSqrtMat M C h T ω c).mulVec x) ≤
        (h + 1 + 2 * (M.dim : ℝ) * H_sc) * dotProduct x x :=
      le_trans h0 (mul_le_mul_of_nonneg_right (by linarith only [hH_frob]) hwnn)
    have hs := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul (by positivity)] at hs
  -- Helper: compute `ringDeriv z (fun ω' => r_vec ω' c i)` cleanly as `(∂_z E_c)ᵀ fc + (∂_z C_c) (-(A_c fc) - bfc)`!
  have hdr_eq : ∀ (z : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hz : ∀ x, IsInLieAlg M (z x))
      (ω : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L),
      (fun i => ringDeriv M z hz (fun ω' => r_vec ω' c i) ω) =
        (subcellSqrtResidualDeriv M C h T u z hu hz u_anc ω c).transpose.mulVec ((F_anc c) ∘ finProdFinEquiv.symm) +
        (subcellSqrtDeriv M C h T z hz ω c).mulVec
          (-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) - (BuF_anc c) ∘ finProdFinEquiv.symm) := by
    intro z hz ω c; funext i
    have hd1 : HasDerivAt (fun t : ℝ => ∑ k, (subcellSqrtDeriv M C h T u hu (ringRotFlow M z hz t ω) c -
          (adMatrix M T (u_anc c) * subcellSqrtMat M C h T (ringRotFlow M z hz t ω) c -
           subcellSqrtMat M C h T (ringRotFlow M z hz t ω) c * adMatrix M T (u_anc c))) k i *
          ((F_anc c) ∘ finProdFinEquiv.symm) k)
        (∑ k, subcellSqrtResidualDeriv M C h T u z hu hz u_anc ω c k i * ((F_anc c) ∘ finProdFinEquiv.symm) k) 0 :=
      HasDerivAt.fun_sum fun k _ => by
        have h1 := ringSmooth_hasDerivAt_ringRot M z hz (hEc_sm c k i) ω 0
        simpa [ringRotFlow_zero, subcellSqrtResidualDeriv, Matrix.of_apply] using h1.mul_const (((F_anc c) ∘ finProdFinEquiv.symm) k)
    have hd2 : HasDerivAt (fun t : ℝ => ∑ k, subcellSqrtMat M C h T (ringRotFlow M z hz t ω) c i k *
          (-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) - (BuF_anc c) ∘ finProdFinEquiv.symm) k)
        (∑ k, subcellSqrtDeriv M C h T z hz ω c i k *
          (-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) - (BuF_anc c) ∘ finProdFinEquiv.symm) k) 0 :=
      HasDerivAt.fun_sum fun k _ => by
        have h1 := ringSmooth_hasDerivAt_ringRot M z hz (hC_sm c i k) ω 0
        simpa [ringRotFlow_zero, subcellSqrtDeriv, Matrix.of_apply] using
          h1.mul_const ((-(adMatrix M T (u_anc c)).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) - (BuF_anc c) ∘ finProdFinEquiv.symm) k)
    exact (hd1.fun_add hd2).deriv
  -- Helper: compute `ringDeriv w (fun ω' => ⟨r_vec ω' c, C_c(ω') (d_S v)_c⟩)` via product rule!
  have hshift_deriv : ∀ (ω : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L),
      ringDeriv M w hw (fun ω' => dotProduct (r_vec ω' c)
          ((subcellSqrtMat M C h T ω' c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))) ω =
        dotProduct (fun i => ringDeriv M w hw (fun ω' => r_vec ω' c i) ω)
          ((subcellSqrtMat M C h T ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm)) +
        dotProduct (r_vec ω c)
          ((subcellSqrtDeriv M C h T w hw ω c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm)) := by
    intro ω c
    have hd_dot : HasDerivAt (fun t : ℝ => ∑ i : Fin (2 * M.dim),
          r_vec (ringRotFlow M w hw t ω) c i *
            ∑ j : Fin (2 * M.dim), subcellSqrtMat M C h T (ringRotFlow M w hw t ω) c i j *
              ((dSv_anc c) ∘ finProdFinEquiv.symm) j)
        (∑ i : Fin (2 * M.dim),
          (ringDeriv M w hw (fun ω' => r_vec ω' c i) ω *
            (∑ j : Fin (2 * M.dim), subcellSqrtMat M C h T ω c i j * ((dSv_anc c) ∘ finProdFinEquiv.symm) j) +
           r_vec ω c i *
            (∑ j : Fin (2 * M.dim), subcellSqrtDeriv M C h T w hw ω c i j * ((dSv_anc c) ∘ finProdFinEquiv.symm) j))) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hr1 := ringSmooth_hasDerivAt_ringRot M w hw (hr_sm c i) ω 0
      have hc1 : HasDerivAt (fun t : ℝ => ∑ j, subcellSqrtMat M C h T (ringRotFlow M w hw t ω) c i j *
            ((dSv_anc c) ∘ finProdFinEquiv.symm) j)
          (∑ j, subcellSqrtDeriv M C h T w hw ω c i j * ((dSv_anc c) ∘ finProdFinEquiv.symm) j) 0 :=
        HasDerivAt.fun_sum fun j _ => by
          have h1 := ringSmooth_hasDerivAt_ringRot M w hw (hC_sm c i j) ω 0
          simpa [ringRotFlow_zero, subcellSqrtDeriv, Matrix.of_apply] using h1.mul_const (((dSv_anc c) ∘ finProdFinEquiv.symm) j)
      simpa [ringRotFlow_zero] using hr1.fun_mul hc1
    change deriv (fun t : ℝ => ∑ i : Fin (2 * M.dim),
          r_vec (ringRotFlow M w hw t ω) c i *
            ∑ j : Fin (2 * M.dim), subcellSqrtMat M C h T (ringRotFlow M w hw t ω) c i j *
              ((dSv_anc c) ∘ finProdFinEquiv.symm) j) 0 =
        (∑ i : Fin (2 * M.dim), ringDeriv M w hw (fun ω' => r_vec ω' c i) ω *
          ∑ j : Fin (2 * M.dim), subcellSqrtMat M C h T ω c i j * ((dSv_anc c) ∘ finProdFinEquiv.symm) j) +
        (∑ i : Fin (2 * M.dim), r_vec ω c i *
          ∑ j : Fin (2 * M.dim), subcellSqrtDeriv M C h T w hw ω c i j * ((dSv_anc c) ∘ finProdFinEquiv.symm) j)
    rw [hd_dot.deriv, Finset.sum_add_distrib]
  -- Pointwise subcell bound at every `(c, ω)`
  have hcell_pt : ∀ c ω,
      |dotProduct (fun i => ringDeriv M v hv (fun ω' => r_vec ω' c i) ω + ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c)) i)
          ((subcellSqrtMat M C h T ω c).mulVec ((dSw_anc c) ∘ finProdFinEquiv.symm)) +
        ringDeriv M w hw (fun ω' => dotProduct (r_vec ω' c)
          ((subcellSqrtMat M C h T ω' c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))) ω| ≤
        let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
        let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
        let dsvc : Fin (2 * M.dim) → ℝ := (dSv_anc c) ∘ finProdFinEquiv.symm
        let dswc : Fin (2 * M.dim) → ℝ := (dSw_anc c) ∘ finProdFinEquiv.symm
        let Ac := adMatrix M T (u_anc c)
        let dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
        let V := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
        let W := subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q))
        let nf := Real.sqrt (dotProduct fc fc)
        let nd := Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc))
        let nsv := Real.sqrt (dotProduct dsvc dsvc)
        let nsw := Real.sqrt (dotProduct dswc dswc)
        let nr := E_sc * dSuc * nf + C_op * nd
        let nAv := 2 * (2 * (M.dim : ℝ)) * Real.sqrt (frobNormSq (v_anc c))
        ((E2_sc * dSuc * V * nf + dC_sc * V * nd + nAv * nr) * (C_op * nsw) +
         (E2_sc * dSuc * W * nf + dC_sc * W * nd) * (C_op * nsv) +
         nr * (dC_sc * W * nsv)) := by
    intro c ω
    set fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
    set bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
    set dsvc : Fin (2 * M.dim) → ℝ := (dSv_anc c) ∘ finProdFinEquiv.symm
    set dswc : Fin (2 * M.dim) → ℝ := (dSw_anc c) ∘ finProdFinEquiv.symm
    set Ac := adMatrix M T (u_anc c)
    set dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
    set V := subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))
    set W := subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q))
    set nf := Real.sqrt (dotProduct fc fc)
    set nd := Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc))
    set nsv := Real.sqrt (dotProduct dsvc dsvc)
    set nsw := Real.sqrt (dotProduct dswc dswc)
    set nr := E_sc * dSuc * nf + C_op * nd
    set nAv := 2 * (2 * (M.dim : ℝ)) * Real.sqrt (frobNormSq (v_anc c))
    have hdSuc_nn : 0 ≤ dSuc := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _)
    have hV_nn : 0 ≤ V := add_nonneg (subcellSiteSup_nonneg R L c v)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _))
    have hW_nn : 0 ≤ W := add_nonneg (subcellSiteSup_nonneg R L c w)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _))
    -- Bound `‖E_c(u)‖ ≤ E_sc * dSuc`, `‖∂_z C_c‖ ≤ dC_sc * Z`, `‖∂_z E_c(u)‖ ≤ E2_sc * dSuc * Z`
    have hE_le : Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T u hu ω c -
        (Ac * subcellSqrtMat M C h T ω c - subcellSqrtMat M C h T ω c * Ac))) ≤ E_sc * dSuc := by
      have hb := hE_bd β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup u hu hu_bdry ω c
      dsimp only at hb
      have hm1 := (hM_mono C_8c hC8c_pos.le (le_max_right _ _)).1
      have hm2 := hH_mono C_2b hC2b_pos.le (le_trans (le_max_right _ _) (le_max_left _ _))
      set mc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8c * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
      set Hb : ℝ := β + (C_2b * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
      have hmono : (2 * (M.dim : ℝ)) * (48 * mc * (1 + mc ^ 2) + 8 * (2 * (M.dim : ℝ)) * Hb) ≤ E_sc := by
        dsimp only [E_sc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 48)
        have hb' := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 8 * (2 * (M.dim : ℝ)))
        linarith only [ha, hb']
      exact le_trans hb (mul_le_mul_of_nonneg_right hmono hdSuc_nn)
    have hdC_z : ∀ (z : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hz : ∀ x, IsInLieAlg M (z x)),
        (∀ x ∈ cellBoundary (R * L), z x = 0) →
        Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T z hz ω c)) ≤
          dC_sc * (subcellSiteSup R L c z + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) z).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) z).2 (subcellShiftSite R c q))) := fun z hz hz_bdry => by
      have hb := hdC_bd β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup z hz hz_bdry ω c
      dsimp only at hb
      have hm1 := (hM_mono C_8b hC8b_pos.le (le_trans (le_max_right _ _) (le_max_left _ _))).1
      have hZ_nn : 0 ≤ subcellSiteSup R L c z + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) z).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) z).2 (subcellShiftSite R c q)) :=
        add_nonneg (subcellSiteSup_nonneg R L c z) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _))
      have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ (2 * (M.dim : ℝ)) * 16)) hZ_nn
      dsimp only [dC_sc]; linarith only [hb, hstep]
    have hE2_z : ∀ (z : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hz : ∀ x, IsInLieAlg M (z x)),
        (∀ x ∈ cellBoundary (R * L), z x = 0) →
        Real.sqrt (realFrobNormSq (subcellSqrtResidualDeriv M C h T u z hu hz u_anc ω c)) ≤
          E2_sc * dSuc * (subcellSiteSup R L c z + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) z).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) z).2 (subcellShiftSite R c q))) := fun z hz hz_bdry => by
      have hb := hE2_bd β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup u z hu hz hu_bdry hz_bdry ω c
      dsimp only at hb
      have hm1 := (hM_mono C_8a hC8a_pos.le (le_trans (le_max_left _ _) (le_max_left _ _))).1
      have hm2 := (hM_mono C_8a hC8a_pos.le (le_trans (le_max_left _ _) (le_max_left _ _))).2
      have hmH := hH_mono C_2a hC2a_pos.le (le_trans (le_max_left _ _) (le_max_left _ _))
      have hZ_nn : 0 ≤ subcellSiteSup R L c z + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) z).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) z).2 (subcellShiftSite R c q)) :=
        add_nonneg (subcellSiteSup_nonneg R L c z) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (staggeredCellC1Norm_nonneg R _ _))
      set ma : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8a * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
      set Ha : ℝ := β + (C_2a * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
      have hE_mono : (2 * (M.dim : ℝ)) * (48 * ma * (1 + ma ^ 2) + 8 * (2 * (M.dim : ℝ)) * Ha) ≤ E_sc := by
        dsimp only [E_sc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 48)
        have hb' := mul_le_mul_of_nonneg_left hmH (by positivity : 0 ≤ 8 * (2 * (M.dim : ℝ)))
        linarith only [ha, hb']
      have hmono : (2 * (M.dim : ℝ)) * (960 * ma * (1 + ma ^ 3) + (2 * (M.dim : ℝ)) * 256 * ma * (1 + ma ^ 2) +
          16 * ma * (1 + ma ^ 2) * ((2 * (M.dim : ℝ)) * (48 * ma * (1 + ma ^ 2) + 8 * (2 * (M.dim : ℝ)) * Ha))) ≤ E2_sc := by
        dsimp only [E2_sc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 960)
        have hb' := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ (2 * (M.dim : ℝ)) * 256)
        have hc' := mul_le_mul (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 16)) hE_mono
          (by positivity) (by positivity)
        linarith only [ha, hb', hc']
      have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hdSuc_nn) hZ_nn
      exact le_trans hb hstep
    -- Norm bounds on `r_vec ω c`, `∂_v r_vec`, `∂_w r_vec`, and `A_{v,c}ᵀ r_vec`
    have hr_norm : Real.sqrt (dotProduct (r_vec ω c) (r_vec ω c)) ≤ nr := by
      have h1 : Real.sqrt (dotProduct ((subcellSqrtDeriv M C h T u hu ω c -
            (Ac * subcellSqrtMat M C h T ω c - subcellSqrtMat M C h T ω c * Ac)).transpose.mulVec fc)
          ((subcellSqrtDeriv M C h T u hu ω c -
            (Ac * subcellSqrtMat M C h T ω c - subcellSqrtMat M C h T ω c * Ac)).transpose.mulVec fc)) ≤
          E_sc * dSuc * nf := by
        have h0 := hmat_vec (subcellSqrtDeriv M C h T u hu ω c -
          (Ac * subcellSqrtMat M C h T ω c - subcellSqrtMat M C h T ω c * Ac)).transpose fc
        rw [htr_frob] at h0
        exact le_trans h0 (mul_le_mul_of_nonneg_right hE_le (Real.sqrt_nonneg _))
      have h2 := hC_vec ω c (-(Ac.mulVec fc) - bfc)
      exact le_trans (hdot_tri _ _) (add_le_add h1 h2)
    have hdr_norm : ∀ (z : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hz : ∀ x, IsInLieAlg M (z x)),
        (∀ x ∈ cellBoundary (R * L), z x = 0) →
        let Z := subcellSiteSup R L c z + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) z).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) z).2 (subcellShiftSite R c q))
        Real.sqrt (dotProduct (fun i => ringDeriv M z hz (fun ω' => r_vec ω' c i) ω)
          (fun i => ringDeriv M z hz (fun ω' => r_vec ω' c i) ω)) ≤
          E2_sc * dSuc * Z * nf + dC_sc * Z * nd := fun z hz hz_bdry => by
      rw [hdr_eq z hz ω c]
      have h1 : Real.sqrt (dotProduct ((subcellSqrtResidualDeriv M C h T u z hu hz u_anc ω c).transpose.mulVec fc)
          ((subcellSqrtResidualDeriv M C h T u z hu hz u_anc ω c).transpose.mulVec fc)) ≤
          E2_sc * dSuc * (subcellSiteSup R L c z + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) z).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) z).2 (subcellShiftSite R c q))) * nf := by
        have h0 := hmat_vec (subcellSqrtResidualDeriv M C h T u z hu hz u_anc ω c).transpose fc
        rw [htr_frob] at h0
        exact le_trans h0 (mul_le_mul_of_nonneg_right (hE2_z z hz hz_bdry) (Real.sqrt_nonneg _))
      have h2 := le_trans (hmat_vec (subcellSqrtDeriv M C h T z hz ω c) (-(Ac.mulVec fc) - bfc))
        (mul_le_mul_of_nonneg_right (hdC_z z hz hz_bdry) (Real.sqrt_nonneg _))
      exact le_trans (hdot_tri _ _) (add_le_add h1 h2)
    have hAv_norm : Real.sqrt (dotProduct ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c))
        ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c))) ≤ nAv * nr := by
      have h1 := hmat_vec (adMatrix M T (v_anc c)).transpose (r_vec ω c)
      rw [htr_frob] at h1
      exact le_trans h1 (mul_le_mul (adMatrix_frob_le M T horth (v_anc c)) hr_norm (Real.sqrt_nonneg _) (by positivity))
    -- Combine the 3 terms via `hshift_deriv` + `hdot_cs`!
    rw [hshift_deriv ω c]
    have ht1 : |dotProduct (fun i => ringDeriv M v hv (fun ω' => r_vec ω' c i) ω +
          ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c)) i)
        ((subcellSqrtMat M C h T ω c).mulVec dswc)| ≤
        (E2_sc * dSuc * V * nf + dC_sc * V * nd + nAv * nr) * (C_op * nsw) := by
      have hnorm : Real.sqrt (dotProduct
          (fun i => ringDeriv M v hv (fun ω' => r_vec ω' c i) ω + ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c)) i)
          (fun i => ringDeriv M v hv (fun ω' => r_vec ω' c i) ω + ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c)) i)) ≤
          E2_sc * dSuc * V * nf + dC_sc * V * nd + nAv * nr :=
        le_trans (hdot_tri (fun i => ringDeriv M v hv (fun ω' => r_vec ω' c i) ω)
          ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c))) (add_le_add (hdr_norm v hv hv_bdry) hAv_norm)
      exact le_trans (hdot_cs _ _) (mul_le_mul hnorm (hC_vec ω c dswc) (Real.sqrt_nonneg _) (by positivity))
    have ht2 : |dotProduct (fun i => ringDeriv M w hw (fun ω' => r_vec ω' c i) ω)
        ((subcellSqrtMat M C h T ω c).mulVec dsvc)| ≤
        (E2_sc * dSuc * W * nf + dC_sc * W * nd) * (C_op * nsv) :=
      le_trans (hdot_cs _ _) (mul_le_mul (hdr_norm w hw hw_bdry) (hC_vec ω c dsvc) (Real.sqrt_nonneg _) (by positivity))
    have ht3 : |dotProduct (r_vec ω c) ((subcellSqrtDeriv M C h T w hw ω c).mulVec dsvc)| ≤
        nr * (dC_sc * W * nsv) := by
      have h2 := le_trans (hmat_vec _ dsvc) (mul_le_mul_of_nonneg_right (hdC_z w hw hw_bdry) (Real.sqrt_nonneg _))
      exact le_trans (hdot_cs _ _) (mul_le_mul hr_norm h2 (Real.sqrt_nonneg _) (by positivity))
    have htri1 := abs_add_le
      (dotProduct (fun i => ringDeriv M v hv (fun ω' => r_vec ω' c i) ω + ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c)) i)
        ((subcellSqrtMat M C h T ω c).mulVec dswc))
      (dotProduct (fun i => ringDeriv M w hw (fun ω' => r_vec ω' c i) ω) ((subcellSqrtMat M C h T ω c).mulVec dsvc) +
       dotProduct (r_vec ω c) ((subcellSqrtDeriv M C h T w hw ω c).mulVec dsvc))
    have htri2 := abs_add_le
      (dotProduct (fun i => ringDeriv M w hw (fun ω' => r_vec ω' c i) ω) ((subcellSqrtMat M C h T ω c).mulVec dsvc))
      (dotProduct (r_vec ω c) ((subcellSqrtDeriv M C h T w hw ω c).mulVec dsvc))
    dsimp only
    rw [add_assoc]
    exact le_trans htri1 (add_le_add ht1 (le_trans htri2 (add_le_add ht2 ht3)))
  -- Average over `ringExpect M C`
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => ?_)) (by positivity)
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  rw [← integral_ringProbMeasure_eq_ringExpect M C]
  have hsm : RingSmooth M R L (fun ω =>
      dotProduct (fun i => ringDeriv M v hv (fun ω' => r_vec ω' c i) ω +
          ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c)) i)
        ((subcellSqrtMat M C h T ω c).mulVec ((dSw_anc c) ∘ finProdFinEquiv.symm)) +
      ringDeriv M w hw (fun ω' => dotProduct (r_vec ω' c)
        ((subcellSqrtMat M C h T ω' c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))) ω) := by
    refine ringSmooth_add M R L ?_ (ringSmooth_ringDeriv M w hw ?_)
    · simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      exact ringSmooth_sum M R L Finset.univ _ fun i _ =>
        ringSmooth_mul M R L
          (ringSmooth_add M R L (ringSmooth_ringDeriv M v hv (hr_sm c i))
            (ringSmooth_sum M R L Finset.univ _ fun j _ => ringSmooth_mul M R L (ringSmooth_const M R L _) (hr_sm c j)))
          (ringSmooth_sum M R L Finset.univ _ fun j _ => ringSmooth_mul M R L (hC_sm c i j) (ringSmooth_const M R L _))
    · simp only [dotProduct, Matrix.mulVec]
      exact ringSmooth_sum M R L Finset.univ _ fun i _ =>
        ringSmooth_mul M R L (hr_sm c i)
          (ringSmooth_sum M R L Finset.univ _ fun j _ => ringSmooth_mul M R L (hC_sm c i j) (ringSmooth_const M R L _))
  have hI : Integrable (fun ω => |dotProduct (fun i => ringDeriv M v hv (fun ω' => r_vec ω' c i) ω +
          ((adMatrix M T (v_anc c)).transpose.mulVec (r_vec ω c)) i)
        ((subcellSqrtMat M C h T ω c).mulVec ((dSw_anc c) ∘ finProdFinEquiv.symm)) +
      ringDeriv M w hw (fun ω' => dotProduct (r_vec ω' c)
        ((subcellSqrtMat M C h T ω' c).mulVec ((dSv_anc c) ∘ finProdFinEquiv.symm))) ω|) (ringProbMeasure M C) :=
    (ringSmooth_continuous M R L hsm).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc |∫ ω, _ ∂(ringProbMeasure M C)|
      ≤ ∫ ω, |_| ∂(ringProbMeasure M C) := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, _ ∂(ringProbMeasure M C) := integral_mono hI (integrable_const _) (fun ω => hcell_pt c ω)
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

end PCMMassGap

