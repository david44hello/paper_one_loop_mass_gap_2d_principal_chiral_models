-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcreteHigherOrderRes29
public import PCMMassGap.Proofs.ConcreteEqRes1Order2Bounds29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcretePhysicalLattice29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Final29
public import PCMMassGap.Proofs.ConcretePhysicalErrBounds29

/-!
# Section 2.2 Physical Terms 3, 4, & 5 Higher-Order Error Bounds

Clean, modular error bounds for Terms 3, 4, and 5 of `ordered_five_term_rem_of_L2_decomp`
(pure standard axioms, zero `L`-growth across every term):
1. **`phys_mode_subcell_bounds_29`**: uniform subcell `C¹`, oscillation, anchor `N₁`, anchor `ℓ²`,
   `subcellSiteSup`, and `V_u` bounds for `physModeF` (`s = 1`) and `physModeG` (`s = 2 / p`).
2. **`phys_B34_err_le_29`**: unified bound on BOTH `B_3_err` (`isG_j = false`) and `B_4_err`
   (`isG_j = true`), exploiting `s_v * s_w = 2 / q`.
3. **`phys_B5_le_29`**: complete Term 5 bound combining `term5_contact_sum_le`,
   `paired_bool_double_jointCurrent_eq_zero`, `integral_jointDerivRNoise_eq_zero_29`, and all 5
   `t = 0, 1, 2` `R_det`/`R_noise` error bounds.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Shared Helpers, Single-Mode Bounds, & Unified Order-2 Residual Bounds -/

private lemma avg_fin_prod_le {L : ℕ} (hL : 1 ≤ L) {f : Fin L × Fin L → ℝ} {B : ℝ}
    (hf : ∀ c, f c ≤ B) : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f c ≤ B := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  calc ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f c
      ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hf c) (by positivity)
    _ = ((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2 * B) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hL_pos.ne'), one_mul]

private lemma phys_mode_subcell_bounds_29
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (isG : Bool) (i : OrderedModeIdx M M_cut K_cut) (c : Fin L × Fin L) :
    let S : ℕ := R * L
    let p : ℝ := orderedModeFreq i
    let s : ℝ := if isG then 2 * p⁻¹ else 1
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      if isG then physModeG M T A₁ A₂ S m i else physModeF M T S m i
    let du : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      if isG then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
      else centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    (∀ x, u x ∈ Submodule.span ℝ (Set.range T)) ∧
    staggeredCellC1Norm R
      (fun q => (discreteGradField S u).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField S u).2 (subcellShiftSite R c q)) ≤ 700 * s ∧
    staggeredCellC1Norm R
      (fun q => (discreteGradField S u).1 (subcellShiftSite R c q) - (linCombPair T (du c)).1)
      (fun q => (discreteGradField S u).2 (subcellShiftSite R c q) - (linCombPair T (du c)).2) ≤ 1600 * s * α ∧
    staggeredCellC1Norm R (fun _ => (linCombPair T (du c)).1) (fun _ => (linCombPair T (du c)).2) ≤ 200 * s ∧
    Real.sqrt (dotProduct ((du c) ∘ finProdFinEquiv.symm) ((du c) ∘ finProdFinEquiv.symm)) ≤ 100 * s ∧
    subcellSiteSup R L c u ≤ 2 * p⁻¹ * s ∧
    (subcellSiteSup R L c u + (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField S u).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField S u).2 (subcellShiftSite R c q))) ≤ 702 * p⁻¹ * s := by
  intro S p s α u du
  have hp_pos : 0 < p :=
    lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hp_leK : p ≤ K_cut := by dsimp only [p]; unfold orderedModeFreq; exact mem_halfAnnulusInt_le_K hK i.2.2.2
  have hs_nn : 0 ≤ s := by dsimp only [s]; split_ifs <;> positivity
  have hL_inv_le : (L : ℝ)⁻¹ ≤ p⁻¹ := by
    have h1 : (L : ℝ)⁻¹ ≤ α * p⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hp_pos]
      have hm_nn : 0 ≤ 4 * Real.pi * (m : ℝ) := by positivity
      have h2 : p ≤ K_cut + 4 * Real.pi * (m : ℝ) := by linarith only [hp_leK, hm_nn]
      calc (L : ℝ)⁻¹ * p ≤ (L : ℝ)⁻¹ * (K_cut + 4 * Real.pi * (m : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = α := by dsimp only [α]; ring
    exact h1.trans ((mul_le_mul_of_nonneg_right hKL1 (by positivity)).trans_eq (one_mul _))
  let col : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    if isG then ((p⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ i else T i.1
  have hcol_span : col ∈ Submodule.span ℝ (Set.range T) := by
    dsimp only [col]; split_ifs
    · exact Submodule.smul_mem _ _ (matAd_mem_span_of_closed T hclosed
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
        (Submodule.subset_span ⟨i.1, rfl⟩))
    · exact Submodule.subset_span ⟨i.1, rfl⟩
  have hcol_bd : frobNormSq col ≤ s ^ 2 := by
    dsimp only [col, s]; split_ifs
    · have h4 := frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos i
      have hsc : frobNormSq (((p⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ i) =
          (p⁻¹) ^ 2 * frobNormSq (physModeGColor M T A₁ A₂ i) := by
        unfold frobNormSq frobInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hsc, mul_pow]; nlinarith [h4, sq_nonneg p⁻¹]
    · unfold frobNormSq; simp [horth]
  have hcont_eq : (if isG then physModeGCont M T A₁ A₂ m i else physModeFCont M T m i) =
      (fun x y => ((normPhysModeScalar m isG i x y : ℝ) : ℂ) • col) := by
    funext x y; dsimp only [col, p]; cases isG
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold physModeFCont normPhysModeScalar; simp
    · simp only [↓reduceIte]; unfold physModeGCont normPhysModeScalar; dsimp only
      have hnp : norm2Pi i.2.2.1 = orderedModeFreq i := (freq2PiNorm_eq_norm2Pi i.2.2.1).symm
      rw [hnp, smul_smul, ← Complex.ofReal_mul]; simp only [↓reduceIte]; congr 2; ring
  have hu_eq : u = fun x => ((normPhysModeScalar m isG i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col := by
    funext x
    have hx := congrFun (congrFun hcont_eq ((x.1 : ℝ) / (S : ℝ))) ((x.2 : ℝ) / (S : ℝ))
    dsimp only [u]; cases isG
    · simpa [physModeF] using hx
    · simpa [physModeG] using hx
  have hdu_eq : du = centeredHalfStepCornerCoords M S L T
      (fun x y => ((normPhysModeScalar m isG i x y : ℝ) : ℂ) • col) := by
    dsimp only [du]; rw [← hcont_eq]; cases isG <;> rfl
  have hb := single_physMode_C1_and_osc_le M T hskew horth hR hL hM_pos hK hMm hKL1 isG i col hcol_span hs_nn hcol_bd c
  have hsup := subcellSiteSup_normPhysMode_le_29 (R := R) (L := L) (m := m) hM_pos isG i col hs_nn hcol_bd c
  have hdot_rt : Real.sqrt (dotProduct ((du c) ∘ finProdFinEquiv.symm) ((du c) ∘ finProdFinEquiv.symm)) ≤ 100 * s := by
    rw [hdu_eq]
    calc _ ≤ Real.sqrt ((100 * s) ^ 2) := Real.sqrt_le_sqrt (hb.2.2.1.trans_eq (by ring))
      _ = 100 * s := Real.sqrt_sq (by positivity)
  have hanc_C1 : staggeredCellC1Norm R (fun _ => (linCombPair T (du c)).1) (fun _ => (linCombPair T (du c)).2) ≤ 200 * s := by
    have hfr : frobNormSq (linCombPair T (du c)).1 + frobNormSq (linCombPair T (du c)).2 ≤ (100 * s) ^ 2 := by
      rw [linCombPair_frobNormSq T horth]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdot_rt 2
      have hdn : 0 ≤ dotProduct ((du c) ∘ finProdFinEquiv.symm) ((du c) ∘ finProdFinEquiv.symm) :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [Real.sq_sqrt hdn] at hsq
      refine le_trans ?_ hsq
      unfold dotProduct; rw [← Equiv.sum_comp finProdFinEquiv]
      exact le_of_eq (Finset.sum_congr rfl fun j _ => by simp [sq])
    have h0 : Real.sqrt (frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by simp [frobNormSq, frobInner]
    have hsup_c : ∀ (s0 : Finset LatticeSite) (r : ℝ), 0 ≤ r → finsetSupNonneg s0 (fun _ => r) ≤ r := fun s0 r hr => by
      unfold finsetSupNonneg; split_ifs with hs0
      · rw [Finset.sup'_const]; exact max_le hr le_rfl
      · exact hr
    have h1 : Real.sqrt (frobNormSq (linCombPair T (du c)).1) ≤ 100 * s :=
      (Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg (linCombPair T (du c)).2, hfr])).trans_eq (Real.sqrt_sq (by positivity))
    have h2 : Real.sqrt (frobNormSq (linCombPair T (du c)).2) ≤ 100 * s :=
      (Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg (linCombPair T (du c)).1, hfr])).trans_eq (Real.sqrt_sq (by positivity))
    unfold staggeredCellC1Norm; simp_rw [sub_self, h0]
    have ha := (hsup_c (cellHorizEdges R) _ (Real.sqrt_nonneg _)).trans h1
    have hb' := (hsup_c (cellVertEdges R) _ (Real.sqrt_nonneg _)).trans h2
    have h3 := hsup_c (validGridNeighbors (cellHorizEdges R) (1, 0)) 0 le_rfl
    have h4 := hsup_c (validGridNeighbors (cellHorizEdges R) (0, 1)) 0 le_rfl
    have h5 := hsup_c (validGridNeighbors (cellVertEdges R) (1, 0)) 0 le_rfl
    have h6 := hsup_c (validGridNeighbors (cellVertEdges R) (0, 1)) 0 le_rfl
    have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith only [ha, hb', h3, h4, h5, h6, hRnn]
  refine ⟨fun x => by rw [hu_eq]; exact Submodule.smul_mem _ _ hcol_span,
    by rw [hu_eq]; exact hb.1, by rw [hu_eq, hdu_eq]; exact hb.2.1,
    hanc_C1, hdot_rt, by rw [hu_eq]; exact hsup, ?_⟩
  rw [hu_eq]
  have h1 : (L : ℝ)⁻¹ * staggeredCellC1Norm R _ _ ≤ (L : ℝ)⁻¹ * (700 * s) :=
    mul_le_mul_of_nonneg_left hb.1 (by positivity)
  have h2 : (L : ℝ)⁻¹ * (700 * s) ≤ p⁻¹ * (700 * s) := mul_le_mul_of_nonneg_right hL_inv_le (by positivity)
  linarith only [hsup, h1, h2]

private lemma ordered_sum_inv_pq_le_29 (M : PCMGroupRep) {L : ℕ} (hL : 1 ≤ L)
    {M_cut K_cut A B : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ)
    (hf : ∀ i j, orderedModeFreq j ≤ orderedModeFreq i →
      f i j ≤ A * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ +
        B * (L : ℝ)⁻¹ * (((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹ +
          (orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹)) :
    let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
      if orderedModeFreq j < orderedModeFreq i then 2
      else if orderedModeFreq i = orderedModeFreq j then 1 else 0
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut, w i j * f i j) ≤
      2 * (M.dim : ℝ) ^ 2 * A * (annulus2PiT M_cut K_cut) ^ 2 +
      24 * (M.dim : ℝ) ^ 2 * B * (K_cut / (L : ℝ)) * annulus2PiT M_cut K_cut := by
  intro w
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hterm : ∀ i j : OrderedModeIdx M M_cut K_cut,
      w i j * f i j ≤ 2 * (A * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ +
        B * (L : ℝ)⁻¹ * (((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹ +
          (orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹)) := fun i j => by
    have hnn : 0 ≤ A * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ +
        B * (L : ℝ)⁻¹ * (((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹ +
          (orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹) := by
      unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity
    dsimp only [w]
    by_cases hlt : orderedModeFreq j < orderedModeFreq i
    · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]; exact mul_le_mul_of_nonneg_left (hf i j hlt.le) (by norm_num)
    · by_cases heq : orderedModeFreq i = orderedModeFreq j
      · rw [ite_eq_right_iff.mpr fun h => absurd h hlt, ite_eq_left_iff.mpr fun h => absurd heq h, one_mul]
        have h1 := hf i j heq.ge
        linarith only [h1, hnn]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hlt, ite_eq_right_iff.mpr fun h => absurd h heq, zero_mul]
        linarith only [hnn]
  have hS2 := sum_orderedModeFreq_inv_sq_eq_29 M M_cut K_cut
  have hS1 := sum_orderedModeFreq_inv_le_29 M hM_pos hK
  have hT_nn : 0 ≤ annulus2PiT M_cut K_cut :=
    Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  calc ∑ i, ∑ j, w i j * f i j
      ≤ ∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
          2 * (A * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ +
            B * (L : ℝ)⁻¹ * (((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹ +
              (orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = 2 * A * (∑ i, ((orderedModeFreq i) ^ 2)⁻¹) * (∑ j, ((orderedModeFreq j) ^ 2)⁻¹) +
        2 * B * (L : ℝ)⁻¹ * ((∑ i, ((orderedModeFreq i) ^ 2)⁻¹) * (∑ j, (orderedModeFreq j)⁻¹) +
          (∑ i, (orderedModeFreq i)⁻¹) * (∑ j, ((orderedModeFreq j) ^ 2)⁻¹)) := by
        have h1 : ∀ i j : OrderedModeIdx M M_cut K_cut,
            2 * (A * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ +
              B * (L : ℝ)⁻¹ * (((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹ +
                (orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹)) =
            (2 * A * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹) +
            ((2 * B * (L : ℝ)⁻¹ * ((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹) +
             (2 * B * (L : ℝ)⁻¹ * (orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹)) := fun i j => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        have hF : ∀ (c : ℝ) (f1 g1 : OrderedModeIdx M M_cut K_cut → ℝ),
            (∑ i, ∑ j, c * f1 i * g1 j) = c * (∑ i, f1 i) * (∑ j, g1 j) := fun c f1 g1 => by
          calc (∑ i, ∑ j, c * f1 i * g1 j)
              = ∑ i, (c * f1 i) * (∑ j, g1 j) := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = (∑ i, c * f1 i) * (∑ j, g1 j) := (Finset.sum_mul _ _ _).symm
            _ = c * (∑ i, f1 i) * (∑ j, g1 j) := by rw [← Finset.mul_sum]
        rw [hF, hF, hF]; ring
    _ ≤ 2 * (M.dim : ℝ) ^ 2 * A * (annulus2PiT M_cut K_cut) ^ 2 +
        24 * (M.dim : ℝ) ^ 2 * B * (K_cut / (L : ℝ)) * annulus2PiT M_cut K_cut := by
        rw [hS2]
        have h1 : (M.dim : ℝ) * annulus2PiT M_cut K_cut * (∑ j, (orderedModeFreq j)⁻¹) ≤
            (M.dim : ℝ) * annulus2PiT M_cut K_cut * (6 * (M.dim : ℝ) * K_cut) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
        have h2 : (∑ i, (orderedModeFreq i)⁻¹) * ((M.dim : ℝ) * annulus2PiT M_cut K_cut) ≤
            (6 * (M.dim : ℝ) * K_cut) * ((M.dim : ℝ) * annulus2PiT M_cut K_cut) :=
          mul_le_mul_of_nonneg_right hS1 (by positivity)
        have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 2 * B * (L : ℝ)⁻¹)
        have heq1 : 2 * A * ((M.dim : ℝ) * annulus2PiT M_cut K_cut) * ((M.dim : ℝ) * annulus2PiT M_cut K_cut) =
            2 * (M.dim : ℝ) ^ 2 * A * (annulus2PiT M_cut K_cut) ^ 2 := by ring
        have heq2 : 2 * B * (L : ℝ)⁻¹ * ((M.dim : ℝ) * annulus2PiT M_cut K_cut * (6 * (M.dim : ℝ) * K_cut) +
            6 * (M.dim : ℝ) * K_cut * ((M.dim : ℝ) * annulus2PiT M_cut K_cut)) =
            24 * (M.dim : ℝ) ^ 2 * B * (K_cut / (L : ℝ)) * annulus2PiT M_cut K_cut := by
          rw [div_eq_mul_inv]; ring
        linarith only [h3, heq1, heq2]

/-- Unified package of the 5 `t = 0, 1, 2` `R_det`/`R_noise` bounds at a single `(C_2, C_8)`. -/
private structure PhysicalOrder2Bounds29 (M : PCMGroupRep) (β h : ℝ) (R L : ℕ)
    (C : PinnedCellData M β (R * L)) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (C_2 C_8 : ℝ) where
  hRdet0 : ∀ (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
      (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e)) →
      (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e)) →
      (∀ e, IsInLieAlg M (F₁ e)) → (∀ e, IsInLieAlg M (F₂ e)) →
      (∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)) →
      (∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)) →
      (∀ c q, IsInLieAlg M (F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)) →
      (∀ c q, IsInLieAlg M (F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) →
      ∀ ω,
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        |jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ ω| ≤
          H_sc * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (staggeredCellC1Norm R
                (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
                (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
              staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
             staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
              staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
                (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)))
  hRdet1 : ∀ (u v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (hv : ∀ x, IsInLieAlg M (v x)) (_hv_bdry : ∀ x ∈ cellBoundary (R * L), v x = 0)
      (v_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (dSv_anc dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
      (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e)) →
      (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e)) →
      (∀ e, IsInLieAlg M (F₁ e)) → (∀ e, IsInLieAlg M (F₂ e)) →
      ∀ p,
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        |jointDeriv M C h T v hv v_anc dSv_anc (fun q => jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ q.1) p| ≤
          32 * M_sc * (1 + M_sc ^ 2) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (staggeredCellC1Norm R
                (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
                (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
              staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
             staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
              staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
                (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
            (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))))
  hRnoise1 : ∀ (u v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (hu : ∀ x, IsInLieAlg M (u x)) (_hu_bdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
      (hv : ∀ x, IsInLieAlg M (v x)) (v_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (dSv_anc F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
        let u_anc := fun c : Fin L × Fin L => u (subcellShiftSite R c (0, 0))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        |∫ p, jointDeriv M C h T v hv v_anc dSv_anc
          (jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc) p ∂(jointCellMeasure M C)| ≤
          ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            let fc := (F_anc c) ∘ finProdFinEquiv.symm
            let bfc := (BuF_anc c) ∘ finProdFinEquiv.symm
            let dsvc := (dSv_anc c) ∘ finProdFinEquiv.symm
            let Ac := adMatrix M T (u_anc c)
            let dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (E_sc * dSuc * Real.sqrt (dotProduct fc fc) +
              Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
                Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc))) *
            (Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc) * Real.sqrt (dotProduct dsvc dsvc))
  hRdet2 : ∀ (u v w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (hv : ∀ x, IsInLieAlg M (v x)) (hw : ∀ x, IsInLieAlg M (w x))
      (_hv_bdry : ∀ x ∈ cellBoundary (R * L), v x = 0) (_hw_bdry : ∀ x ∈ cellBoundary (R * L), w x = 0)
      (v_anc w_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (dSv_anc dSw_anc dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
      (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e)) →
      (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e)) →
      (∀ e, IsInLieAlg M (F₁ e)) → (∀ e, IsInLieAlg M (F₂ e)) →
      ∀ p,
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        |jointDeriv M C h T w hw w_anc dSw_anc (jointDeriv M C h T v hv v_anc dSv_anc
          (fun q => jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ q.1)) p| ≤
          640 * M_sc * (1 + M_sc ^ 3) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (staggeredCellC1Norm R
                (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
                (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
              staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
             staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
              staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
                (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) *
            (subcellSiteSup R L c v + (L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) v).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) v).2 (subcellShiftSite R c q))) *
            (subcellSiteSup R L c w + (L : ℝ)⁻¹ * staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) w).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) w).2 (subcellShiftSite R c q))))
  hRnoise2 : ∀ (u v w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (hu : ∀ x, IsInLieAlg M (u x)) (hv : ∀ x, IsInLieAlg M (v x)) (hw : ∀ x, IsInLieAlg M (w x))
      (_hu_bdry : ∀ x ∈ cellBoundary (R * L), u x = 0) (_hv_bdry : ∀ x ∈ cellBoundary (R * L), v x = 0)
      (_hw_bdry : ∀ x ∈ cellBoundary (R * L), w x = 0)
      (v_anc w_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (dSv_anc dSw_anc F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
        let u_anc := fun c : Fin L × Fin L => u (subcellShiftSite R c (0, 0))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        let dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
        let E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
          (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) + 16 * M_sc * (1 + M_sc ^ 2) * E_sc)
        let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
        |∫ p, jointDeriv M C h T w hw w_anc dSw_anc (jointDeriv M C h T v hv v_anc dSv_anc
          (jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc)) p ∂(jointCellMeasure M C)| ≤
          ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            let fc := (F_anc c) ∘ finProdFinEquiv.symm
            let bfc := (BuF_anc c) ∘ finProdFinEquiv.symm
            let dsvc := (dSv_anc c) ∘ finProdFinEquiv.symm
            let dswc := (dSw_anc c) ∘ finProdFinEquiv.symm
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
             nr * (dC_sc * W * nsv))

/-- Pure real-number monotonicity helper for the `hRnoise2` cell summand. -/
private lemma rnoise2_mono_cell_le
    {Ed E_sc dCd dC_sc E2d E2_sc Cd C_op dSuc V W nf nd nsv nsw nAv : ℝ}
    (hEd_nn : 0 ≤ Ed) (hdCd_nn : 0 ≤ dCd) (hE2d_nn : 0 ≤ E2d) (hCd_nn : 0 ≤ Cd)
    (hE_le : Ed ≤ E_sc) (hdC_le : dCd ≤ dC_sc) (hE2_le : E2d ≤ E2_sc) (hC_le : Cd ≤ C_op)
    (hdSu_nn : 0 ≤ dSuc) (hV_nn : 0 ≤ V) (hW_nn : 0 ≤ W)
    (hnf_nn : 0 ≤ nf) (hnd_nn : 0 ≤ nd) (hnsv_nn : 0 ≤ nsv) (hnsw_nn : 0 ≤ nsw) (hAv_nn : 0 ≤ nAv) :
    ((E2d * dSuc * V * nf + dCd * V * nd + nAv * (Ed * dSuc * nf + Cd * nd)) * (Cd * nsw) +
     (E2d * dSuc * W * nf + dCd * W * nd) * (Cd * nsv) +
     (Ed * dSuc * nf + Cd * nd) * (dCd * W * nsv)) ≤
    ((E2_sc * dSuc * V * nf + dC_sc * V * nd + nAv * (E_sc * dSuc * nf + C_op * nd)) * (C_op * nsw) +
     (E2_sc * dSuc * W * nf + dC_sc * W * nd) * (C_op * nsv) +
     (E_sc * dSuc * nf + C_op * nd) * (dC_sc * W * nsv)) := by
  have hE_nn : 0 ≤ E_sc := hEd_nn.trans hE_le
  have hdC_nn : 0 ≤ dC_sc := hdCd_nn.trans hdC_le
  have hE2_nn : 0 ≤ E2_sc := hE2d_nn.trans hE2_le
  have hC_nn : 0 ≤ C_op := hCd_nn.trans hC_le
  have hnr : Ed * dSuc * nf + Cd * nd ≤ E_sc * dSuc * nf + C_op * nd :=
    add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE_le hdSu_nn) hnf_nn)
      (mul_le_mul_of_nonneg_right hC_le hnd_nn)
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE2_le hdSu_nn) hV_nn) hnf_nn)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdC_le hV_nn) hnd_nn))
      (mul_le_mul_of_nonneg_left hnr hAv_nn))
      (mul_le_mul_of_nonneg_right hC_le hnsw_nn) (by positivity) (by positivity)
  · exact mul_le_mul (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE2_le hdSu_nn) hW_nn) hnf_nn)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdC_le hW_nn) hnd_nn))
      (mul_le_mul_of_nonneg_right hC_le hnsv_nn) (by positivity) (by positivity)
  · exact mul_le_mul hnr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdC_le hW_nn) hnsv_nn)
      (by positivity) (by positivity)

private lemma physicalOrder2Bounds_of_liu_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_2 C_8 : ℝ, 0 < C_2 ∧ 0 < C_8 ∧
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
        (_hsup : concretePinnedHessianSup M β R ≤ h),
        Nonempty (PhysicalOrder2Bounds29 M β h R L C T C_2 C_8) := by
  obtain ⟨C_2a, hC2a, hRd0⟩ := abs_jointDerivRDet_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  obtain ⟨C_8a, hC8a, hRd1⟩ := abs_jointDeriv_jointDerivRDet_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_8b, C_2b, hC8b, hC2b, hRn1⟩ := abs_integral_jointDeriv_jointDerivRNoise_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_8c, hC8c, hRd2⟩ := abs_jointDeriv_jointDeriv_jointDerivRDet_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_8d, C_2d, hC8d, hC2d, hRn2⟩ := abs_integral_jointDeriv_jointDeriv_jointDerivRNoise_le_of_liu_5_1 M hM hLiu
  set C_2 := max (max C_2a C_2b) C_2d
  set C_8 := max (max C_8a C_8b) (max C_8c C_8d)
  have hC2_pos : 0 < C_2 := lt_of_lt_of_le hC2a (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC8_pos : 0 < C_8 := lt_of_lt_of_le hC8a (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_2, C_8, hC2_pos, hC8_pos, fun β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup => ⟨?_⟩⟩
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  set M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
  set E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
  set dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
  set E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
    (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) + 16 * M_sc * (1 + M_sc ^ 2) * E_sc)
  set C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  have hM_mono : ∀ c0, 0 ≤ c0 → c0 ≤ C_8 →
      let m0 := 4 * β * Real.sqrt (M.repDim : ℝ) + c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
      m0 * (1 + m0 ^ 2) ≤ M_sc * (1 + M_sc ^ 2) ∧ m0 * (1 + m0 ^ 3) ≤ M_sc * (1 + M_sc ^ 3) := fun c0 hc0 hle => by
    set m0 := 4 * β * Real.sqrt (M.repDim : ℝ) + c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    have h1 : m0 ≤ M_sc := by
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + β * (M.repDim : ℝ))) hlog_nn
      dsimp only [m0, M_sc]; linarith only [ha]
    exact ⟨mul_le_mul h1 (by have := pow_le_pow_left₀ (by positivity) h1 2; linarith only [this]) (by positivity) hM_nn,
      mul_le_mul h1 (by have := pow_le_pow_left₀ (by positivity) h1 3; linarith only [this]) (by positivity) hM_nn⟩
  have hH_mono : ∀ c0, 0 ≤ c0 → c0 ≤ C_2 → β + (c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 ≤ H_sc := fun c0 hc0 hle => by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + β * (M.repDim : ℝ))) hlog_nn
    have h2 := pow_le_pow_left₀ (by positivity) h1 2; dsimp only [H_sc]; linarith only [h2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u dSu F_anc F₁ F₂ hu1 hu2 hF1 hF2 hd1 hd2 hf1 hf2 ω
    have hb := hRd0 β hβ R L hR hL C T hskew horth hexp u dSu F_anc F₁ F₂ hu1 hu2 hF1 hF2 hd1 hd2 hf1 hf2 ω
    have hH := hH_mono C_2a hC2a.le (le_trans (le_max_left _ _) (le_max_left _ _))
    refine hb.trans (mul_le_mul_of_nonneg_right hH ?_)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => add_nonneg
      (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _))
      (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _)))
  · intro u v0 hv0 hv0_b v_anc dSv dSu F_anc F₁ F₂ hu1 hu2 hF1 hF2 p
    have hb := hRd1 β hβ R L hR hL C h T hskew horth hexp hspan hclosed u v0 hv0 hv0_b v_anc dSv dSu F_anc F₁ F₂ hu1 hu2 hF1 hF2 p
    have hm := (hM_mono C_8a hC8a.le (le_trans (le_max_left _ _) (le_max_left _ _))).1
    have hcoeff : 32 * (4 * β * Real.sqrt (M.repDim : ℝ) + C_8a * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) *
        (1 + (4 * β * Real.sqrt (M.repDim : ℝ) + C_8a * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) ≤
        32 * M_sc * (1 + M_sc ^ 2) := by
      have := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 32); linarith only [this]
    refine hb.trans (mul_le_mul_of_nonneg_right hcoeff ?_)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => mul_nonneg
      (add_nonneg (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _))
        (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _)))
      (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))))
  · intro u v0 hu hu_b hv0 v_anc dSv F_anc BuF_anc
    have hb := hRn1 β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup u v0 hu hu_b hv0 v_anc dSv F_anc BuF_anc
    have hm := (hM_mono C_8b hC8b.le (le_trans (le_max_right _ _) (le_max_left _ _))).1
    have hH := hH_mono C_2b hC2b.le (le_trans (le_max_right _ _) (le_max_left _ _))
    have hE_le : (2 * (M.dim : ℝ)) * (48 * (4 * β * Real.sqrt (M.repDim : ℝ) + C_8b * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) *
          (1 + (4 * β * Real.sqrt (M.repDim : ℝ) + C_8b * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) +
          8 * (2 * (M.dim : ℝ)) * (β + (C_2b * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2)) ≤ E_sc := by
      dsimp only [E_sc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 48)
      have h2 := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 8 * (2 * (M.dim : ℝ)))
      linarith only [h1, h2]
    have hC_le : Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * (β + (C_2b * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2)) ≤ C_op :=
      Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 2 * (M.dim : ℝ)); linarith only [this])
    refine hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity))
    dsimp only
    exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE_le
      (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)))
      (mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)) (by positivity)
      (add_nonneg (mul_nonneg (mul_nonneg hE_nn (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) (Real.sqrt_nonneg _))
        (mul_nonneg hCop_nn (Real.sqrt_nonneg _)))
  · intro u v0 w0 hv0 hw0 hv0_b hw0_b v_anc w_anc dSv dSw dSu F_anc F₁ F₂ hu1 hu2 hF1 hF2 p
    have hb := hRd2 β hβ R L hR hL C h T hskew horth hexp hspan hclosed u v0 w0 hv0 hw0 hv0_b hw0_b v_anc w_anc dSv dSw dSu F_anc F₁ F₂ hu1 hu2 hF1 hF2 p
    have hm := (hM_mono C_8c hC8c.le (le_trans (le_max_left _ _) (le_max_right _ _))).2
    have hcoeff : 640 * (4 * β * Real.sqrt (M.repDim : ℝ) + C_8c * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) *
        (1 + (4 * β * Real.sqrt (M.repDim : ℝ) + C_8c * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 3) ≤
        640 * M_sc * (1 + M_sc ^ 3) := by
      have := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 640); linarith only [this]
    refine hb.trans (mul_le_mul_of_nonneg_right hcoeff ?_)
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => mul_nonneg (mul_nonneg
      (add_nonneg (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _))
        (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _)))
      (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))))
      (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))))
  · intro u v0 w0 hu hv0 hw0 hu_b hv0_b hw0_b v_anc w_anc dSv dSw F_anc BuF_anc
    have hb := hRn2 β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup u v0 w0 hu hv0 hw0 hu_b hv0_b hw0_b v_anc w_anc dSv dSw F_anc BuF_anc
    have hm := hM_mono C_8d hC8d.le (le_trans (le_max_right _ _) (le_max_right _ _))
    have hH := hH_mono C_2d hC2d.le (le_max_right _ _)
    set md := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8d * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    set Hd := β + (C_2d * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    set Ed := (2 * (M.dim : ℝ)) * (48 * md * (1 + md ^ 2) + 8 * (2 * (M.dim : ℝ)) * Hd)
    set dCd := (2 * (M.dim : ℝ)) * 16 * md * (1 + md ^ 2)
    set E2d := (2 * (M.dim : ℝ)) * (960 * md * (1 + md ^ 3) + (2 * (M.dim : ℝ)) * 256 * md * (1 + md ^ 2) + 16 * md * (1 + md ^ 2) * Ed)
    set Cd := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * Hd)
    have hEd_le : Ed ≤ E_sc := by
      dsimp only [Ed, E_sc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hm.1 (by norm_num : (0 : ℝ) ≤ 48)
      have h2 := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 8 * (2 * (M.dim : ℝ)))
      linarith only [h1, h2]
    have hdCd_le : dCd ≤ dC_sc := by
      dsimp only [dCd, dC_sc]; linarith only [mul_le_mul_of_nonneg_left hm.1 (by positivity : 0 ≤ (2 * (M.dim : ℝ)) * 16)]
    have hE2d_le : E2d ≤ E2_sc := by
      dsimp only [E2d, E2_sc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hm.2 (by norm_num : (0 : ℝ) ≤ 960)
      have h2 := mul_le_mul_of_nonneg_left hm.1 (by positivity : 0 ≤ (2 * (M.dim : ℝ)) * 256)
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hm.1 (by norm_num : (0 : ℝ) ≤ 16)) hEd_le (by positivity) (by positivity)
      linarith only [h1, h2, h3]
    have hCd_le : Cd ≤ C_op := Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 2 * (M.dim : ℝ)); linarith only [this])
    refine hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity))
    exact rnoise2_mono_cell_le (by positivity) (by positivity) (by positivity) (Real.sqrt_nonneg _)
      hEd_le hdCd_le hE2d_le hCd_le
      (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))
      (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _)))
      (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity)

/-! ### 2. Unified `B_3_err` & `B_4_err` Bound (`P1..P4` Modular Pieces) -/

private lemma phys_B34_P1_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (_hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (hw_j : ∀ x, IsInLieAlg M ((if isG_j then physModeF M T (R * L) m j else physModeG M T A₁ A₂ (R * L) m j) x)) :
    let S : ℕ := R * L
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let v_j := if isG_j then physModeG M T A₁ A₂ S m j else physModeF M T S m j
    let w_j := if isG_j then physModeF M T S m j else physModeG M T A₁ A₂ S m j
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSv_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
      else centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSw_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
      else centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let BF := endpointAvgBracketField f_i (discreteGradField S v_j).1 (discreteGradField S v_j).2
    let BuF := fun c => cornerBracketCoords M T (dSv_j c) (f_i (subcellShiftSite R c (0, 0)))
    |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
      (fun q => jointDerivRDet M C T g_i dSg_i BuF BF.1 BF.2 q.1) r ∂(jointCellMeasure M C)| ≤
      10 ^ 15 * (M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ := by
  intro S α M_sc f_i g_i v_j w_j dSg_i dSv_j dSw_j BF BuF
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hL_inv_p : (L : ℝ)⁻¹ ≤ α * p⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp_pos]
    have hpK : p ≤ K_cut := by dsimp only [p]; unfold orderedModeFreq; exact mem_halfAnnulusInt_le_K hK i.2.2.2
    have hm_nn : 0 ≤ 4 * Real.pi * (m : ℝ) := by positivity
    have h1 : p ≤ K_cut + 4 * Real.pi * (m : ℝ) := by linarith only [hpK, hm_nn]
    calc (L : ℝ)⁻¹ * p ≤ (L : ℝ)⁻¹ * (K_cut + 4 * Real.pi * (m : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = α := by dsimp only [α]; ring
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  set sv : ℝ := if isG_j then 2 * q⁻¹ else 1
  set sw : ℝ := if isG_j then 1 else 2 * q⁻¹
  have hsv_nn : 0 ≤ sv := by dsimp only [sv]; split_ifs <;> positivity
  have hsv_sw : sv * sw = 2 * q⁻¹ := by dsimp only [sv, sw]; cases isG_j <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
  have hinv_p2 : p⁻¹ * p⁻¹ = (p ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hinv_q2 : q⁻¹ * q⁻¹ = (q ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hg_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hw_bdry : ∀ x ∈ cellBoundary S, w_j x = 0 := fun x hx => by
    dsimp only [w_j]; cases isG_j
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
    · simp only [↓reduceIte]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hf_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hg_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true i c
  have hv_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 isG_j j c
  have hw_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 (!isG_j) j c
  have hBF_sub := fun c => bracket_subcell_C1_and_osc_le_29 M T hskew horth hclosed hR hL c
    f_i (discreteGradField S v_j).1 (discreteGradField S v_j).2
    ((hf_sub c).1 (subcellShiftSite R c (0, 0))) (dSv_j c)
    (by positivity : 0 ≤ 2 * p⁻¹) (by positivity : 0 ≤ 700 * (L : ℝ)⁻¹)
    (by positivity : 0 ≤ 700 * sv) (by positivity : 0 ≤ 1600 * sv * α)
    (by simpa [f_i, p] using (hf_sub c).2.2.2.2.2.1)
    (by have h1 := (hf_sub c).2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h1
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    (by simpa [v_j, sv] using (hv_sub c).2.1)
    (by simpa [v_j, dSv_j, sv] using (hv_sub c).2.2.1)
  have hmem : ∀ X, X ∈ Submodule.span ℝ (Set.range T) → IsInLieAlg M X := fun X hX =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp hX
  have hf_sp := (hf_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hg_sp := (hg_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hv_sp := (hv_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hg_lie : ∀ x, IsInLieAlg M (g_i x) := fun x => hmem _ (hg_sp x)
  have hBF_lie : (∀ e, IsInLieAlg M (BF.1 e)) ∧ (∀ e, IsInLieAlg M (BF.2 e)) := by
    unfold BF endpointAvgBracketField
    exact ⟨fun e => hmem _ (matAd_mem_span_of_closed T hclosed (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hv_sp _) (hv_sp _)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hf_sp _) (hf_sp _)))),
      fun e => hmem _ (matAd_mem_span_of_closed T hclosed (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hv_sp _) (hv_sp _)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hf_sp _) (hf_sp _))))⟩
  have hpt : ∀ r, |jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
      (fun q => jointDerivRDet M C T g_i dSg_i BuF BF.1 BF.2 q.1) r| ≤
      10 ^ 15 * (M_sc * (1 + M_sc ^ 2)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun r => by
    have hb := hb2.hRdet1 g_i w_j hw_j hw_bdry (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j dSg_i BuF BF.1 BF.2
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hg_sp _) (hg_sp _))))
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hg_sp _) (hg_sp _))))
      hBF_lie.1 hBF_lie.2 r
    have hcell : ∀ c : Fin L × Fin L,
        (staggeredCellC1Norm R (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).1)
            (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).2) *
          staggeredCellC1Norm R (fun q0 => BF.1 (subcellShiftSite R c q0)) (fun q0 => BF.2 (subcellShiftSite R c q0)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSg_i c)).1) (fun _ => (linCombPair T (dSg_i c)).2) *
          staggeredCellC1Norm R (fun q0 => BF.1 (subcellShiftSite R c q0) - (linCombPair T (BuF c)).1)
            (fun q0 => BF.2 (subcellShiftSite R c q0) - (linCombPair T (BuF c)).2)) *
        (subcellSiteSup R L c w_j + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S w_j).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S w_j).2 (subcellShiftSite R c q0))) ≤
        2 * 10 ^ 13 * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun c => by
      have hgo : staggeredCellC1Norm R (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).1)
          (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).2) ≤ 3200 * p⁻¹ * α := by
        have h := (hg_sub c).2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
      have hga : staggeredCellC1Norm R (fun _ => (linCombPair T (dSg_i c)).1) (fun _ => (linCombPair T (dSg_i c)).2) ≤ 400 * p⁻¹ := by
        have h := (hg_sub c).2.2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
      have hB1 : staggeredCellC1Norm R (fun q0 => BF.1 (subcellShiftSite R c q0)) (fun q0 => BF.2 (subcellShiftSite R c q0)) ≤
          2000000 * sv * p⁻¹ := by
        have h := (hBF_sub c).1
        have hL_p : (L : ℝ)⁻¹ ≤ p⁻¹ := hL_inv_p.trans ((mul_le_mul_of_nonneg_right hKL1 (by positivity)).trans_eq (one_mul _))
        have h2 : 4 * (700 * sv) * (2 * p⁻¹ + 700 * (L : ℝ)⁻¹) ≤ 4 * (700 * sv) * (702 * p⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith only [hL_p]) (by positivity)
        have hnn : 0 ≤ sv * p⁻¹ := by positivity
        linarith only [h, h2, hnn]
      have hBo : staggeredCellC1Norm R (fun q0 => BF.1 (subcellShiftSite R c q0) - (linCombPair T (BuF c)).1)
          (fun q0 => BF.2 (subcellShiftSite R c q0) - (linCombPair T (BuF c)).2) ≤ 6000000 * sv * α * p⁻¹ := by
        have h := (hBF_sub c).2.1
        have h2 : 12 * (700 * sv) * (700 * (L : ℝ)⁻¹) ≤ 12 * (700 * sv) * (700 * (α * p⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_inv_p (by norm_num)) (by positivity)
        have hnn : 0 ≤ sv * α * p⁻¹ := by positivity
        linarith only [h, h2, hnn]
      have hW : subcellSiteSup R L c w_j + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S w_j).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S w_j).2 (subcellShiftSite R c q0)) ≤ 702 * q⁻¹ * sw := by
        have h := (hw_sub c).2.2.2.2.2.2; cases isG_j <;> simpa [w_j, sw, q] using h
      have hm1 := mul_le_mul hgo hB1 (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hm2 := mul_le_mul hga hBo (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hsum_le : staggeredCellC1Norm R (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).1)
            (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).2) *
          staggeredCellC1Norm R (fun q0 => BF.1 (subcellShiftSite R c q0)) (fun q0 => BF.2 (subcellShiftSite R c q0)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSg_i c)).1) (fun _ => (linCombPair T (dSg_i c)).2) *
          staggeredCellC1Norm R (fun q0 => BF.1 (subcellShiftSite R c q0) - (linCombPair T (BuF c)).1)
            (fun q0 => BF.2 (subcellShiftSite R c q0) - (linCombPair T (BuF c)).2) ≤
          10 ^ 10 * sv * α * (p ^ 2)⁻¹ := by
        have hrew1 : (3200 * p⁻¹ * α) * (2000000 * sv * p⁻¹) = 6400000000 * (sv * α * (p ^ 2)⁻¹) := by rw [← hinv_p2]; ring
        have hrew2 : (400 * p⁻¹) * (6000000 * sv * α * p⁻¹) = 2400000000 * (sv * α * (p ^ 2)⁻¹) := by rw [← hinv_p2]; ring
        have hnn : 0 ≤ sv * α * (p ^ 2)⁻¹ := by positivity
        linarith only [hm1, hm2, hrew1, hrew2, hnn]
      have hprod := mul_le_mul hsum_le hW
        (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) (by positivity)
      have hrew3 : (10 ^ 10 * sv * α * (p ^ 2)⁻¹) * (702 * q⁻¹ * sw) =
          14040000000000 * (α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) := by
        calc _ = 702 * 10 ^ 10 * (sv * sw) * q⁻¹ * α * (p ^ 2)⁻¹ := by ring
          _ = 702 * 10 ^ 10 * (2 * q⁻¹) * q⁻¹ * α * (p ^ 2)⁻¹ := by rw [hsv_sw]
          _ = 14040000000000 * (α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) := by rw [← hinv_q2]; ring
      have hnn : 0 ≤ α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
      linarith only [hprod, hrew3, hnn]
    calc _ ≤ 32 * M_sc * (1 + M_sc ^ 2) * (2 * 10 ^ 13 * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) :=
          hb.trans (mul_le_mul_of_nonneg_left (avg_fin_prod_le hL hcell) (by positivity))
      _ ≤ 10 ^ 15 * (M_sc * (1 + M_sc ^ 2)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by
          have hnn : 0 ≤ (M_sc * (1 + M_sc ^ 2)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
          linarith only [hnn]
  have hsm := jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup w_j hw_j
    (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
    (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
      g_i hg_lie hg_bdry (fun c => g_i (subcellShiftSite R c (0, 0))) (fun c => (hg_lie _).1) dSg_i BuF BF.1 BF.2)
  calc _ ≤ ∫ r, |jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
        (fun q => jointDerivRDet M C T g_i dSg_i BuF BF.1 BF.2 q.1) r| ∂(jointCellMeasure M C) := abs_integral_le_integral_abs
    _ ≤ ∫ _r, _ ∂(jointCellMeasure M C) := integral_mono (jointSmoothPoly_integrable M hR hL C hsm).abs (integrable_const _) hpt
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

private lemma phys_B34_P2_29
    (M : PCMGroupRep)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (_hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x))
    (hw_j : ∀ x, IsInLieAlg M ((if isG_j then physModeF M T (R * L) m j else physModeG M T A₁ A₂ (R * L) m j) x)) :
    let S : ℕ := R * L
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
    let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let w_j := if isG_j then physModeF M T S m j else physModeG M T A₁ A₂ S m j
    let dSv_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
      else centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSw_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
      else centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let BuF := fun c => cornerBracketCoords M T (dSv_j c) (f_i (subcellShiftSite R c (0, 0)))
    let B2F := fun c => cornerBracketCoords M T (BuF c) (g_i (subcellShiftSite R c (0, 0)))
    |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
      (jointDerivRNoise M (h := h) C T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) BuF B2F) r ∂(jointCellMeasure M C)| ≤
      10 ^ 9 * ((M.dim : ℝ) * E_sc) * C_op * (L : ℝ)⁻¹ * ((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹ := by
  intro S M_sc H_sc E_sc C_op f_i g_i w_j dSv_j dSw_j BuF B2F
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  have hdim1 : (1 : ℝ) ≤ (M.dim : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt M.dim_pos)
  set sv : ℝ := if isG_j then 2 * q⁻¹ else 1
  set sw : ℝ := if isG_j then 1 else 2 * q⁻¹
  have hsv_nn : 0 ≤ sv := by dsimp only [sv]; split_ifs <;> positivity
  have hsv_sw : sv * sw = 2 * q⁻¹ := by dsimp only [sv, sw]; cases isG_j <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
  have hinv_p2 : p⁻¹ * p⁻¹ = (p ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hg_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hf_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hg_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true i c
  have hv_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 isG_j j c
  have hw_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 (!isG_j) j c
  let v_j := if isG_j then physModeG M T A₁ A₂ S m j else physModeF M T S m j
  let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
  have hBF_sub := fun c => bracket_subcell_C1_and_osc_le_29 M T hskew horth hclosed hR hL c
    f_i (discreteGradField S v_j).1 (discreteGradField S v_j).2
    ((hf_sub c).1 (subcellShiftSite R c (0, 0))) (dSv_j c)
    (by positivity : 0 ≤ 2 * p⁻¹) (by positivity : 0 ≤ 700 * (L : ℝ)⁻¹)
    (by positivity : 0 ≤ 700 * sv) (by positivity : 0 ≤ 1600 * sv * α)
    (by simpa [f_i, p] using (hf_sub c).2.2.2.2.2.1)
    (by have h1 := (hf_sub c).2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h1
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    (by simpa [v_j, sv] using (hv_sub c).2.1)
    (by simpa [v_j, dSv_j, sv] using (hv_sub c).2.2.1)
  have hb := hb2.hRnoise1 g_i w_j hg_i hg_bdry hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j BuF B2F
  refine hb.trans (avg_fin_prod_le hL fun c => ?_)
  dsimp only
  rw [adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero, dotProduct_zero, Real.sqrt_zero, mul_zero, add_zero]
  have hg1 : staggeredCellC1Norm R (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0))
      (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0)) ≤ 1400 * p⁻¹ := by
    have h := (hg_sub c).2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
  have hBu_rt : Real.sqrt (dotProduct ((BuF c) ∘ finProdFinEquiv.symm) ((BuF c) ∘ finProdFinEquiv.symm)) ≤ 400 * sv * p⁻¹ := by
    have h1 := (hBF_sub c).2.2
    have h2 : dotProduct ((dSv_j c) ∘ finProdFinEquiv.symm) ((dSv_j c) ∘ finProdFinEquiv.symm) ≤ (100 * sv) ^ 2 := by
      have hrt := (hv_sub c).2.2.2.2.1
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      have hdn : 0 ≤ dotProduct ((dSv_j c) ∘ finProdFinEquiv.symm) ((dSv_j c) ∘ finProdFinEquiv.symm) :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rwa [Real.sq_sqrt hdn] at hsq
    have h3 : dotProduct ((BuF c) ∘ finProdFinEquiv.symm) ((BuF c) ∘ finProdFinEquiv.symm) ≤ (400 * sv * p⁻¹) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (2 * p⁻¹) ^ 2)
      have heq : 4 * (2 * p⁻¹) ^ 2 * (100 * sv) ^ 2 = (400 * sv * p⁻¹) ^ 2 := by ring
      linarith only [h1, hmul, heq]
    exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
  have hnsw : Real.sqrt (dotProduct ((dSw_j c) ∘ finProdFinEquiv.symm) ((dSw_j c) ∘ finProdFinEquiv.symm)) ≤ 100 * sw := by
    have h := (hw_sub c).2.2.2.2.1; cases isG_j <;> simpa [dSw_j, sw, q] using h
  have hL_term := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg1 (by positivity : (0 : ℝ) ≤ (L : ℝ)⁻¹)) hE_nn)
    hBu_rt (Real.sqrt_nonneg _) (by positivity)
  have hR_term := mul_le_mul_of_nonneg_left hnsw hCop_nn
  have hprod := mul_le_mul hL_term hR_term (by positivity) (by positivity)
  have hrew : E_sc * ((L : ℝ)⁻¹ * (1400 * p⁻¹)) * (400 * sv * p⁻¹) * (C_op * (100 * sw)) =
      112000000 * (E_sc * C_op * (L : ℝ)⁻¹ * (p ^ 2)⁻¹ * q⁻¹) := by
    calc _ = 56000000 * (sv * sw) * (E_sc * C_op * (L : ℝ)⁻¹ * (p⁻¹ * p⁻¹)) := by ring
      _ = 56000000 * (2 * q⁻¹) * (E_sc * C_op * (L : ℝ)⁻¹ * (p ^ 2)⁻¹) := by rw [hsv_sw, hinv_p2]
      _ = 112000000 * (E_sc * C_op * (L : ℝ)⁻¹ * (p ^ 2)⁻¹ * q⁻¹) := by ring
  have hnn : 0 ≤ E_sc * C_op * (L : ℝ)⁻¹ * (p ^ 2)⁻¹ * q⁻¹ := by positivity
  have hdim_le : E_sc * C_op * (L : ℝ)⁻¹ * (p ^ 2)⁻¹ * q⁻¹ ≤ ((M.dim : ℝ) * E_sc) * C_op * (L : ℝ)⁻¹ * (p ^ 2)⁻¹ * q⁻¹ := by
    have := mul_le_mul_of_nonneg_right hdim1 hnn; linarith only [this]
  dsimp only [C_op] at hprod hrew hnn hdim_le ⊢
  linarith only [hprod, hrew, hnn, hdim_le]

private lemma phys_B34_P3_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (_hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x))
    (hw_j : ∀ x, IsInLieAlg M ((if isG_j then physModeF M T (R * L) m j else physModeG M T A₁ A₂ (R * L) m j) x)) :
    let S : ℕ := R * L
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let v_j := if isG_j then physModeG M T A₁ A₂ S m j else physModeF M T S m j
    let w_j := if isG_j then physModeF M T S m j else physModeG M T A₁ A₂ S m j
    let dSf_i := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSv_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
      else centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSw_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
      else centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
      (jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (fun q => jointDerivRDet M C T f_i dSf_i dSv_j (discreteGradField S v_j).1 (discreteGradField S v_j).2 q.1)) r
      ∂(jointCellMeasure M C)| ≤
      5 * 10 ^ 15 * (M_sc * (1 + M_sc ^ 3)) * α * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ := by
  intro S α M_sc f_i g_i v_j w_j dSf_i dSg_i dSv_j dSw_j
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  set sv : ℝ := if isG_j then 2 * q⁻¹ else 1
  set sw : ℝ := if isG_j then 1 else 2 * q⁻¹
  have hsv_nn : 0 ≤ sv := by dsimp only [sv]; split_ifs <;> positivity
  have hsv_sw : sv * sw = 2 * q⁻¹ := by dsimp only [sv, sw]; cases isG_j <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
  have hinv_p2 : p⁻¹ * p⁻¹ = (p ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hinv_q2 : q⁻¹ * q⁻¹ = (q ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hf_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hg_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hw_bdry : ∀ x ∈ cellBoundary S, w_j x = 0 := fun x hx => by
    dsimp only [w_j]; cases isG_j
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
    · simp only [↓reduceIte]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hf_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hg_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true i c
  have hv_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 isG_j j c
  have hw_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 (!isG_j) j c
  have hmem : ∀ X, X ∈ Submodule.span ℝ (Set.range T) → IsInLieAlg M X := fun X hX =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp hX
  have hf_sp := (hf_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hv_sp := (hv_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hpt : ∀ r, |jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
      (jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (fun q => jointDerivRDet M C T f_i dSf_i dSv_j (discreteGradField S v_j).1 (discreteGradField S v_j).2 q.1)) r| ≤
      5 * 10 ^ 15 * (M_sc * (1 + M_sc ^ 3)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun r => by
    have hb := hb2.hRdet2 f_i g_i w_j hg_i hw_j hg_bdry hw_bdry
      (fun c => g_i (subcellShiftSite R c (0, 0))) (fun c => w_j (subcellShiftSite R c (0, 0)))
      dSg_i dSw_j dSf_i dSv_j (discreteGradField S v_j).1 (discreteGradField S v_j).2
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hf_sp _) (hf_sp _))))
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hf_sp _) (hf_sp _))))
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hv_sp _) (hv_sp _))))
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hv_sp _) (hv_sp _)))) r
    have hcell : ∀ c : Fin L × Fin L,
        (staggeredCellC1Norm R (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).1)
            (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).2) *
          staggeredCellC1Norm R (fun q0 => (discreteGradField S v_j).1 (subcellShiftSite R c q0))
            (fun q0 => (discreteGradField S v_j).2 (subcellShiftSite R c q0)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSf_i c)).1) (fun _ => (linCombPair T (dSf_i c)).2) *
          staggeredCellC1Norm R (fun q0 => (discreteGradField S v_j).1 (subcellShiftSite R c q0) - (linCombPair T (dSv_j c)).1)
            (fun q0 => (discreteGradField S v_j).2 (subcellShiftSite R c q0) - (linCombPair T (dSv_j c)).2)) *
        (subcellSiteSup R L c g_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0))) *
        (subcellSiteSup R L c w_j + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S w_j).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S w_j).2 (subcellShiftSite R c q0))) ≤
        4 * 10 ^ 12 * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun c => by
      have hfo : staggeredCellC1Norm R (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).1)
          (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).2) ≤ 1600 * α := by
        have h := (hf_sub c).2.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
      have hfa : staggeredCellC1Norm R (fun _ => (linCombPair T (dSf_i c)).1) (fun _ => (linCombPair T (dSf_i c)).2) ≤ 200 := by
        have h := (hf_sub c).2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
      have hv1 : staggeredCellC1Norm R (fun q0 => (discreteGradField S v_j).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S v_j).2 (subcellShiftSite R c q0)) ≤ 700 * sv := by
        simpa [v_j, sv] using (hv_sub c).2.1
      have hvo : staggeredCellC1Norm R (fun q0 => (discreteGradField S v_j).1 (subcellShiftSite R c q0) - (linCombPair T (dSv_j c)).1)
          (fun q0 => (discreteGradField S v_j).2 (subcellShiftSite R c q0) - (linCombPair T (dSv_j c)).2) ≤ 1600 * sv * α := by
        simpa [v_j, dSv_j, sv] using (hv_sub c).2.2.1
      have hVg : subcellSiteSup R L c g_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0)) ≤ 1404 * (p ^ 2)⁻¹ := by
        have h := (hg_sub c).2.2.2.2.2.2; simp only [↓reduceIte] at h; exact h.trans_eq (by rw [← hinv_p2]; ring)
      have hW : subcellSiteSup R L c w_j + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S w_j).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S w_j).2 (subcellShiftSite R c q0)) ≤ 702 * q⁻¹ * sw := by
        have h := (hw_sub c).2.2.2.2.2.2; cases isG_j <;> simpa [w_j, sw, q] using h
      have hm1 := mul_le_mul hfo hv1 (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hm2 := mul_le_mul hfa hvo (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hsum_le : staggeredCellC1Norm R (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).1)
            (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).2) *
          staggeredCellC1Norm R (fun q0 => (discreteGradField S v_j).1 (subcellShiftSite R c q0))
            (fun q0 => (discreteGradField S v_j).2 (subcellShiftSite R c q0)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSf_i c)).1) (fun _ => (linCombPair T (dSf_i c)).2) *
          staggeredCellC1Norm R (fun q0 => (discreteGradField S v_j).1 (subcellShiftSite R c q0) - (linCombPair T (dSv_j c)).1)
            (fun q0 => (discreteGradField S v_j).2 (subcellShiftSite R c q0) - (linCombPair T (dSv_j c)).2) ≤
          1500000 * sv * α := by
        have hnn : 0 ≤ sv * α := by positivity
        linarith only [hm1, hm2, hnn]
      have hprod1 := mul_le_mul hsum_le hVg (add_nonneg (subcellSiteSup_nonneg _ _ _ _)
        (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) (by positivity)
      have hprod2 := mul_le_mul hprod1 hW (add_nonneg (subcellSiteSup_nonneg _ _ _ _)
        (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) (by positivity)
      have hrew : 1500000 * sv * α * (1404 * (p ^ 2)⁻¹) * (702 * q⁻¹ * sw) =
          2956824000000 * (α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) := by
        calc _ = 1500000 * 1404 * 702 * (sv * sw) * q⁻¹ * α * (p ^ 2)⁻¹ := by ring
          _ = 1500000 * 1404 * 702 * (2 * q⁻¹) * q⁻¹ * α * (p ^ 2)⁻¹ := by rw [hsv_sw]
          _ = 2956824000000 * (α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) := by rw [← hinv_q2]; ring
      have hnn : 0 ≤ α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
      linarith only [hprod2, hrew, hnn]
    calc _ ≤ 640 * M_sc * (1 + M_sc ^ 3) * (4 * 10 ^ 12 * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) :=
          hb.trans (mul_le_mul_of_nonneg_left (avg_fin_prod_le hL hcell) (by positivity))
      _ ≤ 5 * 10 ^ 15 * (M_sc * (1 + M_sc ^ 3)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by
          have hnn : 0 ≤ (M_sc * (1 + M_sc ^ 3)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
          linarith only [hnn]
  have hsm := jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup w_j hw_j
    (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
    (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup g_i hg_i
      (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
        f_i hf_i hf_bdry (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => (hf_i _).1) dSf_i dSv_j
        (discreteGradField S v_j).1 (discreteGradField S v_j).2))
  calc _ ≤ ∫ r, |jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
        (jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
          (fun q => jointDerivRDet M C T f_i dSf_i dSv_j (discreteGradField S v_j).1 (discreteGradField S v_j).2 q.1)) r|
        ∂(jointCellMeasure M C) := abs_integral_le_integral_abs
    _ ≤ ∫ _r, _ ∂(jointCellMeasure M C) := integral_mono (jointSmoothPoly_integrable M hR hL C hsm).abs (integrable_const _) hpt
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

/-- Pure real-number cell combination helper for `hRnoise2` (`nd = 0`). -/
private lemma rnoise2_cell_combine_le
    {E2_sc E_sc dC_sc C_op dSuc V W nf nd nsv nsw nr nAv : ℝ}
    {dSuB VB WB nfB nsvB nswB nAvB : ℝ}
    (hE2 : 0 ≤ E2_sc) (hE : 0 ≤ E_sc) (hdC : 0 ≤ dC_sc) (hCop : 0 ≤ C_op)
    (hdSu_nn : 0 ≤ dSuc) (hV_nn : 0 ≤ V) (hW_nn : 0 ≤ W)
    (hnf_nn : 0 ≤ nf) (hnsv_nn : 0 ≤ nsv) (hnsw_nn : 0 ≤ nsw) (hAv_nn : 0 ≤ nAv)
    (hnd0 : nd = 0) (hnr_eq : nr = E_sc * dSuc * nf + C_op * nd)
    (hdSu : dSuc ≤ dSuB) (hV : V ≤ VB) (hW : W ≤ WB)
    (hnf : nf ≤ nfB) (hnsv : nsv ≤ nsvB) (hnsw : nsw ≤ nswB) (hnAv : nAv ≤ nAvB) :
    (E2_sc * dSuc * V * nf + dC_sc * V * nd + nAv * nr) * (C_op * nsw) +
    (E2_sc * dSuc * W * nf + dC_sc * W * nd) * (C_op * nsv) +
    nr * (dC_sc * W * nsv) ≤
    (E2_sc * dSuB * VB * nfB + nAvB * (E_sc * dSuB * nfB)) * (C_op * nswB) +
    (E2_sc * dSuB * WB * nfB) * (C_op * nsvB) +
    (E_sc * dSuB * nfB) * (dC_sc * WB * nsvB) := by
  have hdSuB : 0 ≤ dSuB := hdSu_nn.trans hdSu
  have hVB : 0 ≤ VB := hV_nn.trans hV
  have hWB : 0 ≤ WB := hW_nn.trans hW
  have hnfB : 0 ≤ nfB := hnf_nn.trans hnf
  have hnsvB : 0 ≤ nsvB := hnsv_nn.trans hnsv
  have hnswB : 0 ≤ nswB := hnsw_nn.trans hnsw
  have hAvB : 0 ≤ nAvB := hAv_nn.trans hnAv
  rw [hnr_eq, hnd0]
  simp only [mul_zero, add_zero]
  have hnr : E_sc * dSuc * nf ≤ E_sc * dSuB * nfB :=
    mul_le_mul (mul_le_mul_of_nonneg_left hdSu hE) hnf hnf_nn (mul_nonneg hE hdSuB)
  have hS1 : (E2_sc * dSuc * V * nf + nAv * (E_sc * dSuc * nf)) * (C_op * nsw) ≤
      (E2_sc * dSuB * VB * nfB + nAvB * (E_sc * dSuB * nfB)) * (C_op * nswB) :=
    mul_le_mul (add_le_add
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hdSu hE2) hV hV_nn (mul_nonneg hE2 hdSuB))
        hnf hnf_nn (mul_nonneg (mul_nonneg hE2 hdSuB) hVB))
      (mul_le_mul hnAv hnr (mul_nonneg (mul_nonneg hE hdSu_nn) hnf_nn) hAvB))
      (mul_le_mul_of_nonneg_left hnsw hCop)
      (mul_nonneg hCop hnsw_nn)
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hE2 hdSuB) hVB) hnfB)
        (mul_nonneg hAvB (mul_nonneg (mul_nonneg hE hdSuB) hnfB)))
  have hS2 : E2_sc * dSuc * W * nf * (C_op * nsv) ≤ E2_sc * dSuB * WB * nfB * (C_op * nsvB) :=
    mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hdSu hE2) hW hW_nn (mul_nonneg hE2 hdSuB))
      hnf hnf_nn (mul_nonneg (mul_nonneg hE2 hdSuB) hWB))
      (mul_le_mul_of_nonneg_left hnsv hCop)
      (mul_nonneg hCop hnsv_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg hE2 hdSuB) hWB) hnfB)
  have hS3 : E_sc * dSuc * nf * (dC_sc * W * nsv) ≤ E_sc * dSuB * nfB * (dC_sc * WB * nsvB) :=
    mul_le_mul hnr (mul_le_mul (mul_le_mul_of_nonneg_left hW hdC) hnsv hnsv_nn (mul_nonneg hdC hWB))
      (mul_nonneg (mul_nonneg hdC hW_nn) hnsv_nn)
      (mul_nonneg (mul_nonneg hE hdSuB) hnfB)
  linarith only [hS1, hS2, hS3]

/-- Pure real-number algebraic cleanup for `phys_B34_P4_29` (zero nested `let` expansion). -/
private lemma rnoise2_P4_alg_le
    {E2_sc E_sc dC_sc C_op Linv p q sv sw d : ℝ}
    (hE2 : 0 ≤ E2_sc) (hE : 0 ≤ E_sc) (hdC : 0 ≤ dC_sc) (hCop : 0 ≤ C_op)
    (hL : 0 ≤ Linv) (hp : 0 < p) (hq : 0 < q) (hd : 0 ≤ d)
    (hsv_sw : sv * sw = 2 * q⁻¹) :
    (E2_sc * (700 * Linv) * (1404 * (p ^ 2)⁻¹) * (100 * sv) +
      16 * d * (p ^ 2)⁻¹ * (E_sc * (700 * Linv) * (100 * sv))) * (C_op * (100 * sw)) +
    E2_sc * (700 * Linv) * (702 * q⁻¹ * sw) * (100 * sv) * (C_op * (200 * p⁻¹)) +
    E_sc * (700 * Linv) * (100 * sv) * (dC_sc * (702 * q⁻¹ * sw) * (200 * p⁻¹)) ≤
    5 * 10 ^ 10 * ((E2_sc + d * E_sc) * C_op + E_sc * dC_sc) * Linv *
      ((p ^ 2)⁻¹ * q⁻¹ + p⁻¹ * (q ^ 2)⁻¹) := by
  have hinv_q2 : q⁻¹ * q⁻¹ = (q ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hrew : (E2_sc * (700 * Linv) * (1404 * (p ^ 2)⁻¹) * (100 * sv) +
        16 * d * (p ^ 2)⁻¹ * (E_sc * (700 * Linv) * (100 * sv))) * (C_op * (100 * sw)) +
      E2_sc * (700 * Linv) * (702 * q⁻¹ * sw) * (100 * sv) * (C_op * (200 * p⁻¹)) +
      E_sc * (700 * Linv) * (100 * sv) * (dC_sc * (702 * q⁻¹ * sw) * (200 * p⁻¹)) =
      (19656000000 * E2_sc + 224000000 * (d * E_sc)) * C_op * Linv * ((p ^ 2)⁻¹ * q⁻¹) +
      (19656000000 * E2_sc * C_op + 19656000000 * (E_sc * dC_sc)) * Linv * (p⁻¹ * (q ^ 2)⁻¹) := by
    calc _ = (9828000000 * E2_sc + 112000000 * (d * E_sc)) * (sv * sw) * C_op * Linv * (p ^ 2)⁻¹ +
          (9828000000 * E2_sc * C_op + 9828000000 * (E_sc * dC_sc)) * (sv * sw) * Linv * (p⁻¹ * q⁻¹) := by ring
      _ = (9828000000 * E2_sc + 112000000 * (d * E_sc)) * (2 * q⁻¹) * C_op * Linv * (p ^ 2)⁻¹ +
          (9828000000 * E2_sc * C_op + 9828000000 * (E_sc * dC_sc)) * (2 * q⁻¹) * Linv * (p⁻¹ * q⁻¹) := by rw [hsv_sw]
      _ = (19656000000 * E2_sc + 224000000 * (d * E_sc)) * C_op * Linv * ((p ^ 2)⁻¹ * q⁻¹) +
          (19656000000 * E2_sc * C_op + 19656000000 * (E_sc * dC_sc)) * Linv * (p⁻¹ * (q⁻¹ * q⁻¹)) := by ring
      _ = _ := by rw [hinv_q2]
  have hnn1 : 0 ≤ E2_sc * C_op * Linv * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnn2 : 0 ≤ d * E_sc * C_op * Linv * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnn3 : 0 ≤ E_sc * dC_sc * Linv * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnn4 : 0 ≤ E2_sc * C_op * Linv * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  have hnn5 : 0 ≤ d * E_sc * C_op * Linv * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  have hnn6 : 0 ≤ E_sc * dC_sc * Linv * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  linarith only [hrew, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]

private lemma phys_B34_P4_29
    (M : PCMGroupRep)
    {β h : ℝ} (hβ : 0 < β) (_hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (_hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x))
    (hw_j : ∀ x, IsInLieAlg M ((if isG_j then physModeF M T (R * L) m j else physModeG M T A₁ A₂ (R * L) m j) x)) :
    let S : ℕ := R * L
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
    let dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
    let E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
      (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) + 16 * M_sc * (1 + M_sc ^ 2) * E_sc)
    let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let w_j := if isG_j then physModeF M T S m j else physModeG M T A₁ A₂ S m j
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSv_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
      else centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSw_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
      else centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let BuF := fun c => cornerBracketCoords M T (dSv_j c) (f_i (subcellShiftSite R c (0, 0)))
    |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j
      (jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSv_j BuF)) r
      ∂(jointCellMeasure M C)| ≤
      5 * 10 ^ 10 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc) * (L : ℝ)⁻¹ *
        (((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹ + (orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹) := by
  intro S M_sc H_sc E_sc dC_sc E2_sc C_op f_i g_i w_j dSg_i dSv_j dSw_j BuF
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hdC_nn : 0 ≤ dC_sc := by positivity
  have hE2_nn : 0 ≤ E2_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  set sv : ℝ := if isG_j then 2 * q⁻¹ else 1
  set sw : ℝ := if isG_j then 1 else 2 * q⁻¹
  have hsv_nn : 0 ≤ sv := by dsimp only [sv]; split_ifs <;> positivity
  have hsw_nn : 0 ≤ sw := by dsimp only [sw]; split_ifs <;> positivity
  have hsv_sw : sv * sw = 2 * q⁻¹ := by dsimp only [sv, sw]; cases isG_j <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
  have hinv_p2 : p⁻¹ * p⁻¹ = (p ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hinv_q2 : q⁻¹ * q⁻¹ = (q ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hf_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hg_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hw_bdry : ∀ x ∈ cellBoundary S, w_j x = 0 := fun x hx => by
    dsimp only [w_j]; cases isG_j
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
    · simp only [↓reduceIte]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hf_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hg_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true i c
  have hv_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 isG_j j c
  have hw_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 (!isG_j) j c
  have hb := hb2.hRnoise2 f_i g_i w_j hf_i hg_i hw_j hf_bdry hg_bdry hw_bdry
    (fun c => g_i (subcellShiftSite R c (0, 0))) (fun c => w_j (subcellShiftSite R c (0, 0))) dSg_i dSw_j dSv_j BuF
  refine hb.trans (avg_fin_prod_le hL fun c => ?_)
  dsimp only
  set fc := (dSv_j c) ∘ finProdFinEquiv.symm
  set bfc := (BuF c) ∘ finProdFinEquiv.symm
  set dsvc := (dSg_i c) ∘ finProdFinEquiv.symm
  set dswc := (dSw_j c) ∘ finProdFinEquiv.symm
  set Ac := adMatrix M T (f_i (subcellShiftSite R c (0, 0)))
  set dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0))
    (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0))
  set V := subcellSiteSup R L c g_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0))
    (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0))
  set W := subcellSiteSup R L c w_j + (L : ℝ)⁻¹ * staggeredCellC1Norm R (fun q0 => (discreteGradField S w_j).1 (subcellShiftSite R c q0))
    (fun q0 => (discreteGradField S w_j).2 (subcellShiftSite R c q0))
  set nf := Real.sqrt (dotProduct fc fc)
  set nd := Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc))
  set nsv := Real.sqrt (dotProduct dsvc dsvc)
  set nsw := Real.sqrt (dotProduct dswc dswc)
  set nr := E_sc * dSuc * nf + C_op * nd
  set nAv := 2 * (2 * (M.dim : ℝ)) * Real.sqrt (frobNormSq (g_i (subcellShiftSite R c (0, 0))))
  have hnd0 : nd = 0 := by
    dsimp only [nd, Ac, fc, bfc, BuF]
    rw [adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero, dotProduct_zero, Real.sqrt_zero]
  have hdSu_le : dSuc ≤ 700 * (L : ℝ)⁻¹ := by
    have h := (hf_sub c).2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_comm _ _)
  have hV_le : V ≤ 1404 * (p ^ 2)⁻¹ := by
    have h := (hg_sub c).2.2.2.2.2.2; simp only [↓reduceIte] at h; exact h.trans_eq (by rw [← hinv_p2]; ring)
  have hW_le : W ≤ 702 * q⁻¹ * sw := by
    have h := (hw_sub c).2.2.2.2.2.2
    cases isG_j
    · simp only [Bool.not_false, ↓reduceIte] at h; simpa only [W, w_j, sw, q, Bool.false_eq_true, ↓reduceIte] using h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; simpa only [W, w_j, sw, q, ↓reduceIte] using h
  have hnf_le : nf ≤ 100 * sv := by
    have h := (hv_sub c).2.2.2.2.1
    cases isG_j
    · simpa only [nf, fc, dSv_j, sv, Bool.false_eq_true, ↓reduceIte] using h
    · simpa only [nf, fc, dSv_j, sv, ↓reduceIte] using h
  have hnsv_le : nsv ≤ 200 * p⁻¹ := by
    have h := (hg_sub c).2.2.2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
  have hnsw_le : nsw ≤ 100 * sw := by
    have h := (hw_sub c).2.2.2.2.1
    cases isG_j
    · simp only [Bool.not_false, ↓reduceIte] at h; simpa only [nsw, dswc, dSw_j, sw, q, Bool.false_eq_true, ↓reduceIte] using h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; simpa only [nsw, dswc, dSw_j, sw, q, ↓reduceIte] using h
  have hnAv_le : nAv ≤ 16 * (M.dim : ℝ) * (p ^ 2)⁻¹ := by
    have h0mem : (0, 0) ∈ cellSites R :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg R⟩, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg R⟩⟩
    have hg0 : Real.sqrt (frobNormSq (g_i (subcellShiftSite R c (0, 0)))) ≤ 4 * (p ^ 2)⁻¹ := by
      have h := (hg_sub c).2.2.2.2.2.1; simp only [↓reduceIte] at h
      exact (le_subcellSiteSup (u := g_i) h0mem).trans (h.trans_eq (by rw [← hinv_p2]; ring))
    dsimp only [nAv]; exact (mul_le_mul_of_nonneg_left hg0 (by positivity)).trans_eq (by ring)
  have hcomb := rnoise2_cell_combine_le hE2_nn hE_nn hdC_nn hCop_nn
    (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))
    (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _)))
    (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by dsimp only [nAv]; positivity)
    hnd0 rfl hdSu_le hV_le hW_le hnf_le hnsv_le hnsw_le hnAv_le
  exact hcomb.trans (rnoise2_P4_alg_le hE2_nn hE_nn hdC_nn hCop_nn (by positivity) hp_pos hq_pos (Nat.cast_nonneg M.dim) hsv_sw)

private lemma phys_B34_pair_le_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x))
    (hw_j : ∀ x, IsInLieAlg M ((if isG_j then physModeF M T (R * L) m j else physModeG M T A₁ A₂ (R * L) m j) x)) :
    let S : ℕ := R * L
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
    let dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
    let E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
      (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) + 16 * M_sc * (1 + M_sc ^ 2) * E_sc)
    let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let v_j := if isG_j then physModeG M T A₁ A₂ S m j else physModeF M T S m j
    let w_j := if isG_j then physModeF M T S m j else physModeG M T A₁ A₂ S m j
    let dSf_i := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSv_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
      else centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSw_j := if isG_j then centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
      else centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let BF := endpointAvgBracketField f_i (discreteGradField S v_j).1 (discreteGradField S v_j).2
    let BuF := fun c => cornerBracketCoords M T (dSv_j c) (f_i (subcellShiftSite R c (0, 0)))
    let B2F := fun c => cornerBracketCoords M T (BuF c) (g_i (subcellShiftSite R c (0, 0)))
    let Err34 : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun p =>
      jointDerivRDet M C T g_i dSg_i BuF BF.1 BF.2 p.1 +
      jointDerivRNoise M (h := h) C T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) BuF B2F p +
      jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (fun q => jointDerivRDet M C T f_i dSf_i dSv_j (discreteGradField S v_j).1 (discreteGradField S v_j).2 q.1) p +
      jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSv_j BuF) p
    |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j Err34 r ∂(jointCellMeasure M C)| ≤
      10 ^ 16 * (M_sc * (1 + M_sc ^ 2) + M_sc * (1 + M_sc ^ 3)) * α *
        ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ +
      10 ^ 11 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc) * (L : ℝ)⁻¹ *
        (((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹ + (orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹) := by
  intro S α M_sc H_sc E_sc dC_sc E2_sc C_op f_i g_i v_j w_j dSf_i dSg_i dSv_j dSw_j BF BuF B2F Err34
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hdC_nn : 0 ≤ dC_sc := by positivity
  have hE2_nn : 0 ≤ E2_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  have hα_nn : 0 ≤ α := by positivity
  have hf_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hg_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hw_bdry : ∀ x ∈ cellBoundary S, w_j x = 0 := fun x hx => by
    dsimp only [w_j]; cases isG_j
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
    · simp only [↓reduceIte]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  let t1 : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ :=
    fun r => jointDerivRDet M C T g_i dSg_i BuF BF.1 BF.2 r.1
  let t2 := jointDerivRNoise M (h := h) C T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) BuF B2F
  let t3 := jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
    (fun r => jointDerivRDet M C T f_i dSf_i dSv_j (discreteGradField S v_j).1 (discreteGradField S v_j).2 r.1)
  let t4 := jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
    (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSv_j BuF)
  let dir_w : ConcreteRotDir M R L :=
    ⟨w_j, hw_j, hw_bdry, fun c => w_j (subcellShiftSite R c (0, 0)), fun c => (hw_j _).1, dSw_j⟩
  let algW := concreteScoreDerivAlgebra M hM hβ hh hR hL C T hskew horth hexp hsup (Dir := Unit) (fun _ => dir_w)
  have hsm1 : algW.Smooth t1 := jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
    g_i hg_i hg_bdry (fun c => g_i (subcellShiftSite R c (0, 0))) (fun c => (hg_i _).1) dSg_i BuF BF.1 BF.2
  have hsm2 : algW.Smooth t2 := jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup
    g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) BuF B2F
  have hsm3 : algW.Smooth t3 := jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup
    g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
    (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
      f_i hf_i hf_bdry (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => (hf_i _).1) dSf_i dSv_j _ _)
  have hsm4 : algW.Smooth t4 := jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup
    g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
    (jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup
      f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSv_j BuF)
  have hD_split : jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j Err34 =
      fun r => ((algW.D () t1 r + algW.D () t2 r) + algW.D () t3 r) + algW.D () t4 r := by
    funext r
    have hE : Err34 = fun x => ((t1 x + t2 x) + t3 x) + t4 x := rfl
    change algW.D () Err34 r = _
    rw [hE, algW.D_add () (algW.smooth_add (algW.smooth_add hsm1 hsm2) hsm3) hsm4,
      algW.D_add () (algW.smooth_add hsm1 hsm2) hsm3, algW.D_add () hsm1 hsm2]
  have hint_split : |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j Err34 r ∂(jointCellMeasure M C)| ≤
      |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j t1 r ∂(jointCellMeasure M C)| +
      |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j t2 r ∂(jointCellMeasure M C)| +
      |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j t3 r ∂(jointCellMeasure M C)| +
      |∫ r, jointDeriv M C h T w_j hw_j (fun c => w_j (subcellShiftSite R c (0, 0))) dSw_j t4 r ∂(jointCellMeasure M C)| := by
    rw [hD_split]
    have hI1 := algW.smooth_integrable (algW.smooth_D () hsm1)
    have hI2 := algW.smooth_integrable (algW.smooth_D () hsm2)
    have hI3 := algW.smooth_integrable (algW.smooth_D () hsm3)
    have hI4 := algW.smooth_integrable (algW.smooth_D () hsm4)
    have ha1 := integral_add ((hI1.add hI2).add hI3) hI4
    have ha2 := integral_add (hI1.add hI2) hI3
    have ha3 := integral_add hI1 hI2
    simp only [Pi.add_apply] at ha1 ha2 ha3
    rw [ha1, ha2, ha3]
    have h1 := abs_add_le ((∫ r, algW.D () t1 r ∂(jointCellMeasure M C)) + (∫ r, algW.D () t2 r ∂(jointCellMeasure M C)) +
      (∫ r, algW.D () t3 r ∂(jointCellMeasure M C))) (∫ r, algW.D () t4 r ∂(jointCellMeasure M C))
    have h2 := abs_add_le ((∫ r, algW.D () t1 r ∂(jointCellMeasure M C)) + (∫ r, algW.D () t2 r ∂(jointCellMeasure M C)))
      (∫ r, algW.D () t3 r ∂(jointCellMeasure M C))
    have h3 := abs_add_le (∫ r, algW.D () t1 r ∂(jointCellMeasure M C)) (∫ r, algW.D () t2 r ∂(jointCellMeasure M C))
    have h123 : |((∫ r, algW.D () t1 r ∂(jointCellMeasure M C)) + (∫ r, algW.D () t2 r ∂(jointCellMeasure M C))) +
        (∫ r, algW.D () t3 r ∂(jointCellMeasure M C)) + (∫ r, algW.D () t4 r ∂(jointCellMeasure M C))| ≤
        |∫ r, algW.D () t1 r ∂(jointCellMeasure M C)| + |∫ r, algW.D () t2 r ∂(jointCellMeasure M C)| +
        |∫ r, algW.D () t3 r ∂(jointCellMeasure M C)| + |∫ r, algW.D () t4 r ∂(jointCellMeasure M C)| := by
      linarith only [h1, h2, h3]
    exact h123
  have hP1 := phys_B34_P1_29 M hM hβ hh hR hL C T hskew horth hexp hclosed hsup A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2 hC8 hb2 isG_j i j hw_j
  have hP2 := phys_B34_P2_29 M hβ hh hR hL C T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2 hC8 hb2 isG_j i j hg_i hw_j
  have hP3 := phys_B34_P3_29 M hM hβ hh hR hL C T hskew horth hexp hclosed hsup A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2 hC8 hb2 isG_j i j hf_i hg_i hw_j
  have hP4 := phys_B34_P4_29 M hβ hh hR hL C T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2 hC8 hb2 isG_j i j hf_i hg_i hw_j
  have hnnA1 : 0 ≤ M_sc * (1 + M_sc ^ 2) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
  have hnnA2 : 0 ≤ M_sc * (1 + M_sc ^ 3) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
  have hnnB1 : 0 ≤ E2_sc * C_op * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnnB2 : 0 ≤ (M.dim : ℝ) * E_sc * C_op * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnnB3 : 0 ≤ E_sc * dC_sc * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnnB4 : 0 ≤ E2_sc * C_op * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  have hnnB5 : 0 ≤ (M.dim : ℝ) * E_sc * C_op * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  have hnnB6 : 0 ≤ E_sc * dC_sc * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  linarith only [hint_split, hP1, hP2, hP3, hP4, hnnA1, hnnA2, hnnB1, hnnB2, hnnB3, hnnB4, hnnB5, hnnB6]

/-- **UNIFIED `B_3_err` / `B_4_err` ORDERED SUM BOUND:**
bounds BOTH `B_3_err` (`isG_j = false`) and `B_4_err` (`isG_j = true`) with ZERO `L`-growth! -/
public theorem phys_B34_err_le_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_2 C_8 : ℝ, 0 < C_2 ∧ 0 < C_8 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L m : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hskew : ∀ a, (T a)ᴴ = -T a)
        (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (hsup : concretePinnedHessianSup M β R ≤ h)
        (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
        (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
        (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
        {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
        (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
        (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
        (isG_j : Bool),
        let S : ℕ := R * L
        let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        let dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
        let E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
          (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) + 16 * M_sc * (1 + M_sc ^ 2) * E_sc)
        let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
        let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
          if orderedModeFreq j < orderedModeFreq i then 2
          else if orderedModeFreq i = orderedModeFreq j then 1 else 0
        let f_i := fun i : OrderedModeIdx M M_cut K_cut => physModeF M T S m i
        let g_i := fun i : OrderedModeIdx M M_cut K_cut => physModeG M T A₁ A₂ S m i
        let v_j := fun j : OrderedModeIdx M M_cut K_cut => if isG_j then g_i j else f_i j
        let w_j := fun j : OrderedModeIdx M M_cut K_cut => if isG_j then f_i j else g_i j
        let dSf := fun i : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
        let dSg := fun i : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
        let dSv := fun j : OrderedModeIdx M M_cut K_cut => if isG_j then dSg j else dSf j
        let dSw := fun j : OrderedModeIdx M M_cut K_cut => if isG_j then dSf j else dSg j
        let hf : ∀ i x, IsInLieAlg M (f_i i x) := fun i _ =>
          isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
        let hg : ∀ i x, IsInLieAlg M (g_i i x) := fun i _ =>
          isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _
            (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
              (Submodule.subset_span ⟨i.1, rfl⟩)))
        let hw : ∀ j x, IsInLieAlg M (w_j j x) := fun j x => by dsimp only [w_j]; split_ifs; exact hf j x; exact hg j x
        let Err34 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
            (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun i j p =>
          let BF := endpointAvgBracketField (f_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2
          let BuF := fun c => cornerBracketCoords M T (dSv j c) (f_i i (subcellShiftSite R c (0, 0)))
          let B2F := fun c => cornerBracketCoords M T (BuF c) (g_i i (subcellShiftSite R c (0, 0)))
          jointDerivRDet M C T (g_i i) (dSg i) BuF BF.1 BF.2 p.1 +
          jointDerivRNoise M (h := h) C T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) BuF B2F p +
          jointDeriv M C h T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
            (fun q => jointDerivRDet M C T (f_i i) (dSf i) (dSv j) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2 q.1) p +
          jointDeriv M C h T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
            (jointDerivRNoise M (h := h) C T (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSv j) BuF) p
        (∑ i, ∑ j, w i j * ∫ r, jointDeriv M C h T (w_j j) (hw j) (fun c => w_j j (subcellShiftSite R c (0, 0))) (dSw j)
          (Err34 i j) r ∂(jointCellMeasure M C)) ≤
          2 * 10 ^ 16 * (M.dim : ℝ) ^ 2 * (M_sc * (1 + M_sc ^ 2) + M_sc * (1 + M_sc ^ 3)) * α * (annulus2PiT M_cut K_cut) ^ 2 +
          3 * 10 ^ 12 * (M.dim : ℝ) ^ 2 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc) *
            (K_cut / (L : ℝ)) * annulus2PiT M_cut K_cut := by
  obtain ⟨C_2, C_8, hC2_pos, hC8_pos, hB2⟩ := physicalOrder2Bounds_of_liu_29 M hM hLiu
  refine ⟨C_2, C_8, hC2_pos, hC8_pos, fun β h hβ hh R L m hR hL C T hskew horth hexp hspan hclosed hsup
      A₁ A₂ hA₁ hA₂ hunit M_cut K_cut hM_pos hK hMm hKL1 isG_j => ?_⟩
  intro S α M_sc H_sc E_sc dC_sc E2_sc C_op w f_i g_i v_j w_j dSf dSg dSv dSw hf hg hw Err34
  obtain ⟨hb2⟩ := hB2 β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hdC_nn : 0 ≤ dC_sc := by positivity
  have hE2_nn : 0 ≤ E2_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  have hα_nn : 0 ≤ α := by positivity
  have hsum := ordered_sum_inv_pq_le_29 M hL hM_pos hK
    (A := 10 ^ 16 * (M_sc * (1 + M_sc ^ 2) + M_sc * (1 + M_sc ^ 3)) * α)
    (B := 10 ^ 11 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc))
    (by positivity) (by positivity)
    (fun i j => ∫ r, jointDeriv M C h T (w_j j) (hw j) (fun c => w_j j (subcellShiftSite R c (0, 0))) (dSw j) (Err34 i j) r ∂(jointCellMeasure M C))
    (fun i j _ => (le_abs_self _).trans
      (phys_B34_pair_le_29 M hM hβ hh hR hL C T hskew horth hexp hclosed hsup A₁ A₂ hA₁ hA₂ hunit
        hM_pos hK hMm hKL1 hC2_pos hC8_pos hb2 isG_j i j (hf i) (hg i) (hw j)))
  have hT_nn : 0 ≤ annulus2PiT M_cut K_cut := Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  have hnn : 0 ≤ (M.dim : ℝ) ^ 2 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc) * (K_cut / (L : ℝ)) * annulus2PiT M_cut K_cut := by positivity
  linarith only [hsum, hnn]

/-! ### 3. Complete Term 5 Bound (`P5a..P5e` + `phys_B5_int_decomp_29` + `phys_B5_le_29`) -/

private lemma phys_B5_brackets_sub_29
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (i j : OrderedModeIdx M M_cut K_cut) (hqp : orderedModeFreq j ≤ orderedModeFreq i) (c : Fin L × Fin L) :
    let S : ℕ := R * L
    let p : ℝ := orderedModeFreq i
    let q : ℝ := orderedModeFreq j
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let f_i := physModeF M T S m i
    let f_j := physModeF M T S m j
    let g_j := physModeG M T A₁ A₂ S m j
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let Hj := endpointAvgBracketField f_j (discreteGradField S g_j).1 (discreteGradField S g_j).2
    let Hj_anc := fun c => cornerBracketCoords M T (dSg_j c) (f_j (subcellShiftSite R c (0, 0)))
    let Kij := endpointAvgBracketField f_i Hj.1 Hj.2
    let Kij_anc := fun c => cornerBracketCoords M T (Hj_anc c) (f_i (subcellShiftSite R c (0, 0)))
    staggeredCellC1Norm R (fun q0 => Hj.1 (subcellShiftSite R c q0)) (fun q0 => Hj.2 (subcellShiftSite R c q0)) ≤ 4000000 * (q ^ 2)⁻¹ ∧
    staggeredCellC1Norm R (fun q0 => Hj.1 (subcellShiftSite R c q0) - (linCombPair T (Hj_anc c)).1)
      (fun q0 => Hj.2 (subcellShiftSite R c q0) - (linCombPair T (Hj_anc c)).2) ≤ 12000000 * α * (q ^ 2)⁻¹ ∧
    Real.sqrt (dotProduct ((Hj_anc c) ∘ finProdFinEquiv.symm) ((Hj_anc c) ∘ finProdFinEquiv.symm)) ≤ 800 * (q ^ 2)⁻¹ ∧
    staggeredCellC1Norm R (fun q0 => Kij.1 (subcellShiftSite R c q0)) (fun q0 => Kij.2 (subcellShiftSite R c q0)) ≤ 12 * 10 ^ 9 * p⁻¹ * (q ^ 2)⁻¹ ∧
    staggeredCellC1Norm R (fun q0 => Kij.1 (subcellShiftSite R c q0) - (linCombPair T (Kij_anc c)).1)
      (fun q0 => Kij.2 (subcellShiftSite R c q0) - (linCombPair T (Kij_anc c)).2) ≤ 4 * 10 ^ 10 * α * p⁻¹ * (q ^ 2)⁻¹ := by
  intro S p q α f_i f_j g_j dSg_j Hj Hj_anc Kij Kij_anc
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hpinv_le_qinv : p⁻¹ ≤ q⁻¹ := inv_anti₀ hq_pos hqp
  have hL_inv_p : (L : ℝ)⁻¹ ≤ α * p⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp_pos]
    have hpK : p ≤ K_cut := by dsimp only [p]; unfold orderedModeFreq; exact mem_halfAnnulusInt_le_K hK i.2.2.2
    have hm_nn : 0 ≤ 4 * Real.pi * (m : ℝ) := by positivity
    have h1 : p ≤ K_cut + 4 * Real.pi * (m : ℝ) := by linarith only [hpK, hm_nn]
    calc (L : ℝ)⁻¹ * p ≤ (L : ℝ)⁻¹ * (K_cut + 4 * Real.pi * (m : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = α := by dsimp only [α]; ring
  have hL_inv_q : (L : ℝ)⁻¹ ≤ α * q⁻¹ := hL_inv_p.trans (mul_le_mul_of_nonneg_left hpinv_le_qinv (by positivity))
  have hL_p : (L : ℝ)⁻¹ ≤ p⁻¹ := hL_inv_p.trans ((mul_le_mul_of_nonneg_right hKL1 (by positivity)).trans_eq (one_mul _))
  have hL_q : (L : ℝ)⁻¹ ≤ q⁻¹ := hL_p.trans hpinv_le_qinv
  have hinv_q2 : q⁻¹ * q⁻¹ = (q ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hfi_sub := phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hfj_sub := phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false j c
  have hgj_sub := phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true j c
  have hbH := bracket_subcell_C1_and_osc_le_29 M T hskew horth hclosed hR hL c
    f_j (discreteGradField S g_j).1 (discreteGradField S g_j).2 (hfj_sub.1 (subcellShiftSite R c (0, 0))) (dSg_j c)
    (by positivity : 0 ≤ 2 * q⁻¹) (by positivity : 0 ≤ 700 * (L : ℝ)⁻¹)
    (by positivity : 0 ≤ 1400 * q⁻¹) (by positivity : 0 ≤ 3200 * q⁻¹ * α)
    (by simpa [f_j, q] using hfj_sub.2.2.2.2.2.1)
    (by have h := hfj_sub.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h
        exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))
    (by have h := hgj_sub.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring))
    (by have h := hgj_sub.2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring))
  have hH1 : staggeredCellC1Norm R (fun q0 => Hj.1 (subcellShiftSite R c q0)) (fun q0 => Hj.2 (subcellShiftSite R c q0)) ≤ 4000000 * (q ^ 2)⁻¹ := by
    have h2 : 4 * (1400 * q⁻¹) * (2 * q⁻¹ + 700 * (L : ℝ)⁻¹) ≤ 4 * (1400 * q⁻¹) * (702 * q⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith only [hL_q]) (by positivity)
    have h3 : 4 * (1400 * q⁻¹) * (702 * q⁻¹) = 3931200 * (q ^ 2)⁻¹ := by rw [← hinv_q2]; ring
    have hnn : 0 ≤ (q ^ 2)⁻¹ := by positivity
    linarith only [hbH.1, h2, h3, hnn]
  have hH2 : staggeredCellC1Norm R (fun q0 => Hj.1 (subcellShiftSite R c q0) - (linCombPair T (Hj_anc c)).1)
      (fun q0 => Hj.2 (subcellShiftSite R c q0) - (linCombPair T (Hj_anc c)).2) ≤ 12000000 * α * (q ^ 2)⁻¹ := by
    have h2 : 12 * (1400 * q⁻¹) * (700 * (L : ℝ)⁻¹) ≤ 12 * (1400 * q⁻¹) * (700 * (α * q⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_inv_q (by norm_num)) (by positivity)
    have h3 : 12 * (1400 * q⁻¹) * (700 * (α * q⁻¹)) + 4 * (3200 * q⁻¹ * α) * (2 * q⁻¹) =
        11785600 * (α * (q ^ 2)⁻¹) := by rw [← hinv_q2]; ring
    have hnn : 0 ≤ α * (q ^ 2)⁻¹ := by positivity
    linarith only [hbH.2.1, h2, h3, hnn]
  have hH3 : Real.sqrt (dotProduct ((Hj_anc c) ∘ finProdFinEquiv.symm) ((Hj_anc c) ∘ finProdFinEquiv.symm)) ≤ 800 * (q ^ 2)⁻¹ := by
    have hd : dotProduct ((dSg_j c) ∘ finProdFinEquiv.symm) ((dSg_j c) ∘ finProdFinEquiv.symm) ≤ (200 * q⁻¹) ^ 2 := by
      have hrt := hgj_sub.2.2.2.2.1; simp only [↓reduceIte] at hrt
      have hrt2 : Real.sqrt (dotProduct ((dSg_j c) ∘ finProdFinEquiv.symm) ((dSg_j c) ∘ finProdFinEquiv.symm)) ≤ 200 * q⁻¹ :=
        hrt.trans_eq (by ring)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt2 2
      have hdn : 0 ≤ dotProduct ((dSg_j c) ∘ finProdFinEquiv.symm) ((dSg_j c) ∘ finProdFinEquiv.symm) :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [Real.sq_sqrt hdn] at hsq
      exact hsq
    have h2 : dotProduct ((Hj_anc c) ∘ finProdFinEquiv.symm) ((Hj_anc c) ∘ finProdFinEquiv.symm) ≤ (800 * (q ^ 2)⁻¹) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 * (2 * q⁻¹) ^ 2)
      have heq : 4 * (2 * q⁻¹) ^ 2 * (200 * q⁻¹) ^ 2 = (800 * (q ^ 2)⁻¹) ^ 2 := by rw [← hinv_q2]; ring
      linarith only [hbH.2.2, hmul, heq]
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))
  have hbK := bracket_subcell_C1_and_osc_le_29 M T hskew horth hclosed hR hL c
    f_i Hj.1 Hj.2 (hfi_sub.1 (subcellShiftSite R c (0, 0))) (Hj_anc c)
    (by positivity : 0 ≤ 2 * p⁻¹) (by positivity : 0 ≤ 700 * (L : ℝ)⁻¹)
    (by positivity : 0 ≤ 4000000 * (q ^ 2)⁻¹) (by positivity : 0 ≤ 12000000 * α * (q ^ 2)⁻¹)
    (by simpa [f_i, p] using hfi_sub.2.2.2.2.2.1)
    (by have h := hfi_sub.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h
        exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))
    hH1 hH2
  refine ⟨hH1, hH2, hH3, ?_, ?_⟩
  · have h2 : 4 * (4000000 * (q ^ 2)⁻¹) * (2 * p⁻¹ + 700 * (L : ℝ)⁻¹) ≤ 4 * (4000000 * (q ^ 2)⁻¹) * (702 * p⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith only [hL_p]) (by positivity)
    have hnn : 0 ≤ p⁻¹ * (q ^ 2)⁻¹ := by positivity
    linarith only [hbK.1, h2, hnn]
  · have h2 : 12 * (4000000 * (q ^ 2)⁻¹) * (700 * (L : ℝ)⁻¹) ≤ 12 * (4000000 * (q ^ 2)⁻¹) * (700 * (α * p⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_inv_p (by norm_num)) (by positivity)
    have hnn : 0 ≤ α * p⁻¹ * (q ^ 2)⁻¹ := by positivity
    linarith only [hbK.2.1, h2, hnn]

private lemma phys_B5_P5a_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (_hC2 : 0 < C_2) (_hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (i j : OrderedModeIdx M M_cut K_cut) (hqp : orderedModeFreq j ≤ orderedModeFreq i)
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x)) :
    let S : ℕ := R * L
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let f_j := physModeF M T S m j
    let g_j := physModeG M T A₁ A₂ S m j
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let Hj := endpointAvgBracketField f_j (discreteGradField S g_j).1 (discreteGradField S g_j).2
    let Hj_anc := fun c => cornerBracketCoords M T (dSg_j c) (f_j (subcellShiftSite R c (0, 0)))
    let Kij := endpointAvgBracketField f_i Hj.1 Hj.2
    let Kij_anc := fun c => cornerBracketCoords M T (Hj_anc c) (f_i (subcellShiftSite R c (0, 0)))
    |∫ r, jointDerivRDet M C T g_i dSg_i Kij_anc Kij.1 Kij.2 r.1 ∂(jointCellMeasure M C)| ≤
      10 ^ 14 * H_sc * α * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ := by
  intro S α H_sc f_i g_i f_j g_j dSg_i dSg_j Hj Hj_anc Kij Kij_anc
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hinv_p2 : p⁻¹ * p⁻¹ = (p ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hH_nn : 0 ≤ H_sc := by positivity
  have hgi_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hgi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true i c
  have hfj_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false j c
  have hgj_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true j c
  have hbr := fun c => phys_B5_brackets_sub_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 i j hqp c
  have hmem : ∀ X, X ∈ Submodule.span ℝ (Set.range T) → IsInLieAlg M X := fun X hX =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp hX
  have hlc_sp : ∀ a : Fin 2 × Fin M.dim → ℝ, (linCombPair T a).1 ∈ Submodule.span ℝ (Set.range T) ∧
      (linCombPair T a).2 ∈ Submodule.span ℝ (Set.range T) := fun a => by
    unfold linCombPair; dsimp only
    exact ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (a (0, b)) (Submodule.subset_span (Set.mem_range_self b)),
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (a (1, b)) (Submodule.subset_span (Set.mem_range_self b))⟩
  have hfi_sp := (hfi_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hgi_sp := (hgi_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hfj_sp := (hfj_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hgj_sp := (hgj_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hKij_sp : (∀ e, Kij.1 e ∈ Submodule.span ℝ (Set.range T)) ∧ (∀ e, Kij.2 e ∈ Submodule.span ℝ (Set.range T)) := by
    unfold Kij Hj endpointAvgBracketField
    exact ⟨fun e => matAd_mem_span_of_closed T hclosed
        (matAd_mem_span_of_closed T hclosed (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgj_sp _) (hgj_sp _)))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (hfj_sp _) (hfj_sp _))))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hfi_sp _) (hfi_sp _))),
      fun e => matAd_mem_span_of_closed T hclosed
        (matAd_mem_span_of_closed T hclosed (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgj_sp _) (hgj_sp _)))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (hfj_sp _) (hfj_sp _))))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hfi_sp _) (hfi_sp _)))⟩
  have hpt : ∀ ω, |jointDerivRDet M C T g_i dSg_i Kij_anc Kij.1 Kij.2 ω| ≤ 10 ^ 14 * H_sc * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun ω => by
    have hb := hb2.hRdet0 g_i dSg_i Kij_anc Kij.1 Kij.2
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgi_sp _) (hgi_sp _))))
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgi_sp _) (hgi_sp _))))
      (fun e => hmem _ (hKij_sp.1 e)) (fun e => hmem _ (hKij_sp.2 e))
      (fun c q0 => hmem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgi_sp _) (hgi_sp _))) (hlc_sp _).1))
      (fun c q0 => hmem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgi_sp _) (hgi_sp _))) (hlc_sp _).2))
      (fun c q0 => hmem _ (Submodule.sub_mem _ (hKij_sp.1 _) (hlc_sp _).1))
      (fun c q0 => hmem _ (Submodule.sub_mem _ (hKij_sp.2 _) (hlc_sp _).2)) ω
    have hcell : ∀ c : Fin L × Fin L,
        staggeredCellC1Norm R (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).1)
            (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).2) *
          staggeredCellC1Norm R (fun q0 => Kij.1 (subcellShiftSite R c q0)) (fun q0 => Kij.2 (subcellShiftSite R c q0)) +
        staggeredCellC1Norm R (fun _ => (linCombPair T (dSg_i c)).1) (fun _ => (linCombPair T (dSg_i c)).2) *
          staggeredCellC1Norm R (fun q0 => Kij.1 (subcellShiftSite R c q0) - (linCombPair T (Kij_anc c)).1)
            (fun q0 => Kij.2 (subcellShiftSite R c q0) - (linCombPair T (Kij_anc c)).2) ≤
        10 ^ 14 * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun c => by
      have hgo : staggeredCellC1Norm R (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).1)
          (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSg_i c)).2) ≤ 3200 * p⁻¹ * α := by
        have h := (hgi_sub c).2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
      have hga : staggeredCellC1Norm R (fun _ => (linCombPair T (dSg_i c)).1) (fun _ => (linCombPair T (dSg_i c)).2) ≤ 400 * p⁻¹ := by
        have h := (hgi_sub c).2.2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
      have hm1 := mul_le_mul hgo (hbr c).2.2.2.1 (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hm2 := mul_le_mul hga (hbr c).2.2.2.2 (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hrew1 : (3200 * p⁻¹ * α) * (12 * 10 ^ 9 * p⁻¹ * (q ^ 2)⁻¹) = 38400000000000 * (α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) := by rw [← hinv_p2]; ring
      have hrew2 : (400 * p⁻¹) * (4 * 10 ^ 10 * α * p⁻¹ * (q ^ 2)⁻¹) = 16000000000000 * (α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) := by rw [← hinv_p2]; ring
      have hnn : 0 ≤ α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
      linarith only [hm1, hm2, hrew1, hrew2, hnn]
    exact (hb.trans (mul_le_mul_of_nonneg_left (avg_fin_prod_le hL hcell) hH_nn)).trans_eq (by ring)
  calc _ ≤ ∫ r, |jointDerivRDet M C T g_i dSg_i Kij_anc Kij.1 Kij.2 r.1| ∂(jointCellMeasure M C) := abs_integral_le_integral_abs
    _ ≤ ∫ _r, _ ∂(jointCellMeasure M C) := integral_mono (jointSmoothPoly_integrable M hR hL C
        (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
          g_i hg_i hgi_bdry (fun c => g_i (subcellShiftSite R c (0, 0))) (fun c => (hg_i _).1) dSg_i Kij_anc Kij.1 Kij.2)).abs
        (integrable_const _) (fun r => hpt r.1)
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

private lemma phys_B5_P5b_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (_hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (i j : OrderedModeIdx M M_cut K_cut) (hqp : orderedModeFreq j ≤ orderedModeFreq i)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x)) :
    let S : ℕ := R * L
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let f_j := physModeF M T S m j
    let g_j := physModeG M T A₁ A₂ S m j
    let dSf_i := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let Hj := endpointAvgBracketField f_j (discreteGradField S g_j).1 (discreteGradField S g_j).2
    let Hj_anc := fun c => cornerBracketCoords M T (dSg_j c) (f_j (subcellShiftSite R c (0, 0)))
    |∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (fun q => jointDerivRDet M C T f_i dSf_i Hj_anc Hj.1 Hj.2 q.1) r ∂(jointCellMeasure M C)| ≤
      5 * 10 ^ 14 * (M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ := by
  intro S α M_sc f_i g_i f_j g_j dSf_i dSg_i dSg_j Hj Hj_anc
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hinv_p2 : p⁻¹ * p⁻¹ = (p ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hfi_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hgi_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hgi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true i c
  have hfj_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false j c
  have hgj_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true j c
  have hbr := fun c => phys_B5_brackets_sub_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 i j hqp c
  have hmem : ∀ X, X ∈ Submodule.span ℝ (Set.range T) → IsInLieAlg M X := fun X hX =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp hX
  have hfi_sp := (hfi_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hfj_sp := (hfj_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hgj_sp := (hgj_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hHj_lie : (∀ e, IsInLieAlg M (Hj.1 e)) ∧ (∀ e, IsInLieAlg M (Hj.2 e)) := by
    unfold Hj endpointAvgBracketField
    exact ⟨fun e => hmem _ (matAd_mem_span_of_closed T hclosed (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgj_sp _) (hgj_sp _)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hfj_sp _) (hfj_sp _)))),
      fun e => hmem _ (matAd_mem_span_of_closed T hclosed (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgj_sp _) (hgj_sp _)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hfj_sp _) (hfj_sp _))))⟩
  have hpt : ∀ r, |jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (fun q => jointDerivRDet M C T f_i dSf_i Hj_anc Hj.1 Hj.2 q.1) r| ≤
      5 * 10 ^ 14 * (M_sc * (1 + M_sc ^ 2)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun r => by
    have hb := hb2.hRdet1 f_i g_i hg_i hgi_bdry (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i dSf_i Hj_anc Hj.1 Hj.2
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hfi_sp _) (hfi_sp _))))
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hfi_sp _) (hfi_sp _))))
      hHj_lie.1 hHj_lie.2 r
    have hcell : ∀ c : Fin L × Fin L,
        (staggeredCellC1Norm R (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).1)
            (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).2) *
          staggeredCellC1Norm R (fun q0 => Hj.1 (subcellShiftSite R c q0)) (fun q0 => Hj.2 (subcellShiftSite R c q0)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSf_i c)).1) (fun _ => (linCombPair T (dSf_i c)).2) *
          staggeredCellC1Norm R (fun q0 => Hj.1 (subcellShiftSite R c q0) - (linCombPair T (Hj_anc c)).1)
            (fun q0 => Hj.2 (subcellShiftSite R c q0) - (linCombPair T (Hj_anc c)).2)) *
        (subcellSiteSup R L c g_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0))) ≤
        15 * 10 ^ 12 * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun c => by
      have hfo : staggeredCellC1Norm R (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).1)
          (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).2) ≤ 1600 * α := by
        have h := (hfi_sub c).2.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
      have hfa : staggeredCellC1Norm R (fun _ => (linCombPair T (dSf_i c)).1) (fun _ => (linCombPair T (dSf_i c)).2) ≤ 200 := by
        have h := (hfi_sub c).2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
      have hVg : subcellSiteSup R L c g_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0)) ≤ 1404 * (p ^ 2)⁻¹ := by
        have h := (hgi_sub c).2.2.2.2.2.2; simp only [↓reduceIte] at h; exact h.trans_eq (by rw [← hinv_p2]; ring)
      have hm1 := mul_le_mul hfo (hbr c).1 (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hm2 := mul_le_mul hfa (hbr c).2.1 (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hsum_le : staggeredCellC1Norm R (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).1)
            (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0) - (linCombPair T (dSf_i c)).2) *
          staggeredCellC1Norm R (fun q0 => Hj.1 (subcellShiftSite R c q0)) (fun q0 => Hj.2 (subcellShiftSite R c q0)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSf_i c)).1) (fun _ => (linCombPair T (dSf_i c)).2) *
          staggeredCellC1Norm R (fun q0 => Hj.1 (subcellShiftSite R c q0) - (linCombPair T (Hj_anc c)).1)
            (fun q0 => Hj.2 (subcellShiftSite R c q0) - (linCombPair T (Hj_anc c)).2) ≤
          9 * 10 ^ 9 * α * (q ^ 2)⁻¹ := by
        have hnn : 0 ≤ α * (q ^ 2)⁻¹ := by positivity
        linarith only [hm1, hm2, hnn]
      have hprod := mul_le_mul hsum_le hVg (add_nonneg (subcellSiteSup_nonneg _ _ _ _)
        (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) (by positivity)
      have hnn : 0 ≤ α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
      linarith only [hprod, hnn]
    calc _ ≤ 32 * M_sc * (1 + M_sc ^ 2) * (15 * 10 ^ 12 * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) :=
          hb.trans (mul_le_mul_of_nonneg_left (avg_fin_prod_le hL hcell) (by positivity))
      _ ≤ 5 * 10 ^ 14 * (M_sc * (1 + M_sc ^ 2)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by
          have hnn : 0 ≤ (M_sc * (1 + M_sc ^ 2)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
          linarith only [hnn]
  have hsm := jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup g_i hg_i
    (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
    (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
      f_i hf_i hfi_bdry (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => (hf_i _).1) dSf_i Hj_anc Hj.1 Hj.2)
  calc _ ≤ ∫ r, |jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (fun q => jointDerivRDet M C T f_i dSf_i Hj_anc Hj.1 Hj.2 q.1) r| ∂(jointCellMeasure M C) := abs_integral_le_integral_abs
    _ ≤ ∫ _r, _ ∂(jointCellMeasure M C) := integral_mono (jointSmoothPoly_integrable M hR hL C hsm).abs (integrable_const _) hpt
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

private lemma phys_B5_P5c_29
    (M : PCMGroupRep)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (_hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (i j : OrderedModeIdx M M_cut K_cut) (hqp : orderedModeFreq j ≤ orderedModeFreq i)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x)) :
    let S : ℕ := R * L
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
    let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let f_j := physModeF M T S m j
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let Hj_anc := fun c => cornerBracketCoords M T (dSg_j c) (f_j (subcellShiftSite R c (0, 0)))
    let Kij_anc := fun c => cornerBracketCoords M T (Hj_anc c) (f_i (subcellShiftSite R c (0, 0)))
    |∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) Hj_anc Kij_anc) r
      ∂(jointCellMeasure M C)| ≤
      10 ^ 9 * ((M.dim : ℝ) * E_sc) * C_op * (L : ℝ)⁻¹ * ((orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹) := by
  intro S M_sc H_sc E_sc C_op f_i g_i f_j dSg_i dSg_j Hj_anc Kij_anc
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  have hdim1 : (1 : ℝ) ≤ (M.dim : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt M.dim_pos)
  have hfi_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hgi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true i c
  have hbr := fun c => phys_B5_brackets_sub_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 i j hqp c
  have hb := hb2.hRnoise1 f_i g_i hf_i hfi_bdry hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i Hj_anc Kij_anc
  refine hb.trans (avg_fin_prod_le hL fun c => ?_)
  dsimp only
  rw [adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero, dotProduct_zero, Real.sqrt_zero, mul_zero, add_zero]
  have hf1 : staggeredCellC1Norm R (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0))
      (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0)) ≤ 700 := by
    have h := (hfi_sub c).2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
  have hnsg : Real.sqrt (dotProduct ((dSg_i c) ∘ finProdFinEquiv.symm) ((dSg_i c) ∘ finProdFinEquiv.symm)) ≤ 200 * p⁻¹ := by
    have h := (hgi_sub c).2.2.2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
  have hprod := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf1 (by positivity : (0 : ℝ) ≤ (L : ℝ)⁻¹)) hE_nn)
      (hbr c).2.2.1 (Real.sqrt_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hnsg hCop_nn) (by positivity) (by positivity)
  have hrew : E_sc * ((L : ℝ)⁻¹ * 700) * (800 * (q ^ 2)⁻¹) * (C_op * (200 * p⁻¹)) =
      112000000 * (E_sc * C_op * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹)) := by ring
  have hnn : 0 ≤ E_sc * C_op * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  have hdim_le : E_sc * C_op * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹) ≤ ((M.dim : ℝ) * E_sc) * C_op * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹) := by
    have := mul_le_mul_of_nonneg_right hdim1 hnn; linarith only [this]
  dsimp only [C_op] at hprod hrew hnn hdim_le ⊢
  linarith only [hprod, hrew, hnn, hdim_le]

private lemma phys_B5_P5d_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (_hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (i j : OrderedModeIdx M M_cut K_cut) (hqp : orderedModeFreq j ≤ orderedModeFreq i)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x))
    (hf_j : ∀ x, IsInLieAlg M (physModeF M T (R * L) m j x)) :
    let S : ℕ := R * L
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let f_j := physModeF M T S m j
    let g_j := physModeG M T A₁ A₂ S m j
    let dSf_i := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSf_j := centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    |∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (fun q => jointDerivRDet M C T f_j dSf_j dSg_j (discreteGradField S g_j).1 (discreteGradField S g_j).2 q.1)) r
      ∂(jointCellMeasure M C)| ≤
      5 * 10 ^ 15 * (M_sc * (1 + M_sc ^ 3)) * α * ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ := by
  intro S α M_sc f_i g_i f_j g_j dSf_i dSg_i dSf_j dSg_j
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hpinv_le_qinv : p⁻¹ ≤ q⁻¹ := inv_anti₀ hq_pos hqp
  have hinv_p2 : p⁻¹ * p⁻¹ = (p ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hinv_q2 : q⁻¹ * q⁻¹ = (q ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hfi_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hgi_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfj_bdry : ∀ x ∈ cellBoundary S, f_j x = 0 := fun x hx => by
    dsimp only [f_j]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hgi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true i c
  have hfj_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false j c
  have hgj_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true j c
  have hmem : ∀ X, X ∈ Submodule.span ℝ (Set.range T) → IsInLieAlg M X := fun X hX =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp hX
  have hfj_sp := (hfj_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hgj_sp := (hgj_sub ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩).1
  have hpt : ∀ r, |jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (fun q => jointDerivRDet M C T f_j dSf_j dSg_j (discreteGradField S g_j).1 (discreteGradField S g_j).2 q.1)) r| ≤
      5 * 10 ^ 15 * (M_sc * (1 + M_sc ^ 3)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun r => by
    have hb := hb2.hRdet2 f_j f_i g_i hf_i hg_i hfi_bdry hgi_bdry
      (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => g_i (subcellShiftSite R c (0, 0)))
      dSf_i dSg_i dSf_j dSg_j (discreteGradField S g_j).1 (discreteGradField S g_j).2
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hfj_sp _) (hfj_sp _))))
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hfj_sp _) (hfj_sp _))))
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgj_sp _) (hgj_sp _))))
      (fun e => hmem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hgj_sp _) (hgj_sp _)))) r
    have hcell : ∀ c : Fin L × Fin L,
        (staggeredCellC1Norm R (fun q0 => (discreteGradField S f_j).1 (subcellShiftSite R c q0) - (linCombPair T (dSf_j c)).1)
            (fun q0 => (discreteGradField S f_j).2 (subcellShiftSite R c q0) - (linCombPair T (dSf_j c)).2) *
          staggeredCellC1Norm R (fun q0 => (discreteGradField S g_j).1 (subcellShiftSite R c q0))
            (fun q0 => (discreteGradField S g_j).2 (subcellShiftSite R c q0)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSf_j c)).1) (fun _ => (linCombPair T (dSf_j c)).2) *
          staggeredCellC1Norm R (fun q0 => (discreteGradField S g_j).1 (subcellShiftSite R c q0) - (linCombPair T (dSg_j c)).1)
            (fun q0 => (discreteGradField S g_j).2 (subcellShiftSite R c q0) - (linCombPair T (dSg_j c)).2)) *
        (subcellSiteSup R L c f_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0))) *
        (subcellSiteSup R L c g_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0))) ≤
        4 * 10 ^ 12 * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := fun c => by
      have hfo : staggeredCellC1Norm R (fun q0 => (discreteGradField S f_j).1 (subcellShiftSite R c q0) - (linCombPair T (dSf_j c)).1)
          (fun q0 => (discreteGradField S f_j).2 (subcellShiftSite R c q0) - (linCombPair T (dSf_j c)).2) ≤ 1600 * α := by
        have h := (hfj_sub c).2.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
      have hfa : staggeredCellC1Norm R (fun _ => (linCombPair T (dSf_j c)).1) (fun _ => (linCombPair T (dSf_j c)).2) ≤ 200 := by
        have h := (hfj_sub c).2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
      have hg1 : staggeredCellC1Norm R (fun q0 => (discreteGradField S g_j).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S g_j).2 (subcellShiftSite R c q0)) ≤ 1400 * q⁻¹ := by
        have h := (hgj_sub c).2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
      have hgo : staggeredCellC1Norm R (fun q0 => (discreteGradField S g_j).1 (subcellShiftSite R c q0) - (linCombPair T (dSg_j c)).1)
          (fun q0 => (discreteGradField S g_j).2 (subcellShiftSite R c q0) - (linCombPair T (dSg_j c)).2) ≤ 3200 * q⁻¹ * α := by
        have h := (hgj_sub c).2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
      have hVf : subcellSiteSup R L c f_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0)) ≤ 702 * p⁻¹ := by
        have h := (hfi_sub c).2.2.2.2.2.2; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
      have hWg : subcellSiteSup R L c g_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0))
          (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0)) ≤ 1404 * (p ^ 2)⁻¹ := by
        have h := (hgi_sub c).2.2.2.2.2.2; simp only [↓reduceIte] at h; exact h.trans_eq (by rw [← hinv_p2]; ring)
      have hm1 := mul_le_mul hfo hg1 (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hm2 := mul_le_mul hfa hgo (staggeredCellC1Norm_nonneg R _ _) (by positivity)
      have hsum_le : staggeredCellC1Norm R (fun q0 => (discreteGradField S f_j).1 (subcellShiftSite R c q0) - (linCombPair T (dSf_j c)).1)
            (fun q0 => (discreteGradField S f_j).2 (subcellShiftSite R c q0) - (linCombPair T (dSf_j c)).2) *
          staggeredCellC1Norm R (fun q0 => (discreteGradField S g_j).1 (subcellShiftSite R c q0))
            (fun q0 => (discreteGradField S g_j).2 (subcellShiftSite R c q0)) +
         staggeredCellC1Norm R (fun _ => (linCombPair T (dSf_j c)).1) (fun _ => (linCombPair T (dSf_j c)).2) *
          staggeredCellC1Norm R (fun q0 => (discreteGradField S g_j).1 (subcellShiftSite R c q0) - (linCombPair T (dSg_j c)).1)
            (fun q0 => (discreteGradField S g_j).2 (subcellShiftSite R c q0) - (linCombPair T (dSg_j c)).2) ≤
          3000000 * α * q⁻¹ := by
        have hnn : 0 ≤ α * q⁻¹ := by positivity
        linarith only [hm1, hm2, hnn]
      have hprod1 := mul_le_mul hsum_le hVf (add_nonneg (subcellSiteSup_nonneg _ _ _ _)
        (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) (by positivity)
      have hprod2 := mul_le_mul hprod1 hWg (add_nonneg (subcellSiteSup_nonneg _ _ _ _)
        (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) (by positivity)
      have hpq : p⁻¹ * q⁻¹ ≤ (q ^ 2)⁻¹ := by
        rw [← hinv_q2]; exact mul_le_mul_of_nonneg_right hpinv_le_qinv (by positivity)
      have hrew : 3000000 * α * q⁻¹ * (702 * p⁻¹) * (1404 * (p ^ 2)⁻¹) =
          2956824000000 * (α * (p ^ 2)⁻¹ * (p⁻¹ * q⁻¹)) := by ring
      have hle := mul_le_mul_of_nonneg_left hpq (by positivity : 0 ≤ 2956824000000 * (α * (p ^ 2)⁻¹))
      have hnn : 0 ≤ α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
      linarith only [hprod2, hrew, hle, hnn]
    calc _ ≤ 640 * M_sc * (1 + M_sc ^ 3) * (4 * 10 ^ 12 * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹) :=
          hb.trans (mul_le_mul_of_nonneg_left (avg_fin_prod_le hL hcell) (by positivity))
      _ ≤ 5 * 10 ^ 15 * (M_sc * (1 + M_sc ^ 3)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by
          have hnn : 0 ≤ (M_sc * (1 + M_sc ^ 3)) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
          linarith only [hnn]
  have hsm := jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup g_i hg_i
    (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
    (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup f_i hf_i
      (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
      (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
        f_j hf_j hfj_bdry (fun c => f_j (subcellShiftSite R c (0, 0))) (fun c => (hf_j _).1) dSf_j dSg_j
        (discreteGradField S g_j).1 (discreteGradField S g_j).2))
  calc _ ≤ ∫ r, |jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
          (fun q => jointDerivRDet M C T f_j dSf_j dSg_j (discreteGradField S g_j).1 (discreteGradField S g_j).2 q.1)) r|
        ∂(jointCellMeasure M C) := abs_integral_le_integral_abs
    _ ≤ ∫ _r, _ ∂(jointCellMeasure M C) := integral_mono (jointSmoothPoly_integrable M hR hL C hsm).abs (integrable_const _) hpt
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

private lemma phys_B5_P5e_29
    (M : PCMGroupRep)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (_hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (i j : OrderedModeIdx M M_cut K_cut)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x))
    (hf_j : ∀ x, IsInLieAlg M (physModeF M T (R * L) m j x)) :
    let S : ℕ := R * L
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
    let dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
    let E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
      (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) + 16 * M_sc * (1 + M_sc ^ 2) * E_sc)
    let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let f_j := physModeF M T S m j
    let dSf_i := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let Hj_anc := fun c => cornerBracketCoords M T (dSg_j c) (f_j (subcellShiftSite R c (0, 0)))
    |∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (jointDerivRNoise M (h := h) C T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSg_j Hj_anc)) r
      ∂(jointCellMeasure M C)| ≤
      5 * 10 ^ 10 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc) * (L : ℝ)⁻¹ *
        (((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹) := by
  intro S M_sc H_sc E_sc dC_sc E2_sc C_op f_i g_i f_j dSf_i dSg_i dSg_j Hj_anc
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hinv_p2 : p⁻¹ * p⁻¹ = (p ^ 2)⁻¹ := by rw [← mul_inv, sq]
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hdC_nn : 0 ≤ dC_sc := by positivity
  have hE2_nn : 0 ≤ E2_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  have hfi_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hgi_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfj_bdry : ∀ x ∈ cellBoundary S, f_j x = 0 := fun x hx => by
    dsimp only [f_j]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false i c
  have hgi_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true i c
  have hfj_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 false j c
  have hgj_sub := fun c => phys_mode_subcell_bounds_29 M T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hR hL hM_pos hK hMm hKL1 true j c
  have hb := hb2.hRnoise2 f_j f_i g_i hf_j hf_i hg_i hfj_bdry hfi_bdry hgi_bdry
    (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => g_i (subcellShiftSite R c (0, 0))) dSf_i dSg_i dSg_j Hj_anc
  refine hb.trans (avg_fin_prod_le hL fun c => ?_)
  dsimp only
  set fc := (dSg_j c) ∘ finProdFinEquiv.symm
  set bfc := (Hj_anc c) ∘ finProdFinEquiv.symm
  set dsvc := (dSf_i c) ∘ finProdFinEquiv.symm
  set dswc := (dSg_i c) ∘ finProdFinEquiv.symm
  set Ac := adMatrix M T (f_j (subcellShiftSite R c (0, 0)))
  set dSuc := (L : ℝ)⁻¹ * staggeredCellC1Norm R (fun q0 => (discreteGradField S f_j).1 (subcellShiftSite R c q0))
    (fun q0 => (discreteGradField S f_j).2 (subcellShiftSite R c q0))
  set V := subcellSiteSup R L c f_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R (fun q0 => (discreteGradField S f_i).1 (subcellShiftSite R c q0))
    (fun q0 => (discreteGradField S f_i).2 (subcellShiftSite R c q0))
  set W := subcellSiteSup R L c g_i + (L : ℝ)⁻¹ * staggeredCellC1Norm R (fun q0 => (discreteGradField S g_i).1 (subcellShiftSite R c q0))
    (fun q0 => (discreteGradField S g_i).2 (subcellShiftSite R c q0))
  set nf := Real.sqrt (dotProduct fc fc)
  set nd := Real.sqrt (dotProduct (-(Ac.mulVec fc) - bfc) (-(Ac.mulVec fc) - bfc))
  set nsv := Real.sqrt (dotProduct dsvc dsvc)
  set nsw := Real.sqrt (dotProduct dswc dswc)
  set nr := E_sc * dSuc * nf + C_op * nd
  set nAv := 2 * (2 * (M.dim : ℝ)) * Real.sqrt (frobNormSq (f_i (subcellShiftSite R c (0, 0))))
  have hnd0 : nd = 0 := by
    dsimp only [nd, Ac, fc, bfc, Hj_anc]
    rw [adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero, dotProduct_zero, Real.sqrt_zero]
  have hdSu_le : dSuc ≤ 700 * (L : ℝ)⁻¹ := by
    have h := (hfj_sub c).2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_comm _ _)
  have hV_le : V ≤ 702 * p⁻¹ := by
    have h := (hfi_sub c).2.2.2.2.2.2; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
  have hW_le : W ≤ 1404 * (p ^ 2)⁻¹ := by
    have h := (hgi_sub c).2.2.2.2.2.2; simp only [↓reduceIte] at h; exact h.trans_eq (by rw [← hinv_p2]; ring)
  have hnf_le : nf ≤ 200 * q⁻¹ := by
    have h := (hgj_sub c).2.2.2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
  have hnsv_le : nsv ≤ 100 := by
    have h := (hfi_sub c).2.2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h; exact h
  have hnsw_le : nsw ≤ 200 * p⁻¹ := by
    have h := (hgi_sub c).2.2.2.2.1; simp only [↓reduceIte] at h; exact h.trans_eq (by ring)
  have hnAv_le : nAv ≤ 8 * (M.dim : ℝ) * p⁻¹ := by
    have h0mem : (0, 0) ∈ cellSites R :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg R⟩, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg R⟩⟩
    have hf0 : Real.sqrt (frobNormSq (f_i (subcellShiftSite R c (0, 0)))) ≤ 2 * p⁻¹ := by
      have h := (hfi_sub c).2.2.2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h
      exact (le_subcellSiteSup (u := f_i) h0mem).trans h
    dsimp only [nAv]; exact (mul_le_mul_of_nonneg_left hf0 (by positivity)).trans_eq (by ring)
  have hcomb := rnoise2_cell_combine_le hE2_nn hE_nn hdC_nn hCop_nn
    (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))
    (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _)))
    (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by dsimp only [nAv]; positivity)
    hnd0 rfl hdSu_le hV_le hW_le hnf_le hnsv_le hnsw_le hnAv_le
  refine hcomb.trans ?_
  have hrew : (E2_sc * (700 * (L : ℝ)⁻¹) * (702 * p⁻¹) * (200 * q⁻¹) +
        8 * (M.dim : ℝ) * p⁻¹ * (E_sc * (700 * (L : ℝ)⁻¹) * (200 * q⁻¹))) * (C_op * (200 * p⁻¹)) +
      E2_sc * (700 * (L : ℝ)⁻¹) * (1404 * (p ^ 2)⁻¹) * (200 * q⁻¹) * (C_op * 100) +
      E_sc * (700 * (L : ℝ)⁻¹) * (200 * q⁻¹) * (dC_sc * (1404 * (p ^ 2)⁻¹) * 100) =
      (39312000000 * E2_sc + 224000000 * ((M.dim : ℝ) * E_sc)) * C_op * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) +
      19656000000 * (E_sc * dC_sc) * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by
    calc _ = (19656000000 * E2_sc + 224000000 * ((M.dim : ℝ) * E_sc)) * C_op * (L : ℝ)⁻¹ * ((p⁻¹ * p⁻¹) * q⁻¹) +
          (19656000000 * E2_sc * C_op + 19656000000 * (E_sc * dC_sc)) * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by ring
      _ = _ := by rw [hinv_p2]; ring
  have hnn1 : 0 ≤ E2_sc * C_op * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnn2 : 0 ≤ (M.dim : ℝ) * E_sc * C_op * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnn3 : 0 ≤ E_sc * dC_sc * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  linarith only [hrew, hnn1, hnn2, hnn3]

private lemma phys_B5_D2_pt_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (i j : OrderedModeIdx M M_cut K_cut)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hf_j : ∀ x, IsInLieAlg M (physModeF M T (R * L) m j x)) :
    let S : ℕ := R * L
    let v : ℝ := h + 1
    let f_i := physModeF M T S m i
    let f_j := physModeF M T S m j
    let g_j := physModeG M T A₁ A₂ S m j
    let dSf_i := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSf_j := centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let Z_g := jointCurrentOfField M C h T (discreteGradField S g_j).1 (discreteGradField S g_j).2 dSg_j
    let Hj := endpointAvgBracketField f_j (discreteGradField S g_j).1 (discreteGradField S g_j).2
    let Hj_anc := fun c => cornerBracketCoords M T (dSg_j c) (f_j (subcellShiftSite R c (0, 0)))
    let Kij := endpointAvgBracketField f_i Hj.1 Hj.2
    let Kij_anc := fun c => cornerBracketCoords M T (Hj_anc c) (f_i (subcellShiftSite R c (0, 0)))
    let c2 : ℝ := v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      dotProduct ((dSf_i c) ∘ finProdFinEquiv.symm) ((Hj_anc c) ∘ finProdFinEquiv.symm))
    let rd1 : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ :=
      fun q => jointDerivRDet M C T f_j dSf_j dSg_j (discreteGradField S g_j).1 (discreteGradField S g_j).2 q.1
    let rn1 := jointDerivRNoise M (h := h) C T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSg_j Hj_anc
    let rd2 : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ :=
      fun q => jointDerivRDet M C T f_i dSf_i Hj_anc Hj.1 Hj.2 q.1
    let rn2 := jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) Hj_anc Kij_anc
    ∀ r, jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
      (jointDeriv M C h T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSf_j Z_g) r =
      (((c2 + jointCurrentOfField M C h T Kij.1 Kij.2 Kij_anc r) + (rd2 r + rn2 r)) +
        (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rd1 r +
         jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rn1 r)) := by
  intro S v f_i f_j g_j dSf_i dSf_j dSg_j Z_g Hj Hj_anc Kij Kij_anc c2 rd1 rn1 rd2 rn2 r
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hfi_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfj_bdry : ∀ x ∈ cellBoundary S, f_j x = 0 := fun x hx => by
    dsimp only [f_j]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  let dir_f : ConcreteRotDir M R L :=
    ⟨f_i, hf_i, hfi_bdry, fun c => f_i (subcellShiftSite R c (0, 0)), fun c => (hf_i _).1, dSf_i⟩
  let algF := concreteScoreDerivAlgebra M hM hβ hh hR hL C T hskew horth hexp hsup (Dir := Unit) (fun _ => dir_f)
  let c1 : ℝ := v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
    dotProduct ((dSf_j c) ∘ finProdFinEquiv.symm) ((dSg_j c) ∘ finProdFinEquiv.symm))
  have hD1 : jointDeriv M C h T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSf_j Z_g =
      fun x => (c1 + jointCurrentOfField M C h T Hj.1 Hj.2 Hj_anc x) + (rd1 x + rn1 x) := by
    funext x
    have heq := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh hR hL C T hskew horth hexp hsup
      f_j hf_j hfj_bdry (fun c => f_j (subcellShiftSite R c (0, 0))) (fun c => (hf_j _).1)
      dSf_j dSg_j Hj_anc (discreteGradField S g_j).1 (discreteGradField S g_j).2 x
    dsimp only [Z_g, Hj, Hj_anc, c1, rd1, rn1, v]; linarith only [heq]
  have hsm_c1 : algF.Smooth (fun _ => c1) := algF.smooth_const _
  have hsm_J1 : algF.Smooth (jointCurrentOfField M C h T Hj.1 Hj.2 Hj_anc) :=
    jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup _ _ _
  have hsm_rd1 : algF.Smooth rd1 :=
    jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
      f_j hf_j hfj_bdry (fun c => f_j (subcellShiftSite R c (0, 0))) (fun c => (hf_j _).1) dSf_j dSg_j _ _
  have hsm_rn1 : algF.Smooth rn1 :=
    jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup _ _ _ _ _
  rw [hD1]
  have h1 := algF.D_add () (algF.smooth_add hsm_c1 hsm_J1) (algF.smooth_add hsm_rd1 hsm_rn1) r
  rw [algF.D_add () hsm_c1 hsm_J1, algF.D_add () hsm_rd1 hsm_rn1, algF.D_const () c1 r, zero_add] at h1
  have h2 := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh hR hL C T hskew horth hexp hsup
    f_i hf_i hfi_bdry (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => (hf_i _).1)
    dSf_i Hj_anc Kij_anc Hj.1 Hj.2 r
  have hLHS : jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
      (fun x => (c1 + jointCurrentOfField M C h T Hj.1 Hj.2 Hj_anc x) + (rd1 x + rn1 x)) r =
      algF.D () (fun x => (c1 + jointCurrentOfField M C h T Hj.1 Hj.2 Hj_anc x) + (rd1 x + rn1 x)) r := rfl
  have hJ : algF.D () (jointCurrentOfField M C h T Hj.1 Hj.2 Hj_anc) r =
      jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (jointCurrentOfField M C h T Hj.1 Hj.2 Hj_anc) r := rfl
  have hDrd : algF.D () rd1 r = jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rd1 r := rfl
  have hDrn : algF.D () rn1 r = jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rn1 r := rfl
  rw [hLHS, h1, hJ, hDrd, hDrn]; dsimp only [Kij, Kij_anc, c2, rd2, rn2, v] at h2 ⊢; linarith only [h2]

private lemma phys_B5_D3_pt_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (i j : OrderedModeIdx M M_cut K_cut)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x))
    (hf_j : ∀ x, IsInLieAlg M (physModeF M T (R * L) m j x)) :
    let S : ℕ := R * L
    let v : ℝ := h + 1
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let f_j := physModeF M T S m j
    let g_j := physModeG M T A₁ A₂ S m j
    let dSf_i := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSf_j := centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let Z_g := jointCurrentOfField M C h T (discreteGradField S g_j).1 (discreteGradField S g_j).2 dSg_j
    let Hj := endpointAvgBracketField f_j (discreteGradField S g_j).1 (discreteGradField S g_j).2
    let Hj_anc := fun c => cornerBracketCoords M T (dSg_j c) (f_j (subcellShiftSite R c (0, 0)))
    let Kij := endpointAvgBracketField f_i Hj.1 Hj.2
    let Kij_anc := fun c => cornerBracketCoords M T (Hj_anc c) (f_i (subcellShiftSite R c (0, 0)))
    let Lij := endpointAvgBracketField g_i Kij.1 Kij.2
    let Lij_anc := fun c => cornerBracketCoords M T (Kij_anc c) (g_i (subcellShiftSite R c (0, 0)))
    let c5 : ℝ := v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      dotProduct ((dSg_i c) ∘ finProdFinEquiv.symm) ((Kij_anc c) ∘ finProdFinEquiv.symm))
    let Curr5 := jointCurrentOfField M C h T Lij.1 Lij.2 Lij_anc
    let rd1 : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ :=
      fun q => jointDerivRDet M C T f_j dSf_j dSg_j (discreteGradField S g_j).1 (discreteGradField S g_j).2 q.1
    let rn1 := jointDerivRNoise M (h := h) C T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSg_j Hj_anc
    let rd2 : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ :=
      fun q => jointDerivRDet M C T f_i dSf_i Hj_anc Hj.1 Hj.2 q.1
    let rn2 := jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) Hj_anc Kij_anc
    ∀ q, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (jointDeriv M C h T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSf_j Z_g)) q =
      (((((c5 + Curr5 q) + jointDerivRDet M C T g_i dSg_i Kij_anc Kij.1 Kij.2 q.1) +
        jointDerivRNoise M (h := h) C T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) Kij_anc Lij_anc q) +
        (jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i rd2 q +
         jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i rn2 q)) +
        (jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
          (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rd1) q +
         jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
          (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rn1) q)) := by
  intro S v f_i g_i f_j g_j dSf_i dSg_i dSf_j dSg_j Z_g Hj Hj_anc Kij Kij_anc Lij Lij_anc c5 Curr5 rd1 rn1 rd2 rn2 q
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hfi_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hgi_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfj_bdry : ∀ x ∈ cellBoundary S, f_j x = 0 := fun x hx => by
    dsimp only [f_j]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  let dir_g : ConcreteRotDir M R L :=
    ⟨g_i, hg_i, hgi_bdry, fun c => g_i (subcellShiftSite R c (0, 0)), fun c => (hg_i _).1, dSg_i⟩
  let algG := concreteScoreDerivAlgebra M hM hβ hh hR hL C T hskew horth hexp hsup (Dir := Unit) (fun _ => dir_g)
  let c2 : ℝ := v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
    dotProduct ((dSf_i c) ∘ finProdFinEquiv.symm) ((Hj_anc c) ∘ finProdFinEquiv.symm))
  have hD2 : jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
      (jointDeriv M C h T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSf_j Z_g) =
      fun r => (((c2 + jointCurrentOfField M C h T Kij.1 Kij.2 Kij_anc r) + (rd2 r + rn2 r)) +
        (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rd1 r +
         jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rn1 r)) :=
    funext (phys_B5_D2_pt_29 M hM hβ hh hR hL C T hskew horth hexp hsup A₁ A₂ i j hf_i hf_j)
  have hsm_c2 : algG.Smooth (fun _ => c2) := algG.smooth_const _
  have hsm_J2 : algG.Smooth (jointCurrentOfField M C h T Kij.1 Kij.2 Kij_anc) :=
    jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup _ _ _
  have hsm_rd2 : algG.Smooth rd2 :=
    jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
      f_i hf_i hfi_bdry (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => (hf_i _).1) dSf_i Hj_anc _ _
  have hsm_rn2 : algG.Smooth rn2 :=
    jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup _ _ _ _ _
  have hsm_Drd1 : algG.Smooth (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rd1) :=
    jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
      (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
        f_j hf_j hfj_bdry (fun c => f_j (subcellShiftSite R c (0, 0))) (fun c => (hf_j _).1) dSf_j dSg_j _ _)
  have hsm_Drn1 : algG.Smooth (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rn1) :=
    jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
      (jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup _ _ _ _ _)
  rw [hD2]
  have h1 := algG.D_add () (algG.smooth_add (algG.smooth_add hsm_c2 hsm_J2) (algG.smooth_add hsm_rd2 hsm_rn2))
    (algG.smooth_add hsm_Drd1 hsm_Drn1) q
  rw [algG.D_add () (algG.smooth_add hsm_c2 hsm_J2) (algG.smooth_add hsm_rd2 hsm_rn2),
    algG.D_add () hsm_c2 hsm_J2, algG.D_add () hsm_rd2 hsm_rn2,
    algG.D_add () hsm_Drd1 hsm_Drn1, algG.D_const () c2 q, zero_add] at h1
  have h2 := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh hR hL C T hskew horth hexp hsup
    g_i hg_i hgi_bdry (fun c => g_i (subcellShiftSite R c (0, 0))) (fun c => (hg_i _).1)
    dSg_i Kij_anc Lij_anc Kij.1 Kij.2 q
  have hLHS : jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (fun r => ((c2 + jointCurrentOfField M C h T Kij.1 Kij.2 Kij_anc r) + (rd2 r + rn2 r)) +
        (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rd1 r +
         jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rn1 r)) q =
      algG.D () (fun r => ((c2 + jointCurrentOfField M C h T Kij.1 Kij.2 Kij_anc r) + (rd2 r + rn2 r)) +
        (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rd1 r +
         jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rn1 r)) q := rfl
  have hJ : algG.D () (jointCurrentOfField M C h T Kij.1 Kij.2 Kij_anc) q =
      jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (jointCurrentOfField M C h T Kij.1 Kij.2 Kij_anc) q := rfl
  have hG1 : algG.D () rd2 q = jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i rd2 q := rfl
  have hG2 : algG.D () rn2 q = jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i rn2 q := rfl
  have hG3 : algG.D () (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rd1) q =
      jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rd1) q := rfl
  have hG4 : algG.D () (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rn1) q =
      jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
        (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i rn1) q := rfl
  rw [hLHS, h1, hJ, hG1, hG2, hG3, hG4]; dsimp only [c5, Curr5, Lij, Lij_anc, v] at h2 ⊢; linarith only [h2]

private lemma phys_B5_int_decomp_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (i j : OrderedModeIdx M M_cut K_cut)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x))
    (hf_j : ∀ x, IsInLieAlg M (physModeF M T (R * L) m j x)) :
    let S : ℕ := R * L
    let v : ℝ := h + 1
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let f_j := physModeF M T S m j
    let g_j := physModeG M T A₁ A₂ S m j
    let dSf_i := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSf_j := centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let Z_g := jointCurrentOfField M C h T (discreteGradField S g_j).1 (discreteGradField S g_j).2 dSg_j
    let Hj := endpointAvgBracketField f_j (discreteGradField S g_j).1 (discreteGradField S g_j).2
    let Hj_anc := fun c => cornerBracketCoords M T (dSg_j c) (f_j (subcellShiftSite R c (0, 0)))
    let Kij := endpointAvgBracketField f_i Hj.1 Hj.2
    let Kij_anc := fun c => cornerBracketCoords M T (Hj_anc c) (f_i (subcellShiftSite R c (0, 0)))
    let Lij := endpointAvgBracketField g_i Kij.1 Kij.2
    let Lij_anc := fun c => cornerBracketCoords M T (Kij_anc c) (g_i (subcellShiftSite R c (0, 0)))
    let c5 : ℝ := v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      dotProduct ((dSg_i c) ∘ finProdFinEquiv.symm) ((Kij_anc c) ∘ finProdFinEquiv.symm))
    let Curr5 := jointCurrentOfField M C h T Lij.1 Lij.2 Lij_anc
    let e5a := ∫ r, jointDerivRDet M C T g_i dSg_i Kij_anc Kij.1 Kij.2 r.1 ∂(jointCellMeasure M C)
    let e5b := ∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (fun q => jointDerivRDet M C T f_i dSf_i Hj_anc Hj.1 Hj.2 q.1) r ∂(jointCellMeasure M C)
    let e5c := ∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) Hj_anc Kij_anc) r ∂(jointCellMeasure M C)
    let e5d := ∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (fun q => jointDerivRDet M C T f_j dSf_j dSg_j (discreteGradField S g_j).1 (discreteGradField S g_j).2 q.1)) r ∂(jointCellMeasure M C)
    let e5e := ∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (jointDerivRNoise M (h := h) C T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSg_j Hj_anc)) r ∂(jointCellMeasure M C)
    (-∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (jointDeriv M C h T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSf_j Z_g)) r ∂(jointCellMeasure M C)) =
    (-c5) + (-∫ r, Curr5 r ∂(jointCellMeasure M C)) + (-(e5a + e5b + e5c + e5d + e5e)) := by
  intro S v f_i g_i f_j g_j dSf_i dSg_i dSf_j dSg_j Z_g Hj Hj_anc Kij Kij_anc Lij Lij_anc c5 Curr5 e5a e5b e5c e5d e5e
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hfi_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hgi_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hfj_bdry : ∀ x ∈ cellBoundary S, f_j x = 0 := fun x hx => by
    dsimp only [f_j]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hD3 : (fun r => jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (jointDeriv M C h T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSf_j Z_g)) r) = _ :=
    funext (phys_B5_D3_pt_29 M hM hβ hh hR hL C T hskew horth hexp hsup A₁ A₂ i j hf_i hg_i hf_j)
  have hsm_rd1 := jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
    f_j hf_j hfj_bdry (fun c => f_j (subcellShiftSite R c (0, 0))) (fun c => (hf_j _).1) dSf_j dSg_j
    (discreteGradField S g_j).1 (discreteGradField S g_j).2
  have hsm_rn1 := jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup
    f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSg_j Hj_anc
  have hsm_rd2 := jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
    f_i hf_i hfi_bdry (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => (hf_i _).1) dSf_i Hj_anc Hj.1 Hj.2
  have hsm_rn2 := jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup
    f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) Hj_anc Kij_anc
  have hI_c5 : Integrable (fun _ => c5) (jointCellMeasure M C) := integrable_const _
  have hI_cur : Integrable Curr5 (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup _ _ _)
  have hI_5a : Integrable (fun q => jointDerivRDet M C T g_i dSg_i Kij_anc Kij.1 Kij.2 q.1) (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
      g_i hg_i hgi_bdry (fun c => g_i (subcellShiftSite R c (0, 0))) (fun c => (hg_i _).1) dSg_i Kij_anc _ _)
  have hI_rn0 : Integrable (jointDerivRNoise M (h := h) C T g_i hg_i
      (fun c => g_i (subcellShiftSite R c (0, 0))) Kij_anc Lij_anc) (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup _ _ _ _ _)
  have hI_5b := jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup
    g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i hsm_rd2)
  have hI_5c := jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup
    g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i hsm_rn2)
  have hI_5d := jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup
    g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
    (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i hsm_rd1))
  have hI_5e := jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup
    g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
    (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i hsm_rn1))
  have ha1 := integral_add ((((hI_c5.add hI_cur).add hI_5a).add hI_rn0).add (hI_5b.add hI_5c)) (hI_5d.add hI_5e)
  have ha2 := integral_add (((hI_c5.add hI_cur).add hI_5a).add hI_rn0) (hI_5b.add hI_5c)
  have ha3 := integral_add ((hI_c5.add hI_cur).add hI_5a) hI_rn0
  have ha4 := integral_add (hI_c5.add hI_cur) hI_5a
  have ha5 := integral_add hI_c5 hI_cur
  have ha6 := integral_add hI_5b hI_5c
  have ha7 := integral_add hI_5d hI_5e
  have hz0 : ∫ r, jointDerivRNoise M (h := h) C T g_i hg_i
      (fun c => g_i (subcellShiftSite R c (0, 0))) Kij_anc Lij_anc r ∂(jointCellMeasure M C) = 0 :=
    integral_jointDerivRNoise_eq_zero_29 M hM hβ hh hR hL C T hskew horth hexp hsup _ _ _ _ _
  simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at ha1 ha2 ha3 ha4 ha5 ha6 ha7
  rw [hD3, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hz0, add_zero]
  dsimp only [e5a, e5b, e5c, e5d, e5e]; ring

private lemma phys_B5_pair_err_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (hC2 : 0 < C_2) (hC8 : 0 < C_8)
    (hb2 : PhysicalOrder2Bounds29 M β h R L C T C_2 C_8)
    (i j : OrderedModeIdx M M_cut K_cut) (hqp : orderedModeFreq j ≤ orderedModeFreq i)
    (hf_i : ∀ x, IsInLieAlg M (physModeF M T (R * L) m i x))
    (hg_i : ∀ x, IsInLieAlg M (physModeG M T A₁ A₂ (R * L) m i x))
    (hf_j : ∀ x, IsInLieAlg M (physModeF M T (R * L) m j x)) :
    let S : ℕ := R * L
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
    let dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
    let E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
      (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) + 16 * M_sc * (1 + M_sc ^ 2) * E_sc)
    let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let f_j := physModeF M T S m j
    let g_j := physModeG M T A₁ A₂ S m j
    let dSf_i := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg_i := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let dSf_j := centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let dSg_j := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
    let Hj := endpointAvgBracketField f_j (discreteGradField S g_j).1 (discreteGradField S g_j).2
    let Hj_anc := fun c => cornerBracketCoords M T (dSg_j c) (f_j (subcellShiftSite R c (0, 0)))
    let Kij := endpointAvgBracketField f_i Hj.1 Hj.2
    let Kij_anc := fun c => cornerBracketCoords M T (Hj_anc c) (f_i (subcellShiftSite R c (0, 0)))
    let e5a := ∫ r, jointDerivRDet M C T g_i dSg_i Kij_anc Kij.1 Kij.2 r.1 ∂(jointCellMeasure M C)
    let e5b := ∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (fun q => jointDerivRDet M C T f_i dSf_i Hj_anc Hj.1 Hj.2 q.1) r ∂(jointCellMeasure M C)
    let e5c := ∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) Hj_anc Kij_anc) r ∂(jointCellMeasure M C)
    let e5d := ∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (fun q => jointDerivRDet M C T f_j dSf_j dSg_j (discreteGradField S g_j).1 (discreteGradField S g_j).2 q.1)) r ∂(jointCellMeasure M C)
    let e5e := ∫ r, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg_i
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf_i
        (jointDerivRNoise M (h := h) C T f_j hf_j (fun c => f_j (subcellShiftSite R c (0, 0))) dSg_j Hj_anc)) r ∂(jointCellMeasure M C)
    (-(e5a + e5b + e5c + e5d + e5e)) ≤
      10 ^ 16 * (H_sc + M_sc * (1 + M_sc ^ 2) + M_sc * (1 + M_sc ^ 3)) * α *
        ((orderedModeFreq i) ^ 2)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹ +
      10 ^ 11 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc) * (L : ℝ)⁻¹ *
        (((orderedModeFreq i) ^ 2)⁻¹ * (orderedModeFreq j)⁻¹ + (orderedModeFreq i)⁻¹ * ((orderedModeFreq j) ^ 2)⁻¹) := by
  intro S α M_sc H_sc E_sc dC_sc E2_sc C_op f_i g_i f_j g_j dSf_i dSg_i dSf_j dSg_j Hj Hj_anc Kij Kij_anc e5a e5b e5c e5d e5e
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hdC_nn : 0 ≤ dC_sc := by positivity
  have hE2_nn : 0 ≤ E2_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  have hα_nn : 0 ≤ α := by positivity
  have htri : -(e5a + e5b + e5c + e5d + e5e) ≤ |e5a| + |e5b| + |e5c| + |e5d| + |e5e| := by
    have ha := neg_le_abs e5a; have hb := neg_le_abs e5b; have hc := neg_le_abs e5c
    have hd := neg_le_abs e5d; have he := neg_le_abs e5e; linarith only [ha, hb, hc, hd, he]
  have h5a := phys_B5_P5a_29 M hM hβ hh hR hL C T hskew horth hexp hclosed hsup A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2 hC8 hb2 i j hqp hg_i
  have h5b := phys_B5_P5b_29 M hM hβ hh hR hL C T hskew horth hexp hclosed hsup A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2 hC8 hb2 i j hqp hf_i hg_i
  have h5c := phys_B5_P5c_29 M hβ hh hR hL C T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2 hC8 hb2 i j hqp hf_i hg_i
  have h5d := phys_B5_P5d_29 M hM hβ hh hR hL C T hskew horth hexp hclosed hsup A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2 hC8 hb2 i j hqp hf_i hg_i hf_j
  have h5e := phys_B5_P5e_29 M hβ hh hR hL C T hskew horth hclosed A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2 hC8 hb2 i j hf_i hg_i hf_j
  set p := orderedModeFreq i; set q := orderedModeFreq j
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by dsimp only [p]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  have hq_pos : 0 < q := lt_of_lt_of_le hM_pos (by dsimp only [q]; unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hnnA0 : 0 ≤ H_sc * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
  have hnnA1 : 0 ≤ M_sc * (1 + M_sc ^ 2) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
  have hnnA2 : 0 ≤ M_sc * (1 + M_sc ^ 3) * α * (p ^ 2)⁻¹ * (q ^ 2)⁻¹ := by positivity
  have hnnB1 : 0 ≤ E2_sc * C_op * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnnB2 : 0 ≤ (M.dim : ℝ) * E_sc * C_op * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnnB3 : 0 ≤ E_sc * dC_sc * (L : ℝ)⁻¹ * ((p ^ 2)⁻¹ * q⁻¹) := by positivity
  have hnnB4 : 0 ≤ E2_sc * C_op * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  have hnnB5 : 0 ≤ (M.dim : ℝ) * E_sc * C_op * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  have hnnB6 : 0 ≤ E_sc * dC_sc * (L : ℝ)⁻¹ * (p⁻¹ * (q ^ 2)⁻¹) := by positivity
  linarith only [htri, h5a, h5b, h5c, h5d, h5e, hnnA0, hnnA1, hnnA2, hnnB1, hnnB2, hnnB3, hnnB4, hnnB5, hnnB6]

/-- **COMPLETE TERM 5 BOUND (`B_5`):**
combines `term5_contact_sum_le`, `paired_bool_double_jointCurrent_eq_zero`,
`integral_jointDerivRNoise_eq_zero_29`, and all 5 `t = 0, 1, 2` error bounds with ZERO `L`-growth! -/
public theorem phys_B5_le_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_2 C_8 : ℝ, 0 < C_2 ∧ 0 < C_8 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L m : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hskew : ∀ a, (T a)ᴴ = -T a)
        (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (_hsup : concretePinnedHessianSup M β R ≤ h)
        (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
        (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
        (_hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
        {M_cut K_cut : ℝ} (_hM_pos : 0 < M_cut) (_hK : 0 ≤ K_cut)
        (_hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
        (_hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1),
        let S : ℕ := R * L
        let v : ℝ := h + 1
        let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        let dC_sc : ℝ := (2 * (M.dim : ℝ)) * 16 * M_sc * (1 + M_sc ^ 2)
        let E2_sc : ℝ := (2 * (M.dim : ℝ)) * (960 * M_sc * (1 + M_sc ^ 3) +
          (2 * (M.dim : ℝ)) * 256 * M_sc * (1 + M_sc ^ 2) + 16 * M_sc * (1 + M_sc ^ 2) * E_sc)
        let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
        let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
          if orderedModeFreq j < orderedModeFreq i then 2
          else if orderedModeFreq i = orderedModeFreq j then 1 else 0
        let f_i := fun i : OrderedModeIdx M M_cut K_cut => physModeF M T S m i
        let g_i := fun i : OrderedModeIdx M M_cut K_cut => physModeG M T A₁ A₂ S m i
        let dSf := fun i : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
        let dSg := fun i : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
        let hf : ∀ i x, IsInLieAlg M (f_i i x) := fun i _ =>
          isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
        let hg : ∀ i x, IsInLieAlg M (g_i i x) := fun i _ =>
          isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _
            (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
              (Submodule.subset_span ⟨i.1, rfl⟩)))
        let Z_g := fun j : OrderedModeIdx M M_cut K_cut =>
          jointCurrentOfField M C h T (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2 (dSg j)
        (∑ i, ∑ j, w i j * (-∫ r,
          jointDeriv M C h T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
            (jointDeriv M C h T (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf i)
              (jointDeriv M C h T (f_i j) (hf j) (fun c => f_i j (subcellShiftSite R c (0, 0))) (dSf j) (Z_g j))) r
            ∂(jointCellMeasure M C))) ≤
          128 * (M.dim : ℝ) ^ 2 * v * (annulus2PiT M_cut K_cut) ^ 2 +
          2 * 10 ^ 16 * (M.dim : ℝ) ^ 2 * (H_sc + M_sc * (1 + M_sc ^ 2) + M_sc * (1 + M_sc ^ 3)) * α *
            (annulus2PiT M_cut K_cut) ^ 2 +
          3 * 10 ^ 12 * (M.dim : ℝ) ^ 2 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc) *
            (K_cut / (L : ℝ)) * annulus2PiT M_cut K_cut := by
  obtain ⟨C_2, C_8, hC2_pos, hC8_pos, hB2⟩ := physicalOrder2Bounds_of_liu_29 M hM hLiu
  refine ⟨C_2, C_8, hC2_pos, hC8_pos, fun β h hβ hh R L m hR hL C T hskew horth hexp hspan hclosed hsup
      A₁ A₂ hA₁ hA₂ hunit M_cut K_cut hM_pos hK hMm hKL1 => ?_⟩
  intro S v α M_sc H_sc E_sc dC_sc E2_sc C_op w f_i g_i dSf dSg hf hg Z_g
  obtain ⟨hb2⟩ := hB2 β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hM_nn : 0 ≤ M_sc := by positivity
  have hH_nn : 0 ≤ H_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hdC_nn : 0 ≤ dC_sc := by positivity
  have hE2_nn : 0 ≤ E2_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  have hα_nn : 0 ≤ α := by positivity
  let Hj := fun j : OrderedModeIdx M M_cut K_cut => endpointAvgBracketField (f_i j) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2
  let Hj_anc := fun j : OrderedModeIdx M M_cut K_cut => fun c => cornerBracketCoords M T (dSg j c) (f_i j (subcellShiftSite R c (0, 0)))
  let Kij := fun i j : OrderedModeIdx M M_cut K_cut => endpointAvgBracketField (f_i i) (Hj j).1 (Hj j).2
  let Kij_anc := fun i j : OrderedModeIdx M M_cut K_cut => fun c => cornerBracketCoords M T (Hj_anc j c) (f_i i (subcellShiftSite R c (0, 0)))
  let Lij := fun i j : OrderedModeIdx M M_cut K_cut => endpointAvgBracketField (g_i i) (Kij i j).1 (Kij i j).2
  let Lij_anc := fun i j : OrderedModeIdx M M_cut K_cut => fun c => cornerBracketCoords M T (Kij_anc i j c) (g_i i (subcellShiftSite R c (0, 0)))
  let c5 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
    v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      dotProduct ((dSg i c) ∘ finProdFinEquiv.symm) ((Kij_anc i j c) ∘ finProdFinEquiv.symm))
  let Curr5 := fun i j : OrderedModeIdx M M_cut K_cut => jointCurrentOfField M C h T (Lij i j).1 (Lij i j).2 (Lij_anc i j)
  let e5a := fun i j : OrderedModeIdx M M_cut K_cut => ∫ r, jointDerivRDet M C T (g_i i) (dSg i) (Kij_anc i j) (Kij i j).1 (Kij i j).2 r.1 ∂(jointCellMeasure M C)
  let e5b := fun i j : OrderedModeIdx M M_cut K_cut => ∫ r, jointDeriv M C h T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
    (fun q => jointDerivRDet M C T (f_i i) (dSf i) (Hj_anc j) (Hj j).1 (Hj j).2 q.1) r ∂(jointCellMeasure M C)
  let e5c := fun i j : OrderedModeIdx M M_cut K_cut => ∫ r, jointDeriv M C h T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
    (jointDerivRNoise M (h := h) C T (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (Hj_anc j) (Kij_anc i j)) r ∂(jointCellMeasure M C)
  let e5d := fun i j : OrderedModeIdx M M_cut K_cut => ∫ r, jointDeriv M C h T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
    (jointDeriv M C h T (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf i)
      (fun q => jointDerivRDet M C T (f_i j) (dSf j) (dSg j) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2 q.1)) r ∂(jointCellMeasure M C)
  let e5e := fun i j : OrderedModeIdx M M_cut K_cut => ∫ r, jointDeriv M C h T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
    (jointDeriv M C h T (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf i)
      (jointDerivRNoise M (h := h) C T (f_i j) (hf j) (fun c => f_i j (subcellShiftSite R c (0, 0))) (dSg j) (Hj_anc j))) r ∂(jointCellMeasure M C)
  have hdecomp : ∀ i j : OrderedModeIdx M M_cut K_cut,
      (-∫ r, jointDeriv M C h T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
        (jointDeriv M C h T (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf i)
          (jointDeriv M C h T (f_i j) (hf j) (fun c => f_i j (subcellShiftSite R c (0, 0))) (dSf j) (Z_g j))) r ∂(jointCellMeasure M C)) =
      (-c5 i j) + (-∫ r, Curr5 i j r ∂(jointCellMeasure M C)) + (-(e5a i j + e5b i j + e5c i j + e5d i j + e5e i j)) := fun i j =>
    phys_B5_int_decomp_29 M hM hβ hh hR hL C T hskew horth hexp hsup A₁ A₂ i j (hf i) (hg i) (hf j)
  have hCurr5_zero : (∑ i, ∑ j, w i j * (-∫ r, Curr5 i j r ∂(jointCellMeasure M C))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hw_indep : ∀ σ : Bool, w (a, (σ, k)) j = w (a, (false, k)) j := fun _ => rfl
    simp_rw [hw_indep, ← Finset.mul_sum, Finset.sum_neg_distrib]
    have hzero : (∑ σ : Bool, ∫ r, Curr5 (a, (σ, k)) j r ∂(jointCellMeasure M C)) = 0 := by
      rw [← integral_finsetSum Finset.univ fun σ _ =>
        jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup _ _ _)]
      have hpt0 : (fun r => ∑ σ : Bool, Curr5 (a, (σ, k)) j r) = fun _ => 0 := funext fun r =>
        paired_bool_double_jointCurrent_eq_zero M C h T horth hclosed A₁ A₂ a k (Hj j).1 (Hj j).2 (Hj_anc j) r
      rw [hpt0, integral_zero]
    rw [hzero, neg_zero, mul_zero]
  have hCon5 : (∑ i, ∑ j, w i j * (-c5 i j)) ≤ 128 * (M.dim : ℝ) ^ 2 * v * (annulus2PiT M_cut K_cut) ^ 2 :=
    term5_contact_sum_le M T hskew horth hclosed (m := m) hR hL hM_pos (by linarith only [hh] : 0 ≤ v) A₁ A₂ hA₁ hA₂ hunit
  have hErr5 : (∑ i, ∑ j, w i j * (-(e5a i j + e5b i j + e5c i j + e5d i j + e5e i j))) ≤
      2 * 10 ^ 16 * (M.dim : ℝ) ^ 2 * (H_sc + M_sc * (1 + M_sc ^ 2) + M_sc * (1 + M_sc ^ 3)) * α * (annulus2PiT M_cut K_cut) ^ 2 +
      3 * 10 ^ 12 * (M.dim : ℝ) ^ 2 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc) * (K_cut / (L : ℝ)) * annulus2PiT M_cut K_cut := by
    have hsum := ordered_sum_inv_pq_le_29 M hL hM_pos hK
      (A := 10 ^ 16 * (H_sc + M_sc * (1 + M_sc ^ 2) + M_sc * (1 + M_sc ^ 3)) * α)
      (B := 10 ^ 11 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc))
      (by positivity) (by positivity)
      (fun i j => -(e5a i j + e5b i j + e5c i j + e5d i j + e5e i j))
      (fun i j hqp => phys_B5_pair_err_29 M hM hβ hh hR hL C T hskew horth hexp hclosed hsup
        A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 hC2_pos hC8_pos hb2 i j hqp (hf i) (hg i) (hf j))
    have hT_nn : 0 ≤ annulus2PiT M_cut K_cut := Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
    have hnn : 0 ≤ (M.dim : ℝ) ^ 2 * ((E2_sc + (M.dim : ℝ) * E_sc) * C_op + E_sc * dC_sc) * (K_cut / (L : ℝ)) * annulus2PiT M_cut K_cut := by positivity
    linarith only [hsum, hnn]
  have hrew : (∑ i, ∑ j, w i j * (-∫ r,
        jointDeriv M C h T (g_i i) (hg i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
          (jointDeriv M C h T (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf i)
            (jointDeriv M C h T (f_i j) (hf j) (fun c => f_i j (subcellShiftSite R c (0, 0))) (dSf j) (Z_g j))) r
          ∂(jointCellMeasure M C))) =
      (∑ i, ∑ j, w i j * (-c5 i j)) + (∑ i, ∑ j, w i j * (-∫ r, Curr5 i j r ∂(jointCellMeasure M C))) +
      (∑ i, ∑ j, w i j * (-(e5a i j + e5b i j + e5c i j + e5d i j + e5e i j))) := by
    simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]
  rw [hrew, hCurr5_zero, add_zero]
  linarith only [hCon5, hErr5]

end PCMMassGap
