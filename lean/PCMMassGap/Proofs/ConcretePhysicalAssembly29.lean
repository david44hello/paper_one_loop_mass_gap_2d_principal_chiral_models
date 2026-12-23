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
public import PCMMassGap.Proofs.ConcreteFiveTermBridge29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcretePhysicalLattice29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Final29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Columns29
public import PCMMassGap.Proofs.ConcretePhysicalBlinAssembly29
public import PCMMassGap.Proofs.ConcretePhysicalBracketPairAssembly29
public import PCMMassGap.Proofs.ConcretePhysicalErrBounds29
public import PCMMassGap.Proofs.ConcretePhysicalTerms345Err29

/-!
# Section 2 Full Concrete Physical Assembly (`model_screening_application`)

Assembles the physical bounds into `ConcreteJointCellDerivBounds M T b`
(`b = max b₀ 30`) and discharges `ScreeningExternalInputs M` from ONLY `LiuPinnedCellInputs`
using pure standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **`phys_scale_bounds_29`**: all scale inequalities at `b ≥ 30` and `B ≥ 400π + 16`.
2. **`phys_B_block_L2_le_29`**: unified ordered `L²` bound for all four blocks (`ff, gg, gf, fg`)
   combining `bracketpair_L2_sum_le_of_liu_6_5`, `eq_res2_RDet_column_le`, and `eq_res2_RNoise_column_le`
   via `(p q)⁻¹ ≤ q⁻²` on `q ≤ p` (ZERO `L`-growth!).
3. **`concreteJointCellDerivBounds_of_liu_29`**: full instantiation of `ConcreteJointCellDerivBounds`.
4. **`screeningExternalInputs_of_liu_pinned_cell`**: end-to-end theorem
   `(M : PCMGroupRep) → IsSimpleNonAbelianModel M → LiuPinnedCellInputs → Nonempty (ScreeningExternalInputs M)`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Scale Inequalities at `b ≥ 30` -/

private lemma phys_scale_bounds_29
    {b R L : ℕ} (hb : 30 ≤ b) (hR : 1 ≤ R) (hL : 1 ≤ L)
    {B h Cstar : ℝ} (hB400 : 400 * Real.pi + 16 ≤ B)
    (hh1 : 1 ≤ h) (hhB : h ≤ B)
    (hRL : Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ Cstar * B)
    (hLbig : B ^ (10 * b) ≤ (L : ℝ))
    (hlogh : Real.log (L : ℝ) ≤ h) :
    let M_cut := B ^ b
    let K_cut := (L : ℝ) / B ^ (4 * b)
    let m := Nat.ceil (B ^ 4)
    let T_ann := annulus2PiT M_cut K_cut
    let α := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    16 ≤ B ∧
    (m : ℝ) ≤ 2 * B ^ 4 ∧
    0 ≤ T_ann ∧ T_ann ≤ B ∧
    0 < M_cut ∧ 0 ≤ K_cut ∧
    8 * Real.pi * (m : ℝ) ≤ M_cut ∧
    128 * Real.pi * (m : ℝ) / M_cut ≤ 1 ∧
    (128 * Real.pi * (m : ℝ)) ^ 2 * T_ann ≤ M_cut ^ 2 ∧
    (128 * Real.pi * (m : ℝ) / M_cut) * T_ann ≤ 1 ∧
    (m : ℝ) * T_ann ≤ (L : ℝ) ∧
    2 * M_cut ≤ K_cut ∧
    K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ) ∧
    K_cut < Real.pi * (L : ℝ) ∧
    α ≤ 1 ∧
    K_cut / (L : ℝ) = (B ^ (4 * b))⁻¹ ∧
    α ≤ 2 * (B ^ (4 * b))⁻¹ ∧
    (K_cut + 1) / (L : ℝ) ≤ 2 * (B ^ (4 * b))⁻¹ ∧
    Real.log (2 + (R : ℝ)) ≤ Cstar * B ∧
    B ^ 40 * (B ^ (4 * b))⁻¹ ≤ (B ^ 2)⁻¹ ∧
    B ^ 20 * (B ^ b)⁻¹ ≤ 1 ∧
    B ^ 10 * (L : ℝ)⁻¹ ≤ (B ^ 2)⁻¹ := by
  intro M_cut K_cut m T_ann α
  have hB16 : 16 ≤ B := by linarith [Real.pi_pos]
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hM_pos : 0 < M_cut := pow_pos hB_pos b
  have hK_nn : 0 ≤ K_cut := by dsimp only [K_cut]; positivity
  have hm_le : (m : ℝ) ≤ 2 * B ^ 4 := by
    have h1 : (Nat.ceil (B ^ 4) : ℝ) < B ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hB4 : (1 : ℝ) ≤ B ^ 4 := one_le_pow₀ hB1
    dsimp only [m]; linarith
  have hT_nn : 0 ≤ T_ann := Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  -- `2 M_cut ≤ K_cut`
  have h2MK : 2 * M_cut ≤ K_cut := by
    dsimp only [M_cut, K_cut]; rw [le_div_iff₀ (by positivity)]
    have h5b : (2 : ℝ) ≤ B ^ (5 * b) := by
      have h1 : B ^ 1 ≤ B ^ (5 * b) := pow_le_pow_right₀ hB1 (by omega)
      linarith [pow_one B]
    have hmul : B ^ b * B ^ (4 * b) = B ^ (5 * b) := by rw [← pow_add]; congr 1; omega
    have h10 : B ^ (5 * b) * B ^ (5 * b) = B ^ (10 * b) := by rw [← pow_add]; congr 1; omega
    nlinarith only [hmul, h5b, h10, hLbig, show (0 : ℝ) < B ^ (5 * b) by positivity]
  -- `T_ann ≤ B` via `annulus2PiT_asymptotic`
  have hT_le : T_ann ≤ B := by
    have hM_pi : 8 * Real.pi ≤ M_cut := by
      have h1 : B ≤ M_cut := by simpa [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ b)
      linarith [Real.pi_pos]
    have hassymp := (annulus2PiT_asymptotic hM_pi h2MK).2
    have hlogB_ge1 : 1 ≤ Real.log B := by
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
        have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
          have h1 := pow_le_pow_left₀ (by norm_num) hhalf 2
          have h2 : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1 : ℝ) := by rw [sq, ← Real.exp_add]; congr 1; norm_num
          linarith
        rw [Real.exp_neg] at hsq
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq; rw [inv_inv] at hinv; norm_num at hinv; exact hinv
      have h1 := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ B)
      rwa [Real.log_exp] at h1
    have hKM : K_cut / M_cut = (L : ℝ) / B ^ (5 * b) := by
      dsimp only [K_cut, M_cut]; rw [div_div, ← pow_add]; congr 2; omega
    have hlog_KM : Real.log (K_cut / M_cut) = Real.log (L : ℝ) - 5 * (b : ℝ) * Real.log B := by
      rw [hKM, Real.log_div hL_pos.ne' (by positivity), Real.log_pow]; push_cast; ring
    have h200 : 200 / M_cut ≤ Real.log B / (2 * Real.pi) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      have h1 : 400 * Real.pi ≤ M_cut := by
        have hle : B ≤ M_cut := by simpa [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ b)
        linarith
      nlinarith [Real.pi_pos]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have h5b : Real.log B / (2 * Real.pi) ≤ 5 * (b : ℝ) * Real.log B / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
    have hdiv_le : Real.log (L : ℝ) / (2 * Real.pi) ≤ Real.log (L : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    rw [hlog_KM, sub_div] at hassymp
    linarith only [hassymp, h200, h5b, hdiv_le, hlogh, hhB]
  -- `128 * π * m ≤ B^6` and `M_cut ≥ B^30`
  have h128_B6 : 128 * Real.pi * (m : ℝ) ≤ B ^ 6 := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h1 : 128 * Real.pi * (m : ℝ) ≤ 1024 * B ^ 4 := by nlinarith [hm_le, Real.pi_pos, show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hB2 : 1024 ≤ B ^ 2 := by nlinarith [hB400, Real.pi_gt_three]
    have hB4_nn : 0 ≤ B ^ 4 := by positivity
    nlinarith only [h1, hB2, hB4_nn]
  have hB7_M : B ^ 7 ≤ M_cut := pow_le_pow_right₀ hB1 (by omega)
  have hB14_M2 : B ^ 14 ≤ M_cut ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hB7_M 2
    rwa [← pow_mul] at h1
  have hMm : 8 * Real.pi * (m : ℝ) ≤ M_cut := by
    have hB6_M : B ^ 6 ≤ M_cut := pow_le_pow_right₀ hB1 (by omega)
    nlinarith [h128_B6, hB6_M, Real.pi_pos, show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have h128T1 : (128 * Real.pi * (m : ℝ) / M_cut) * T_ann ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hM_pos]
    calc 128 * Real.pi * (m : ℝ) * T_ann ≤ B ^ 6 * B := mul_le_mul h128_B6 hT_le hT_nn (by positivity)
      _ = B ^ 7 := by ring
      _ ≤ M_cut := hB7_M
  have h128 : 128 * Real.pi * (m : ℝ) / M_cut ≤ 1 := by
    rw [div_le_one hM_pos]; exact h128_B6.trans (pow_le_pow_right₀ hB1 (by omega))
  have h128T : (128 * Real.pi * (m : ℝ)) ^ 2 * T_ann ≤ M_cut ^ 2 := by
    calc (128 * Real.pi * (m : ℝ)) ^ 2 * T_ann ≤ (B ^ 6) ^ 2 * B :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h128_B6 2) hT_le hT_nn (by positivity)
      _ = B ^ 13 := by ring
      _ ≤ B ^ 14 := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ M_cut ^ 2 := hB14_M2
  have hmT : (m : ℝ) * T_ann ≤ (L : ℝ) := by
    calc (m : ℝ) * T_ann ≤ (2 * B ^ 4) * B := mul_le_mul hm_le hT_le hT_nn (by positivity)
      _ ≤ B ^ 6 := by nlinarith [show 2 ≤ B by linarith, show (0 : ℝ) ≤ B ^ 5 by positivity]
      _ ≤ B ^ (10 * b) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ (L : ℝ) := hLbig
  have hKL_B : K_cut / (L : ℝ) = (B ^ (4 * b))⁻¹ := by
    dsimp only [K_cut]; rw [div_div, mul_comm, ← div_div, div_self hL_pos.ne', one_div]
  have h4pm_le_K : 4 * Real.pi * (m : ℝ) ≤ K_cut := by
    have h1 : 4 * Real.pi * (m : ℝ) ≤ M_cut := by nlinarith [hMm, Real.pi_pos, show (0 : ℝ) ≤ (m : ℝ) by positivity]
    linarith only [h1, h2MK, hM_pos]
  have h1_le_K : 1 ≤ K_cut := by
    have h1 : 1 ≤ M_cut := one_le_pow₀ hB1
    linarith only [h1, h2MK]
  have hα_B : α ≤ 2 * (B ^ (4 * b))⁻¹ := by
    dsimp only [α]
    calc (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ (K_cut + K_cut) / (L : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [h4pm_le_K]) hL_pos.le
      _ = 2 * (K_cut / (L : ℝ)) := by ring
      _ = 2 * (B ^ (4 * b))⁻¹ := by rw [hKL_B]
  have hK1L_B : (K_cut + 1) / (L : ℝ) ≤ 2 * (B ^ (4 * b))⁻¹ := by
    calc (K_cut + 1) / (L : ℝ) ≤ (K_cut + K_cut) / (L : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [h1_le_K]) hL_pos.le
      _ = 2 * (K_cut / (L : ℝ)) := by ring
      _ = 2 * (B ^ (4 * b))⁻¹ := by rw [hKL_B]
  have h2_le_B4b : 2 ≤ B ^ (4 * b) := by
    have h1 : B ^ 1 ≤ B ^ (4 * b) := pow_le_pow_right₀ hB1 (by omega)
    linarith [pow_one B]
  have hα_le1 : α ≤ 1 := hα_B.trans (by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h2_le_B4b)
  have halias : K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ) := by
    have h1 : K_cut / Real.pi + 4 * (m : ℝ) ≤ (K_cut + 4 * Real.pi * (m : ℝ)) / 3 := by
      have hdiv : K_cut / Real.pi ≤ K_cut / 3 := div_le_div_of_nonneg_left hK_nn (by norm_num) Real.pi_gt_three.le
      have h2 : 4 * (m : ℝ) ≤ 4 * Real.pi * (m : ℝ) / 3 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith [Real.pi_gt_three, show (0 : ℝ) ≤ (m : ℝ) by positivity]
      linarith only [hdiv, h2]
    have h2 : K_cut + 4 * Real.pi * (m : ℝ) ≤ (L : ℝ) := (div_le_one hL_pos).mp hα_le1
    linarith only [h1, h2, hL_pos]
  have hK_lt_piL : K_cut < Real.pi * (L : ℝ) := by
    have h1 : K_cut / Real.pi < (L : ℝ) := by linarith [show (0 : ℝ) ≤ 4 * (m : ℝ) by positivity]
    exact ((div_lt_iff₀ Real.pi_pos).mp h1).trans_eq (mul_comm _ _)
  have hlogR_le : Real.log (2 + (R : ℝ)) ≤ Cstar * B := by
    have hR_le_RL : (R : ℝ) ≤ ((R * L : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right R (by omega)
    exact (Real.log_le_log (by positivity) (by linarith)).trans hRL
  have hBpow40 : B ^ 40 * (B ^ (4 * b))⁻¹ ≤ (B ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm (B ^ 2)⁻¹, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 : B ^ 40 * B ^ 2 = B ^ 42 := by ring
    rw [h1]; exact pow_le_pow_right₀ hB1 (by omega)
  have hBpow20 : B ^ 20 * (B ^ b)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact pow_le_pow_right₀ hB1 (by omega)
  have hBpow10 : B ^ 10 * (L : ℝ)⁻¹ ≤ (B ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hL_pos, mul_comm (B ^ 2)⁻¹, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 : B ^ 10 * B ^ 2 = B ^ 12 := by ring
    rw [h1]; exact (pow_le_pow_right₀ hB1 (by omega : 12 ≤ 10 * b)).trans hLbig
  exact ⟨hB16, hm_le, hT_nn, hT_le, hM_pos, hK_nn, hMm, h128, h128T, h128T1, hmT, h2MK,
    halias, hK_lt_piL, hα_le1, hKL_B, hα_B, hK1L_B, hlogR_le, hBpow40, hBpow20, hBpow10⟩

/-! ### 2. Unified `L²` Bound for ALL FOUR Blocks (`B_ff, B_gg, B_gf, B_fg`) -/

/-- Pointwise scaling identity `E_blk i j ω = (si i * sj j) * (J_norm + Rdet_norm + Rnoise_norm)`. -/
private lemma phys_E_blk_scale_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh0 : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (_hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    {M_cut K_cut : ℝ} (isG_i isG_j : Bool)
    (i j : OrderedModeIdx M M_cut K_cut)
    (ω : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    let S : ℕ := R * L
    let u_phys := if isG_i then physModeG M T A₁ A₂ S m i else physModeF M T S m i
    let v_phys := if isG_j then physModeG M T A₁ A₂ S m j else physModeF M T S m j
    let dSu_phys := if isG_i then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
      else centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSv_phys := if isG_j then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
      else centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let hu_phys : ∀ x, IsInLieAlg M (u_phys x) := fun _ =>
      isInLieAlg_of_mem_span_29 M T hskew horth hexp (by
        dsimp only [u_phys]; split_ifs
        · exact Submodule.smul_mem _ _ (matAd_mem_span_of_closed T hclosed
            (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂)) (Submodule.subset_span ⟨i.1, rfl⟩))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
    let BuF_phys := fun c => cornerBracketCoords M T (dSv_phys c) (u_phys (subcellShiftSite R c (0, 0)))
    let col_i := if isG_i then physModeGColor M T A₁ A₂ i else T i.1
    let col_j := if isG_j then physModeGColor M T A₁ A₂ j else T j.1
    let uCont : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i
    let vCont : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j
    let u_i : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun x => uCont ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
    let v_j : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun x => vCont ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
    let dSu_i := centeredHalfStepCornerCoords M S L T uCont
    let F_anc := centeredHalfStepCornerCoords M S L T vCont
    let BuF_anc := fun c => cornerBracketCoords M T (F_anc c) (u_i (subcellShiftSite R c (0, 0)))
    let hu_i : ∀ x, IsInLieAlg M (u_i x) := fun _ =>
      isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (by
        dsimp only [col_i]; split_ifs
        · exact matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
            (Submodule.subset_span ⟨i.1, rfl⟩)
        · exact Submodule.subset_span ⟨i.1, rfl⟩))
    let si : ℝ := if isG_i then (orderedModeFreq i)⁻¹ else 1
    let sj : ℝ := if isG_j then (orderedModeFreq j)⁻¹ else 1
    (jointCurrentOfField M C h T
        (endpointAvgBracketField u_phys (discreteGradField S v_phys).1 (discreteGradField S v_phys).2).1
        (endpointAvgBracketField u_phys (discreteGradField S v_phys).1 (discreteGradField S v_phys).2).2
        BuF_phys ω +
      jointDerivRDet M C T u_phys dSu_phys dSv_phys (discreteGradField S v_phys).1 (discreteGradField S v_phys).2 ω.1 +
      jointDerivRNoise M (h := h) C T u_phys hu_phys (fun c => u_phys (subcellShiftSite R c (0, 0))) dSv_phys BuF_phys ω) =
    (si * sj) *
      (jointCurrentOfField M C h T
          (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).1
          (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).2
          BuF_anc ω +
        jointDerivRDet M C T u_i dSu_i F_anc (discreteGradField S v_j).1 (discreteGradField S v_j).2 ω.1 +
        jointDerivRNoise M (h := h) C T u_i hu_i (fun c => u_i (subcellShiftSite R c (0, 0))) F_anc BuF_anc ω) := by
  intro S u_phys v_phys dSu_phys dSv_phys hu_phys BuF_phys col_i col_j uCont vCont u_i v_j dSu_i F_anc BuF_anc hu_i si sj
  have hu_scale : ∀ x, u_phys x = ((si : ℝ) : ℂ) • u_i x := fun x => by
    dsimp only [u_phys, si, u_i, uCont, col_i]; cases isG_i
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, one_smul]; unfold physModeF physModeFCont normPhysModeScalar; simp
    · simp only [↓reduceIte]; unfold physModeG physModeGCont normPhysModeScalar; dsimp only
      have hnp : norm2Pi i.2.2.1 = orderedModeFreq i := (freq2PiNorm_eq_norm2Pi i.2.2.1).symm
      rw [hnp, smul_smul, ← Complex.ofReal_mul]; simp only [↓reduceIte]; congr 2; ring
  have hv_scale : ∀ x, v_phys x = ((sj : ℝ) : ℂ) • v_j x := fun x => by
    dsimp only [v_phys, sj, v_j, vCont, col_j]; cases isG_j
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, one_smul]; unfold physModeF physModeFCont normPhysModeScalar; simp
    · simp only [↓reduceIte]; unfold physModeG physModeGCont normPhysModeScalar; dsimp only
      have hnp : norm2Pi j.2.2.1 = orderedModeFreq j := (freq2PiNorm_eq_norm2Pi j.2.2.1).symm
      rw [hnp, smul_smul, ← Complex.ofReal_mul]; simp only [↓reduceIte]; congr 2; ring
  have hcor_smul : ∀ (r : ℝ) (F : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) c idx,
      centeredHalfStepCornerCoords M S L T (fun x y => ((r : ℝ) : ℂ) • F x y) c idx =
      r * centeredHalfStepCornerCoords M S L T F c idx := fun r F c idx => by
    unfold centeredHalfStepCornerCoords frobInner; dsimp only
    split_ifs <;>
      (rw [← smul_sub, smul_comm (((S : ℝ) : ℂ)), Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring)
  have hdSu_scale : ∀ c idx, dSu_phys c idx = si * dSu_i c idx := fun c idx => by
    have hcont : (if isG_i then physModeGCont M T A₁ A₂ m i else physModeFCont M T m i) =
        fun x y => ((si : ℝ) : ℂ) • uCont x y := by
      funext x y; dsimp only [si, uCont, col_i]; cases isG_i
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, one_smul]; unfold physModeFCont normPhysModeScalar; simp
      · simp only [↓reduceIte]; unfold physModeGCont normPhysModeScalar; dsimp only
        have hnp : norm2Pi i.2.2.1 = orderedModeFreq i := (freq2PiNorm_eq_norm2Pi i.2.2.1).symm
        rw [hnp, smul_smul, ← Complex.ofReal_mul]; simp only [↓reduceIte]; congr 2; ring
    have heq : dSu_phys = centeredHalfStepCornerCoords M S L T (fun x y => ((si : ℝ) : ℂ) • uCont x y) := by
      rw [← hcont]; dsimp only [dSu_phys]; cases isG_i <;> rfl
    rw [heq]; exact hcor_smul si uCont c idx
  have hdSv_scale : ∀ c idx, dSv_phys c idx = sj * F_anc c idx := fun c idx => by
    have hcont : (if isG_j then physModeGCont M T A₁ A₂ m j else physModeFCont M T m j) =
        fun x y => ((sj : ℝ) : ℂ) • vCont x y := by
      funext x y; dsimp only [sj, vCont, col_j]; cases isG_j
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, one_smul]; unfold physModeFCont normPhysModeScalar; simp
      · simp only [↓reduceIte]; unfold physModeGCont normPhysModeScalar; dsimp only
        have hnp : norm2Pi j.2.2.1 = orderedModeFreq j := (freq2PiNorm_eq_norm2Pi j.2.2.1).symm
        rw [hnp, smul_smul, ← Complex.ofReal_mul]; simp only [↓reduceIte]; congr 2; ring
    have heq : dSv_phys = centeredHalfStepCornerCoords M S L T (fun x y => ((sj : ℝ) : ℂ) • vCont x y) := by
      rw [← hcont]; dsimp only [dSv_phys]; cases isG_j <;> rfl
    rw [heq]; exact hcor_smul sj vCont c idx
  have hBu_sc : ∀ c idx, BuF_phys c idx = (si * sj) * BuF_anc c idx := fun c idx => by
    dsimp only [BuF_phys, BuF_anc]; unfold cornerBracketCoords linCombPair
    have hlc : ∀ μ : Fin 2, (∑ b : Fin M.dim, ((dSv_phys c (μ, b) : ℝ) : ℂ) • T b) =
        ((sj : ℝ) : ℂ) • ∑ b : Fin M.dim, ((F_anc c (μ, b) : ℝ) : ℂ) • T b := fun μ => by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ => by rw [hdSv_scale, Complex.ofReal_mul, smul_smul]
    rw [hu_scale]
    have hmat : ∀ (a b : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        frobInner (T idx.2) (matAd (((a : ℝ) : ℂ) • X) (((b : ℝ) : ℂ) • Y)) = (a * b) * frobInner (T idx.2) (matAd X Y) := fun a b X Y => by
      unfold matAd frobInner
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
        mul_comm (b : ℂ) (a : ℂ), ← smul_sub, ← Complex.ofReal_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    by_cases h0 : idx.1 = 0
    · simp only [h0, ↓reduceIte]; rw [hlc 0, hmat]; ring
    · simp only [h0, ↓reduceIte]; rw [hlc 1, hmat]; ring
  have hcur_sc :
      jointCurrentOfField M C h T
        (endpointAvgBracketField u_phys (discreteGradField S v_phys).1 (discreteGradField S v_phys).2).1
        (endpointAvgBracketField u_phys (discreteGradField S v_phys).1 (discreteGradField S v_phys).2).2
        BuF_phys ω =
      (si * sj) * jointCurrentOfField M C h T
        (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).1
        (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).2
        BuF_anc ω := by
    have hmat_sc : ∀ (a b : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        matAd (((a : ℝ) : ℂ) • X) (((b : ℝ) : ℂ) • Y) = (((a * b : ℝ) : ℂ)) • matAd X Y := fun a b X Y => by
      unfold matAd
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
        mul_comm (b : ℂ) (a : ℂ), ← smul_sub, ← Complex.ofReal_mul]
    have hB1 : (endpointAvgBracketField u_phys (discreteGradField S v_phys).1 (discreteGradField S v_phys).2).1 =
        fun q => (((si * sj : ℝ) : ℂ)) • (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).1 q := by
      funext q; unfold endpointAvgBracketField discreteGradField; dsimp only
      simp_rw [hu_scale, hv_scale, ← smul_sub, ← smul_add, smul_comm (((S : ℝ) : ℂ)), smul_comm (((1 / 2 : ℝ) : ℂ))]
      rw [hmat_sc, mul_comm sj si]
    have hB2 : (endpointAvgBracketField u_phys (discreteGradField S v_phys).1 (discreteGradField S v_phys).2).2 =
        fun q => (((si * sj : ℝ) : ℂ)) • (endpointAvgBracketField u_i (discreteGradField S v_j).1 (discreteGradField S v_j).2).2 q := by
      funext q; unfold endpointAvgBracketField discreteGradField; dsimp only
      simp_rw [hu_scale, hv_scale, ← smul_sub, ← smul_add, smul_comm (((S : ℝ) : ℂ)), smul_comm (((1 / 2 : ℝ) : ℂ))]
      rw [hmat_sc, mul_comm sj si]
    have hA : BuF_phys = fun c idx => (si * sj) * BuF_anc c idx := funext fun c => funext fun idx => hBu_sc c idx
    rw [hB1, hB2, hA]
    exact jointCurrentOfField_smul M C h T (si * sj) _ _ _ ω
  have hRdet_sc :
      jointDerivRDet M C T u_phys dSu_phys dSv_phys (discreteGradField S v_phys).1 (discreteGradField S v_phys).2 ω.1 =
      (si * sj) * jointDerivRDet M C T u_i dSu_i F_anc (discreteGradField S v_j).1 (discreteGradField S v_j).2 ω.1 := by
    have hu_fun : u_phys = fun x => (((si : ℝ) : ℂ)) • u_i x := funext hu_scale
    have hdu_fun : dSu_phys = fun c idx => si * dSu_i c idx := funext fun c => funext (hdSu_scale c)
    have hv1 : (discreteGradField S v_phys).1 = fun e => (((sj : ℝ) : ℂ)) • (discreteGradField S v_j).1 e := by
      funext e; unfold discreteGradField; simp_rw [hv_scale, ← smul_sub, smul_comm (((S : ℝ) : ℂ))]
    have hv2 : (discreteGradField S v_phys).2 = fun e => (((sj : ℝ) : ℂ)) • (discreteGradField S v_j).2 e := by
      funext e; unfold discreteGradField; simp_rw [hv_scale, ← smul_sub, smul_comm (((S : ℝ) : ℂ))]
    have h1 := jointDerivRDet_linear_sum (ι := Fin 1) M C T (fun _ => si) (fun _ => u_i) (fun _ => dSu_i)
      dSv_phys (discreteGradField S v_phys).1 (discreteGradField S v_phys).2 ω.1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1
    rw [← hu_fun, ← hdu_fun] at h1
    rw [← h1]; unfold jointDerivRDet
    rw [mul_left_comm si, mul_left_comm (si * sj)]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hbil : pinnedCellFieldHessianBilin M (restrictSubcell C ω.1 c)
        (fun q => (discreteGradField S u_i).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField S u_i).2 (subcellShiftSite R c q))
        (fun q => (discreteGradField S v_phys).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField S v_phys).2 (subcellShiftSite R c q)) =
      sj * pinnedCellFieldHessianBilin M (restrictSubcell C ω.1 c)
        (fun q => (discreteGradField S u_i).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField S u_i).2 (subcellShiftSite R c q))
        (fun q => (discreteGradField S v_j).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField S v_j).2 (subcellShiftSite R c q)) := by
      have hsym : ∀ A₁ A₂ B₁ B₂, pinnedCellFieldHessianBilin M (restrictSubcell C ω.1 c) A₁ A₂ B₁ B₂ =
          pinnedCellFieldHessianBilin M (restrictSubcell C ω.1 c) B₁ B₂ A₁ A₂ := fun A₁ A₂ B₁ B₂ => by
        simp_rw [pinnedCellFieldHessianBilin_eq_split]
        have hK : pinnedCellFieldContactBilin M (restrictSubcell C ω.1 c) A₁ A₂ B₁ B₂ =
            pinnedCellFieldContactBilin M (restrictSubcell C ω.1 c) B₁ B₂ A₁ A₂ := funext fun ω' => by
          unfold pinnedCellFieldContactBilin; congr 1; congr 1
          · exact Finset.sum_congr rfl fun e _ => by rw [add_comm (A₁ e * B₁ e)]
          · exact Finset.sum_congr rfl fun e _ => by rw [add_comm (A₂ e * B₂ e)]
        have hm : (fun ω' => pinnedCellCurrentOfField M (restrictSubcell C ω.1 c) A₁ A₂ ω' *
            pinnedCellCurrentOfField M (restrictSubcell C ω.1 c) B₁ B₂ ω') =
          fun ω' => pinnedCellCurrentOfField M (restrictSubcell C ω.1 c) B₁ B₂ ω' *
            pinnedCellCurrentOfField M (restrictSubcell C ω.1 c) A₁ A₂ ω' := funext fun _ => mul_comm _ _
        rw [hK, hm]; ring
      rw [hsym, hv1, hv2]
      have hL := pinnedCellFieldHessianBilin_sum_left (ι := Fin 1) M (restrictSubcell C ω.1 c) (fun _ => sj)
        (fun _ q => (discreteGradField S v_j).1 (subcellShiftSite R c q))
        (fun _ q => (discreteGradField S v_j).2 (subcellShiftSite R c q))
        (fun q => (discreteGradField S u_i).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField S u_i).2 (subcellShiftSite R c q))
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hL
      rw [← hL, hsym]
    have hdot : dotProduct ((dSv_phys c) ∘ finProdFinEquiv.symm)
        ((cellHessianMat M (restrictSubcell C ω.1 c) T).mulVec ((dSu_i c) ∘ finProdFinEquiv.symm)) =
      sj * dotProduct ((F_anc c) ∘ finProdFinEquiv.symm)
        ((cellHessianMat M (restrictSubcell C ω.1 c) T).mulVec ((dSu_i c) ∘ finProdFinEquiv.symm)) := by
      unfold dotProduct; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
        simp only [Function.comp_apply, hdSv_scale]; ring
    rw [hbil, hdot]; ring
  have hRnoise_sc :
      jointDerivRNoise M (h := h) C T u_phys hu_phys (fun c => u_phys (subcellShiftSite R c (0, 0))) dSv_phys BuF_phys ω =
      (si * sj) * jointDerivRNoise M (h := h) C T u_i hu_i (fun c => u_i (subcellShiftSite R c (0, 0))) F_anc BuF_anc ω := by
    have hsub_flow : ∀ t : ℝ, ringRotFlow M u_phys hu_phys t ω.1 = ringRotFlow M u_i hu_i (si * t) ω.1 := fun t => by
      funext x; apply M.ρ_faithful; simp only [ringRotFlow, M.ρ.map_mul, rho_expGroupElem]
      rw [hu_scale, smul_smul, ← Complex.ofReal_mul, mul_comm si t]
    have hsub_deriv : ∀ c a b,
        subcellSqrtDeriv M C h T u_phys hu_phys ω.1 c a b = si * subcellSqrtDeriv M C h T u_i hu_i ω.1 c a b := fun c a b => by
      unfold subcellSqrtDeriv; simp only [Matrix.of_apply]; unfold ringDeriv
      have hsm := ringSmooth_subcellSqrtMat M hM hβ hh0 hR C T hskew horth hexp hsup c a b
      have hd := ringSmooth_hasDerivAt_ringRot M u_i hu_i hsm ω.1 0
      have hcomp : HasDerivAt (fun t : ℝ => subcellSqrtMat M C h T (ringRotFlow M u_i hu_i (si * t) ω.1) c a b)
          (ringDeriv M u_i hu_i (fun ω' => subcellSqrtMat M C h T ω' c a b) ω.1 * si) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => si * t) si 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul si
        have hd0 : HasDerivAt (fun s : ℝ => subcellSqrtMat M C h T (ringRotFlow M u_i hu_i s ω.1) c a b)
            (ringDeriv M u_i hu_i (fun ω' => subcellSqrtMat M C h T ω' c a b) ω.1) (si * 0) := by
          simpa [mul_zero, ringRotFlow_zero] using hd
        exact hd0.comp (0 : ℝ) hlin
      have hfun : (fun t : ℝ => subcellSqrtMat M C h T (ringRotFlow M u_phys hu_phys t ω.1) c a b) =
          fun t => subcellSqrtMat M C h T (ringRotFlow M u_i hu_i (si * t) ω.1) c a b := funext fun t => by rw [hsub_flow]
      unfold ringDeriv at hcomp; rw [hfun, hcomp.deriv]; ring
    have had_sc : ∀ (c : Fin L × Fin L) (a b : Fin (2 * M.dim)), adMatrix M T (u_phys (subcellShiftSite R c (0, 0))) a b =
        si * adMatrix M T (u_i (subcellShiftSite R c (0, 0))) a b := fun c a b => by
      unfold adMatrix; simp only [Matrix.of_apply]; rw [hu_scale]
      unfold matAd frobInner
      by_cases hab : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · simp only [hab, ↓reduceIte]
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      · simp only [hab, ↓reduceIte]; ring
    unfold jointDerivRNoise
    rw [mul_left_comm (si * sj)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [BuF_phys, BuF_anc]
    rw [adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero, adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero]
    simp only [zero_dotProduct, add_zero]
    have hD_mat : subcellSqrtDeriv M C h T u_phys hu_phys ω.1 c =
        si • subcellSqrtDeriv M C h T u_i hu_i ω.1 c := Matrix.ext fun a b => hsub_deriv c a b
    have hA_mat : adMatrix M T (u_phys (subcellShiftSite R c (0, 0))) =
        si • adMatrix M T (u_i (subcellShiftSite R c (0, 0))) := Matrix.ext fun a b => had_sc c a b
    have hfc_vec : (dSv_phys c ∘ finProdFinEquiv.symm) = sj • (F_anc c ∘ finProdFinEquiv.symm) :=
      funext fun a => hdSv_scale c (finProdFinEquiv.symm a)
    have hE_mat : subcellSqrtDeriv M C h T u_phys hu_phys ω.1 c -
        (adMatrix M T (u_phys (subcellShiftSite R c (0, 0))) * subcellSqrtMat M C h T ω.1 c -
         subcellSqrtMat M C h T ω.1 c * adMatrix M T (u_phys (subcellShiftSite R c (0, 0)))) =
        si • (subcellSqrtDeriv M C h T u_i hu_i ω.1 c -
          (adMatrix M T (u_i (subcellShiftSite R c (0, 0))) * subcellSqrtMat M C h T ω.1 c -
           subcellSqrtMat M C h T ω.1 c * adMatrix M T (u_i (subcellShiftSite R c (0, 0))))) := by
      rw [hD_mat, hA_mat, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_sub]
    rw [hE_mat, hfc_vec, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hcur_sc, hRdet_sc, hRnoise_sc]; ring

private lemma integral_add3_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g k : α → ℝ}
    (hf : Integrable (fun ω => f ω ^ 2) μ)
    (hg : Integrable (fun ω => g ω ^ 2) μ)
    (hk : Integrable (fun ω => k ω ^ 2) μ)
    (hsum : Integrable (fun ω => (f ω + g ω + k ω) ^ 2) μ) :
    (∫ ω, (f ω + g ω + k ω) ^ 2 ∂μ) ≤
      3 * (∫ ω, f ω ^ 2 ∂μ) + 3 * (∫ ω, g ω ^ 2 ∂μ) + 3 * (∫ ω, k ω ^ 2 ∂μ) := by
  calc _ ≤ ∫ ω, (3 * f ω ^ 2 + 3 * g ω ^ 2 + 3 * k ω ^ 2) ∂μ :=
        integral_mono hsum (((hf.const_mul 3).add (hg.const_mul 3)).add (hk.const_mul 3)) fun ω => by
          nlinarith only [sq_nonneg (f ω - g ω), sq_nonneg (f ω - k ω), sq_nonneg (g ω - k ω)]
    _ = _ := by
        have ha1 := integral_add ((hf.const_mul 3).add (hg.const_mul 3)) (hk.const_mul 3)
        have ha2 := integral_add (hf.const_mul 3) (hg.const_mul 3)
        simp only [Pi.add_apply] at ha1 ha2
        rw [ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul]

/-- Bounds ANY one of the 4 ordered blocks `(isG_i, isG_j)` (`ff, gg, gf, fg`) with its exact
reciprocal weight (`(p q)⁻¹`, `p q`, `p / q`, `q / p`) by combining:
- `3 * J²` from `bracketpair_L2_sum_le_of_liu_6_5`,
- `3 * R_det²` from `(p q)⁻¹ ≤ q⁻²` + `eq_res2_RDet_column_le`,
- `3 * R_noise²` from `(p q)⁻¹ ≤ q⁻²` + `eq_res2_RNoise_column_le`! -/
private lemma phys_B_block_L2_le_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh1 : 1 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (_hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_W C_2 C_8 : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hC_W : 0 < C_W) (_hC_2 : 0 < C_2) (_hC_8 : 0 < C_8)
    (isG_i isG_j : Bool)
    (hBP_inst :
      let S : ℕ := R * L
      let col_i : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun i => if isG_i then physModeGColor M T A₁ A₂ i else T i.1
      let col_j : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun j => if isG_j then physModeGColor M T A₁ A₂ j else T j.1
      let C_i : ℝ := if isG_i then 2 else 1
      let C_j : ℝ := if isG_j then 2 else 1
      let uCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun i x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i i
      let vCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun j x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j j
      let u_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun i x => uCont i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
      let v_j : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun j x => vCont j ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
      let F_anc : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
        fun j => centeredHalfStepCornerCoords M S L T (vCont j)
      let BuF_anc : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
        fun i j c => cornerBracketCoords M T (F_anc j c) (u_i i (subcellShiftSite R c (0, 0)))
      let S_ord := (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
        (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1)
      let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
      (∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (orderedModeFreq p.1 * jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).1
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).2
          (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      10 ^ 11 * (M.dim : ℝ) ^ 2 * C_i ^ 2 * C_j ^ 2 *
        (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ)) +
         ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
           (Real.pi * (m : ℝ)) ^ 2 * (K_cut / (L : ℝ)) ^ 2 +
         (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) / (L : ℝ)) ^ 4))
    (hColDet_inst : ∀ (j : OrderedModeIdx M M_cut K_cut) (ω_ring : {x // x ∈ ringSites R L} → M.G),
      let S : ℕ := R * L
      let col_i : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun i => if isG_i then physModeGColor M T A₁ A₂ i else T i.1
      let col_j : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := if isG_j then physModeGColor M T A₁ A₂ j else T j.1
      let C_i : ℝ := if isG_i then 2 else 1
      let C_j : ℝ := if isG_j then 2 else 1
      let uCont_i : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun i x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i i
      let u_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun i x => uCont_i i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
      let dSu_i : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
        fun i => centeredHalfStepCornerCoords M S L T (uCont_i i)
      let vCont_j : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j
      let v_j : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun x => vCont_j ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
      let F_anc := centeredHalfStepCornerCoords M S L T vCont_j
      ∑ i : OrderedModeIdx M M_cut K_cut,
        (jointDerivRDet M C T (u_i i) (dSu_i i) F_anc
          (discreteGradField S v_j).1 (discreteGradField S v_j).2 ω_ring) ^ 2 ≤
      ((β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
        (8000000 * C_i * C_j * Real.sqrt (M.dim : ℝ) * ((K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)))) ^ 2)
    (hColNoise_inst : ∀ (j : OrderedModeIdx M M_cut K_cut),
      let S : ℕ := R * L
      let col_i : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun i => if isG_i then physModeGColor M T A₁ A₂ i else T i.1
      let col_j : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := if isG_j then physModeGColor M T A₁ A₂ j else T j.1
      let C_i : ℝ := if isG_i then 2 else 1
      let C_j : ℝ := if isG_j then 2 else 1
      let uCont_i : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun i x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i i
      let u_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun i x => uCont_i i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
      let hu_i : ∀ i x, IsInLieAlg M (u_i i x) := fun i _ =>
        isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (by
          dsimp only [col_i]; split_ifs
          · exact matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
              (Submodule.subset_span ⟨i.1, rfl⟩)
          · exact Submodule.subset_span ⟨i.1, rfl⟩))
      let u_anc_i := fun i c => u_i i (subcellShiftSite R c (0, 0))
      let vCont_j : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j
      let F_anc := centeredHalfStepCornerCoords M S L T vCont_j
      let BuF_anc_i := fun i c => cornerBracketCoords M T (F_anc c) (u_anc_i i c)
      let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
      let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
      let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
      ∑ i : OrderedModeIdx M M_cut K_cut,
        (∫ p, (jointDerivRNoise M (h := h) C T (u_i i) (hu_i i) (u_anc_i i) F_anc (BuF_anc_i i) p) ^ 2
          ∂(jointCellMeasure M C)) ≤
      20000000000 * (M.dim : ℝ) * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2) :
    let S : ℕ := R * L
    let u_phys : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i => if isG_i then physModeG M T A₁ A₂ S m i else physModeF M T S m i
    let v_phys : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun j => if isG_j then physModeG M T A₁ A₂ S m j else physModeF M T S m j
    let dSu_phys : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun i => if isG_i then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
               else centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSv_phys : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun j => if isG_j then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
               else centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
    let hu_phys : ∀ i x, IsInLieAlg M (u_phys i x) := fun i _ =>
      isInLieAlg_of_mem_span_29 M T hskew horth hexp (by
        dsimp only [u_phys]; split_ifs
        · exact Submodule.smul_mem _ _ (matAd_mem_span_of_closed T hclosed
            (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂)) (Submodule.subset_span ⟨i.1, rfl⟩))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
    let BuF_phys := fun i j c => cornerBracketCoords M T (dSv_phys j c) (u_phys i (subcellShiftSite R c (0, 0)))
    let E_blk : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
        (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun i j p =>
      jointCurrentOfField M C h T
        (endpointAvgBracketField (u_phys i) (discreteGradField S (v_phys j)).1 (discreteGradField S (v_phys j)).2).1
        (endpointAvgBracketField (u_phys i) (discreteGradField S (v_phys j)).1 (discreteGradField S (v_phys j)).2).2
        (BuF_phys i j) p +
      jointDerivRDet M C T (u_phys i) (dSu_phys i) (dSv_phys j)
        (discreteGradField S (v_phys j)).1 (discreteGradField S (v_phys j)).2 p.1 +
      jointDerivRNoise M (h := h) C T (u_phys i) (hu_phys i) (fun c => u_phys i (subcellShiftSite R c (0, 0)))
        (dSv_phys j) (BuF_phys i j) p
    let w_blk : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
      if isG_i then (if isG_j then orderedModeFreq i * orderedModeFreq j else orderedModeFreq i / orderedModeFreq j)
      else (if isG_j then orderedModeFreq j / orderedModeFreq i else (orderedModeFreq i * orderedModeFreq j)⁻¹)
    let S_ord := (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
      (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1)
    let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    (∑ p ∈ S_ord, w_blk p.1 p.2 * ∫ ω, (E_blk p.1 p.2 ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      48 * 10 ^ 11 * (M.dim : ℝ) ^ 2 *
        (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ)) +
         ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
           (Real.pi * (m : ℝ)) ^ 2 * (K_cut / (L : ℝ)) ^ 2 +
         (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) / (L : ℝ)) ^ 4) +
      4 * 10 ^ 15 * (M.dim : ℝ) ^ 2 * H_sc ^ 2 * α ^ 2 * annulus2PiT M_cut K_cut +
      10 ^ 12 * (M.dim : ℝ) ^ 2 * E_sc ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 * annulus2PiT M_cut K_cut := by
  intro S u_phys v_phys dSu_phys dSv_phys hu_phys BuF_phys E_blk w_blk S_ord M_sc H_sc E_sc α
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hh0 : 0 ≤ h := by linarith
  -- Normalized objects `(u_i, v_j, dSu_i, F_anc, BuF_anc)` so `u_phys i = s_i • u_i i`, `v_phys j = s_j • v_j j`!
  let col_i : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i => if isG_i then physModeGColor M T A₁ A₂ i else T i.1
  let col_j : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun j => if isG_j then physModeGColor M T A₁ A₂ j else T j.1
  let C_i : ℝ := if isG_i then 2 else 1
  let C_j : ℝ := if isG_j then 2 else 1
  let uCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i i
  let vCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun j x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j j
  let u_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i x => uCont i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
  let v_j : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun j x => vCont j ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
  let dSu_i := fun i => centeredHalfStepCornerCoords M S L T (uCont i)
  let F_anc := fun j => centeredHalfStepCornerCoords M S L T (vCont j)
  let BuF_anc := fun i j c => cornerBracketCoords M T (F_anc j c) (u_i i (subcellShiftSite R c (0, 0)))
  let hu_i : ∀ i x, IsInLieAlg M (u_i i x) := fun i _ =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (by
      dsimp only [col_i]; split_ifs
      · exact matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
          (Submodule.subset_span ⟨i.1, rfl⟩)
      · exact Submodule.subset_span ⟨i.1, rfl⟩))
  let si : OrderedModeIdx M M_cut K_cut → ℝ := fun i => if isG_i then (orderedModeFreq i)⁻¹ else 1
  let sj : OrderedModeIdx M M_cut K_cut → ℝ := fun j => if isG_j then (orderedModeFreq j)⁻¹ else 1
  have hE_scale : ∀ i j ω,
      E_blk i j ω = (si i * sj j) *
        (jointCurrentOfField M C h T
            (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
            (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2
            (BuF_anc i j) ω +
         jointDerivRDet M C T (u_i i) (dSu_i i) (F_anc j)
            (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2 ω.1 +
         jointDerivRNoise M (h := h) C T (u_i i) (hu_i i) (fun c => u_i i (subcellShiftSite R c (0, 0)))
            (F_anc j) (BuF_anc i j) ω) := fun i j ω =>
    phys_E_blk_scale_29 M hM hβ hh0 hR hL C T hskew horth hexp hclosed hsup A₁ A₂ hA₁ hA₂ isG_i isG_j i j ω
  -- Weight simplification: `w_blk p.1 p.2 * (si p.1 * sj p.2)^2 = (p * q)⁻¹`!
  have hw_simp : ∀ p ∈ S_ord, w_blk p.1 p.2 * (si p.1 * sj p.2) ^ 2 = (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ := fun p _ => by
    have hp_pos : 0 < orderedModeFreq p.1 := lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le p.1.2.2.2).1)
    have hq_pos : 0 < orderedModeFreq p.2 := lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le p.2.2.2.2).1)
    dsimp only [w_blk, si, sj]; cases isG_i <;> cases isG_j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      field_simp [hp_pos.ne', hq_pos.ne']
  -- Split `(J + R_det + R_noise)² ≤ 3 J² + 3 R_det² + 3 R_noise²`!
  have h3_int : ∀ i j : OrderedModeIdx M M_cut K_cut,
      (∫ ω, (jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2
          (BuF_anc i j) ω +
        jointDerivRDet M C T (u_i i) (dSu_i i) (F_anc j)
          (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2 ω.1 +
        jointDerivRNoise M (h := h) C T (u_i i) (hu_i i) (fun c => u_i i (subcellShiftSite R c (0, 0)))
          (F_anc j) (BuF_anc i j) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      3 * (∫ ω, (jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2
          (BuF_anc i j) ω) ^ 2 ∂(jointCellMeasure M C)) +
      3 * (∫ ω, (jointDerivRDet M C T (u_i i) (dSu_i i) (F_anc j)
          (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2 ω.1) ^ 2 ∂(jointCellMeasure M C)) +
      3 * (∫ ω, (jointDerivRNoise M (h := h) C T (u_i i) (hu_i i) (fun c => u_i i (subcellShiftSite R c (0, 0)))
          (F_anc j) (BuF_anc i j) ω) ^ 2 ∂(jointCellMeasure M C)) := fun i j => by
    have hu_bdry : ∀ x ∈ cellBoundary S, u_i i x = 0 := fun x hx => by
      dsimp only [u_i, uCont]; unfold normPhysModeScalar; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
    have hsmJ := jointSmoothPoly_jointCurrentOfField M hM hβ hh0 hR C T hskew horth hexp hsup
      (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
      (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2 (BuF_anc i j)
    have hsmD := jointSmoothPoly_jointDerivRDet_29 M hM hβ hh0 hR hL C T hskew horth hexp hsup
      (u_i i) (hu_i i) hu_bdry (fun c => u_i i (subcellShiftSite R c (0, 0))) (fun c => (hu_i i _).1)
      (dSu_i i) (F_anc j) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2
    have hsmN := jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh0 hR C T hskew horth hexp hsup
      (u_i i) (hu_i i) (fun c => u_i i (subcellShiftSite R c (0, 0))) (F_anc j) (BuF_anc i j)
    have hI_sum : Integrable (fun ω => (jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2
          (BuF_anc i j) ω +
        jointDerivRDet M C T (u_i i) (dSu_i i) (F_anc j)
          (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2 ω.1 +
        jointDerivRNoise M (h := h) C T (u_i i) (hu_i i) (fun c => u_i i (subcellShiftSite R c (0, 0)))
          (F_anc j) (BuF_anc i j) ω) ^ 2) (jointCellMeasure M C) := by
      have h := jointSmoothPoly_add M R L (jointSmoothPoly_add M R L hsmJ hsmD) hsmN
      have hsq := jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_mul M R L h h)
      simpa only [← sq] using hsq
    have hIJ : Integrable (fun ω => (jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).1
          (endpointAvgBracketField (u_i i) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2).2
          (BuF_anc i j) ω) ^ 2) (jointCellMeasure M C) := by
      simpa only [← sq] using jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_mul M R L hsmJ hsmJ)
    have hID : Integrable (fun ω => (jointDerivRDet M C T (u_i i) (dSu_i i) (F_anc j)
          (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2 ω.1) ^ 2) (jointCellMeasure M C) := by
      simpa only [← sq] using jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_mul M R L hsmD hsmD)
    have hIN : Integrable (fun ω => (jointDerivRNoise M (h := h) C T (u_i i) (hu_i i)
          (fun c => u_i i (subcellShiftSite R c (0, 0))) (F_anc j) (BuF_anc i j) ω) ^ 2) (jointCellMeasure M C) := by
      simpa only [← sq] using jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_mul M R L hsmN hsmN)
    exact integral_add3_sq_le (jointCellMeasure M C) hIJ hID hIN hI_sum
  -- Rewrite LHS as `∑_{p ∈ S_ord} (p.1 * p.2)⁻¹ * ∫ (J + R_det + R_noise)²`!
  have hLHS_rew : (∑ p ∈ S_ord, w_blk p.1 p.2 * ∫ ω, (E_blk p.1 p.2 ω) ^ 2 ∂(jointCellMeasure M C)) =
      ∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T
            (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).1
            (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).2
            (BuF_anc p.1 p.2) ω +
          jointDerivRDet M C T (u_i p.1) (dSu_i p.1) (F_anc p.2)
            (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2 ω.1 +
          jointDerivRNoise M (h := h) C T (u_i p.1) (hu_i p.1) (fun c => u_i p.1 (subcellShiftSite R c (0, 0)))
            (F_anc p.2) (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := hE_scale p.1 p.2
    simp_rw [h1, mul_pow, integral_const_mul]
    rw [← mul_pow, ← mul_assoc, hw_simp p hp]
  rw [hLHS_rew]
  -- Split into 3 sums!
  have hsplit3 :
      (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T
            (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).1
            (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).2
            (BuF_anc p.1 p.2) ω +
          jointDerivRDet M C T (u_i p.1) (dSu_i p.1) (F_anc p.2)
            (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2 ω.1 +
          jointDerivRNoise M (h := h) C T (u_i p.1) (hu_i p.1) (fun c => u_i p.1 (subcellShiftSite R c (0, 0)))
            (F_anc p.2) (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      3 * (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).1
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).2
          (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) +
      3 * (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointDerivRDet M C T (u_i p.1) (dSu_i p.1) (F_anc p.2)
          (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2 ω.1) ^ 2 ∂(jointCellMeasure M C)) +
      3 * (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointDerivRNoise M (h := h) C T (u_i p.1) (hu_i p.1) (fun c => u_i p.1 (subcellShiftSite R c (0, 0)))
          (F_anc p.2) (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) := by
    have hpt := Finset.sum_le_sum fun p (_ : p ∈ S_ord) =>
      mul_le_mul_of_nonneg_left (h3_int p.1 p.2) (by
        show 0 ≤ (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹
        unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity)
    refine hpt.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ (3 : ℝ), ← Finset.mul_sum]
  have hCij_le : C_i ^ 2 * C_j ^ 2 ≤ 16 := by dsimp only [C_i, C_j]; cases isG_i <;> cases isG_j <;> norm_num
  -- Sum 1 (`J²`): via `hBP_inst`!
  have hSum1 : (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
      ∫ ω, (jointCurrentOfField M C h T
        (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).1
        (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).2
        (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      16 * 10 ^ 11 * (M.dim : ℝ) ^ 2 *
        (C_W * (h + 1) * (h + 2 + Real.log (L : ℝ)) +
         ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
           (Real.pi * (m : ℝ)) ^ 2 * (K_cut / (L : ℝ)) ^ 2 +
         (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) / (L : ℝ)) ^ 4) := by
    have heq : (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).1
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).2
          (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) =
      ∑ p ∈ S_ord, (orderedModeFreq p.1 ^ 3 * orderedModeFreq p.2)⁻¹ *
        ∫ ω, (orderedModeFreq p.1 * jointCurrentOfField M C h T
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).1
          (endpointAvgBracketField (u_i p.1) (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2).2
          (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp_pos : 0 < orderedModeFreq p.1 := lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le p.1.2.2.2).1)
      have hq_pos : 0 < orderedModeFreq p.2 := lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le p.2.2.2.2).1)
      simp_rw [mul_pow, integral_const_mul, ← mul_assoc]; congr 1; field_simp [hp_pos.ne', hq_pos.ne']
    rw [heq]
    refine hBP_inst.trans ?_
    have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
    have hH_nn : 0 ≤ H_sc := by positivity
    have hbr_nn : 0 ≤ C_W * (h + 1) * (h + 2 + Real.log (L : ℝ)) +
        ((8 * β * Real.sqrt (M.repDim : ℝ)) ^ 2 + (h + 1 + β + 8 * β ^ 2 * (M.repDim : ℝ))) *
          (Real.pi * (m : ℝ)) ^ 2 * (K_cut / (L : ℝ)) ^ 2 +
        (h + 1 + 2 * (M.dim : ℝ) * H_sc) * ((K_cut + 1) / (L : ℝ)) ^ 4 := by positivity
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCij_le (by positivity : 0 ≤ 10 ^ 11 * (M.dim : ℝ) ^ 2)) hbr_nn
    linarith only [h1]
  -- Helper: on `S_ord`, `(p.1 * p.2)⁻¹ ≤ (p.2 ^ 2)⁻¹`, so sum `i` FIRST then `q⁻²` over `j`!
  have hord_col : ∀ (g : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ) (Bcol : ℝ),
      (∀ i j, 0 ≤ g i j) → (∀ j, (∑ i, g i j) ≤ Bcol) →
      (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ * g p.1 p.2) ≤
        (M.dim : ℝ) * Bcol * annulus2PiT M_cut K_cut := fun g Bcol hgnn hcol => by
    calc ∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ * g p.1 p.2
        ≤ ∑ p ∈ S_ord, ((orderedModeFreq p.2) ^ 2)⁻¹ * g p.1 p.2 := Finset.sum_le_sum fun p hp => by
          have hle : orderedModeFreq p.2 ≤ orderedModeFreq p.1 := (Finset.mem_filter.mp hp).2
          have hq_pos : 0 < orderedModeFreq p.2 := lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le p.2.2.2.2).1)
          have hinv : (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ ≤ ((orderedModeFreq p.2) ^ 2)⁻¹ :=
            inv_anti₀ (sq_pos_of_pos hq_pos) (by nlinarith only [hle, hq_pos])
          exact mul_le_mul_of_nonneg_right hinv (hgnn p.1 p.2)
      _ ≤ ∑ p : OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut, ((orderedModeFreq p.2) ^ 2)⁻¹ * g p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
            mul_nonneg (by unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity) (hgnn p.1 p.2)
      _ = ∑ j : OrderedModeIdx M M_cut K_cut, ((orderedModeFreq j) ^ 2)⁻¹ * ∑ i : OrderedModeIdx M M_cut K_cut, g i j := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j : OrderedModeIdx M M_cut K_cut, ((orderedModeFreq j) ^ 2)⁻¹ * Bcol :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j)
            (by unfold orderedModeFreq freq2PiNorm freq2PiNormSq freqNormSq; positivity)
      _ = (∑ j : OrderedModeIdx M M_cut K_cut, ((orderedModeFreq j) ^ 2)⁻¹) * Bcol := (Finset.sum_mul _ _ _).symm
      _ = (M.dim : ℝ) * Bcol * annulus2PiT M_cut K_cut := by rw [sum_orderedModeFreq_inv_sq_eq_29]; ring
  -- Sum 2 (`R_det²`): via `hord_col` + `hColDet_inst`!
  have hSum2 : (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
      ∫ ω, (jointDerivRDet M C T (u_i p.1) (dSu_i p.1) (F_anc p.2)
        (discreteGradField S (v_j p.2)).1 (discreteGradField S (v_j p.2)).2 ω.1) ^ 2 ∂(jointCellMeasure M C)) ≤
      12 * 10 ^ 14 * (M.dim : ℝ) ^ 2 * H_sc ^ 2 * α ^ 2 * annulus2PiT M_cut K_cut := by
    have hcol : ∀ j : OrderedModeIdx M M_cut K_cut,
        (∑ i : OrderedModeIdx M M_cut K_cut, ∫ ω, (jointDerivRDet M C T (u_i i) (dSu_i i) (F_anc j)
          (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2 ω.1) ^ 2 ∂(jointCellMeasure M C)) ≤
        12 * 10 ^ 14 * (M.dim : ℝ) * H_sc ^ 2 * α ^ 2 := fun j => by
      have hI : ∀ i ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut)),
          Integrable (fun ω => (jointDerivRDet M C T (u_i i) (dSu_i i) (F_anc j)
            (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2 ω.1) ^ 2) (jointCellMeasure M C) := fun i _ => by
        have hu_bdry : ∀ x ∈ cellBoundary S, u_i i x = 0 := fun x hx => by
          dsimp only [u_i, uCont]; unfold normPhysModeScalar; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
        have hsm := jointSmoothPoly_jointDerivRDet_29 M hM hβ hh0 hR hL C T hskew horth hexp hsup
          (u_i i) (hu_i i) hu_bdry (fun c => u_i i (subcellShiftSite R c (0, 0))) (fun c => (hu_i i _).1)
          (dSu_i i) (F_anc j) (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2
        exact jointSmoothPoly_integrable M hR hL C (by simpa [sq] using jointSmoothPoly_mul M R L hsm hsm)
      rw [← integral_finsetSum Finset.univ hI]
      have hpt : ∀ ω : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ),
          (∑ i : OrderedModeIdx M M_cut K_cut, (jointDerivRDet M C T (u_i i) (dSu_i i) (F_anc j)
            (discreteGradField S (v_j j)).1 (discreteGradField S (v_j j)).2 ω.1) ^ 2) ≤
          12 * 10 ^ 14 * (M.dim : ℝ) * H_sc ^ 2 * α ^ 2 := fun ω => by
        refine (hColDet_inst j ω.1).trans ?_
        have hrew : (H_sc * (8000000 * C_i * C_j * Real.sqrt (M.dim : ℝ) * α)) ^ 2 =
            64 * 10 ^ 12 * (C_i ^ 2 * C_j ^ 2) * ((M.dim : ℝ) * H_sc ^ 2 * α ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M.dim)]; ring
        change (H_sc * (8000000 * C_i * C_j * Real.sqrt (M.dim : ℝ) * α)) ^ 2 ≤ _
        rw [hrew]
        have hnn : 0 ≤ (M.dim : ℝ) * H_sc ^ 2 * α ^ 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCij_le (by norm_num : (0 : ℝ) ≤ 64 * 10 ^ 12)) hnn
        linarith only [h1, hnn]
      calc _ ≤ ∫ _ω, (12 * 10 ^ 14 * (M.dim : ℝ) * H_sc ^ 2 * α ^ 2) ∂(jointCellMeasure M C) :=
            integral_mono (integrable_finsetSum Finset.univ hI) (integrable_const _) hpt
        _ = _ := by rw [integral_const, probReal_univ, one_smul]
    exact (hord_col _ _ (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hcol).trans_eq (by ring)
  -- Sum 3 (`R_noise²`): via `hord_col` + `hColNoise_inst`!
  have hSum3 : (∑ p ∈ S_ord, (orderedModeFreq p.1 * orderedModeFreq p.2)⁻¹ *
      ∫ ω, (jointDerivRNoise M (h := h) C T (u_i p.1) (hu_i p.1) (fun c => u_i p.1 (subcellShiftSite R c (0, 0)))
        (F_anc p.2) (BuF_anc p.1 p.2) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
      32 * 10 ^ 10 * (M.dim : ℝ) ^ 2 * E_sc ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 * annulus2PiT M_cut K_cut := by
    have hcol : ∀ j : OrderedModeIdx M M_cut K_cut,
        (∑ i : OrderedModeIdx M M_cut K_cut, ∫ ω, (jointDerivRNoise M (h := h) C T (u_i i) (hu_i i)
          (fun c => u_i i (subcellShiftSite R c (0, 0))) (F_anc j) (BuF_anc i j) ω) ^ 2 ∂(jointCellMeasure M C)) ≤
        32 * 10 ^ 10 * (M.dim : ℝ) * E_sc ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 := fun j => by
      refine (hColNoise_inst j).trans ?_
      have hnn : 0 ≤ (M.dim : ℝ) * E_sc ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 := by positivity
      have hrew : 20000000000 * (M.dim : ℝ) * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 =
          20000000000 * (C_i ^ 2 * C_j ^ 2) * ((M.dim : ℝ) * E_sc ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2) := by ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCij_le (by norm_num : (0 : ℝ) ≤ 20000000000)) hnn
      linarith only [h1]
    exact (hord_col _ _ (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hcol).trans_eq (by ring)
  have hT_nn : 0 ≤ annulus2PiT M_cut K_cut := Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  have hnn2 : 0 ≤ (M.dim : ℝ) ^ 2 * H_sc ^ 2 * α ^ 2 * annulus2PiT M_cut K_cut := by positivity
  have hnn3 : 0 ≤ (M.dim : ℝ) ^ 2 * E_sc ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 * annulus2PiT M_cut K_cut := by positivity
  have hcomb := hsplit3.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSum1 (by norm_num))
    (mul_le_mul_of_nonneg_left hSum2 (by norm_num))) (mul_le_mul_of_nonneg_left hSum3 (by norm_num)))
  linarith only [hcomb, hnn2, hnn3]

/-! ### 3. Modular Algebraic Envelope Helpers & Full `ConcreteJointCellDerivBounds` -/

private lemma assembly_covclaim_alg_29
    {cG dim : ℝ} (hcG : 0 < cG) (hdim : 0 ≤ dim)
    {b : ℕ} {B v m L S K_cut T_ann α H_c M_c3 E_c Cop_c K_H K_M K_E K_op K_cov : ℝ}
    (hB16 : 16 ≤ B) (hv_le : v ≤ 2 * B) (hm_nn : 0 ≤ m) (hm_le : m ≤ 2 * B ^ 4)
    (hL_pos : 0 < L) (hS_ge_L : L ≤ S) (hT_nn : 0 ≤ T_ann) (hT_le : T_ann ≤ B)
    (hKL_B : K_cut / L = (B ^ (4 * b))⁻¹) (hα_nn : 0 ≤ α) (hα_B : α ≤ 2 * (B ^ (4 * b))⁻¹)
    (hBpow40 : B ^ 40 * (B ^ (4 * b))⁻¹ ≤ (B ^ 2)⁻¹)
    (hBpow10 : B ^ 10 * L⁻¹ ≤ (B ^ 2)⁻¹)
    (_hH_nn : 0 ≤ H_c) (_hM_nn : 0 ≤ M_c3) (_hE_nn : 0 ≤ E_c) (hCop_nn : 0 ≤ Cop_c)
    (hKH_nn : 0 ≤ K_H) (hKM_nn : 0 ≤ K_M) (hKE_nn : 0 ≤ K_E) (hKop_nn : 0 ≤ K_op)
    (hHc : H_c ≤ K_H * B ^ 4) (hMc : M_c3 ≤ K_M * (1 + K_M ^ 2) * B ^ 6)
    (hEc : E_c ≤ K_E * B ^ 6) (hCopc : Cop_c ≤ K_op * B ^ 2)
    (hKcov_def : K_cov = 16 * Real.pi * cG + 512 * Real.pi * dim + dim +
      2 * 10 ^ 9 * dim * (K_H + K_M * (1 + K_M ^ 2)) + 10 ^ 6 * dim * K_E * K_op + 1) :
    v * (8 * Real.pi * cG * m / L + 256 * Real.pi * dim * m / L + dim * K_cut ^ 2 / (3 * S ^ 2)) * T_ann +
      10 ^ 9 * dim * (H_c + M_c3) * α * T_ann +
      10 ^ 6 * dim * E_c * Cop_c * (K_cut / L) ≤ K_cov / B ^ 2 := by
  have hB1 : 1 ≤ B := by linarith only [hB16]
  have hBpos : 0 < B := by linarith only [hB1]
  have hS_pos : 0 < S := lt_of_lt_of_le hL_pos hS_ge_L
  have ht1 : v * (8 * Real.pi * cG * m / L + 256 * Real.pi * dim * m / L + dim * K_cut ^ 2 / (3 * S ^ 2)) * T_ann ≤
      (16 * Real.pi * cG + 512 * Real.pi * dim + dim) / B ^ 2 := by
    have hmL : v * (m / L) * T_ann ≤ 2 / B ^ 2 := by
      have hnum : v * m * T_ann ≤ 2 * B ^ 10 := by
        have ha := mul_le_mul (mul_le_mul hv_le hm_le hm_nn (by positivity)) hT_le hT_nn (by positivity)
        have hB4 : (4 : ℝ) ≤ B ^ 4 := by have h4 := pow_le_pow_left₀ (by norm_num) hB16 4; linarith only [h4]
        nlinarith only [ha, hB4, show (0 : ℝ) ≤ B ^ 6 by positivity]
      calc v * (m / L) * T_ann = (v * m * T_ann) * L⁻¹ := by ring
        _ ≤ (2 * B ^ 10) * L⁻¹ := mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = 2 * (B ^ 10 * L⁻¹) := by ring
        _ ≤ 2 * (B ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hBpow10 (by norm_num)
        _ = 2 / B ^ 2 := by rw [div_eq_mul_inv]
    have hKS : v * (K_cut ^ 2 / (3 * S ^ 2)) * T_ann ≤ 1 / B ^ 2 := by
      have hdiv : K_cut ^ 2 / (3 * S ^ 2) ≤ (K_cut / L) ^ 2 := by
        rw [div_pow]; refine div_le_div_of_nonneg_left (sq_nonneg K_cut) (by positivity) ?_
        have hs := pow_le_pow_left₀ hL_pos.le hS_ge_L 2; nlinarith only [hs, sq_nonneg L]
      rw [hKL_B] at hdiv
      have hB2_le : v * T_ann ≤ B ^ 40 := by
        have h1 := mul_le_mul hv_le hT_le hT_nn (by positivity)
        have h2 : 2 * B ^ 2 ≤ B ^ 40 := by
          have h38 : (2 : ℝ) ≤ B ^ 38 :=
            (show (2 : ℝ) ≤ B by linarith only [hB16]).trans (by simpa [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ 38))
          nlinarith only [h38, sq_nonneg B]
        linarith only [h1, h2]
      have hinv2 : ((B ^ (4 * b))⁻¹) ^ 2 ≤ (B ^ (4 * b))⁻¹ := by
        have h1 : (B ^ (4 * b))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
        nlinarith only [h1, inv_nonneg.mpr (pow_nonneg hBpos.le (4 * b))]
      calc v * (K_cut ^ 2 / (3 * S ^ 2)) * T_ann = (v * T_ann) * (K_cut ^ 2 / (3 * S ^ 2)) := by ring
        _ ≤ B ^ 40 * (B ^ (4 * b))⁻¹ := mul_le_mul hB2_le (hdiv.trans hinv2) (by positivity) (by positivity)
        _ ≤ (B ^ 2)⁻¹ := hBpow40
        _ = 1 / B ^ 2 := by rw [one_div]
    have hexp : v * (8 * Real.pi * cG * m / L + 256 * Real.pi * dim * m / L + dim * K_cut ^ 2 / (3 * S ^ 2)) * T_ann =
        (8 * Real.pi * cG + 256 * Real.pi * dim) * (v * (m / L) * T_ann) + dim * (v * (K_cut ^ 2 / (3 * S ^ 2)) * T_ann) := by ring
    rw [hexp]
    have h1 := mul_le_mul_of_nonneg_left hmL (by have := Real.pi_pos; positivity : 0 ≤ 8 * Real.pi * cG + 256 * Real.pi * dim)
    have h2 := mul_le_mul_of_nonneg_left hKS hdim
    linarith only [h1, h2, show (8 * Real.pi * cG + 256 * Real.pi * dim) * (2 / B ^ 2) + dim * (1 / B ^ 2) =
      (16 * Real.pi * cG + 512 * Real.pi * dim + dim) / B ^ 2 by ring]
  have ht2 : 10 ^ 9 * dim * (H_c + M_c3) * α * T_ann ≤ 2 * 10 ^ 9 * dim * (K_H + K_M * (1 + K_M ^ 2)) / B ^ 2 := by
    have hB46 : B ^ 4 ≤ B ^ 6 := pow_le_pow_right₀ hB1 (by omega)
    have hB740 : B ^ 7 ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by omega)
    have h1 : H_c + M_c3 ≤ (K_H + K_M * (1 + K_M ^ 2)) * B ^ 6 := by
      have hHc6 : H_c ≤ K_H * B ^ 6 := hHc.trans (mul_le_mul_of_nonneg_left hB46 hKH_nn)
      linarith only [hHc6, hMc]
    have h2 := mul_le_mul (mul_le_mul h1 hα_B (by positivity) (by positivity)) hT_le hT_nn (by positivity)
    have h3 : (K_H + K_M * (1 + K_M ^ 2)) * B ^ 6 * (2 * (B ^ (4 * b))⁻¹) * B ≤ 2 * (K_H + K_M * (1 + K_M ^ 2)) * (B ^ 2)⁻¹ := by
      calc _ = 2 * (K_H + K_M * (1 + K_M ^ 2)) * (B ^ 7 * (B ^ (4 * b))⁻¹) := by ring
        _ ≤ 2 * (K_H + K_M * (1 + K_M ^ 2)) * (B ^ 40 * (B ^ (4 * b))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB740 (by positivity)) (by positivity)
        _ ≤ 2 * (K_H + K_M * (1 + K_M ^ 2)) * (B ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hBpow40 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity : 0 ≤ 10 ^ 9 * dim)
    rw [div_eq_mul_inv]; linarith only [h4]
  have ht3 : 10 ^ 6 * dim * E_c * Cop_c * (K_cut / L) ≤ 10 ^ 6 * dim * K_E * K_op / B ^ 2 := by
    rw [hKL_B]
    have hB840 : B ^ 8 ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by omega)
    have h1 := mul_le_mul hEc hCopc hCop_nn (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (B ^ (4 * b))⁻¹)
    have h3 : K_E * B ^ 6 * (K_op * B ^ 2) * (B ^ (4 * b))⁻¹ ≤ K_E * K_op * (B ^ 2)⁻¹ := by
      calc _ = K_E * K_op * (B ^ 8 * (B ^ (4 * b))⁻¹) := by ring
        _ ≤ K_E * K_op * (B ^ 40 * (B ^ (4 * b))⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB840 (by positivity)) (by positivity)
        _ ≤ K_E * K_op * (B ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hBpow40 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity : 0 ≤ 10 ^ 6 * dim)
    rw [div_eq_mul_inv]; linarith only [h4]
  have hsum_K : (16 * Real.pi * cG + 512 * Real.pi * dim + dim) / B ^ 2 +
      2 * 10 ^ 9 * dim * (K_H + K_M * (1 + K_M ^ 2)) / B ^ 2 +
      10 ^ 6 * dim * K_E * K_op / B ^ 2 ≤ K_cov / B ^ 2 := by
    rw [hKcov_def, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only []) (sq_nonneg B)
  linarith only [ht1, ht2, ht3, hsum_K]

private lemma assembly_B_lin_mean_eq_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh0 : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hH : concretePinnedHessianSup M β R ≤ h)
    (u w0 : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu0 : ∀ x, IsInLieAlg M (u x)) (hu0_b : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (du dw : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) :
    let S : ℕ := R * L
    let BuF := fun c => cornerBracketCoords M T (dw c) (u (subcellShiftSite R c (0, 0)))
    (∫ p, (jointCurrentOfField M C h T
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).1
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).2
        BuF p +
      jointDerivRDet M C T u du dw (discreteGradField S w0).1 (discreteGradField S w0).2 p.1 +
      jointDerivRNoise M (h := h) C T u hu0 (fun c => u (subcellShiftSite R c (0, 0))) dw BuF p)
      ∂(jointCellMeasure M C)) =
    ringExpect M C (ringFieldCurrent M C
      (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).1
      (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).2) +
    ringExpect M C (jointDerivRDet M C T u du dw (discreteGradField S w0).1 (discreteGradField S w0).2) := by
  intro S BuF
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have hIJ := jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointCurrentOfField M hM hβ hh0 hR C T hskew horth hexp hH
    (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).1
    (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).2 BuF)
  have hID := jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh0 hR hL C T hskew horth hexp hH
    u hu0 hu0_b (fun c => u (subcellShiftSite R c (0, 0))) (fun c => (hu0 _).1) du dw
    (discreteGradField S w0).1 (discreteGradField S w0).2)
  have hIN := jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh0 hR C T hskew horth hexp hH
    u hu0 (fun c => u (subcellShiftSite R c (0, 0))) dw BuF)
  have ha1 := integral_add (hIJ.add hID) hIN
  have ha2 := integral_add hIJ hID
  have hz0 : ∫ p, jointDerivRNoise M (h := h) C T u hu0 (fun c => u (subcellShiftSite R c (0, 0))) dw BuF p ∂(jointCellMeasure M C) = 0 :=
    integral_jointDerivRNoise_eq_zero_29 M hM hβ hh0 hR hL C T hskew horth hexp hH _ _ _ _ _
  simp only [Pi.add_apply] at ha1 ha2
  rw [ha1, ha2, hz0, add_zero]
  have hJ_mean : (∫ p, jointCurrentOfField M C h T
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).1
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).2 BuF p ∂(jointCellMeasure M C)) =
      ringExpect M C (ringFieldCurrent M C
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).1
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).2) := by
    have hlin : jointCurrentOfField M C h T
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).1
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).2 BuF =
      fun p => ringFieldCurrent M C
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).1
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).2 p.1 +
        linearNoiseObs M R L (fun ω c => (subcellSqrtMat M C h T ω c).mulVec ((BuF c) ∘ finProdFinEquiv.symm)) p := by
      funext p; unfold jointCurrentOfField linearNoiseObs; congr 1; congr 1
      rw [show (∑ idx : CellNoiseIdx M L,
          ((subcellSqrtMat M C h T p.1 idx.1).mulVec ((BuF idx.1) ∘ finProdFinEquiv.symm)
            (finProdFinEquiv idx.2)) * p.2 idx) =
        ∑ c : Fin L × Fin L, ∑ k : Fin 2 × Fin M.dim,
          ((subcellSqrtMat M C h T p.1 c).mulVec ((BuF c) ∘ finProdFinEquiv.symm)
            (finProdFinEquiv k)) * p.2 (c, k) from Fintype.sum_prod_type _]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold dotProduct; rw [← Equiv.sum_comp finProdFinEquiv.symm]
      refine Finset.sum_congr rfl fun k _ => by simp only [Equiv.apply_symm_apply]
    have hsm_w : ∀ c k, RingSmooth M R L (fun ω => (subcellSqrtMat M C h T ω c).mulVec ((BuF c) ∘ finProdFinEquiv.symm) k) := fun c k => by
      unfold Matrix.mulVec dotProduct
      exact ringSmooth_sum M R L Finset.univ _ fun l _ => ringSmooth_mul M R L
        (ringSmooth_subcellSqrtMat M hM hβ hh0 hR C T hskew horth hexp hH c k l) (ringSmooth_const M R L _)
    have hIr : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        ringFieldCurrent M C (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).1
          (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).2 p.1) (jointCellMeasure M C) :=
      jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_of_ringSmooth M R L (ringSmooth_ringFieldCurrent M C _ _))
    have hIn : Integrable (linearNoiseObs M R L (fun ω c => (subcellSqrtMat M C h T ω c).mulVec ((BuF c) ∘ finProdFinEquiv.symm))) (jointCellMeasure M C) :=
      jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _)
        (jointSmoothPoly_sum M R L Finset.univ _ fun c _ => jointSmoothPoly_sum M R L Finset.univ _ fun k _ =>
          jointSmoothPoly_mul M R L (jointSmoothPoly_of_ringSmooth M R L (hsm_w c k))
            (jointSmoothPoly_noiseCoord M R L (c, finProdFinEquiv.symm k))))
    rw [hlin, integral_add hIr hIn, integral_linearNoiseObs_eq_zero M hR hL C _ hsm_w, add_zero]
    unfold jointCellMeasure
    have h1 := integral_prod_mul (μ := ringProbMeasure M C) (ν := cellGaussianMeasure M L)
      (f := ringFieldCurrent M C
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).1
        (endpointAvgBracketField u (discreteGradField S w0).1 (discreteGradField S w0).2).2)
      (g := fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    rw [h1, integral_ringProbMeasure_eq_ringExpect]
  have hD_mean : (∫ p, jointDerivRDet M C T u du dw (discreteGradField S w0).1 (discreteGradField S w0).2 p.1 ∂(jointCellMeasure M C)) =
      ringExpect M C (jointDerivRDet M C T u du dw (discreteGradField S w0).1 (discreteGradField S w0).2) := by
    unfold jointCellMeasure
    have h1 := integral_prod_mul (μ := ringProbMeasure M C) (ν := cellGaussianMeasure M L)
      (f := jointDerivRDet M C T u du dw (discreteGradField S w0).1 (discreteGradField S w0).2) (g := fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    rw [h1, integral_ringProbMeasure_eq_ringExpect]
  rw [hJ_mean, hD_mean]

private lemma assembly_B_lin_alg_29
    {b : ℕ} (hb30 : 30 ≤ b)
    {dim B v m C_1b C_1 Cstar βd logS H_b α T_ann K_H K_M K_E K_dC K_E2 K_op K_rem_err : ℝ}
    (hdim : 0 ≤ dim) (hB16 : 16 ≤ B) (hv_ge2 : 2 ≤ v) (hm_nn : 0 ≤ m) (hm_le : m ≤ 2 * B ^ 4)
    (hC1b_nn : 0 ≤ C_1b) (hC1b_le : C_1b ≤ C_1) (hC1_pos : 0 < C_1) (hCstar_nn : 0 ≤ Cstar)
    (hβd_nn : 0 ≤ βd) (hβd_le : βd ≤ B) (hlogS_nn : 0 ≤ logS) (hlogS_le : logS ≤ Cstar * B)
    (hHb_nn : 0 ≤ H_b) (hHb_le : H_b ≤ K_H * B ^ 4) (hα_nn : 0 ≤ α) (hα_B : α ≤ 2 * (B ^ (4 * b))⁻¹)
    (hT_nn : 0 ≤ T_ann) (hT_le : T_ann ≤ B) (hBpow40 : B ^ 40 * (B ^ (4 * b))⁻¹ ≤ (B ^ 2)⁻¹)
    (hKH_nn : 0 ≤ K_H) (hKM_nn : 0 ≤ K_M) (hKE_nn : 0 ≤ K_E) (hKdC_nn : 0 ≤ K_dC)
    (hKE2_nn : 0 ≤ K_E2) (hKop_nn : 0 ≤ K_op) (hKrem_B : K_rem_err ≤ B)
    (hKrem_def : K_rem_err = 10 ^ 18 * (dim ^ 3 + dim ^ 2 + 1) *
      (C_1 * Cstar + K_H + K_H ^ 2 + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3) +
       K_E ^ 2 + (K_E2 + dim * K_E) * K_op + K_E * K_dC + 100) + 1) :
    4 * 10 ^ 12 * dim ^ 2 * v * (8 * m + 1) ^ 2 *
      (dim * C_1b * βd * logS * (1 + Real.pi * m) / B ^ b + H_b * α) * T_ann ≤ v * T_ann ^ 2 + v ^ 2 := by
  have hB1 : 1 ≤ B := by linarith only [hB16]
  have hBpos : 0 < B := by linarith only [hB1]
  have h8m1 : (8 * m + 1) ^ 2 ≤ 400 * B ^ 8 := by
    have h1 : 8 * m + 1 ≤ 20 * B ^ 4 := by have hB4 : (1 : ℝ) ≤ B ^ 4 := one_le_pow₀ hB1; linarith only [hm_le, hB4]
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
  have h1pm : 1 + Real.pi * m ≤ 9 * B ^ 4 := by
    have hB4 : (1 : ℝ) ≤ B ^ 4 := one_le_pow₀ hB1; have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    nlinarith only [hm_le, hB4, hpi4, hm_nn]
  have hpart1 : dim * C_1b * βd * logS * (1 + Real.pi * m) / B ^ b ≤ 9 * dim * C_1 * Cstar * B ^ 6 * (B ^ b)⁻¹ := by
    have h1 := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC1b_le hdim) hβd_le hβd_nn (by positivity))
      hlogS_le hlogS_nn (by positivity)) h1pm (by positivity) (by positivity)
    rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  have hpart2 : H_b * α ≤ 2 * K_H * B ^ 4 * (B ^ (4 * b))⁻¹ :=
    (mul_le_mul hHb_le hα_B hα_nn (by positivity)).trans_eq (by ring)
  have hB15 : B ^ 15 * (B ^ b)⁻¹ ≤ B⁻¹ := by
    have h1 : B ^ 15 * B ≤ B ^ 20 := by
      have h16 : B ^ 16 ≤ B ^ 20 := pow_le_pow_right₀ hB1 (by omega); linarith only [h16, show B ^ 15 * B = B ^ 16 by ring]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm B⁻¹, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h2 : B ^ 20 ≤ B ^ b := pow_le_pow_right₀ hB1 (by omega)
    linarith only [h1, h2]
  have hB13 : B ^ 13 * (B ^ (4 * b))⁻¹ ≤ B⁻¹ := by
    have h1 : B ^ 13 ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by omega)
    have h2 : (B ^ 2)⁻¹ ≤ B⁻¹ := inv_anti₀ hBpos (by nlinarith only [hB1])
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (hBpow40.trans h2)
  have hK_bd : 4 * 10 ^ 12 * dim ^ 2 * (400 * B ^ 8) *
      (9 * dim * C_1 * Cstar * B ^ 6 * (B ^ b)⁻¹ + 2 * K_H * B ^ 4 * (B ^ (4 * b))⁻¹) * B ≤ K_rem_err * B⁻¹ := by
    have h1 : 4 * 10 ^ 12 * dim ^ 2 * (400 * B ^ 8) * (9 * dim * C_1 * Cstar * B ^ 6 * (B ^ b)⁻¹) * B ≤
        2 * 10 ^ 16 * dim ^ 3 * C_1 * Cstar * B⁻¹ := by
      have hrew : 4 * 10 ^ 12 * dim ^ 2 * (400 * B ^ 8) * (9 * dim * C_1 * Cstar * B ^ 6 * (B ^ b)⁻¹) * B =
          14400 * 10 ^ 12 * dim ^ 3 * C_1 * Cstar * (B ^ 15 * (B ^ b)⁻¹) := by ring
      rw [hrew]
      have hle := mul_le_mul_of_nonneg_left hB15 (by positivity : 0 ≤ 14400 * 10 ^ 12 * dim ^ 3 * C_1 * Cstar)
      have hnn : 0 ≤ dim ^ 3 * C_1 * Cstar * B⁻¹ := by positivity
      linarith only [hle, hnn]
    have h2 : 4 * 10 ^ 12 * dim ^ 2 * (400 * B ^ 8) * (2 * K_H * B ^ 4 * (B ^ (4 * b))⁻¹) * B ≤
        4 * 10 ^ 15 * dim ^ 2 * K_H * B⁻¹ := by
      have hrew : 4 * 10 ^ 12 * dim ^ 2 * (400 * B ^ 8) * (2 * K_H * B ^ 4 * (B ^ (4 * b))⁻¹) * B =
          3200 * 10 ^ 12 * dim ^ 2 * K_H * (B ^ 13 * (B ^ (4 * b))⁻¹) := by ring
      rw [hrew]
      have hle := mul_le_mul_of_nonneg_left hB13 (by positivity : 0 ≤ 3200 * 10 ^ 12 * dim ^ 2 * K_H)
      have hnn : 0 ≤ dim ^ 2 * K_H * B⁻¹ := by positivity
      linarith only [hle, hnn]
    have hK_big : 2 * 10 ^ 16 * dim ^ 3 * C_1 * Cstar + 4 * 10 ^ 15 * dim ^ 2 * K_H ≤ K_rem_err := by
      rw [hKrem_def]
      nlinarith only [show (0 : ℝ) ≤ dim ^ 3 by positivity, show (0 : ℝ) ≤ dim ^ 2 by positivity,
        show (0 : ℝ) ≤ C_1 * Cstar by positivity, hKH_nn,
        show (0 : ℝ) ≤ K_H ^ 2 + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3) +
          K_E ^ 2 + (K_E2 + dim * K_E) * K_op + K_E * K_dC + 100 by positivity]
    have h3 := mul_le_mul_of_nonneg_right hK_big (by positivity : 0 ≤ B⁻¹)
    linarith only [h1, h2, h3]
  have hsum_br : 4 * 10 ^ 12 * dim ^ 2 * (8 * m + 1) ^ 2 *
      (dim * C_1b * βd * logS * (1 + Real.pi * m) / B ^ b + H_b * α) * T_ann ≤ 1 := by
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h8m1 (by positivity : 0 ≤ 4 * 10 ^ 12 * dim ^ 2))
      (add_le_add hpart1 hpart2) (by positivity) (by positivity)) hT_le hT_nn (by positivity)
    have hKB1 : K_rem_err * B⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hBpos]; exact hKrem_B
    exact (hmul.trans hK_bd).trans hKB1
  have hv1 : v * 1 ≤ v * T_ann ^ 2 + v ^ 2 := by nlinarith only [hv_ge2, sq_nonneg T_ann]
  have hrew : 4 * 10 ^ 12 * dim ^ 2 * v * (8 * m + 1) ^ 2 *
      (dim * C_1b * βd * logS * (1 + Real.pi * m) / B ^ b + H_b * α) * T_ann =
    v * (4 * 10 ^ 12 * dim ^ 2 * (8 * m + 1) ^ 2 *
      (dim * C_1b * βd * logS * (1 + Real.pi * m) / B ^ b + H_b * α) * T_ann) := by ring
  rw [hrew]; exact (mul_le_mul_of_nonneg_left hsum_br (by linarith only [hv_ge2])).trans hv1

private lemma assembly_B_blk_err_alg_29
    {b : ℕ}
    {dim β h repDim m B KL K1L α T_ann H_e E_e C_1 Cstar K_H K_M K_E K_dC K_E2 K_op K_rem_err : ℝ}
    (hdim : 0 ≤ dim) (hβ : 0 < β) (hhB : h ≤ B) (hrep : 0 ≤ repDim) (hm_nn : 0 ≤ m) (hm_le : m ≤ 2 * B ^ 4)
    (hB16 : 16 ≤ B) (hβ_B : β ≤ B) (hβrd_B : β * Real.sqrt repDim ≤ B)
    (hKL_B : KL = (B ^ (4 * b))⁻¹) (hK1L_nn : 0 ≤ K1L) (hK1L_B : K1L ≤ 2 * (B ^ (4 * b))⁻¹)
    (hα_nn : 0 ≤ α) (hα_B : α ≤ 2 * (B ^ (4 * b))⁻¹) (hT_nn : 0 ≤ T_ann) (hT_le : T_ann ≤ B)
    (hBpow40 : B ^ 40 * (B ^ (4 * b))⁻¹ ≤ (B ^ 2)⁻¹)
    (hHe_nn : 0 ≤ H_e) (hHe_le : H_e ≤ K_H * B ^ 4) (hEe_nn : 0 ≤ E_e) (hEe_le : E_e ≤ K_E * B ^ 6)
    (hC1_pos : 0 < C_1) (hCstar_nn : 0 ≤ Cstar) (hKH_nn : 0 ≤ K_H) (hKM_nn : 0 ≤ K_M) (hKE_nn : 0 ≤ K_E)
    (hKdC_nn : 0 ≤ K_dC) (hKE2_nn : 0 ≤ K_E2) (hKop_nn : 0 ≤ K_op) (hKrem_B : K_rem_err ≤ B)
    (hKrem_def : K_rem_err = 10 ^ 18 * (dim ^ 3 + dim ^ 2 + 1) *
      (C_1 * Cstar + K_H + K_H ^ 2 + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3) +
       K_E ^ 2 + (K_E2 + dim * K_E) * K_op + K_E * K_dC + 100) + 1) :
    48 * 10 ^ 11 * dim ^ 2 *
      (((8 * β * Real.sqrt repDim) ^ 2 + (h + 1 + β + 8 * β ^ 2 * repDim)) * (Real.pi * m) ^ 2 * KL ^ 2 +
       (h + 1 + 2 * dim * H_e) * K1L ^ 4) +
    4 * 10 ^ 15 * dim ^ 2 * H_e ^ 2 * α ^ 2 * T_ann +
    10 ^ 12 * dim ^ 2 * E_e ^ 2 * K1L ^ 2 * T_ann ≤ 1 := by
  have hB1 : 1 ≤ B := by linarith only [hB16]
  have hBpos : 0 < B := by linarith only [hB1]
  have hv_le : h + 1 ≤ 2 * B := by linarith only [hhB, hB1]
  have hinv_le : ((B ^ (4 * b))⁻¹) ^ 2 ≤ (B ^ (4 * b))⁻¹ := by
    have h1 : (B ^ (4 * b))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
    nlinarith only [h1, inv_nonneg.mpr (pow_nonneg hBpos.le (4 * b))]
  have hinv4_le : ((B ^ (4 * b))⁻¹) ^ 4 ≤ (B ^ (4 * b))⁻¹ := by
    have h1 : (B ^ (4 * b))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
    have h2 : ((B ^ (4 * b))⁻¹) ^ 2 ≤ 1 := hinv_le.trans h1
    calc ((B ^ (4 * b))⁻¹) ^ 4 = ((B ^ (4 * b))⁻¹) ^ 2 * ((B ^ (4 * b))⁻¹) ^ 2 := by ring
      _ ≤ (B ^ (4 * b))⁻¹ * 1 := mul_le_mul hinv_le h2 (sq_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hB2_le_B : (B ^ 2)⁻¹ ≤ B⁻¹ := inv_anti₀ hBpos (by nlinarith only [hB1])
  have hB40_inv : B ^ 40 * (B ^ (4 * b))⁻¹ ≤ B⁻¹ := hBpow40.trans hB2_le_B
  have ha1 : ((8 * β * Real.sqrt repDim) ^ 2 + (h + 1 + β + 8 * β ^ 2 * repDim)) * (Real.pi * m) ^ 2 * KL ^ 2 ≤ 7500 * B⁻¹ := by
    have hc1 : (8 * β * Real.sqrt repDim) ^ 2 + (h + 1 + β + 8 * β ^ 2 * repDim) ≤ 75 * B ^ 2 := by
      have h1 : (8 * β * Real.sqrt repDim) ^ 2 ≤ 64 * B ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hβrd_B 2; nlinarith only [hsq]
      have h2 : 8 * β ^ 2 * repDim ≤ 8 * B ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hβrd_B 2
        rw [mul_pow, Real.sq_sqrt hrep] at hsq; linarith only [hsq]
      have h3 : h + 1 + β ≤ 3 * B ^ 2 := by
        have hB2 : B ≤ B ^ 2 := by nlinarith only [hB1]
        linarith only [hhB, hβ_B, hB1, hB2]
      linarith only [h1, h2, h3]
    have hc2 : (Real.pi * m) ^ 2 ≤ 64 * B ^ 8 := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      have h1 : Real.pi * m ≤ 8 * B ^ 4 := by nlinarith only [hpi4, hm_le, Real.pi_pos, hm_nn]
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
    rw [hKL_B]
    have hB10 : B ^ 10 ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by omega)
    calc _ ≤ (75 * B ^ 2) * (64 * B ^ 8) * (B ^ (4 * b))⁻¹ :=
          mul_le_mul (mul_le_mul hc1 hc2 (sq_nonneg _) (by positivity)) hinv_le (sq_nonneg _) (by positivity)
      _ = 4800 * (B ^ 10 * (B ^ (4 * b))⁻¹) := by ring
      _ ≤ 7500 * B⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hB10 (by positivity)).trans hB40_inv) (by norm_num : (0 : ℝ) ≤ 4800)
          linarith only [h1, inv_nonneg.mpr hBpos.le]
  have ha2 : (h + 1 + 2 * dim * H_e) * K1L ^ 4 ≤ 32 * (2 + 2 * dim * K_H) * B⁻¹ := by
    have hc1 : h + 1 + 2 * dim * H_e ≤ (2 + 2 * dim * K_H) * B ^ 4 := by
      have hv4 : h + 1 ≤ 2 * B ^ 4 := hv_le.trans (mul_le_mul_of_nonneg_left (by simpa [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ 4)) (by norm_num))
      have h1 := mul_le_mul_of_nonneg_left hHe_le (by positivity : 0 ≤ 2 * dim)
      linarith only [hv4, h1]
    have hc2 : K1L ^ 4 ≤ 16 * (B ^ (4 * b))⁻¹ := by
      calc K1L ^ 4 ≤ (2 * (B ^ (4 * b))⁻¹) ^ 4 := pow_le_pow_left₀ hK1L_nn hK1L_B 4
        _ = 16 * ((B ^ (4 * b))⁻¹) ^ 4 := by ring
        _ ≤ 16 * (B ^ (4 * b))⁻¹ := mul_le_mul_of_nonneg_left hinv4_le (by norm_num)
    have hB4 : B ^ 4 ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by omega)
    calc _ ≤ ((2 + 2 * dim * K_H) * B ^ 4) * (16 * (B ^ (4 * b))⁻¹) := mul_le_mul hc1 hc2 (by positivity) (by positivity)
      _ = 16 * (2 + 2 * dim * K_H) * (B ^ 4 * (B ^ (4 * b))⁻¹) := by ring
      _ ≤ 32 * (2 + 2 * dim * K_H) * B⁻¹ := by
          have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hB4 (by positivity)).trans hB40_inv) (by positivity : 0 ≤ 16 * (2 + 2 * dim * K_H))
          have hnn : 0 ≤ (2 + 2 * dim * K_H) * B⁻¹ := by positivity
          linarith only [h1, hnn]
  have ha3 : H_e ^ 2 * α ^ 2 * T_ann ≤ 4 * K_H ^ 2 * B⁻¹ := by
    have h1 := pow_le_pow_left₀ hHe_nn hHe_le 2
    have h2 : α ^ 2 ≤ 4 * (B ^ (4 * b))⁻¹ := by
      calc α ^ 2 ≤ (2 * (B ^ (4 * b))⁻¹) ^ 2 := pow_le_pow_left₀ hα_nn hα_B 2
        _ = 4 * ((B ^ (4 * b))⁻¹) ^ 2 := by ring
        _ ≤ 4 * (B ^ (4 * b))⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    have hB9 : B ^ 9 ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by omega)
    calc _ ≤ (K_H * B ^ 4) ^ 2 * (4 * (B ^ (4 * b))⁻¹) * B := mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) hT_le hT_nn (by positivity)
      _ = 4 * K_H ^ 2 * (B ^ 9 * (B ^ (4 * b))⁻¹) := by ring
      _ ≤ 4 * K_H ^ 2 * B⁻¹ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hB9 (by positivity)).trans hB40_inv) (by positivity)
  have ha4 : E_e ^ 2 * K1L ^ 2 * T_ann ≤ 4 * K_E ^ 2 * B⁻¹ := by
    have h1 := pow_le_pow_left₀ hEe_nn hEe_le 2
    have h2 : K1L ^ 2 ≤ 4 * (B ^ (4 * b))⁻¹ := by
      calc K1L ^ 2 ≤ (2 * (B ^ (4 * b))⁻¹) ^ 2 := pow_le_pow_left₀ hK1L_nn hK1L_B 2
        _ = 4 * ((B ^ (4 * b))⁻¹) ^ 2 := by ring
        _ ≤ 4 * (B ^ (4 * b))⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    have hB13 : B ^ 13 ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by omega)
    calc _ ≤ (K_E * B ^ 6) ^ 2 * (4 * (B ^ (4 * b))⁻¹) * B := mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) hT_le hT_nn (by positivity)
      _ = 4 * K_E ^ 2 * (B ^ 13 * (B ^ (4 * b))⁻¹) := by ring
      _ ≤ 4 * K_E ^ 2 * B⁻¹ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hB13 (by positivity)).trans hB40_inv) (by positivity)
  have htot_K : 48 * 10 ^ 11 * dim ^ 2 * (7500 * B⁻¹ + 32 * (2 + 2 * dim * K_H) * B⁻¹) +
      4 * 10 ^ 15 * dim ^ 2 * (4 * K_H ^ 2 * B⁻¹) + 10 ^ 12 * dim ^ 2 * (4 * K_E ^ 2 * B⁻¹) ≤ K_rem_err * B⁻¹ := by
    have hcoeff : 48 * 10 ^ 11 * dim ^ 2 * (7500 + 32 * (2 + 2 * dim * K_H)) +
        4 * 10 ^ 15 * dim ^ 2 * (4 * K_H ^ 2) + 10 ^ 12 * dim ^ 2 * (4 * K_E ^ 2) ≤ K_rem_err := by
      rw [hKrem_def]
      nlinarith only [show (0 : ℝ) ≤ dim ^ 3 by positivity, show (0 : ℝ) ≤ dim ^ 2 by positivity, hKH_nn,
        show (0 : ℝ) ≤ K_H ^ 2 by positivity, show (0 : ℝ) ≤ K_E ^ 2 by positivity,
        show (0 : ℝ) ≤ C_1 * Cstar + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3) +
          (K_E2 + dim * K_E) * K_op + K_E * K_dC by positivity]
    have hrew : 48 * 10 ^ 11 * dim ^ 2 * (7500 * B⁻¹ + 32 * (2 + 2 * dim * K_H) * B⁻¹) +
        4 * 10 ^ 15 * dim ^ 2 * (4 * K_H ^ 2 * B⁻¹) + 10 ^ 12 * dim ^ 2 * (4 * K_E ^ 2 * B⁻¹) =
        (48 * 10 ^ 11 * dim ^ 2 * (7500 + 32 * (2 + 2 * dim * K_H)) +
          4 * 10 ^ 15 * dim ^ 2 * (4 * K_H ^ 2) + 10 ^ 12 * dim ^ 2 * (4 * K_E ^ 2)) * B⁻¹ := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hKB1 : K_rem_err * B⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hBpos]; exact hKrem_B
  have hcomb := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha1 ha2) (by positivity : 0 ≤ 48 * 10 ^ 11 * dim ^ 2))
    (mul_le_mul_of_nonneg_left ha3 (by positivity : 0 ≤ 4 * 10 ^ 15 * dim ^ 2)))
    (mul_le_mul_of_nonneg_left ha4 (by positivity : 0 ≤ 10 ^ 12 * dim ^ 2))
  linarith only [hcomb, htot_K, hKB1]

private lemma assembly_B345_err_alg_29
    {b : ℕ}
    {dim B α KL T_ann H_0 M_2 M_3 E_0 dC_0 E2_0 Cop_0 C_1 Cstar K_H K_M K_E K_dC K_E2 K_op K_rem_err : ℝ}
    (hdim : 0 ≤ dim) (hB16 : 16 ≤ B)
    (hα_nn : 0 ≤ α) (hα_B : α ≤ 2 * (B ^ (4 * b))⁻¹) (hKL_B : KL = (B ^ (4 * b))⁻¹)
    (hT_nn : 0 ≤ T_ann) (hT_le : T_ann ≤ B) (hBpow40 : B ^ 40 * (B ^ (4 * b))⁻¹ ≤ (B ^ 2)⁻¹)
    (hH0_le : H_0 ≤ K_H * B ^ 4)
    (hM2_le : M_2 ≤ K_M * (1 + K_M ^ 2) * B ^ 6) (hM3_le : M_3 ≤ K_M * (1 + K_M ^ 3) * B ^ 8)
    (_hE0_nn : 0 ≤ E_0) (hE0_le : E_0 ≤ K_E * B ^ 6) (hdC0_nn : 0 ≤ dC_0) (hdC0_le : dC_0 ≤ K_dC * B ^ 6)
    (hE20_le : E2_0 ≤ K_E2 * B ^ 12) (hCop0_nn : 0 ≤ Cop_0) (hCop0_le : Cop_0 ≤ K_op * B ^ 2)
    (hC1_pos : 0 < C_1) (hCstar_nn : 0 ≤ Cstar) (hKH_nn : 0 ≤ K_H) (hKM_nn : 0 ≤ K_M) (hKE_nn : 0 ≤ K_E)
    (hKdC_nn : 0 ≤ K_dC) (hKE2_nn : 0 ≤ K_E2) (hKop_nn : 0 ≤ K_op) (hKrem_B : K_rem_err ≤ B)
    (hKrem_def : K_rem_err = 10 ^ 18 * (dim ^ 3 + dim ^ 2 + 1) *
      (C_1 * Cstar + K_H + K_H ^ 2 + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3) +
       K_E ^ 2 + (K_E2 + dim * K_E) * K_op + K_E * K_dC + 100) + 1) :
    2 * 10 ^ 16 * dim ^ 2 * (H_0 + M_2 + M_3) * α * T_ann ^ 2 +
      3 * 10 ^ 12 * dim ^ 2 * ((E2_0 + dim * E_0) * Cop_0 + E_0 * dC_0) * KL * T_ann ≤ 1 := by
  have hB1 : 1 ≤ B := by linarith only [hB16]
  have hBpos : 0 < B := by linarith only [hB1]
  have hB2_le_B : (B ^ 2)⁻¹ ≤ B⁻¹ := inv_anti₀ hBpos (by nlinarith only [hB1])
  have hB40_inv : B ^ 40 * (B ^ (4 * b))⁻¹ ≤ B⁻¹ := hBpow40.trans hB2_le_B
  have hB10 : B ^ 10 ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by omega)
  have hB15 : B ^ 15 ≤ B ^ 40 := pow_le_pow_right₀ hB1 (by omega)
  have hp1 : 2 * 10 ^ 16 * dim ^ 2 * (H_0 + M_2 + M_3) * α * T_ann ^ 2 ≤
      4 * 10 ^ 16 * dim ^ 2 * (K_H + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3)) * B⁻¹ := by
    have hB48 : B ^ 4 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by omega)
    have hB68 : B ^ 6 ≤ B ^ 8 := pow_le_pow_right₀ hB1 (by omega)
    have h1 : H_0 + M_2 + M_3 ≤ (K_H + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3)) * B ^ 8 := by
      have ha := hH0_le.trans (mul_le_mul_of_nonneg_left hB48 hKH_nn)
      have hb := hM2_le.trans (mul_le_mul_of_nonneg_left hB68 (by positivity))
      linarith only [ha, hb, hM3_le]
    have h2 := mul_le_mul (mul_le_mul h1 hα_B hα_nn (by positivity)) (pow_le_pow_left₀ hT_nn hT_le 2) (sq_nonneg _) (by positivity)
    have h3 : (K_H + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3)) * B ^ 8 * (2 * (B ^ (4 * b))⁻¹) * B ^ 2 ≤
        2 * (K_H + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3)) * B⁻¹ := by
      calc _ = 2 * (K_H + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3)) * (B ^ 10 * (B ^ (4 * b))⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hB10 (by positivity)).trans hB40_inv) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity : 0 ≤ 2 * 10 ^ 16 * dim ^ 2)
    linarith only [h4]
  have hp2 : 3 * 10 ^ 12 * dim ^ 2 * ((E2_0 + dim * E_0) * Cop_0 + E_0 * dC_0) * KL * T_ann ≤
      3 * 10 ^ 12 * dim ^ 2 * ((K_E2 + dim * K_E) * K_op + K_E * K_dC) * B⁻¹ := by
    rw [hKL_B]
    have hB612 : B ^ 6 ≤ B ^ 12 := pow_le_pow_right₀ hB1 (by omega)
    have hB1214 : B ^ 12 ≤ B ^ 14 := pow_le_pow_right₀ hB1 (by omega)
    have h1 : (E2_0 + dim * E_0) * Cop_0 + E_0 * dC_0 ≤ ((K_E2 + dim * K_E) * K_op + K_E * K_dC) * B ^ 14 := by
      have ha : E2_0 + dim * E_0 ≤ (K_E2 + dim * K_E) * B ^ 12 := by
        have hE12 := mul_le_mul_of_nonneg_left (hE0_le.trans (mul_le_mul_of_nonneg_left hB612 hKE_nn)) hdim
        linarith only [hE20_le, hE12]
      have hb' := mul_le_mul ha hCop0_le hCop0_nn (by positivity)
      have hc := (mul_le_mul hE0_le hdC0_le hdC0_nn (by positivity)).trans
        (by calc K_E * B ^ 6 * (K_dC * B ^ 6) = K_E * K_dC * B ^ 12 := by ring
          _ ≤ K_E * K_dC * B ^ 14 := mul_le_mul_of_nonneg_left hB1214 (by positivity))
      linarith only [hb', hc, show (K_E2 + dim * K_E) * B ^ 12 * (K_op * B ^ 2) = (K_E2 + dim * K_E) * K_op * B ^ 14 by ring]
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (B ^ (4 * b))⁻¹)) hT_le hT_nn (by positivity)
    have h3 : ((K_E2 + dim * K_E) * K_op + K_E * K_dC) * B ^ 14 * (B ^ (4 * b))⁻¹ * B ≤
        ((K_E2 + dim * K_E) * K_op + K_E * K_dC) * B⁻¹ := by
      calc _ = ((K_E2 + dim * K_E) * K_op + K_E * K_dC) * (B ^ 15 * (B ^ (4 * b))⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hB15 (by positivity)).trans hB40_inv) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity : 0 ≤ 3 * 10 ^ 12 * dim ^ 2)
    linarith only [h4]
  have hKB1 : K_rem_err * B⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hBpos]; exact hKrem_B
  have hK5 : 4 * 10 ^ 16 * dim ^ 2 * (K_H + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3)) * B⁻¹ +
      3 * 10 ^ 12 * dim ^ 2 * ((K_E2 + dim * K_E) * K_op + K_E * K_dC) * B⁻¹ ≤ K_rem_err * B⁻¹ := by
    have hcoeff : 4 * 10 ^ 16 * dim ^ 2 * (K_H + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3)) +
        3 * 10 ^ 12 * dim ^ 2 * ((K_E2 + dim * K_E) * K_op + K_E * K_dC) ≤ K_rem_err := by
      rw [hKrem_def]; nlinarith only [show (0 : ℝ) ≤ dim ^ 3 by positivity, show (0 : ℝ) ≤ dim ^ 2 by positivity,
        show (0 : ℝ) ≤ C_1 * Cstar + K_H ^ 2 + K_E ^ 2 + 100 by positivity,
        show (0 : ℝ) ≤ K_H + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3) by positivity,
        show (0 : ℝ) ≤ (K_E2 + dim * K_E) * K_op + K_E * K_dC by positivity]
    have hm := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ B⁻¹)
    linarith only [hm]
  exact (add_le_add hp1 hp2).trans (hK5.trans hKB1)

private lemma cutoffIntegral_bounds_29 (m : ℕ) : 0 ≤ cutoffIntegral m ∧ cutoffIntegral m ≤ 1 := by
  have h01 : ∀ x y : ℝ, 0 ≤ (cutoffChi m x y) ^ 2 ∧ (cutoffChi m x y) ^ 2 ≤ 1 := fun x y => by
    have h1 : ∀ t : ℝ, 0 ≤ cutoffFactor1D m t ∧ cutoffFactor1D m t ≤ 1 := fun t => by
      unfold cutoffFactor1D
      have hcs : 0 ≤ (Real.cos (Real.pi * t)) ^ (2 * m) ∧ (Real.cos (Real.pi * t)) ^ (2 * m) ≤ 1 := by
        rw [pow_mul]; exact ⟨pow_nonneg (sq_nonneg _) m, pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one _)⟩
      exact ⟨by linarith only [hcs.2], by linarith only [hcs.1]⟩
    have hc : 0 ≤ cutoffChi m x y ∧ cutoffChi m x y ≤ 1 := by
      unfold cutoffChi
      have hm1 := mul_le_mul (h1 x).2 (h1 y).2 (h1 y).1 (by norm_num)
      have hm0 := mul_nonneg (h1 x).1 (h1 y).1
      rw [mul_one] at hm1
      exact ⟨sq_nonneg _, by nlinarith only [hm0, hm1]⟩
    exact ⟨sq_nonneg _, by nlinarith only [hc.1, hc.2]⟩
  have hcont_y : ∀ x, Continuous fun y : ℝ => (cutoffChi m x y) ^ 2 := fun x => by
    unfold cutoffChi cutoffFactor1D; fun_prop
  have hcont_x : Continuous fun x : ℝ => ∫ y in (0 : ℝ)..1, (cutoffChi m x y) ^ 2 := by
    have hfac : ∀ x, (∫ y in (0 : ℝ)..1, (cutoffChi m x y) ^ 2) =
        ((cutoffFactor1D m x) ^ 2) ^ 2 * ∫ y in (0 : ℝ)..1, ((cutoffFactor1D m y) ^ 2) ^ 2 := fun x => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => by unfold cutoffChi; ring
    simp_rw [hfac]; unfold cutoffFactor1D; fun_prop
  constructor
  · unfold cutoffIntegral
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ =>
      intervalIntegral.integral_nonneg zero_le_one fun y _ => (h01 x y).1
  · unfold cutoffIntegral
    calc (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (cutoffChi m x y) ^ 2)
        ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one (hcont_x.intervalIntegrable _ _) intervalIntegrable_const fun x _ => by
            calc (∫ y in (0 : ℝ)..1, (cutoffChi m x y) ^ 2)
                ≤ ∫ _y in (0 : ℝ)..1, (1 : ℝ) :=
                  intervalIntegral.integral_mono_on zero_le_one ((hcont_y x).intervalIntegrable _ _) intervalIntegrable_const fun y _ => (h01 x y).2
              _ = 1 := by simp
      _ = 1 := by simp

private noncomputable def physModeDir29 (M : PCMGroupRep) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (M_cut K_cut : ℝ) (m : ℕ) : Bool × OrderedModeIdx M M_cut K_cut → ConcreteRotDir M R L :=
  let S : ℕ := R * L
  have hS : 1 ≤ S := Nat.mul_pos hR hL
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
  have hf_bdry : ∀ i x, x ∈ cellBoundary S → f_i i x = 0 := fun i x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hg_bdry : ∀ i x, x ∈ cellBoundary S → g_i i x = 0 := fun i x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  fun d =>
    if d.1 then ⟨g_i d.2, hg d.2, hg_bdry d.2, fun c => g_i d.2 (subcellShiftSite R c (0, 0)), fun c => (hg d.2 _).1, dSg d.2⟩
    else ⟨f_i d.2, hf d.2, hf_bdry d.2, fun c => f_i d.2 (subcellShiftSite R c (0, 0)), fun c => (hf d.2 _).1, dSf d.2⟩

private noncomputable def physModeE29 (M : PCMGroupRep) {β h : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (M_cut K_cut : ℝ) (m : ℕ) (isG_i isG_j : Bool)
    (i j : OrderedModeIdx M M_cut K_cut)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) : ℝ :=
  let S : ℕ := R * L
  let u := if isG_i then physModeG M T A₁ A₂ S m i else physModeF M T S m i
  let v0 := if isG_j then physModeG M T A₁ A₂ S m j else physModeF M T S m j
  let hu : ∀ x, IsInLieAlg M (u x) := fun x => by
    dsimp only [u]; split_ifs
    · exact isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _
        (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
          (Submodule.subset_span ⟨i.1, rfl⟩)))
    · exact isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
  let du := if isG_i then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
            else centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
  let dv := if isG_j then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
            else centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
  let BuF := fun c => cornerBracketCoords M T (dv c) (u (subcellShiftSite R c (0, 0)))
  jointCurrentOfField M C h T
    (endpointAvgBracketField u (discreteGradField S v0).1 (discreteGradField S v0).2).1
    (endpointAvgBracketField u (discreteGradField S v0).1 (discreteGradField S v0).2).2 BuF p +
  jointDerivRDet M C T u du dv (discreteGradField S v0).1 (discreteGradField S v0).2 p.1 +
  jointDerivRNoise M (h := h) C T u hu (fun c => u (subcellShiftSite R c (0, 0))) dv BuF p

private noncomputable def physModeErr34_29 (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh0 : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    [IsProbabilityMeasure (jointCellMeasure M C)]
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hH : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (M_cut K_cut : ℝ) (m : ℕ) (isG_j : Bool)
    (i j : OrderedModeIdx M M_cut K_cut)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) : ℝ :=
  let S : ℕ := R * L
  let dir := physModeDir29 M hR hL T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m
  let alg := concreteScoreDerivAlgebra M hM hβ hh0 hR hL C T hskew horth hexp hH dir
  let fi := physModeF M T S m i
  let gi := physModeG M T A₁ A₂ S m i
  let vj := if isG_j then physModeG M T A₁ A₂ S m j else physModeF M T S m j
  let dSf := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
  let dSg := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
  let dSv := if isG_j then centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
             else centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
  let BuF := fun c => cornerBracketCoords M T (dSv c) (fi (subcellShiftSite R c (0, 0)))
  let BF := endpointAvgBracketField fi (discreteGradField S vj).1 (discreteGradField S vj).2
  let B2A := fun c => cornerBracketCoords M T (BuF c) (gi (subcellShiftSite R c (0, 0)))
  let hf : ∀ x, IsInLieAlg M (fi x) := fun _ =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
  let hg : ∀ x, IsInLieAlg M (gi x) := fun _ =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _
      (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
        (Submodule.subset_span ⟨i.1, rfl⟩)))
  jointDerivRDet M C T gi dSg BuF BF.1 BF.2 p.1 +
  jointDerivRNoise M (h := h) C T gi hg (fun c => gi (subcellShiftSite R c (0, 0))) BuF B2A p +
  alg.D (true, i) (fun q => jointDerivRDet M C T fi dSf dSv (discreteGradField S vj).1 (discreteGradField S vj).2 q.1) p +
  alg.D (true, i) (jointDerivRNoise M (h := h) C T fi hf (fun c => fi (subcellShiftSite R c (0, 0))) dSv BuF) p

private lemma assembly_five_term_eqs_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh0 : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    [IsProbabilityMeasure (jointCellMeasure M C)]
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hH : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (M_cut K_cut : ℝ) (m : ℕ)
    (B_lin_val B_blk_val B_5_val : ℝ)
    (hB_lin :
      let eIdx := Fintype.equivFin (CellNoiseIdx M L)
      let d_cont := Fintype.card (CellNoiseIdx M L)
      let U : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ := fun i idx => physActualU M T R L m i (eIdx.symm idx)
      let V : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ := fun i idx => physActualV M T A₁ A₂ R L m i (eIdx.symm idx)
      let E := physModeE29 M (h := h) C T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      (∑ i, ∑ j, w i j *
        ((h + 1) * (∑ n : Fin d_cont, U i n * U j n) * (∫ ω, E true true i j ω ∂(jointCellMeasure M C)) +
         (h + 1) * (∑ n : Fin d_cont, V i n * V j n) * (∫ ω, E false false i j ω ∂(jointCellMeasure M C)) +
         (h + 1) * (∑ n : Fin d_cont, V i n * U j n) * (∫ ω, E false true i j ω ∂(jointCellMeasure M C)) +
         (h + 1) * (∑ n : Fin d_cont, U i n * V j n) * (∫ ω, E true false i j ω ∂(jointCellMeasure M C)))) ≤ B_lin_val)
    (hB_blk : ∀ isG_i isG_j : Bool,
      let E := physModeE29 M (h := h) C T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m
      let w_ij : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if isG_i then (if isG_j then orderedModeFreq i * orderedModeFreq j else orderedModeFreq i / orderedModeFreq j)
        else (if isG_j then orderedModeFreq j / orderedModeFreq i else (orderedModeFreq i * orderedModeFreq j)⁻¹)
      (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
        (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
        w_ij p.1 p.2 * ∫ ω, (E isG_i isG_j p.1 p.2 ω) ^ 2 ∂(jointCellMeasure M C)) ≤ B_blk_val)
    (hB34_err : ∀ isG_j : Bool,
      let alg := concreteScoreDerivAlgebra M hM hβ hh0 hR hL C T hskew horth hexp hH
        (physModeDir29 M hR hL T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m)
      let Err := physModeErr34_29 M hM hβ hh0 hR hL C T hskew horth hexp hclosed hH A₁ A₂ hA₁ hA₂ M_cut K_cut m
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      (∑ i, ∑ j, w i j * ∫ ω, alg.D (!isG_j, j) (Err isG_j i j) ω ∂(jointCellMeasure M C)) ≤ 1)
    (hB5 :
      let alg := concreteScoreDerivAlgebra M hM hβ hh0 hR hL C T hskew horth hexp hH
        (physModeDir29 M hR hL T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m)
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      (∑ i, ∑ j, w i j * (-∫ ω, alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω ∂(jointCellMeasure M C))) ≤ B_5_val) :
    let alg := concreteScoreDerivAlgebra M hM hβ hh0 hR hL C T hskew horth hexp hH
      (physModeDir29 M hR hL T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m)
    let eIdx := Fintype.equivFin (CellNoiseIdx M L)
    let d_cont := Fintype.card (CellNoiseIdx M L)
    let U : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ := fun i idx => physActualU M T R L m i (eIdx.symm idx)
    let V : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ := fun i idx => physActualV M T A₁ A₂ R L m i (eIdx.symm idx)
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
               else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      w * (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
          alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω)
          ∂(jointCellMeasure M C) -
        (h + 1) ^ 2 * ((∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n) +
          (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n)))) +
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
               else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      w * ∫ ω, (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
          alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
          alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω)
          ∂(jointCellMeasure M C)) ≤
      B_lin_val + 2 * (Real.sqrt B_blk_val * Real.sqrt B_blk_val +
        Real.sqrt B_blk_val * Real.sqrt B_blk_val) + 0 + 1 + 0 + 1 + B_5_val := by
  intro alg eIdx d_cont U V
  let S : ℕ := R * L
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  let v : ℝ := h + 1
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
  have hf_bdry : ∀ i x, x ∈ cellBoundary S → f_i i x = 0 := fun i x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hg_bdry : ∀ i x, x ∈ cellBoundary S → g_i i x = 0 := fun i x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  let BuF_gen : (OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) →
      OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
    fun u dv i j c => cornerBracketCoords M T (dv j c) (u i (subcellShiftSite R c (0, 0)))
  let E := physModeE29 M (h := h) C T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m
  let Err := physModeErr34_29 M hM hβ hh0 hR hL C T hskew horth hexp hclosed hH A₁ A₂ hA₁ hA₂ M_cut K_cut m
  let c3 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
    v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct ((dSg i c) ∘ finProdFinEquiv.symm) ((BuF_gen f_i dSf i j c) ∘ finProdFinEquiv.symm))
  let c4 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
    v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct ((dSg i c) ∘ finProdFinEquiv.symm) ((BuF_gen f_i dSg i j c) ∘ finProdFinEquiv.symm))
  let Curr3 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
      (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun i j =>
    let BF := endpointAvgBracketField (f_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2
    let B2F := endpointAvgBracketField (g_i i) BF.1 BF.2
    let B2A := fun c => cornerBracketCoords M T (BuF_gen f_i dSf i j c) (g_i i (subcellShiftSite R c (0, 0)))
    jointCurrentOfField M C h T B2F.1 B2F.2 B2A
  let Curr4 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut →
      (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun i j =>
    let BF := endpointAvgBracketField (f_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2
    let B2F := endpointAvgBracketField (g_i i) BF.1 BF.2
    let B2A := fun c => cornerBracketCoords M T (BuF_gen f_i dSg i j c) (g_i i (subcellShiftSite R c (0, 0)))
    jointCurrentOfField M C h T B2F.1 B2F.2 B2A
  have hdot_UV : ∀ (du dv : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct ((du c) ∘ finProdFinEquiv.symm) ((dv c) ∘ finProdFinEquiv.symm) =
      ∑ idx : CellNoiseIdx M L, ((L : ℝ)⁻¹ * du idx.1 idx.2) * ((L : ℝ)⁻¹ * dv idx.1 idx.2) := fun du dv => by
    rw [Finset.mul_sum, show (∑ idx : CellNoiseIdx M L, ((L : ℝ)⁻¹ * du idx.1 idx.2) * ((L : ℝ)⁻¹ * dv idx.1 idx.2)) =
      ∑ c : Fin L × Fin L, ∑ k : Fin 2 × Fin M.dim, ((L : ℝ)⁻¹ * du c k) * ((L : ℝ)⁻¹ * dv c k) from
      Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold dotProduct; rw [← Equiv.sum_comp finProdFinEquiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp only [Function.comp_apply, Equiv.symm_apply_apply]; ring
  have hcon_eq : ∀ (du dv : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
      (W₁ W₂ : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ),
      (∀ i n, W₁ i n = (L : ℝ)⁻¹ * du i (eIdx.symm n).1 (eIdx.symm n).2) →
      (∀ j n, W₂ j n = (L : ℝ)⁻¹ * dv j (eIdx.symm n).1 (eIdx.symm n).2) →
      ∀ i j, ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct ((du i c) ∘ finProdFinEquiv.symm) ((dv j c) ∘ finProdFinEquiv.symm) =
        ∑ n : Fin d_cont, W₁ i n * W₂ j n := fun du dv W₁ W₂ h1 h2 i j => by
    rw [hdot_UV (du i) (dv j), ← Equiv.sum_comp eIdx.symm]
    refine Finset.sum_congr rfl fun n _ => by rw [h1, h2]
  have hE_eq : ∀ (isG_i isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut) (p),
      alg.D (isG_i, i) (alg.Z (isG_j, j)) p =
        v * (∑ n : Fin d_cont, (if isG_i then V else U) i n * (if isG_j then V else U) j n) +
        E isG_i isG_j i j p := fun isG_i isG_j i j p => by
    cases isG_i <;> cases isG_j
    · have h1 := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh0 hR hL C T hskew horth hexp hH
        (f_i i) (hf i) (hf_bdry i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (fun c => (hf i _).1)
        (dSf i) (dSf j) (BuF_gen f_i dSf i j) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2 p
      rw [hcon_eq dSf dSf U U (fun _ _ => rfl) (fun _ _ => rfl) i j] at h1
      dsimp only [alg, concreteScoreDerivAlgebra, physModeDir29, E, physModeE29, v] at h1 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [h1]
    · have h1 := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh0 hR hL C T hskew horth hexp hH
        (f_i i) (hf i) (hf_bdry i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (fun c => (hf i _).1)
        (dSf i) (dSg j) (BuF_gen f_i dSg i j) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2 p
      rw [hcon_eq dSf dSg U V (fun _ _ => rfl) (fun _ _ => rfl) i j] at h1
      dsimp only [alg, concreteScoreDerivAlgebra, physModeDir29, E, physModeE29, v] at h1 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [h1]
    · have h1 := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh0 hR hL C T hskew horth hexp hH
        (g_i i) (hg i) (hg_bdry i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (fun c => (hg i _).1)
        (dSg i) (dSf j) (BuF_gen g_i dSf i j) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2 p
      rw [hcon_eq dSg dSf V U (fun _ _ => rfl) (fun _ _ => rfl) i j] at h1
      dsimp only [alg, concreteScoreDerivAlgebra, physModeDir29, E, physModeE29, v] at h1 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [h1]
    · have h1 := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh0 hR hL C T hskew horth hexp hH
        (g_i i) (hg i) (hg_bdry i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (fun c => (hg i _).1)
        (dSg i) (dSg j) (BuF_gen g_i dSg i j) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2 p
      rw [hcon_eq dSg dSg V V (fun _ _ => rfl) (fun _ _ => rfl) i j] at h1
      dsimp only [alg, concreteScoreDerivAlgebra, physModeDir29, E, physModeE29, v] at h1 ⊢
      simp only [↓reduceIte]; linarith only [h1]
  have hE_sm : ∀ isG_i isG_j i j, alg.Smooth (E isG_i isG_j i j) := fun isG_i isG_j i j => by
    have h1 : E isG_i isG_j i j = fun p => alg.D (isG_i, i) (alg.Z (isG_j, j)) p -
        v * (∑ n : Fin d_cont, (if isG_i then V else U) i n * (if isG_j then V else U) j n) :=
      funext fun p => by linarith only [hE_eq isG_i isG_j i j p]
    rw [h1]; exact alg.smooth_sub (alg.smooth_D _ (alg.smooth_Z _)) (alg.smooth_const _)
  have hCurr3_sm : ∀ i j, alg.Smooth (Curr3 i j) := fun i j =>
    jointSmoothPoly_jointCurrentOfField M hM hβ hh0 hR C T hskew horth hexp hH _ _ _
  have hCurr4_sm : ∀ i j, alg.Smooth (Curr4 i j) := fun i j =>
    jointSmoothPoly_jointCurrentOfField M hM hβ hh0 hR C T hskew horth hexp hH _ _ _
  have hD34_eq : ∀ (isG_j : Bool) (i j : OrderedModeIdx M M_cut K_cut) (p),
      alg.D (true, i) (alg.D (false, i) (alg.Z (isG_j, j))) p =
        (if isG_j then c4 else c3) i j + (if isG_j then Curr4 else Curr3) i j p + Err isG_j i j p := fun isG_j i j p => by
    cases isG_j
    · have h1 : alg.D (false, i) (alg.Z (false, j)) = fun q => (v * ∑ n : Fin d_cont, U i n * U j n) +
          ((jointCurrentOfField M C h T
              (endpointAvgBracketField (f_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).1
              (endpointAvgBracketField (f_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).2
              (BuF_gen f_i dSf i j) q +
            jointDerivRDet M C T (f_i i) (dSf i) (dSf j) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2 q.1) +
           jointDerivRNoise M (h := h) C T (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf j) (BuF_gen f_i dSf i j) q) :=
        funext fun q => by simpa only [Bool.false_eq_true, ↓reduceIte, E, physModeE29] using hE_eq false false i j q
      have hsmJ := jointSmoothPoly_jointCurrentOfField M hM hβ hh0 hR C T hskew horth hexp hH
        (endpointAvgBracketField (f_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).1
        (endpointAvgBracketField (f_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).2 (BuF_gen f_i dSf i j)
      have hsmD := jointSmoothPoly_jointDerivRDet_29 M hM hβ hh0 hR hL C T hskew horth hexp hH
        (f_i i) (hf i) (hf_bdry i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (fun c => (hf i _).1) (dSf i) (dSf j)
        (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2
      have hsmN := jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh0 hR C T hskew horth hexp hH
        (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf j) (BuF_gen f_i dSf i j)
      rw [h1, alg.D_add (true, i) (alg.smooth_const _) (alg.smooth_add (alg.smooth_add hsmJ hsmD) hsmN),
        alg.D_const (true, i) _ p, zero_add,
        alg.D_add (true, i) (alg.smooth_add hsmJ hsmD) hsmN, alg.D_add (true, i) hsmJ hsmD]
      have h2 := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh0 hR hL C T hskew horth hexp hH
        (g_i i) (hg i) (hg_bdry i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (fun c => (hg i _).1)
        (dSg i) (BuF_gen f_i dSf i j) (fun c => cornerBracketCoords M T (BuF_gen f_i dSf i j c) (g_i i (subcellShiftSite R c (0, 0))))
        (endpointAvgBracketField (f_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).1
        (endpointAvgBracketField (f_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).2 p
      dsimp only [alg, concreteScoreDerivAlgebra, physModeDir29, c3, Curr3, Err, physModeErr34_29, v] at h2 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [h2]
    · have h1 : alg.D (false, i) (alg.Z (true, j)) = fun q => (v * ∑ n : Fin d_cont, U i n * V j n) +
          ((jointCurrentOfField M C h T
              (endpointAvgBracketField (f_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).1
              (endpointAvgBracketField (f_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).2
              (BuF_gen f_i dSg i j) q +
            jointDerivRDet M C T (f_i i) (dSf i) (dSg j) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2 q.1) +
           jointDerivRNoise M (h := h) C T (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSg j) (BuF_gen f_i dSg i j) q) :=
        funext fun q => by simpa only [Bool.false_eq_true, ↓reduceIte, E, physModeE29] using hE_eq false true i j q
      have hsmJ := jointSmoothPoly_jointCurrentOfField M hM hβ hh0 hR C T hskew horth hexp hH
        (endpointAvgBracketField (f_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).1
        (endpointAvgBracketField (f_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).2 (BuF_gen f_i dSg i j)
      have hsmD := jointSmoothPoly_jointDerivRDet_29 M hM hβ hh0 hR hL C T hskew horth hexp hH
        (f_i i) (hf i) (hf_bdry i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (fun c => (hf i _).1) (dSf i) (dSg j)
        (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2
      have hsmN := jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh0 hR C T hskew horth hexp hH
        (f_i i) (hf i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSg j) (BuF_gen f_i dSg i j)
      rw [h1, alg.D_add (true, i) (alg.smooth_const _) (alg.smooth_add (alg.smooth_add hsmJ hsmD) hsmN),
        alg.D_const (true, i) _ p, zero_add,
        alg.D_add (true, i) (alg.smooth_add hsmJ hsmD) hsmN, alg.D_add (true, i) hsmJ hsmD]
      have h2 := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh0 hR hL C T hskew horth hexp hH
        (g_i i) (hg i) (hg_bdry i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (fun c => (hg i _).1)
        (dSg i) (BuF_gen f_i dSg i j) (fun c => cornerBracketCoords M T (BuF_gen f_i dSg i j c) (g_i i (subcellShiftSite R c (0, 0))))
        (endpointAvgBracketField (f_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).1
        (endpointAvgBracketField (f_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).2 p
      dsimp only [alg, concreteScoreDerivAlgebra, physModeDir29, c4, Curr4, Err, physModeErr34_29, v] at h2 ⊢
      simp only [↓reduceIte]; linarith only [h2]
  have hErr_sm : ∀ isG_j i j, alg.Smooth (Err isG_j i j) := fun isG_j i j => by
    have h1 : Err isG_j i j = fun p => alg.D (true, i) (alg.D (false, i) (alg.Z (isG_j, j))) p -
        ((if isG_j then c4 else c3) i j + (if isG_j then Curr4 else Curr3) i j p) :=
      funext fun p => by linarith only [hD34_eq isG_j i j p]
    rw [h1]
    exact alg.smooth_sub (alg.smooth_D _ (alg.smooth_D _ (alg.smooth_Z _)))
      (alg.smooth_add (alg.smooth_const _) (by cases isG_j; exact hCurr3_sm i j; exact hCurr4_sm i j))
  have hB34_ward : ∀ (isG_j : Bool),
      let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
        if orderedModeFreq j < orderedModeFreq i then 2 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
      let Zj := fun j => if isG_j then alg.Z (false, j) else alg.Z (true, j)
      let C34 := if isG_j then Curr4 else Curr3
      (∑ i, ∑ j, w i j * ∫ ω, Zj j ω * C34 i j ω ∂(jointCellMeasure M C)) ≤ 0 := fun isG_j => by
    intro w Zj C34
    refine le_of_eq ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ => ?_
    have hw_indep : ∀ σ : Bool, w (a, (σ, k)) j = w (a, (false, k)) j := fun _ => rfl
    simp_rw [hw_indep, ← Finset.mul_sum]
    have hz : (∑ σ : Bool, ∫ ω, Zj j ω * C34 (a, (σ, k)) j ω ∂(jointCellMeasure M C)) = 0 := by
      rw [← integral_finsetSum Finset.univ fun σ _ => alg.smooth_integrable (alg.smooth_mul
        (by dsimp only [Zj]; cases isG_j <;> exact alg.smooth_Z _)
        (by dsimp only [C34]; cases isG_j; exact hCurr3_sm _ _; exact hCurr4_sm _ _))]
      have hpt : (fun ω => ∑ σ : Bool, Zj j ω * C34 (a, (σ, k)) j ω) = fun _ => 0 := funext fun ω => by
        rw [← Finset.mul_sum]
        have h0 : (∑ σ : Bool, C34 (a, (σ, k)) j ω) = 0 := by
          dsimp only [C34, Curr3, Curr4]; cases isG_j
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact paired_bool_double_jointCurrent_eq_zero M C h T horth hclosed A₁ A₂ a k
              (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2 (dSf j) ω
          · simp only [↓reduceIte]
            exact paired_bool_double_jointCurrent_eq_zero M C h T horth hclosed A₁ A₂ a k
              (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2 (dSg j) ω
        rw [h0, mul_zero]
      rw [hpt, integral_zero]
    rw [hz, mul_zero]
  exact ordered_five_term_rem_of_L2_decomp (jointCellMeasure M C) alg U V c3 c4
    (E false false) (E true true) (E true false) (E false true) Curr3 (Err false) Curr4 (Err true)
    (fun i j p => by simpa only [Bool.false_eq_true, ↓reduceIte] using hE_eq false false i j p)
    (fun i j p => by simpa only [↓reduceIte] using hE_eq true true i j p)
    (fun i j p => by simpa only [Bool.false_eq_true, ↓reduceIte] using hE_eq true false i j p)
    (fun i j p => by simpa only [Bool.false_eq_true, ↓reduceIte] using hE_eq false true i j p)
    (fun i j p => by simpa only [Bool.false_eq_true, ↓reduceIte] using hD34_eq false i j p)
    (fun i j p => by simpa only [↓reduceIte] using hD34_eq true i j p)
    (fun i j => jointSmoothPoly_memLp_two M hR hL C (hE_sm false false i j))
    (fun i j => jointSmoothPoly_memLp_two M hR hL C (hE_sm true true i j))
    (fun i j => jointSmoothPoly_memLp_two M hR hL C (hE_sm true false i j))
    (fun i j => jointSmoothPoly_memLp_two M hR hL C (hE_sm false true i j))
    hCurr3_sm (hErr_sm false) hCurr4_sm (hErr_sm true)
    B_lin_val B_blk_val B_blk_val B_blk_val B_blk_val 0 1 0 1 B_5_val
    hB_lin
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hB_blk false false)
    (by simpa only [↓reduceIte] using hB_blk true true)
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hB_blk true false)
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hB_blk false true)
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hB34_ward false)
    (by simpa only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] using hB34_err false)
    (by simpa only [↓reduceIte] using hB34_ward true)
    (by simpa only [Bool.not_true, ↓reduceIte] using hB34_err true)
    hB5

private lemma assembly_env_bounds_29
    {β h B dim repDim logR Cstar C_2 C_8 K_H K_M K_E K_dC K_E2 K_op : ℝ}
    (hβ : 0 < β) (hdim : 0 ≤ dim) (hrep : 0 ≤ repDim) (hB1 : 1 ≤ B)
    (hv_le : h + 1 ≤ 2 * B) (hβ_B : β ≤ B) (h1βd_B : 1 + β * repDim ≤ B)
    (hβrd_B : β * Real.sqrt repDim ≤ B) (hlogR_nn : 0 ≤ logR) (hlogR_le : logR ≤ Cstar * B)
    (hC2_pos : 0 < C_2) (hC8_pos : 0 < C_8) (_hCstar_nn : 0 ≤ Cstar)
    (hKH_nn : 0 ≤ K_H) (hKM_nn : 0 ≤ K_M) (_hKE_nn : 0 ≤ K_E)
    (hKH_def : K_H = 1 + (C_2 * Cstar) ^ 2)
    (hKM_def : K_M = 4 + C_8 * Cstar)
    (hKE_def : K_E = (2 * dim) * (48 * K_M * (1 + K_M ^ 2) + 8 * (2 * dim) * K_H))
    (hKdC_def : K_dC = (2 * dim) * 16 * K_M * (1 + K_M ^ 2))
    (hKE2_def : K_E2 = (2 * dim) * (960 * K_M * (1 + K_M ^ 3) + (2 * dim) * 256 * K_M * (1 + K_M ^ 2) + 16 * K_M * (1 + K_M ^ 2) * K_E))
    (hKop_def : K_op = Real.sqrt (2 + 2 * dim * K_H)) :
    (∀ c2 : ℝ, 0 ≤ c2 → c2 ≤ C_2 → β + (c2 * (1 + β * repDim) * logR) ^ 2 ≤ K_H * B ^ 4) ∧
    (∀ c8 : ℝ, 0 ≤ c8 → c8 ≤ C_8 →
      let m0 := 4 * β * Real.sqrt repDim + c8 * (1 + β * repDim) * logR
      m0 * (1 + m0 ^ 2) ≤ K_M * (1 + K_M ^ 2) * B ^ 6 ∧ m0 * (1 + m0 ^ 3) ≤ K_M * (1 + K_M ^ 3) * B ^ 8) ∧
    (∀ c2 c8 : ℝ, 0 ≤ c2 → c2 ≤ C_2 → 0 ≤ c8 → c8 ≤ C_8 →
      let m0 := 4 * β * Real.sqrt repDim + c8 * (1 + β * repDim) * logR
      let h0 := β + (c2 * (1 + β * repDim) * logR) ^ 2
      let e0 := (2 * dim) * (48 * m0 * (1 + m0 ^ 2) + 8 * (2 * dim) * h0)
      let dc0 := (2 * dim) * 16 * m0 * (1 + m0 ^ 2)
      let e20 := (2 * dim) * (960 * m0 * (1 + m0 ^ 3) + (2 * dim) * 256 * m0 * (1 + m0 ^ 2) + 16 * m0 * (1 + m0 ^ 2) * e0)
      let cop0 := Real.sqrt (h + 1 + 2 * dim * h0)
      e0 ≤ K_E * B ^ 6 ∧ dc0 ≤ K_dC * B ^ 6 ∧ e20 ≤ K_E2 * B ^ 12 ∧ cop0 ≤ K_op * B ^ 2) := by
  have hH_env : ∀ c2 : ℝ, 0 ≤ c2 → c2 ≤ C_2 → β + (c2 * (1 + β * repDim) * logR) ^ 2 ≤ K_H * B ^ 4 := fun c2 hc2 hle => by
    have h1 : c2 * (1 + β * repDim) * logR ≤ (C_2 * Cstar) * B ^ 2 := by
      have ha := mul_le_mul hle h1βd_B (by positivity) hC2_pos.le
      have hb := mul_le_mul ha hlogR_le hlogR_nn (by positivity)
      exact hb.trans_eq (by ring)
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    have hβ4 : β ≤ B ^ 4 := hβ_B.trans (by simpa [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ 4))
    have hrew : ((C_2 * Cstar) * B ^ 2) ^ 2 = (C_2 * Cstar) ^ 2 * B ^ 4 := by ring
    rw [hKH_def]; linarith only [hsq, hβ4, hrew]
  have hM_env : ∀ c8 : ℝ, 0 ≤ c8 → c8 ≤ C_8 → 4 * β * Real.sqrt repDim + c8 * (1 + β * repDim) * logR ≤ K_M * B ^ 2 := fun c8 hc8 hle => by
    have h1 : c8 * (1 + β * repDim) * logR ≤ (C_8 * Cstar) * B ^ 2 := by
      have ha := mul_le_mul hle h1βd_B (by positivity) hC8_pos.le
      have hb := mul_le_mul ha hlogR_le hlogR_nn (by positivity)
      exact hb.trans_eq (by ring)
    have h2 : 4 * β * Real.sqrt repDim ≤ 4 * B ^ 2 := by
      have hB2 : B ≤ B ^ 2 := by simpa [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ 2)
      nlinarith only [hβrd_B, hB2]
    rw [hKM_def]; linarith only [h1, h2]
  have hM_poly : ∀ c8 : ℝ, 0 ≤ c8 → c8 ≤ C_8 →
      let m0 := 4 * β * Real.sqrt repDim + c8 * (1 + β * repDim) * logR
      m0 * (1 + m0 ^ 2) ≤ K_M * (1 + K_M ^ 2) * B ^ 6 ∧ m0 * (1 + m0 ^ 3) ≤ K_M * (1 + K_M ^ 3) * B ^ 8 := fun c8 hc8 hle => by
    intro m0
    have hm0_nn : 0 ≤ m0 := by dsimp only [m0]; positivity
    have hm0_le : m0 ≤ K_M * B ^ 2 := hM_env c8 hc8 hle
    have hB4 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
    have hB6 : 1 ≤ B ^ 6 := one_le_pow₀ hB1
    constructor
    · have h2 : 1 + m0 ^ 2 ≤ (1 + K_M ^ 2) * B ^ 4 := by
        have hs := pow_le_pow_left₀ hm0_nn hm0_le 2
        have hrew : (K_M * B ^ 2) ^ 2 = K_M ^ 2 * B ^ 4 := by ring
        linarith only [hs, hrew, hB4]
      exact (mul_le_mul hm0_le h2 (by positivity) (by positivity)).trans_eq (by ring)
    · have h3 : 1 + m0 ^ 3 ≤ (1 + K_M ^ 3) * B ^ 6 := by
        have hs := pow_le_pow_left₀ hm0_nn hm0_le 3
        have hrew : (K_M * B ^ 2) ^ 3 = K_M ^ 3 * B ^ 6 := by ring
        linarith only [hs, hrew, hB6]
      exact (mul_le_mul hm0_le h3 (by positivity) (by positivity)).trans_eq (by ring)
  refine ⟨hH_env, hM_poly, fun c2 c8 hc2 hle2 hc8 hle8 => ?_⟩
  intro m0 h0 e0 dc0 e20 cop0
  have hm := hM_poly c8 hc8 hle8
  have hh_e := hH_env c2 hc2 hle2
  have hB46 : B ^ 4 ≤ B ^ 6 := pow_le_pow_right₀ hB1 (by omega)
  have hB612 : B ^ 6 ≤ B ^ 12 := pow_le_pow_right₀ hB1 (by omega)
  have hB812 : B ^ 8 ≤ B ^ 12 := pow_le_pow_right₀ hB1 (by omega)
  have he_le : e0 ≤ K_E * B ^ 6 := by
    have h1 : h0 ≤ K_H * B ^ 6 := hh_e.trans (mul_le_mul_of_nonneg_left hB46 (by positivity))
    have ha := mul_le_mul_of_nonneg_left hm.1 (by norm_num : (0 : ℝ) ≤ 48)
    have hb' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * (2 * dim))
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ha hb') (by positivity : 0 ≤ 2 * dim)
    dsimp only [e0]; rw [hKE_def]; linarith only [hsum]
  have hdc_le : dc0 ≤ K_dC * B ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_left hm.1 (by positivity : 0 ≤ (2 * dim) * 16)
    dsimp only [dc0]; rw [hKdC_def]; linarith only [h1]
  have he2_le : e20 ≤ K_E2 * B ^ 12 := by
    have h1 : m0 * (1 + m0 ^ 3) ≤ K_M * (1 + K_M ^ 3) * B ^ 12 := hm.2.trans (mul_le_mul_of_nonneg_left hB812 (by positivity))
    have h2 : m0 * (1 + m0 ^ 2) ≤ K_M * (1 + K_M ^ 2) * B ^ 12 := hm.1.trans (mul_le_mul_of_nonneg_left hB612 (by positivity))
    have h3 : m0 * (1 + m0 ^ 2) * e0 ≤ K_M * (1 + K_M ^ 2) * K_E * B ^ 12 :=
      (mul_le_mul hm.1 he_le (by dsimp only [e0]; positivity) (by positivity)).trans_eq (by ring)
    have ha := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 960)
    have hb' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 * dim) * 256)
    have hc := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 16)
    have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb') hc) (by positivity : 0 ≤ 2 * dim)
    dsimp only [e20]; rw [hKE2_def]; linarith only [hsum]
  have hcop_le : cop0 ≤ K_op * B ^ 2 := by
    have hv4 : h + 1 ≤ 2 * B ^ 4 := hv_le.trans (mul_le_mul_of_nonneg_left (by simpa [pow_one] using pow_le_pow_right₀ hB1 (by omega : 1 ≤ 4)) (by norm_num))
    have hrad : h + 1 + 2 * dim * h0 ≤ (2 + 2 * dim * K_H) * B ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hh_e (by positivity : 0 ≤ 2 * dim)
      linarith only [hv4, h1]
    calc cop0 ≤ Real.sqrt ((2 + 2 * dim * K_H) * (B ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hrad, show (B ^ 2) ^ 2 = B ^ 4 by ring])
      _ = K_op * B ^ 2 := by rw [hKop_def, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  exact ⟨he_le, hdc_le, he2_le, hcop_le⟩

private lemma assembly_B_lin_sum_eq_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh0 : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hH : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (M_cut K_cut : ℝ) (m : ℕ) :
    let S : ℕ := R * L
    let eIdx := Fintype.equivFin (CellNoiseIdx M L)
    let d_cont := Fintype.card (CellNoiseIdx M L)
    let U : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ := fun i idx => physActualU M T R L m i (eIdx.symm idx)
    let V : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ := fun i idx => physActualV M T A₁ A₂ R L m i (eIdx.symm idx)
    let E := physModeE29 M (h := h) C T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m
    let f_i := fun i : OrderedModeIdx M M_cut K_cut => physModeF M T S m i
    let g_i := fun i : OrderedModeIdx M M_cut K_cut => physModeG M T A₁ A₂ S m i
    let dSf := fun i : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg := fun i : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
      if orderedModeFreq j < orderedModeFreq i then 2 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
    (∑ i, ∑ j, w i j *
      ((h + 1) * (∑ n : Fin d_cont, U i n * U j n) * (∫ ω, E true true i j ω ∂(jointCellMeasure M C)) +
       (h + 1) * (∑ n : Fin d_cont, V i n * V j n) * (∫ ω, E false false i j ω ∂(jointCellMeasure M C)) +
       (h + 1) * (∑ n : Fin d_cont, V i n * U j n) * (∫ ω, E false true i j ω ∂(jointCellMeasure M C)) +
       (h + 1) * (∑ n : Fin d_cont, U i n * V j n) * (∫ ω, E true false i j ω ∂(jointCellMeasure M C)))) =
    ∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      w i j *
      ((h + 1) * (∑ idx : CellNoiseIdx M L, physActualU M T R L m i idx * physActualU M T R L m j idx) *
        (ringExpect M C (ringFieldCurrent M C
            (endpointAvgBracketField (g_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).1
            (endpointAvgBracketField (g_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).2) +
         ringExpect M C (jointDerivRDet M C T (g_i i) (dSg i) (dSg j)
            (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2)) +
       (h + 1) * (∑ idx : CellNoiseIdx M L, physActualV M T A₁ A₂ R L m i idx * physActualV M T A₁ A₂ R L m j idx) *
        (ringExpect M C (ringFieldCurrent M C
            (endpointAvgBracketField (f_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).1
            (endpointAvgBracketField (f_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).2) +
         ringExpect M C (jointDerivRDet M C T (f_i i) (dSf i) (dSf j)
            (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2)) +
       (h + 1) * (∑ idx : CellNoiseIdx M L, physActualV M T A₁ A₂ R L m i idx * physActualU M T R L m j idx) *
        (ringExpect M C (ringFieldCurrent M C
            (endpointAvgBracketField (f_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).1
            (endpointAvgBracketField (f_i i) (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2).2) +
         ringExpect M C (jointDerivRDet M C T (f_i i) (dSf i) (dSg j)
            (discreteGradField S (g_i j)).1 (discreteGradField S (g_i j)).2)) +
       (h + 1) * (∑ idx : CellNoiseIdx M L, physActualU M T R L m i idx * physActualV M T A₁ A₂ R L m j idx) *
        (ringExpect M C (ringFieldCurrent M C
            (endpointAvgBracketField (g_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).1
            (endpointAvgBracketField (g_i i) (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2).2) +
         ringExpect M C (jointDerivRDet M C T (g_i i) (dSg i) (dSf j)
            (discreteGradField S (f_i j)).1 (discreteGradField S (f_i j)).2))) := by
  intro S eIdx d_cont U V E f_i g_i dSf dSg w
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  let hf : ∀ i x, IsInLieAlg M (f_i i x) := fun i _ =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
  let hg : ∀ i x, IsInLieAlg M (g_i i x) := fun i _ =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _
      (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
        (Submodule.subset_span ⟨i.1, rfl⟩)))
  have hf_bdry : ∀ i x, x ∈ cellBoundary S → f_i i x = 0 := fun i x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hg_bdry : ∀ i x, x ∈ cellBoundary S → g_i i x = 0 := fun i x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hUV_rew : ∀ (W₁ W₂ : OrderedModeIdx M M_cut K_cut → CellNoiseIdx M L → ℝ) (i j : OrderedModeIdx M M_cut K_cut),
      (∑ n : Fin d_cont, W₁ i (eIdx.symm n) * W₂ j (eIdx.symm n)) = ∑ idx : CellNoiseIdx M L, W₁ i idx * W₂ j idx :=
    fun W₁ W₂ i j => Equiv.sum_comp eIdx.symm (fun idx => W₁ i idx * W₂ j idx)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hEgg_m := assembly_B_lin_mean_eq_29 M hM hβ hh0 hR hL C T hskew horth hexp hH (g_i i) (g_i j) (hg i) (hg_bdry i) (dSg i) (dSg j)
  have hEff_m := assembly_B_lin_mean_eq_29 M hM hβ hh0 hR hL C T hskew horth hexp hH (f_i i) (f_i j) (hf i) (hf_bdry i) (dSf i) (dSf j)
  have hEfg_m := assembly_B_lin_mean_eq_29 M hM hβ hh0 hR hL C T hskew horth hexp hH (f_i i) (g_i j) (hf i) (hf_bdry i) (dSf i) (dSg j)
  have hEgf_m := assembly_B_lin_mean_eq_29 M hM hβ hh0 hR hL C T hskew horth hexp hH (g_i i) (f_i j) (hg i) (hg_bdry i) (dSg i) (dSf j)
  have hUU := hUV_rew (physActualU M T R L m) (physActualU M T R L m) i j
  have hVV := hUV_rew (physActualV M T A₁ A₂ R L m) (physActualV M T A₁ A₂ R L m) i j
  have hVU := hUV_rew (physActualV M T A₁ A₂ R L m) (physActualU M T R L m) i j
  have hUV := hUV_rew (physActualU M T R L m) (physActualV M T A₁ A₂ R L m) i j
  dsimp only [E, physModeE29]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hEgg_m, hEff_m, hEfg_m, hEgf_m, hUU, hVV, hVU, hUV]

private lemma assembly_B_blk_cn_mono_29
    {β dim repDim logR C_8n C_8 C_2n C_2 K_cut L : ℝ}
    (hβ : 0 < β) (hdim : 0 ≤ dim) (hrep : 0 ≤ repDim) (hlogR_nn : 0 ≤ logR)
    (hC8n_pos : 0 < C_8n) (hC8n_le : C_8n ≤ C_8) (hC2n_pos : 0 < C_2n) (hC2n_le : C_2n ≤ C_2)
    (_hK_nn : 0 ≤ K_cut) (_hL_nn : 0 ≤ L) (isG_i isG_j : Bool) :
    let M_n := 4 * β * Real.sqrt repDim + C_8n * (1 + β * repDim) * logR
    let H_n := β + (C_2n * (1 + β * repDim) * logR) ^ 2
    let E_n := (2 * dim) * (48 * M_n * (1 + M_n ^ 2) + 8 * (2 * dim) * H_n)
    let M_c := 4 * β * Real.sqrt repDim + C_8 * (1 + β * repDim) * logR
    let H_c := β + (C_2 * (1 + β * repDim) * logR) ^ 2
    let E_c := (2 * dim) * (48 * M_c * (1 + M_c ^ 2) + 8 * (2 * dim) * H_c)
    20000000000 * dim * E_n ^ 2 * (if isG_i then (2 : ℝ) else 1) ^ 2 * (if isG_j then (2 : ℝ) else 1) ^ 2 *
      ((K_cut + 1) / L) ^ 2 ≤
    20000000000 * dim * E_c ^ 2 * (if isG_i then (2 : ℝ) else 1) ^ 2 * (if isG_j then (2 : ℝ) else 1) ^ 2 *
      ((K_cut + 1) / L) ^ 2 := by
  intro M_n H_n E_n M_c H_c E_c
  have hMle : M_n ≤ M_c := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC8n_le (by positivity : 0 ≤ 1 + β * repDim)) hlogR_nn
    dsimp only [M_n, M_c]; linarith only [h1]
  have hHle : H_n ≤ H_c := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2n_le (by positivity : 0 ≤ 1 + β * repDim)) hlogR_nn
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    dsimp only [H_n, H_c]; linarith only [h2]
  have hM_n_nn : 0 ≤ M_n := by dsimp only [M_n]; positivity
  have hMsq : 1 + M_n ^ 2 ≤ 1 + M_c ^ 2 := by
    have hsq := pow_le_pow_left₀ hM_n_nn hMle 2; linarith only [hsq]
  have hEle : E_n ≤ E_c := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hm1 := mul_le_mul hMle hMsq (by positivity) (hM_n_nn.trans hMle)
    have h1 := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 48)
    have h2 := mul_le_mul_of_nonneg_left hHle (by positivity : 0 ≤ 8 * (2 * dim))
    linarith only [h1, h2]
  have hsq := pow_le_pow_left₀ (by dsimp only [E_n, M_n, H_n]; positivity) hEle 2
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 20000000000 * dim))
    (by cases isG_i <;> cases isG_j <;> positivity : 0 ≤ (if isG_i then (2 : ℝ) else 1) ^ 2 * (if isG_j then (2 : ℝ) else 1) ^ 2 * ((K_cut + 1) / L) ^ 2)
  linarith only [h1]

private lemma assembly_fields_1_to_7_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh0 : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    [IsProbabilityMeasure (jointCellMeasure M C)]
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hT_cas : ∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
        (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut)
    (hH : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T)) (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK_lt_piL : K_cut < Real.pi * (L : ℝ))
    (h128 : 128 * Real.pi * (m : ℝ) / M_cut ≤ 1)
    (h128T : (128 * Real.pi * (m : ℝ)) ^ 2 * annulus2PiT M_cut K_cut ≤ M_cut ^ 2)
    (h128T1 : 128 * Real.pi * (m : ℝ) / M_cut * annulus2PiT M_cut K_cut ≤ 1)
    (hmT : (m : ℝ) * annulus2PiT M_cut K_cut ≤ (L : ℝ)) :
    let dir := physModeDir29 M hR hL T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m
    let alg := concreteScoreDerivAlgebra M hM hβ hh0 hR hL C T hskew horth hexp hH dir
    let A_coords : Fin 2 × Fin M.dim → ℝ := fun j => frobInner (T j.2) (if j.1 = 0 then A₁ else A₂)
    let J_A := jointCurrentOfField M C h T (fun _ => A₁) (fun _ => A₂) (fun _ => A_coords)
    let eIdx := Fintype.equivFin (CellNoiseIdx M L)
    let d_cont := Fintype.card (CellNoiseIdx M L)
    let U : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ :=
      fun i idx => physActualU M T R L m i (eIdx.symm idx)
    let V : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ :=
      fun i idx => physActualV M T A₁ A₂ R L m i (eIdx.symm idx)
    let Csyn : ℝ := (1 + 128 * Real.pi * (m : ℝ) / M_cut) ^ 2
    alg.Smooth J_A ∧
    MemLp J_A 2 (jointCellMeasure M C) ∧
    MemLp (fun ω => ∑ i : OrderedModeIdx M M_cut K_cut, orderedScoreTerm alg (false, i) (true, i) ω) 2 (jointCellMeasure M C) ∧
    pinnedCellHessian M C A₁ A₂ =
      (h + 1) - ∫ ω, (J_A ω - ∫ ω', J_A ω' ∂(jointCellMeasure M C)) ^ 2 ∂(jointCellMeasure M C) ∧
    (∀ z : OrderedModeIdx M M_cut K_cut → ℝ,
      (∑ n : Fin d_cont, (∑ i, z i * U i n) ^ 2) ≤ Csyn * ∑ i, (z i) ^ 2) ∧
    Csyn * (∑ i, ∑ n : Fin d_cont, (V i n) ^ 2) ≤
      cutoffIntegral m * (M.cG / 2) * annulus2PiT M_cut K_cut + (3 * M.cG / 2 + 4 * (40 * Real.pi * M.cG + M.cG)) := by
  intro dir alg A_coords J_A eIdx d_cont U V Csyn
  have hT_nn : 0 ≤ annulus2PiT M_cut K_cut := Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact jointSmoothPoly_jointCurrentOfField M hM hβ hh0 hR C T hskew horth hexp hH _ _ _
  · exact jointSmoothPoly_memLp_two M hR hL C
      (jointSmoothPoly_jointCurrentOfField M hM hβ hh0 hR C T hskew horth hexp hH _ _ _)
  · refine jointSmoothPoly_memLp_two M hR hL C (jointSmoothPoly_sum M R L Finset.univ _ fun i _ => ?_)
    unfold orderedScoreTerm
    exact alg.smooth_sub (alg.smooth_mul (alg.smooth_Z (false, i)) (alg.smooth_Z (true, i)))
      (alg.smooth_D (false, i) (alg.smooth_Z (true, i)))
  · have htv := concrete_pinnedCellHessian_eq_v_sub_var_joint M hM hβ hh0 hR hL C T hskew horth hexp hH A_coords
    have hlc : (linCombPair T A_coords).1 = A₁ ∧ (linCombPair T A_coords).2 = A₂ := by
      unfold linCombPair A_coords
      exact ⟨(eq_sum_frobInner_of_mem_span M T horth hA₁).symm, (eq_sum_frobInner_of_mem_span M T horth hA₂).symm⟩
    have hsum1 : (∑ j : Fin 2 × Fin M.dim, (A_coords j) ^ 2) = 1 := by
      have := linCombPair_frobNormSq T horth A_coords
      rw [hlc.1, hlc.2, hunit] at this; exact this.symm
    dsimp only at htv; rw [hlc.1, hlc.2, hsum1, mul_one] at htv; exact htv
  · intro z
    have heq : (∑ n : Fin d_cont, (∑ i : OrderedModeIdx M M_cut K_cut, z i * U i n) ^ 2) =
        ∑ idx : CellNoiseIdx M L, (∑ i : OrderedModeIdx M M_cut K_cut, z i * physActualU M T R L m i idx) ^ 2 :=
      Equiv.sum_comp eIdx.symm (fun idx => (∑ i : OrderedModeIdx M M_cut K_cut, z i * physActualU M T R L m i idx) ^ 2)
    rw [heq]
    exact physActualU_parseval_synthesis M T horth (m := m) hR hL hM_pos hK_lt_piL z
  · have heq : (∑ i : OrderedModeIdx M M_cut K_cut, ∑ n : Fin d_cont, (V i n) ^ 2) =
        ∑ i : OrderedModeIdx M M_cut K_cut, ∑ idx : CellNoiseIdx M L, (physActualV M T A₁ A₂ R L m i idx) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Equiv.sum_comp eIdx.symm (fun idx => (physActualV M T A₁ A₂ R L m i idx) ^ 2)
    rw [heq]
    have hV := physActualV_norm_sq_le M T hskew horth hclosed hT_cas (m := m) hR hL hM_pos h128T hmT A₁ A₂ hA₁ hA₂ hunit
    set x : ℝ := 128 * Real.pi * (m : ℝ) / M_cut
    have hx_nn : 0 ≤ x := by positivity
    have hI_le1 : cutoffIntegral m ≤ 1 := (cutoffIntegral_bounds_29 m).2
    have hI_nn : 0 ≤ cutoffIntegral m := (cutoffIntegral_bounds_29 m).1
    have hCsyn_le4 : Csyn ≤ 4 := by dsimp only [Csyn]; nlinarith only [hx_nn, h128]
    have hCsyn_sub : (Csyn - 1) * (cutoffIntegral m * (M.cG / 2) * annulus2PiT M_cut K_cut) ≤ 3 * M.cG / 2 := by
      have h1 : Csyn - 1 ≤ 3 * x := by dsimp only [Csyn]; nlinarith only [hx_nn, h128]
      have hcG_pos := M.cG_pos
      have h2 : cutoffIntegral m * (M.cG / 2) * annulus2PiT M_cut K_cut ≤ (M.cG / 2) * annulus2PiT M_cut K_cut :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hI_le1 (by positivity)).trans_eq (one_mul _)) hT_nn
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : 3 * x * ((M.cG / 2) * annulus2PiT M_cut K_cut) = (3 * M.cG / 2) * (x * annulus2PiT M_cut K_cut) := by ring
      have h5 : (3 * M.cG / 2) * (x * annulus2PiT M_cut K_cut) ≤ 3 * M.cG / 2 := by nlinarith only [h128T1, hcG_pos]
      linarith only [h3, h4, h5]
    have hmul := mul_le_mul_of_nonneg_left hV (sq_nonneg (1 + x))
    have hC0 : Csyn * (40 * Real.pi * M.cG + M.cG) ≤ 4 * (40 * Real.pi * M.cG + M.cG) :=
      mul_le_mul_of_nonneg_right hCsyn_le4 (by have := M.cG_pos; have := Real.pi_pos; positivity)
    dsimp only [Csyn] at hCsyn_sub hC0 ⊢
    linarith only [hmul, hCsyn_sub, hC0]

set_option maxHeartbeats 400000 in
/-- Packages ALL physical bounds into `ConcreteJointCellDerivBounds M T b` (`b = max b₀ 30`)
from ONLY `LiuPinnedCellInputs`! -/
public theorem concreteJointCellDerivBounds_of_liu_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (L_in : LiuPinnedCellInputs)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hT_cas : ∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
        (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut) :
    ∃ (b : ℕ), 1 ≤ b ∧ Nonempty (ConcreteJointCellDerivBounds M T b) := by
  obtain ⟨b₀, hb₀_pos, hBP_all⟩ := bracketpair_L2_sum_le_of_liu_6_5 M hM L_in
  let b : ℕ := max b₀ 30
  have hb30 : 30 ≤ b := le_max_right _ _
  have hb_ge_b0 : b₀ ≤ b := le_max_left _ _
  obtain ⟨C_W, B0_W, C_2w, hBP_spec⟩ := hBP_all b hb_ge_b0
  obtain ⟨C_1b, C_2b, hBlin_spec⟩ := B_lin_physical_le M hM L_in
  obtain ⟨C_2d, hColD_spec⟩ := eq_res2_RDet_column_le M hM L_in
  obtain ⟨C_8n, C_2n, hColN_spec⟩ := eq_res2_RNoise_column_le M hM L_in
  obtain ⟨C_2c, C_8c, hCov_spec⟩ := phys_covclaim_err_le_29 M hM L_in
  obtain ⟨C_234, C_834, hB34_spec⟩ := phys_B34_err_le_29 M hM L_in
  obtain ⟨C_25, C_85, hB5_spec⟩ := phys_B5_le_29 M hM L_in
  -- Uniform opaque constants `C_1, C_2, C_8, Cstar, K_H..B0_deriv` (zero nested `let` expansion!)
  obtain ⟨C_1, hC1_def⟩ : ∃ x : ℝ, x = max C_1b 1 := ⟨_, rfl⟩
  obtain ⟨C_2, hC2_def⟩ : ∃ x : ℝ, x = max (max (max C_2w C_2b) (max C_2d C_2n)) (max (max C_2c C_234) (max C_25 1)) := ⟨_, rfl⟩
  obtain ⟨C_8, hC8_def⟩ : ∃ x : ℝ, x = max (max C_8n C_8c) (max (max C_834 C_85) 1) := ⟨_, rfl⟩
  have hC1_pos : 0 < C_1 := by rw [hC1_def]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC2_pos : 0 < C_2 := by rw [hC2_def]; exact lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC8_pos : 0 < C_8 := by rw [hC8_def]; exact lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC1b_le : C_1b ≤ C_1 := by rw [hC1_def]; exact le_max_left _ _
  have hC2w_le : C_2w ≤ C_2 := by rw [hC2_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC2b_le : C_2b ≤ C_2 := by rw [hC2_def]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC2d_le : C_2d ≤ C_2 := by rw [hC2_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hC2n_le : C_2n ≤ C_2 := by rw [hC2_def]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hC2c_le : C_2c ≤ C_2 := by rw [hC2_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC234_le : C_234 ≤ C_2 := by rw [hC2_def]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC25_le : C_25 ≤ C_2 := by rw [hC2_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC8n_le : C_8n ≤ C_8 := by rw [hC8_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hC8c_le : C_8c ≤ C_8 := by rw [hC8_def]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hC834_le : C_834 ≤ C_8 := by rw [hC8_def]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC85_le : C_85 ≤ C_8 := by rw [hC8_def]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  let Cstar : ℝ := 8 * Real.pi / (M.cG / 2) + 2
  have hCstar_ge2 : 2 ≤ Cstar := by dsimp only [Cstar]; have := M.cG_pos; have := Real.pi_pos; linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) Real.pi_pos.le) (half_pos M.cG_pos).le]
  have hCstar_nn : 0 ≤ Cstar := by linarith only [hCstar_ge2]
  obtain ⟨K_H, hKH_def⟩ : ∃ x : ℝ, x = 1 + (C_2 * Cstar) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K_M, hKM_def⟩ : ∃ x : ℝ, x = 4 + C_8 * Cstar := ⟨_, rfl⟩
  obtain ⟨K_E, hKE_def⟩ : ∃ x : ℝ, x = (2 * (M.dim : ℝ)) * (48 * K_M * (1 + K_M ^ 2) + 8 * (2 * (M.dim : ℝ)) * K_H) := ⟨_, rfl⟩
  obtain ⟨K_dC, hKdC_def⟩ : ∃ x : ℝ, x = (2 * (M.dim : ℝ)) * 16 * K_M * (1 + K_M ^ 2) := ⟨_, rfl⟩
  obtain ⟨K_E2, hKE2_def⟩ : ∃ x : ℝ, x = (2 * (M.dim : ℝ)) * (960 * K_M * (1 + K_M ^ 3) + (2 * (M.dim : ℝ)) * 256 * K_M * (1 + K_M ^ 2) + 16 * K_M * (1 + K_M ^ 2) * K_E) := ⟨_, rfl⟩
  obtain ⟨K_op, hKop_def⟩ : ∃ x : ℝ, x = Real.sqrt (2 + 2 * (M.dim : ℝ) * K_H) := ⟨_, rfl⟩
  obtain ⟨K_cov, hKcov_def⟩ : ∃ x : ℝ, x = 16 * Real.pi * M.cG + 512 * Real.pi * (M.dim : ℝ) + (M.dim : ℝ) +
    2 * 10 ^ 9 * (M.dim : ℝ) * (K_H + K_M * (1 + K_M ^ 2)) + 10 ^ 6 * (M.dim : ℝ) * K_E * K_op + 1 := ⟨_, rfl⟩
  obtain ⟨K_rem_err, hKrem_def⟩ : ∃ x : ℝ, x = 10 ^ 18 * ((M.dim : ℝ) ^ 3 + (M.dim : ℝ) ^ 2 + 1) *
    (C_1 * Cstar + K_H + K_H ^ 2 + K_M * (1 + K_M ^ 2) + K_M * (1 + K_M ^ 3) +
     K_E ^ 2 + (K_E2 + (M.dim : ℝ) * K_E) * K_op + K_E * K_dC + 100) + 1 := ⟨_, rfl⟩
  obtain ⟨B0_deriv, hB0_def⟩ : ∃ x : ℝ, x = max (max B0_W (400 * Real.pi + 16)) (max K_cov K_rem_err) := ⟨_, rfl⟩
  have hKH_nn : 0 ≤ K_H := by rw [hKH_def]; positivity
  have hKM_nn : 0 ≤ K_M := by rw [hKM_def]; positivity
  have hKE_nn : 0 ≤ K_E := by rw [hKE_def]; positivity
  have hKdC_nn : 0 ≤ K_dC := by rw [hKdC_def]; positivity
  have hKE2_nn : 0 ≤ K_E2 := by rw [hKE2_def]; positivity
  have hKop_nn : 0 ≤ K_op := by rw [hKop_def]; exact Real.sqrt_nonneg _
  have hKcov_pos : 0 < K_cov := by rw [hKcov_def]; have := M.cG_pos; have := Real.pi_pos; positivity
  refine ⟨b, by omega, ⟨
    { C_eps := K_cov
      hC_eps := hKcov_pos.le
      C_V_err := 3 * M.cG / 2 + 4 * (40 * Real.pi * M.cG + M.cG)
      hC_V_err := by have := M.cG_pos; have := Real.pi_pos; positivity
      C_rem := 128 * (M.dim : ℝ) ^ 2 + 4 * (48 * 10 ^ 11 * (M.dim : ℝ) ^ 2 * (3 * C_W)) + 100
      hC_rem := by have := hBP_spec.1; positivity
      B0_deriv := B0_deriv
      hB0_deriv := by rw [hB0_def]; exact le_trans hBP_spec.2.1 (le_trans (le_max_left _ _) (le_max_left _ _))
      cell_bounds := fun B0 hB0 β hβ R L hR hL h hh1 hhB hH hRL hLbig hlogh C A₁ A₂ hA₁ hA₂ hunit => by
        let B := max B0 (1 + β * (M.repDim : ℝ))
        have hB0_le_B : B0 ≤ B := le_max_left _ _
        have hB0_W : B0_W ≤ B0 := by rw [hB0_def] at hB0; exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB0
        have hB400 : 400 * Real.pi + 16 ≤ B := by rw [hB0_def] at hB0; exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hB0.trans hB0_le_B)
        have hKrem_B : K_rem_err ≤ B := by rw [hB0_def] at hB0; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hB0.trans hB0_le_B)
        have h1βd_B : 1 + β * (M.repDim : ℝ) ≤ B := le_max_right _ _
        have hβ_B : β ≤ B := by
          have hd1 : (1 : ℝ) ≤ (M.repDim : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt M.repDim_pos)
          nlinarith only [h1βd_B, hd1, hβ]
        have hβrd_B : β * Real.sqrt (M.repDim : ℝ) ≤ B := by
          have hrt : Real.sqrt (M.repDim : ℝ) ≤ (M.repDim : ℝ) := by
            have hd1 : (1 : ℝ) ≤ (M.repDim : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt M.repDim_pos)
            calc Real.sqrt (M.repDim : ℝ) ≤ Real.sqrt ((M.repDim : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hd1])
              _ = (M.repDim : ℝ) := Real.sqrt_sq (by positivity)
          nlinarith only [h1βd_B, hrt, hβ]
        let M_cut := B ^ b
        let K_cut := (L : ℝ) / B ^ (4 * b)
        let m := Nat.ceil (B ^ 4)
        let I_chi := cutoffIntegral m
        let v := h + 1
        let T_ann := annulus2PiT M_cut K_cut
        let S : ℕ := R * L
        let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
        obtain ⟨hB16, hm_le, hT_nn, hT_le, hM_pos, hK_nn, hMm8, h128, h128T, h128T1, hmT, h2MK,
          halias, hK_lt_piL, hKL1, hKL_B, hα_B, hK1L_B, hlogR_le, hBpow40, hBpow20, hBpow10⟩ :=
          phys_scale_bounds_29 hb30 hR hL hB400 hh1 hhB hRL hLbig hlogh
        have hMm4 : 4 * Real.pi * (m : ℝ) ≤ M_cut := by
          have h0 : 0 ≤ 4 * Real.pi * (m : ℝ) := by positivity
          linarith only [hMm8, h0]
        have hB1 : 1 ≤ B := by linarith only [hB16]
        have hBpos : 0 < B := by linarith only [hB1]
        have hS : 1 ≤ S := Nat.mul_pos hR hL
        have hh0 : 0 ≤ h := by linarith only [hh1]
        have hv_pos : 0 < v := by dsimp only [v]; linarith only [hh1]
        have hv_ge2 : 2 ≤ v := by dsimp only [v]; linarith only [hh1]
        have hv_le : v ≤ 2 * B := by dsimp only [v]; linarith only [hhB, hB1]
        have hlogR_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
        have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
        have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
        -- Envelope bounds on `H_sc, M_sc, E_sc, dC_sc, E2_sc, C_op` for ANY `c2 ≤ C_2, c8 ≤ C_8`!
        obtain ⟨hH_env, hM_poly, hE_env⟩ := assembly_env_bounds_29 hβ (Nat.cast_nonneg M.dim) (Nat.cast_nonneg M.repDim)
          hB1 hv_le hβ_B h1βd_B hβrd_B hlogR_nn hlogR_le hC2_pos hC8_pos hCstar_nn hKH_nn hKM_nn hKE_nn
          hKH_def hKM_def hKE_def hKdC_def hKE2_def hKop_def
        -- Build concrete `ScoreDerivAlgebra`, `J_A`, `d_cont`, `U`, `V`, `Csyn`!
        let dir := physModeDir29 M hR hL T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m
        let alg := concreteScoreDerivAlgebra M hM hβ hh0 hR hL C T hskew horth hexp hH dir
        let A_coords : Fin 2 × Fin M.dim → ℝ := fun j => frobInner (T j.2) (if j.1 = 0 then A₁ else A₂)
        let J_A := jointCurrentOfField M C h T (fun _ => A₁) (fun _ => A₂) (fun _ => A_coords)
        let eIdx := Fintype.equivFin (CellNoiseIdx M L)
        let d_cont := Fintype.card (CellNoiseIdx M L)
        let U : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ :=
          fun i idx => physActualU M T R L m i (eIdx.symm idx)
        let V : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ :=
          fun i idx => physActualV M T A₁ A₂ R L m i (eIdx.symm idx)
        let Csyn : ℝ := (1 + 128 * Real.pi * (m : ℝ) / M_cut) ^ 2
        have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
        have hK1L_nn : 0 ≤ (K_cut + 1) / (L : ℝ) := by positivity
        obtain ⟨hf1, hf2, hf3, hf4, hf6, hf7⟩ := assembly_fields_1_to_7_29 M hM hβ hh0 hR hL C T
          hskew horth hexp hclosed hT_cas hH A₁ A₂ hA₁ hA₂ hunit hM_pos hK_lt_piL h128 h128T h128T1 hmT
        refine ⟨alg, J_A, d_cont, U, V, Csyn, hf1, hf2, hf3, hf4, ?_, hf6, hf7, ?_⟩
        · -- 5. `eq:covclaim` via `phys_covclaim_err_le_29`!
          have hcov := hCov_spec.2.2 β h hβ hh0 R L m hR hL C T hskew horth hexp hspan hclosed hT_cas hH
            A₁ A₂ hA₁ hA₂ hunit hM_pos hK_nn hMm4 hKL1
          have hC2c_pos := hCov_spec.1; have hC8c_pos := hCov_spec.2.1
          have hHc := hH_env C_2c hC2c_pos.le hC2c_le
          have hMc := (hM_poly C_8c hC8c_pos.le hC8c_le).1
          have hEc := hE_env C_2c C_8c hC2c_pos.le hC2c_le hC8c_pos.le hC8c_le
          have hS_ge_L : (L : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left L (by omega)
          have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
          exact hcov.trans (assembly_covclaim_alg_29 M.cG_pos (Nat.cast_nonneg M.dim) hB16 hv_le (Nat.cast_nonneg m) hm_le
            hL_pos hS_ge_L hT_nn hT_le hKL_B hα_nn hα_B hBpow40 hBpow10
            (by positivity) (by positivity) (by positivity) (Real.sqrt_nonneg _)
            hKH_nn hKM_nn hKE_nn hKop_nn hHc hMc hEc.1 hEc.2.2.2 hKcov_def)
        · -- 8. Ordered five-term remainder via `assembly_five_term_eqs_29`!
          let E := physModeE29 M (h := h) C T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ M_cut K_cut m
          let Err := physModeErr34_29 M hM hβ hh0 hR hL C T hskew horth hexp hclosed hH A₁ A₂ hA₁ hA₂ M_cut K_cut m
          -- Bound 8a: `B_lin ≤ 1 * (v * T_ann² + v²)` via `B_lin_physical_le`!
          have hB_lin :
              let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
                if orderedModeFreq j < orderedModeFreq i then 2 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
              (∑ i, ∑ j, w i j *
                ((h + 1) * (∑ n : Fin d_cont, U i n * U j n) * (∫ ω, E true true i j ω ∂(jointCellMeasure M C)) +
                 (h + 1) * (∑ n : Fin d_cont, V i n * V j n) * (∫ ω, E false false i j ω ∂(jointCellMeasure M C)) +
                 (h + 1) * (∑ n : Fin d_cont, V i n * U j n) * (∫ ω, E false true i j ω ∂(jointCellMeasure M C)) +
                 (h + 1) * (∑ n : Fin d_cont, U i n * V j n) * (∫ ω, E true false i j ω ∂(jointCellMeasure M C)))) ≤ v * T_ann ^ 2 + v ^ 2 := by
            intro w
            rw [assembly_B_lin_sum_eq_29 M hM hβ hh0 hR hL C T hskew horth hexp hclosed hH A₁ A₂ hA₁ hA₂ M_cut K_cut m]
            have hbl := hBlin_spec.2.2 β h hβ hh0 R L m hR hL C T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ hunit hM_pos hK_nn hMm4 halias hKL1
            have hHb := hH_env C_2b hBlin_spec.2.1.le hC2b_le
            have hlogS_nn : 0 ≤ Real.log (2 + (S : ℝ)) := Real.log_nonneg (by have hS1 : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS; linarith only [hS1])
            exact hbl.trans (assembly_B_lin_alg_29 hb30 (Nat.cast_nonneg M.dim) hB16 hv_ge2 (Nat.cast_nonneg m) hm_le
              hBlin_spec.1.le hC1b_le hC1_pos hCstar_nn (by positivity) h1βd_B hlogS_nn hRL
              (by positivity) hHb (by positivity) hα_B hT_nn hT_le hBpow40
              hKH_nn hKM_nn hKE_nn hKdC_nn hKE2_nn hKop_nn hKrem_B hKrem_def)
          -- Bound 8b: Unified `B_ff, B_gg, B_gf, B_fg` via `phys_B_block_L2_le_29`!
          let B_blk_val : ℝ := 48 * 10 ^ 11 * (M.dim : ℝ) ^ 2 * (3 * C_W * v ^ 2) + 1
          have hB_blk : ∀ isG_i isG_j : Bool,
              let w_ij : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
                if isG_i then (if isG_j then orderedModeFreq i * orderedModeFreq j else orderedModeFreq i / orderedModeFreq j)
                else (if isG_j then orderedModeFreq j / orderedModeFreq i else (orderedModeFreq i * orderedModeFreq j)⁻¹)
              (∑ p ∈ (Finset.univ : Finset (OrderedModeIdx M M_cut K_cut × OrderedModeIdx M M_cut K_cut)).filter
                (fun p => orderedModeFreq p.2 ≤ orderedModeFreq p.1),
                w_ij p.1 p.2 * ∫ ω, (E isG_i isG_j p.1 p.2 ω) ^ 2 ∂(jointCellMeasure M C)) ≤ B_blk_val := by
            intro isG_i isG_j w_ij
            have hcol_mem : ∀ (isG : Bool) (i : OrderedModeIdx M M_cut K_cut),
                (if isG then physModeGColor M T A₁ A₂ i else T i.1) ∈ Submodule.span ℝ (Set.range T) := fun isG i => by
              cases isG
              · exact Submodule.subset_span ⟨i.1, rfl⟩
              · exact matAd_mem_span_of_closed T hclosed
                  (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
                  (Submodule.subset_span ⟨i.1, rfl⟩)
            have hcol_norm : ∀ (isG : Bool) (i : OrderedModeIdx M M_cut K_cut),
                frobNormSq (if isG then physModeGColor M T A₁ A₂ i else T i.1) ≤ (if isG then (2 : ℝ) else 1) ^ 2 := fun isG i => by
              cases isG
              · unfold frobNormSq; simp [horth]
              · exact (frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos i).trans_eq (by norm_num : (4 : ℝ) = 2 ^ 2)
            have hH_mono : ∀ c : ℝ, 0 < c → c ≤ C_2 →
                β + (c * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 ≤
                β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 := fun c hc hcle => by
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle
                (by positivity : 0 ≤ 1 + β * (M.repDim : ℝ))) hlogR_nn
              have h2 := pow_le_pow_left₀ (by positivity) h1 2; linarith only [h2]
            have hblk_raw := phys_B_block_L2_le_29 M hM hβ hh1 hR hL C T hskew horth hexp hclosed hH A₁ A₂ hA₁ hA₂ hunit
              hM_pos hK_nn hBP_spec.1 hC2_pos hC8_pos isG_i isG_j
              (by
                have hbp := hBP_spec.2.2.2 B0 hB0_W β hβ R L hR hL C h hh1 hhB hH hRL hLbig hlogh hMm8 h2MK
                  T hskew horth hexp hspan hclosed isG_i isG_j
                  (fun i => if isG_i then physModeGColor M T A₁ A₂ i else T i.1)
                  (fun j => if isG_j then physModeGColor M T A₁ A₂ j else T j.1)
                  (hcol_mem isG_i) (hcol_mem isG_j)
                  (C_i := if isG_i then (2 : ℝ) else 1) (C_j := if isG_j then (2 : ℝ) else 1)
                  (by cases isG_i <;> norm_num) (by cases isG_j <;> norm_num)
                  (hcol_norm isG_i) (hcol_norm isG_j)
                have hHle := hH_mono C_2w hBP_spec.2.2.1 hC2w_le
                refine hbp.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))) (by cases isG_i <;> cases isG_j <;> positivity))
                have h1 := mul_le_mul_of_nonneg_left hHle (by positivity : 0 ≤ 2 * (M.dim : ℝ)); linarith only [h1])
              (fun j ω_ring => by
                have hcd := hColD_spec.2 β hβ R L m hR hL C T hskew horth hexp hM_pos hK_nn hMm4 hK_lt_piL hKL1
                  isG_i isG_j (fun i => if isG_i then physModeGColor M T A₁ A₂ i else T i.1)
                  (hcol_mem isG_i) (fun a k σ => by cases isG_i <;> rfl)
                  (if isG_i then (2 : ℝ) else 1) (by cases isG_i <;> norm_num) (hcol_norm isG_i)
                  j (if isG_j then physModeGColor M T A₁ A₂ j else T j.1)
                  (hcol_mem isG_j j) (if isG_j then (2 : ℝ) else 1) (by cases isG_j <;> norm_num) (hcol_norm isG_j j) ω_ring
                have hHle := hH_mono C_2d hColD_spec.1 hC2d_le
                refine hcd.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hHle (by cases isG_i <;> cases isG_j <;> positivity)) 2))
              (fun j => by
                have hcn := hColN_spec.2.2 β h hβ hh0 R L m hR hL C T hskew horth hexp hspan hclosed hH hM_pos hK_nn hMm4 hKL1
                  isG_i isG_j (fun i => if isG_i then physModeGColor M T A₁ A₂ i else T i.1)
                  (hcol_mem isG_i) (if isG_i then (2 : ℝ) else 1) (by cases isG_i <;> norm_num) (hcol_norm isG_i)
                  j (if isG_j then physModeGColor M T A₁ A₂ j else T j.1)
                  (hcol_mem isG_j j) (if isG_j then (2 : ℝ) else 1) (by cases isG_j <;> norm_num) (hcol_norm isG_j j)
                refine hcn.trans (assembly_B_blk_cn_mono_29 hβ (Nat.cast_nonneg M.dim) (Nat.cast_nonneg M.repDim)
                  hlogR_nn hColN_spec.1 hC8n_le hColN_spec.2.1 hC2n_le hK_nn (Nat.cast_nonneg L) isG_i isG_j))
            have hmain_le : C_W * (h + 1) * (h + 2 + Real.log (L : ℝ)) ≤ 3 * C_W * v ^ 2 := by
              have h1 : h + 2 + Real.log (L : ℝ) ≤ 3 * v := by dsimp only [v]; linarith only [hh1, hlogh]
              have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hBP_spec.1.le hv_pos.le)
              dsimp only [v] at h2 ⊢; linarith only [h2]
            have hH_e := hH_env C_2 hC2_pos.le le_rfl
            have hE_e := hE_env C_2 C_8 hC2_pos.le le_rfl hC8_pos.le le_rfl
            have herr_le1 := assembly_B_blk_err_alg_29 (Nat.cast_nonneg M.dim) hβ hhB (Nat.cast_nonneg M.repDim)
              (Nat.cast_nonneg m) hm_le hB16 hβ_B hβrd_B hKL_B hK1L_nn hK1L_B hα_nn hα_B
              hT_nn hT_le hBpow40 (by positivity) hH_e (by positivity) hE_e.1
              hC1_pos hCstar_nn hKH_nn hKM_nn hKE_nn hKdC_nn hKE2_nn hKop_nn hKrem_B hKrem_def
            have hmain_mul := mul_le_mul_of_nonneg_left hmain_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48 * 10 ^ 11) (sq_nonneg (M.dim : ℝ)))
            dsimp only [E, physModeE29, w_ij, B_blk_val]
            exact hblk_raw.trans (by dsimp only [v, T_ann, α] at hmain_mul herr_le1 ⊢; linarith only [hmain_mul, herr_le1])
          -- Bound 8d: `B_3_err ≤ 1` and `B_4_err ≤ 1` via `phys_B34_err_le_29`!
          have hB34_err : ∀ (isG_j : Bool),
              let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
                if orderedModeFreq j < orderedModeFreq i then 2 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
              (∑ i, ∑ j, w i j * ∫ ω, alg.D (!isG_j, j) (Err isG_j i j) ω ∂(jointCellMeasure M C)) ≤ 1 := fun isG_j => by
            intro w
            have hraw := hB34_spec.2.2 β h hβ hh0 R L m hR hL C T hskew horth hexp hspan hclosed hH
              A₁ A₂ hA₁ hA₂ hunit hM_pos hK_nn hMm4 hKL1 isG_j
            have hC234_pos := hB34_spec.1; have hC834_pos := hB34_spec.2.1
            have hM34 := hM_poly C_834 hC834_pos.le hC834_le
            have hE34 := hE_env C_234 C_834 hC234_pos.le hC234_le hC834_pos.le hC834_le
            have h34_le := assembly_B345_err_alg_29 (Nat.cast_nonneg M.dim) hB16 hα_nn hα_B hKL_B
              hT_nn hT_le hBpow40 (mul_nonneg hKH_nn (pow_nonneg hBpos.le 4)) hM34.1 hM34.2
              (by positivity) hE34.1 (by positivity) hE34.2.1 hE34.2.2.1 (Real.sqrt_nonneg _) hE34.2.2.2
              hC1_pos hCstar_nn hKH_nn hKM_nn hKE_nn hKdC_nn hKE2_nn hKop_nn hKrem_B hKrem_def
            simp only [zero_add] at h34_le
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)) (hraw.trans h34_le)
            cases isG_j <;> rfl
          -- Bound 8e: `B_5 ≤ 128 d² v T_ann² + 1` via `phys_B5_le_29`!
          have hB5 :
              let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
                if orderedModeFreq j < orderedModeFreq i then 2 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
              (∑ i, ∑ j, w i j * (-∫ ω, alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω ∂(jointCellMeasure M C))) ≤
                128 * (M.dim : ℝ) ^ 2 * v * T_ann ^ 2 + 1 := by
            intro w
            have hraw := hB5_spec.2.2 β h hβ hh0 R L m hR hL C T hskew horth hexp hspan hclosed hH
              A₁ A₂ hA₁ hA₂ hunit hM_pos hK_nn hMm4 hKL1
            have hC25_pos := hB5_spec.1; have hC85_pos := hB5_spec.2.1
            have hH5 := hH_env C_25 hC25_pos.le hC25_le
            have hM5 := hM_poly C_85 hC85_pos.le hC85_le
            have hE5 := hE_env C_25 C_85 hC25_pos.le hC25_le hC85_pos.le hC85_le
            have h5_le := assembly_B345_err_alg_29 (Nat.cast_nonneg M.dim) hB16 hα_nn hα_B hKL_B
              hT_nn hT_le hBpow40 hH5 hM5.1 hM5.2
              (by positivity) hE5.1 (by positivity) hE5.2.1 hE5.2.2.1 (Real.sqrt_nonneg _) hE5.2.2.2
              hC1_pos hCstar_nn hKH_nn hKM_nn hKE_nn hKdC_nn hKE2_nn hKop_nn hKrem_B hKrem_def
            exact hraw.trans (by dsimp only [v]; linarith only [h5_le])
          -- Final assembly via `assembly_five_term_eqs_29`!
          have hfive := assembly_five_term_eqs_29 M hM hβ hh0 hR hL C T hskew horth hexp hclosed hH
            A₁ A₂ hA₁ hA₂ M_cut K_cut m (v * T_ann ^ 2 + v ^ 2) B_blk_val
            (128 * (M.dim : ℝ) ^ 2 * v * T_ann ^ 2 + 1) hB_lin hB_blk hB34_err hB5
          refine hfive.trans ?_
          have hCW_nn : 0 ≤ 48 * 10 ^ 11 * (M.dim : ℝ) ^ 2 * (3 * C_W) :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) hBP_spec.1.le)
          have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
          have hBblk_nn : 0 ≤ B_blk_val := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) hBP_spec.1.le) hv2_nn)) zero_le_one
          rw [Real.mul_self_sqrt hBblk_nn]
          have hv2_ge1 : (1 : ℝ) ≤ v ^ 2 := by nlinarith only [hv_ge2]
          have hvT_nn : 0 ≤ v * T_ann ^ 2 := mul_nonneg hv_pos.le (sq_nonneg _)
          have hd2_nn : 0 ≤ 128 * (M.dim : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
          dsimp only [B_blk_val]
          nlinarith only [hv2_ge1, hvT_nn, hv2_nn, hCW_nn, hd2_nn] }⟩⟩

/-- **The screening inputs from Liu's statements.** For every eligible model `M`, `LiuPinnedCellInputs` alone gives
`ScreeningExternalInputs M`. -/
public theorem screeningExternalInputs_of_liu_pinned_cell
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (L_in : LiuPinnedCellInputs) :
    Nonempty (ScreeningExternalInputs M) := by
  obtain ⟨T, hT_lie, horth, hspan, hclosed, hT_cas⟩ := halfAnnulus2Pi_casimir_paired_with_lie M hM
  obtain ⟨b, hb, ⟨D_bd⟩⟩ := concreteJointCellDerivBounds_of_liu_29 M hM L_in T
    (fun a => (hT_lie a).1) horth (fun a => (hT_lie a).2) hspan hclosed hT_cas
  exact screeningExternalInputs_of_liu_and_joint_deriv M hM L_in T hspan hT_cas b hb D_bd

end PCMMassGap
