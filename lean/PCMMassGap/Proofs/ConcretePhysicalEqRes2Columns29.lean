-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcretePhysicalLattice29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcretePhysicalRes229
public import PCMMassGap.Proofs.ConcretePhysicalRes2Column29
public import PCMMassGap.Proofs.ConcretePhysicalRes2Bounds29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Final29
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1–2.3 Complete `eq:res2` Deterministic & Noise Column Bounds

Completes the full `eq:res2` column bounds (`v1.tex:515–537, 740–745`) on `jointCellMeasure M C`
for ALL FOUR normalized physical blocks (`ũ_i ∈ {f_i, p_i g_i}`, `F̃_j ∈ {d_S f_j, q_j d_S g_j}`):
1. **`eq_res2_RDet_column_le`:** Pointwise-in-`ω_ring` deterministic column bound
   `∑ i, (jointDerivRDet M C T (u_i i) (dSu_i i) F_anc F₁ F₂ ω_ring)² ≤ (H_sc * 8000000 * C_i * C_j * √d * α)²`
   combining `abs_jointDerivRDet_le_of_liu_5_1`, `riesz_sum_sq_le`, `physMode_subcell_osc_L2_le`,
   `physMode_iterDiff_grid_L2_le`, and `single_physMode_C1_and_osc_le`.
2. **`eq_res2_RNoise_column_le`:** Exact `L²(jointCellMeasure M C)` noise column bound
   `∑ i, ∫ p, (jointDerivRNoise ... p)² ≤ 2 * 10^10 * d * E_sc² * C_i² * C_j² * ((K + 1) / L)²`
   combining `integral_jointDerivRNoise_sq_le_of_liu_5_1`, `single_physMode_C1_and_osc_le`, and
   `adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero` (`nd = 0` identically!).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-- Helper: `L⁻² ∑ c, f c ≤ √(L⁻² ∑ c, (f c)²)` by Cauchy–Schwarz on `Fin L × Fin L`. -/
private lemma avg_le_sqrt_avg_sq_29 {L : ℕ} (hL : 1 ≤ L) (f : Fin L × Fin L → ℝ) :
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f c ≤
      Real.sqrt (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (f c) ^ 2) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L × Fin L)) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsq : (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f c) ^ 2 ≤
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (f c) ^ 2 := by
    rw [mul_pow]
    calc (((L : ℝ) ^ 2)⁻¹) ^ 2 * (∑ c, f c) ^ 2
        ≤ (((L : ℝ) ^ 2)⁻¹) ^ 2 * (((L * L : ℕ) : ℝ) * ∑ c, (f c) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((L : ℝ) ^ 2)⁻¹ * ∑ c, (f c) ^ 2 := by push_cast; field_simp [hL_pos.ne']
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)

/-- Helper: `(halfAnnulusInt M_cut K_cut).card ≤ (K_cut + 1) ^ 2` for `0 ≤ K_cut`. -/
private lemma halfAnnulusInt_card_le_29 {M_cut K_cut : ℝ} (hK : 0 ≤ K_cut) :
    ((halfAnnulusInt M_cut K_cut).card : ℝ) ≤ (K_cut + 1) ^ 2 := by
  set N2 : ℕ := Nat.floor (K_cut / 2)
  have hsub2 : halfAnnulusInt M_cut K_cut ⊆
      Finset.Icc (-(N2 : ℤ)) (N2 : ℤ) ×ˢ Finset.Icc (-(N2 : ℤ)) (N2 : ℤ) := by
    intro k hk
    have hk_le : norm2Pi k ≤ K_cut := by
      rw [← freq2PiNorm_eq_norm2Pi]; exact mem_halfAnnulusInt_le_K hK hk
    have h1 : |(k.1 : ℝ)| ≤ K_cut / 2 := by
      have ha : |(k.1 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
      unfold norm2Pi at hk_le
      nlinarith [Real.pi_gt_three, Real.sqrt_nonneg ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)]
    have h2 : |(k.2 : ℝ)| ≤ K_cut / 2 := by
      have ha : |(k.2 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
      unfold norm2Pi at hk_le
      nlinarith [Real.pi_gt_three, Real.sqrt_nonneg ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)]
    have hnat_eq : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
      cases Int.natAbs_eq z with
      | inl h =>
        have h' : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by rw [h]; simp
        rw [h', abs_of_nonneg (Nat.cast_nonneg _)]
      | inr h =>
        have h' : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by rw [h]; simp
        rw [h', abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1i : k.1.natAbs ≤ N2 := Nat.le_floor (by rw [hnat_eq]; exact h1)
    have h2i : k.2.natAbs ≤ N2 := Nat.le_floor (by rw [hnat_eq]; exact h2)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hc2 := Finset.card_le_card hsub2
  rw [Finset.card_product, Int.card_Icc] at hc2
  have hto2 : ((N2 : ℤ) + 1 - -(N2 : ℤ)).toNat = 2 * N2 + 1 := by omega
  rw [hto2] at hc2
  have hc2_r : ((halfAnnulusInt M_cut K_cut).card : ℝ) ≤ (2 * (N2 : ℝ) + 1) ^ 2 := by
    have : ((halfAnnulusInt M_cut K_cut).card : ℝ) ≤ (((2 * N2 + 1) * (2 * N2 + 1) : ℕ) : ℝ) := by
      exact_mod_cast hc2
    push_cast at this; linarith [show (2 * (N2 : ℝ) + 1) * (2 * (N2 : ℝ) + 1) = (2 * (N2 : ℝ) + 1) ^ 2 by ring]
  have hN2 : (N2 : ℝ) ≤ K_cut / 2 := Nat.floor_le (by positivity)
  have h2N2 : 2 * (N2 : ℝ) + 1 ≤ K_cut + 1 := by linarith
  exact hc2_r.trans (pow_le_pow_left₀ (by positivity) h2N2 2)

/-- Helper: `IsInLieAlg M X` whenever `X ∈ Submodule.span ℝ (Set.range T)`! -/
public lemma isInLieAlg_of_mem_span_29 (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    {X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    IsInLieAlg M X := by
  have hlin := linCombPair_isInLieAlg M T hskew horth hexp
    (fun idx : Fin 2 × Fin M.dim => if idx.1 = 0 then frobInner (T idx.2) X else 0)
  have h0 : (linCombPair T (fun idx : Fin 2 × Fin M.dim => if idx.1 = 0 then frobInner (T idx.2) X else 0)).1 = X := by
    unfold linCombPair; simp only [↓reduceIte]
    exact (eq_sum_frobInner_of_mem_span M T horth hX).symm
  rw [← h0]; exact hlin.1

private lemma finsetSupNonneg_nonneg_29 {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ finsetSupNonneg s f := by
  unfold finsetSupNonneg; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private lemma staggeredCellC1Norm_nonneg_29 {M : PCMGroupRep} (R : ℕ)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    0 ≤ staggeredCellC1Norm R F₁ F₂ := by
  unfold staggeredCellC1Norm
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have h1 := finsetSupNonneg_nonneg_29 (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (F₁ p)))
  have h2 := finsetSupNonneg_nonneg_29 (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (F₂ p)))
  have h3 := finsetSupNonneg_nonneg_29 (validGridNeighbors (cellHorizEdges R) (1, 0)) (fun p => Real.sqrt (frobNormSq (F₁ (p.1 + 1, p.2) - F₁ p)))
  have h4 := finsetSupNonneg_nonneg_29 (validGridNeighbors (cellHorizEdges R) (0, 1)) (fun p => Real.sqrt (frobNormSq (F₁ (p.1, p.2 + 1) - F₁ p)))
  have h5 := finsetSupNonneg_nonneg_29 (validGridNeighbors (cellVertEdges R) (1, 0)) (fun p => Real.sqrt (frobNormSq (F₂ (p.1 + 1, p.2) - F₂ p)))
  have h6 := finsetSupNonneg_nonneg_29 (validGridNeighbors (cellVertEdges R) (0, 1)) (fun p => Real.sqrt (frobNormSq (F₂ (p.1, p.2 + 1) - F₂ p)))
  nlinarith

/-- Helper: `L²` average of `(staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_d c)).1) (fun _ => (linCombPair T (dSu_d c)).2))²`
via `physMode_iterDiff_grid_L2_le` (`steps.length = 1`). -/
private lemma physMode_anchor_C1_L2_le_29
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (halias : K_cut < Real.pi * (L : ℝ))
    (isG : Bool)
    (col : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hcol_span : ∀ i, col i ∈ Submodule.span ℝ (Set.range T))
    (hcol_indep_σ : ∀ a k σ, col (a, (σ, k)) = col (a, (false, k)))
    {C_col : ℝ} (hCcol : 0 ≤ C_col) (hcol_bd : ∀ i, frobNormSq (col i) ≤ C_col ^ 2)
    (d : OrderedModeIdx M M_cut K_cut → ℝ) :
    let S : ℕ := R * L
    let uCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i x y => ((normPhysModeScalar m isG i x y : ℝ) : ℂ) • col i
    let dSu_d : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun c idx => ∑ i : OrderedModeIdx M M_cut K_cut, d i * centeredHalfStepCornerCoords M S L T (uCont i) c idx
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      (staggeredCellC1Norm R
        (fun _ => (linCombPair T (dSu_d c)).1)
        (fun _ => (linCombPair T (dSu_d c)).2)) ^ 2 ≤
      (64 * C_col) ^ 2 * (M.dim : ℝ) * ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
  intro S uCont dSu_d
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  -- Constant-field simplification: `staggeredCellC1Norm R (fun _ => A) (fun _ => B) = √‖A‖² + √‖B‖²`!
  have hconst_C1 : ∀ c : Fin L × Fin L,
      (staggeredCellC1Norm R
        (fun _ => (linCombPair T (dSu_d c)).1)
        (fun _ => (linCombPair T (dSu_d c)).2)) ^ 2 ≤
      2 * (frobNormSq (linCombPair T (dSu_d c)).1 + frobNormSq (linCombPair T (dSu_d c)).2) := by
    intro c
    have hsup_const : ∀ (s : Finset LatticeSite) (v : ℝ), 0 ≤ v → finsetSupNonneg s (fun _ => v) ≤ v := by
      intro s v hv; unfold finsetSupNonneg
      by_cases hs : s.Nonempty
      · simp only [hs, ↓reduceDIte, Finset.sup'_const]; exact max_le hv le_rfl
      · simp only [hs, ↓reduceDIte]; exact hv
    have hsup_zero : ∀ (s : Finset LatticeSite) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        finsetSupNonneg s (fun _ => Real.sqrt (frobNormSq (A - A))) = 0 := fun s A => by
      have hz : Real.sqrt (frobNormSq (A - A)) = 0 := by
        rw [sub_self]; simp [frobNormSq, frobInner]
      simp_rw [hz]; unfold finsetSupNonneg
      by_cases hs : s.Nonempty
      · simp only [hs, ↓reduceDIte, Finset.sup'_const, max_self]
      · simp only [hs, ↓reduceDIte]
    have hle : staggeredCellC1Norm R
          (fun _ => (linCombPair T (dSu_d c)).1)
          (fun _ => (linCombPair T (dSu_d c)).2) ≤
        Real.sqrt (frobNormSq (linCombPair T (dSu_d c)).1) +
        Real.sqrt (frobNormSq (linCombPair T (dSu_d c)).2) := by
      unfold staggeredCellC1Norm
      rw [hsup_zero, hsup_zero, hsup_zero, hsup_zero]
      have h1 := hsup_const (cellHorizEdges R) (Real.sqrt (frobNormSq (linCombPair T (dSu_d c)).1)) (Real.sqrt_nonneg _)
      have h2 := hsup_const (cellVertEdges R) (Real.sqrt (frobNormSq (linCombPair T (dSu_d c)).2)) (Real.sqrt_nonneg _)
      linarith
    have hnn := staggeredCellC1Norm_nonneg_29 (M := M) R
      (fun _ => (linCombPair T (dSu_d c)).1) (fun _ => (linCombPair T (dSu_d c)).2)
    have hsq := pow_le_pow_left₀ hnn hle 2
    have hab : (Real.sqrt (frobNormSq (linCombPair T (dSu_d c)).1) +
        Real.sqrt (frobNormSq (linCombPair T (dSu_d c)).2)) ^ 2 ≤
        2 * (frobNormSq (linCombPair T (dSu_d c)).1 + frobNormSq (linCombPair T (dSu_d c)).2) := by
      have ha := Real.sq_sqrt (frobNormSq_nonneg (linCombPair T (dSu_d c)).1)
      have hb := Real.sq_sqrt (frobNormSq_nonneg (linCombPair T (dSu_d c)).2)
      nlinarith [sq_nonneg (Real.sqrt (frobNormSq (linCombPair T (dSu_d c)).1) -
        Real.sqrt (frobNormSq (linCombPair T (dSu_d c)).2))]
    exact hsq.trans hab
  -- Rewrite `(linCombPair T (dSu_d c)).μ` as `S • ∑ i, d i * iterDiff S⁻¹ [μ]`!
  have hμ_L2 : ∀ μ : Fin 2,
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        frobNormSq (if μ = 0 then (linCombPair T (dSu_d c)).1 else (linCombPair T (dSu_d c)).2) ≤
      (32 * C_col) ^ 2 * (M.dim : ℝ) * ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
    intro μ
    have hpt : ∀ c : Fin L × Fin L,
        frobNormSq (if μ = 0 then (linCombPair T (dSu_d c)).1 else (linCombPair T (dSu_d c)).2) =
        (S : ℝ) ^ 2 * frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * iterDiff (S : ℝ)⁻¹ [μ] (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + (if μ = 0 then -(2 * (S : ℝ))⁻¹ else 0))
            ((c.2.1 : ℝ) / (L : ℝ) + (if μ = 0 then 0 else -(2 * (S : ℝ))⁻¹)) : ℝ) : ℂ) • col i) := by
      intro c
      let X : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i =>
        ((S : ℝ) : ℂ) • (if μ = 0 then
          uCont i ((c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)) -
          uCont i ((c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ))
        else
          uCont i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) -
          uCont i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹))
      have hX_mem : ∀ i, X i ∈ Submodule.span ℝ (Set.range T) := fun i => by
        dsimp only [X, uCont]; split_ifs <;>
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hcol_span i))
            (Submodule.smul_mem _ _ (hcol_span i)))
      have hmat_eq : (if μ = 0 then (linCombPair T (dSu_d c)).1 else (linCombPair T (dSu_d c)).2) =
          ((S : ℝ) : ℂ) • ∑ i : OrderedModeIdx M M_cut K_cut,
            ((d i * iterDiff (S : ℝ)⁻¹ [μ] (normPhysModeScalar m isG i)
              ((c.1.1 : ℝ) / (L : ℝ) + (if μ = 0 then -(2 * (S : ℝ))⁻¹ else 0))
              ((c.2.1 : ℝ) / (L : ℝ) + (if μ = 0 then 0 else -(2 * (S : ℝ))⁻¹)) : ℝ) : ℂ) • col i := by
        have hLHS : (if μ = 0 then (linCombPair T (dSu_d c)).1 else (linCombPair T (dSu_d c)).2) =
            ∑ b : Fin M.dim, (((∑ i : OrderedModeIdx M M_cut K_cut, d i * frobInner (T b) (X i)) : ℝ) : ℂ) • T b := by
          unfold linCombPair dSu_d centeredHalfStepCornerCoords
          by_cases hμ : μ = 0
          · subst hμ; simp only [↓reduceIte, X]
          · have hμ1 : μ = 1 := by omega
            subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, X]
        rw [hLHS]
        have hcoord : ∀ b : Fin M.dim,
            (((∑ i : OrderedModeIdx M M_cut K_cut, d i * frobInner (T b) (X i)) : ℝ) : ℂ) • T b =
            ∑ i : OrderedModeIdx M M_cut K_cut, ((d i : ℝ) : ℂ) • ((frobInner (T b) (X i) : ℝ) : ℂ) • T b := fun b => by
          rw [Complex.ofReal_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul, smul_smul]
        simp_rw [hcoord]; rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.smul_sum, ← eq_sum_frobInner_of_mem_span M T horth (hX_mem i)]
        dsimp only [X, uCont, iterDiff, axisShift2]
        by_cases hμ : μ = 0
        · subst hμ; simp only [↓reduceIte, add_zero]
          have h1 : (c.1.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ + (S : ℝ)⁻¹ = (c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹ := by
            field_simp [hS_pos.ne']; ring
          have h2 : (c.1.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ = (c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹ := by ring
          rw [h1, h2, ← sub_smul, ← Complex.ofReal_sub, smul_smul, smul_smul, smul_smul,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 2; ring
        · have hμ1 : μ = 1 := by omega
          subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, add_zero]
          have h1 : (c.2.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ + (S : ℝ)⁻¹ = (c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹ := by
            field_simp [hS_pos.ne']; ring
          have h2 : (c.2.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ = (c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹ := by ring
          rw [h1, h2, ← sub_smul, ← Complex.ofReal_sub, smul_smul, smul_smul, smul_smul,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 2; ring
      rw [hmat_eq]; unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp_rw [hpt, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (((L : ℝ) ^ 2)⁻¹), mul_assoc]
    have hL2 := physMode_iterDiff_grid_L2_le M T hskew horth hL hM_pos hK hMm halias
      isG col hcol_span hcol_indep_σ hCcol hcol_bd (S : ℝ)⁻¹
      (if μ = 0 then -(2 * (S : ℝ))⁻¹ else 0) (if μ = 0 then 0 else -(2 * (S : ℝ))⁻¹) [μ] le_rfl d
    simp only [List.length_singleton, pow_one, Nat.sub_self, pow_zero, mul_one,
      abs_of_pos (inv_pos.mpr hS_pos)] at hL2
    calc (S : ℝ) ^ 2 * _ ≤ (S : ℝ) ^ 2 * ((2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * ((S : ℝ)⁻¹) ^ 2 *
          ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2) := mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
      _ = (32 * C_col) ^ 2 * (M.dim : ℝ) * ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
          field_simp [hS_pos.ne']; ring
  have h0 := hμ_L2 0; have h1 := hμ_L2 1
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hconst_C1 c)
    (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹)
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  nlinarith [hsum, h0, h1]

/-- **COMPLETE `eq:res2` DETERMINISTIC COLUMN BOUND (`v1.tex:515–537, 740–745`):**
for ANY normalized physical family `(isG_i, col_i)` and FIXED target mode `(isG_j, j, col_j)`,
`∑ i, (jointDerivRDet M C T (u_i i) (dSu_i i) F_anc F₁ F₂ ω_ring)² ≤
  (H_sc * 8000000 * C_i * C_j * √(M.dim) * ((K_cut + 4π m) / L))²`
for EVERY `ω_ring`! -/
public theorem eq_res2_RDet_column_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_2 : ℝ, 0 < C_2 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R L m : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ a, (T a)ᴴ = -T a) →
        (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) →
        (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) →
      ∀ {M_cut K_cut : ℝ}, 0 < M_cut → 0 ≤ K_cut →
        4 * Real.pi * (m : ℝ) ≤ M_cut →
        K_cut < Real.pi * (L : ℝ) →
        (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1 →
      ∀ (isG_i isG_j : Bool)
        (col_i : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hcol_i_span : ∀ i, col_i i ∈ Submodule.span ℝ (Set.range T))
        (_hcol_i_indep : ∀ a k σ, col_i (a, (σ, k)) = col_i (a, (false, k)))
        (C_i : ℝ) (_hCi : 0 ≤ C_i) (_hcol_i_bd : ∀ i, frobNormSq (col_i i) ≤ C_i ^ 2)
        (j : OrderedModeIdx M M_cut K_cut)
        (col_j : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hcol_j_span : col_j ∈ Submodule.span ℝ (Set.range T))
        (C_j : ℝ) (_hCj : 0 ≤ C_j) (_hcol_j_bd : frobNormSq col_j ≤ C_j ^ 2)
        (ω_ring : {x // x ∈ ringSites R L} → M.G),
        let S : ℕ := R * L
        let uCont_i : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun i x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i i
        let u_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun i x => uCont_i i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
        let dSu_i : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
          fun i c idx => centeredHalfStepCornerCoords M S L T (uCont_i i) c idx
        let vCont_j : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j
        let v_j : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun x => vCont_j ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
        let F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
          centeredHalfStepCornerCoords M S L T vCont_j
        ∑ i : OrderedModeIdx M M_cut K_cut,
          (jointDerivRDet M C T (u_i i) (dSu_i i) F_anc
            (discreteGradField S v_j).1 (discreteGradField S v_j).2 ω_ring) ^ 2 ≤
          ((β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
            (8000000 * C_i * C_j * Real.sqrt (M.dim : ℝ) *
              ((K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)))) ^ 2 := by
  obtain ⟨C_2, hC2_pos, hRdet⟩ := abs_jointDerivRDet_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  refine ⟨C_2, hC2_pos, fun β hβ R L m hR hL C T hskew horth hexp M_cut K_cut hM_pos hK hMm halias hKL1
      isG_i isG_j col_i hcol_i_span hcol_i_indep C_i hCi hcol_i_bd j col_j hcol_j_span C_j hCj hcol_j_bd ω_ring => ?_⟩
  intro S uCont_i u_i dSu_i vCont_j v_j F_anc
  set H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
  set α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
  have hHsc_nn : 0 ≤ H_sc := by positivity
  have hα_nn : 0 ≤ α := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  -- Single-mode bounds on `j`!
  have hj_bd := fun c => single_physMode_C1_and_osc_le M T hskew horth hR hL hM_pos hK hMm hKL1
    isG_j j col_j hcol_j_span hCj hcol_j_bd c
  -- Lie-algebra membership for `v_j` and `d_S v_j - linCombPair T (F_anc c)`!
  have hF_lie : (∀ e, IsInLieAlg M ((discreteGradField S v_j).1 e)) ∧
      (∀ e, IsInLieAlg M ((discreteGradField S v_j).2 e)) ∧
      (∀ c q, IsInLieAlg M ((discreteGradField S v_j).1 (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)) ∧
      (∀ c q, IsInLieAlg M ((discreteGradField S v_j).2 (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) := by
    have hv_span : ∀ x : LatticeSite, v_j x ∈ Submodule.span ℝ (Set.range T) := fun x =>
      Submodule.smul_mem _ _ hcol_j_span
    have hd_span : ∀ e : LatticeSite,
        (discreteGradField S v_j).1 e ∈ Submodule.span ℝ (Set.range T) ∧
        (discreteGradField S v_j).2 e ∈ Submodule.span ℝ (Set.range T) := fun e => by
      unfold discreteGradField
      exact ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (hv_span _) (hv_span _)),
             Submodule.smul_mem _ _ (Submodule.sub_mem _ (hv_span _) (hv_span _))⟩
    have hanc_span : ∀ c, (linCombPair T (F_anc c)).1 ∈ Submodule.span ℝ (Set.range T) ∧
        (linCombPair T (F_anc c)).2 ∈ Submodule.span ℝ (Set.range T) := fun c => by
      unfold linCombPair; dsimp only
      exact ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b)),
             Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))⟩
    exact ⟨fun e => isInLieAlg_of_mem_span_29 M T hskew horth hexp (hd_span e).1,
           fun e => isInLieAlg_of_mem_span_29 M T hskew horth hexp (hd_span e).2,
           fun c q => isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.sub_mem _ (hd_span _).1 (hanc_span c).1),
           fun c q => isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.sub_mem _ (hd_span _).2 (hanc_span c).2)⟩
  refine riesz_sum_sq_le (fun i => jointDerivRDet M C T (u_i i) (dSu_i i) F_anc
    (discreteGradField S v_j).1 (discreteGradField S v_j).2 ω_ring)
    (H_sc * (8000000 * C_i * C_j * Real.sqrt (M.dim : ℝ) * α)) fun d hd => ?_
  rw [jointDerivRDet_linear_sum M C T d u_i dSu_i F_anc
    (discreteGradField S v_j).1 (discreteGradField S v_j).2 ω_ring]
  set u_d : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun x => ∑ i : OrderedModeIdx M M_cut K_cut, ((d i : ℝ) : ℂ) • u_i i x
  set dSu_d : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
    fun c idx => ∑ i : OrderedModeIdx M M_cut K_cut, d i * dSu_i i c idx
  have hu_span : ∀ x : LatticeSite, u_d x ∈ Submodule.span ℝ (Set.range T) := fun x =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hcol_i_span i))
  have hd_span : ∀ e : LatticeSite,
      (discreteGradField S u_d).1 e ∈ Submodule.span ℝ (Set.range T) ∧
      (discreteGradField S u_d).2 e ∈ Submodule.span ℝ (Set.range T) := fun e => by
    unfold discreteGradField
    exact ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (hu_span _) (hu_span _)),
           Submodule.smul_mem _ _ (Submodule.sub_mem _ (hu_span _) (hu_span _))⟩
  have hanc_span : ∀ c, (linCombPair T (dSu_d c)).1 ∈ Submodule.span ℝ (Set.range T) ∧
      (linCombPair T (dSu_d c)).2 ∈ Submodule.span ℝ (Set.range T) := fun c => by
    unfold linCombPair; dsimp only
    exact ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b)),
           Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))⟩
  have hbd := hRdet β hβ R L hR hL C T hskew horth hexp u_d dSu_d F_anc
    (discreteGradField S v_j).1 (discreteGradField S v_j).2
    (fun e => isInLieAlg_of_mem_span_29 M T hskew horth hexp (hd_span e).1)
    (fun e => isInLieAlg_of_mem_span_29 M T hskew horth hexp (hd_span e).2)
    hF_lie.1 hF_lie.2.1
    (fun c q => isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.sub_mem _ (hd_span _).1 (hanc_span c).1))
    (fun c q => isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.sub_mem _ (hd_span _).2 (hanc_span c).2))
    hF_lie.2.2.1 hF_lie.2.2.2 ω_ring
  refine hbd.trans (mul_le_mul_of_nonneg_left ?_ hHsc_nn)
  -- Bound the two subcell sums using `physMode_subcell_osc_L2_le`, `physMode_anchor_C1_L2_le_29`, and `hj_bd`!
  have hosc_L2 := physMode_subcell_osc_L2_le M T hskew horth hR hL hM_pos hK hMm halias hKL1
    isG_i col_i hcol_i_span hcol_i_indep hCi hcol_i_bd d
  have hanc_L2 := physMode_anchor_C1_L2_le_29 M T hskew horth hR hL hM_pos hK hMm halias
    isG_i col_i hcol_i_span hcol_i_indep hCi hcol_i_bd d
  have hosc_avg : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      staggeredCellC1Norm R
        (fun q => (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)
        (fun q => (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2) ≤
      10000 * C_i * Real.sqrt (M.dim : ℝ) * α := by
    refine (avg_le_sqrt_avg_sq_29 hL _).trans ?_
    have hle1 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (staggeredCellC1Norm R
          (fun q => (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)
          (fun q => (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2)) ^ 2 ≤
        (10000 * C_i * Real.sqrt (M.dim : ℝ) * α) ^ 2 := by
      have hsq_eq : (10000 * C_i * Real.sqrt (M.dim : ℝ) * α) ^ 2 =
          100000000 * C_i ^ 2 * (M.dim : ℝ) * α ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M.dim)]; ring
      rw [hsq_eq]
      exact hosc_L2.trans (by
        calc _ ≤ 100000000 * C_i ^ 2 * (M.dim : ℝ) * α ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ = _ := mul_one _)
    exact (Real.sqrt_le_sqrt hle1).trans_eq (Real.sqrt_sq (by positivity))
  have hanc_avg : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      staggeredCellC1Norm R
        (fun _ => (linCombPair T (dSu_d c)).1)
        (fun _ => (linCombPair T (dSu_d c)).2) ≤
      64 * C_i * Real.sqrt (M.dim : ℝ) := by
    refine (avg_le_sqrt_avg_sq_29 hL _).trans ?_
    have hle1 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (staggeredCellC1Norm R
          (fun _ => (linCombPair T (dSu_d c)).1)
          (fun _ => (linCombPair T (dSu_d c)).2)) ^ 2 ≤
        (64 * C_i * Real.sqrt (M.dim : ℝ)) ^ 2 := by
      have hsq_eq : (64 * C_i * Real.sqrt (M.dim : ℝ)) ^ 2 = (64 * C_i) ^ 2 * (M.dim : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M.dim)]
      rw [hsq_eq]
      exact hanc_L2.trans (by
        calc _ ≤ (64 * C_i) ^ 2 * (M.dim : ℝ) * 1 := mul_le_mul_of_nonneg_left hd (by positivity)
          _ = _ := mul_one _)
    exact (Real.sqrt_le_sqrt hle1).trans_eq (Real.sqrt_sq (by positivity))
  have hC1_nn : ∀ (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      0 ≤ staggeredCellC1Norm R F₁ F₂ := fun F₁ F₂ => staggeredCellC1Norm_nonneg_29 (M := M) R F₁ F₂
  have hcell_le : ∀ c : Fin L × Fin L,
      staggeredCellC1Norm R
          (fun q => (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)
          (fun q => (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2) *
        staggeredCellC1Norm R (fun q => (discreteGradField S v_j).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField S v_j).2 (subcellShiftSite R c q)) +
      staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_d c)).1) (fun _ => (linCombPair T (dSu_d c)).2) *
        staggeredCellC1Norm R
          (fun q => (discreteGradField S v_j).1 (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
          (fun q => (discreteGradField S v_j).2 (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2) ≤
      (700 * C_j) * staggeredCellC1Norm R
          (fun q => (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)
          (fun q => (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2) +
      (1600 * C_j * α) * staggeredCellC1Norm R
          (fun _ => (linCombPair T (dSu_d c)).1) (fun _ => (linCombPair T (dSu_d c)).2) := fun c => by
    refine add_le_add ((mul_le_mul_of_nonneg_left (hj_bd c).1 (hC1_nn _ _)).trans_eq (mul_comm _ _))
      ((mul_le_mul_of_nonneg_left (hj_bd c).2.1 (hC1_nn _ _)).trans_eq (mul_comm _ _))
  calc ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, _
      ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ((700 * C_j) * staggeredCellC1Norm R
              (fun q => (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)
              (fun q => (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2) +
           (1600 * C_j * α) * staggeredCellC1Norm R
              (fun _ => (linCombPair T (dSu_d c)).1) (fun _ => (linCombPair T (dSu_d c)).2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell_le c) (by positivity)
    _ = (700 * C_j) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, staggeredCellC1Norm R
            (fun q => (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)
            (fun q => (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2)) +
        (1600 * C_j * α) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, staggeredCellC1Norm R
            (fun _ => (linCombPair T (dSu_d c)).1) (fun _ => (linCombPair T (dSu_d c)).2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ (700 * C_j) * (10000 * C_i * Real.sqrt (M.dim : ℝ) * α) +
        (1600 * C_j * α) * (64 * C_i * Real.sqrt (M.dim : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hosc_avg (by positivity))
          (mul_le_mul_of_nonneg_left hanc_avg (by positivity))
    _ ≤ 8000000 * C_i * C_j * Real.sqrt (M.dim : ℝ) * α := by
        nlinarith [mul_nonneg (mul_nonneg hCi hCj) (mul_nonneg (Real.sqrt_nonneg (M.dim : ℝ)) hα_nn)]

/-- Helper: `cutoffChiReal m ((x.1 : ℝ) / S) ((x.2 : ℝ) / S) = 0` on `cellBoundary S` (`m ≥ 1` or `m ≥ 0`, wait: `m = 0` has `cos^0 = 1`, `1 - 1 = 0` too!). -/
public lemma cutoffChiReal_eq_zero_of_mem_cellBoundary {S m : ℕ} (hS : 1 ≤ S)
    {x : LatticeSite} (hx : x ∈ cellBoundary S) :
    cutoffChiReal m ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) = 0 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have h0 : 1 - Real.cos 0 ^ (2 * m) = 0 := by
    rw [Real.cos_zero, one_pow, sub_self]
  have h1 : 1 - Real.cos (Real.pi * 1) ^ (2 * m) = 0 := by
    rw [mul_one, Real.cos_pi, pow_mul, neg_one_sq, one_pow, sub_self]
  unfold cellBoundary at hx
  rcases Finset.mem_filter.mp hx with ⟨_, hbd⟩
  unfold cutoffChiReal
  rcases hbd with h | h | h | h
  · rw [h]; simp only [Int.cast_zero, zero_div, mul_zero, h0, zero_mul, sq]
  · rw [h]; simp only [Int.cast_natCast, div_self hS_pos.ne', h1, zero_mul, sq, mul_zero]
  · rw [h]; simp only [Int.cast_zero, zero_div, mul_zero, h0, sq]
  · rw [h]; simp only [Int.cast_natCast, div_self hS_pos.ne', h1, mul_zero, sq]

private lemma eq_res2_RNoise_sum_bound_29
    {M : PCMGroupRep} {h E_sc H_sc : ℝ} (hEsc_nn : 0 ≤ E_sc)
    {R L : ℕ} (hL : 1 ≤ L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {C_i C_j : ℝ}
    (u_i : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (hzero : ∀ c : Fin L × Fin L,
      -(adMatrix M T (u_i (subcellShiftSite R c (0, 0)))).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
        ((BuF_anc c) ∘ finProdFinEquiv.symm) = 0)
    (hi_C1 : ∀ c : Fin L × Fin L,
      staggeredCellC1Norm R
        (fun q => (discreteGradField (R * L) u_i).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) u_i).2 (subcellShiftSite R c q)) ≤ 700 * C_i)
    (hj_dot : ∀ c : Fin L × Fin L,
      dotProduct ((F_anc c) ∘ finProdFinEquiv.symm) ((F_anc c) ∘ finProdFinEquiv.symm) ≤ 10000 * C_j ^ 2) :
    2 * ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      ((E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u_i).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u_i).2 (subcellShiftSite R c q)))) ^ 2 *
          dotProduct ((F_anc c) ∘ finProdFinEquiv.symm) ((F_anc c) ∘ finProdFinEquiv.symm) +
        (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
          dotProduct (-(adMatrix M T (u_i (subcellShiftSite R c (0, 0)))).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
              ((BuF_anc c) ∘ finProdFinEquiv.symm))
            (-(adMatrix M T (u_i (subcellShiftSite R c (0, 0)))).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
              ((BuF_anc c) ∘ finProdFinEquiv.symm))) ≤
    9800000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hcell : ∀ c : Fin L × Fin L,
      (E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u_i).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u_i).2 (subcellShiftSite R c q)))) ^ 2 *
          dotProduct ((F_anc c) ∘ finProdFinEquiv.symm) ((F_anc c) ∘ finProdFinEquiv.symm) +
        (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
          dotProduct (-(adMatrix M T (u_i (subcellShiftSite R c (0, 0)))).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
              ((BuF_anc c) ∘ finProdFinEquiv.symm))
            (-(adMatrix M T (u_i (subcellShiftSite R c (0, 0)))).mulVec ((F_anc c) ∘ finProdFinEquiv.symm) -
              ((BuF_anc c) ∘ finProdFinEquiv.symm)) ≤
      4900000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2 := fun c => by
    rw [hzero c, dotProduct_zero, mul_zero, add_zero]
    have hC1nn := staggeredCellC1Norm_nonneg_29 (M := M) R
      (fun q => (discreteGradField (R * L) u_i).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) u_i).2 (subcellShiftSite R c q))
    have h1 : (E_sc * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u_i).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u_i).2 (subcellShiftSite R c q)))) ^ 2 ≤
        (E_sc * ((L : ℝ)⁻¹ * (700 * C_i))) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi_C1 c) (by positivity)) hEsc_nn) 2
    have hdot_nn : 0 ≤ dotProduct ((F_anc c) ∘ finProdFinEquiv.symm) ((F_anc c) ∘ finProdFinEquiv.symm) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    calc _ * _ ≤ (E_sc * ((L : ℝ)⁻¹ * (700 * C_i))) ^ 2 * (10000 * C_j ^ 2) :=
          mul_le_mul h1 (hj_dot c) hdot_nn (sq_nonneg _)
      _ = 4900000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2 := by field_simp [hL_pos.ne']; ring
  calc 2 * ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, _
      ≤ 2 * ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (4900000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell c) (by positivity)
    _ = 9800000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hL_pos.ne']; ring

/-- **COMPLETE `eq:res2` NOISE COLUMN BOUND (`v1.tex:515–537, 740–745`):**
with `u_anc i c = u_i i (subcellShiftSite R c (0, 0))` and exact `cornerBracketCoords`
(`nd = 0` identically!), summing `integral_jointDerivRNoise_sq_le_of_liu_5_1` over all
`i : OrderedModeIdx M M_cut K_cut` yields
`∑ i, ∫ p, (jointDerivRNoise ... p)² ∂(jointCellMeasure M C) ≤
  20000000000 * (M.dim : ℝ) * E_sc² * C_i² * C_j² * ((K_cut + 1) / L)²`! -/
public theorem eq_res2_RNoise_column_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_8 C_2 : ℝ, 0 < C_8 ∧ 0 < C_2 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L m : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hskew : ∀ a, (T a)ᴴ = -T a)
        (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)),
        (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T)) →
        (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) →
        concretePinnedHessianSup M β R ≤ h →
      ∀ {M_cut K_cut : ℝ}, 0 < M_cut → 0 ≤ K_cut →
        4 * Real.pi * (m : ℝ) ≤ M_cut →
        (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1 →
      ∀ (isG_i isG_j : Bool)
        (col_i : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hcol_i_span : ∀ i, col_i i ∈ Submodule.span ℝ (Set.range T))
        (C_i : ℝ) (_hCi : 0 ≤ C_i) (_hcol_i_bd : ∀ i, frobNormSq (col_i i) ≤ C_i ^ 2)
        (j : OrderedModeIdx M M_cut K_cut)
        (col_j : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hcol_j_span : col_j ∈ Submodule.span ℝ (Set.range T))
        (C_j : ℝ) (_hCj : 0 ≤ C_j) (_hcol_j_bd : frobNormSq col_j ≤ C_j ^ 2),
        let S : ℕ := R * L
        let uCont_i : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun i x y => ((normPhysModeScalar m isG_i i x y : ℝ) : ℂ) • col_i i
        let u_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun i x => uCont_i i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
        let hu_i : ∀ i x, IsInLieAlg M (u_i i x) := fun i _x =>
          isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (hcol_i_span i))
        let u_anc_i : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun i c => u_i i (subcellShiftSite R c (0, 0))
        let vCont_j : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun x y => ((normPhysModeScalar m isG_j j x y : ℝ) : ℂ) • col_j
        let F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
          centeredHalfStepCornerCoords M S L T vCont_j
        let BuF_anc_i : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
          fun i c => cornerBracketCoords M T (F_anc c) (u_anc_i i c)
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        ∑ i : OrderedModeIdx M M_cut K_cut,
          (∫ p, (jointDerivRNoise M (h := h) C T (u_i i) (hu_i i) (u_anc_i i) F_anc (BuF_anc_i i) p) ^ 2
            ∂(jointCellMeasure M C)) ≤
          20000000000 * (M.dim : ℝ) * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 := by
  obtain ⟨C_8, C_2, hC8_pos, hC2_pos, hNoise⟩ := integral_jointDerivRNoise_sq_le_of_liu_5_1 M hM hLiu
  refine ⟨C_8, C_2, hC8_pos, hC2_pos, fun β h hβ hh R L m hR hL C T hskew horth hexp hspan hclosed hsup
      M_cut K_cut hM_pos hK hMm hKL1 isG_i isG_j col_i hcol_i_span C_i hCi hcol_i_bd
      j col_j hcol_j_span C_j hCj hcol_j_bd => ?_⟩
  intro S uCont_i u_i hu_i u_anc_i vCont_j F_anc BuF_anc_i L8 M_sc H_sc E_sc
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith)
  have hL8_nn : 0 ≤ L8 := mul_nonneg (mul_nonneg hC8_pos.le (by positivity)) hlog_nn
  have hMsc_nn : 0 ≤ M_sc := add_nonneg (by positivity) hL8_nn
  have hHsc_nn : 0 ≤ H_sc := add_nonneg hβ.le (sq_nonneg _)
  have hEsc_nn : 0 ≤ E_sc := mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMsc_nn) (by linarith [sq_nonneg M_sc]))
      (mul_nonneg (by positivity) hHsc_nn))
  have hj_bd := fun c => single_physMode_C1_and_osc_le M T hskew horth hR hL hM_pos hK hMm hKL1
    isG_j j col_j hcol_j_span hCj hcol_j_bd c
  have hsingle : ∀ i : OrderedModeIdx M M_cut K_cut,
      (∫ p, (jointDerivRNoise M (h := h) C T (u_i i) (hu_i i) (u_anc_i i) F_anc (BuF_anc_i i) p) ^ 2
        ∂(jointCellMeasure M C)) ≤
      9800000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2 := fun i => by
    have hi_bd := fun c => single_physMode_C1_and_osc_le M T hskew horth hR hL hM_pos hK hMm hKL1
      isG_i i (col_i i) (hcol_i_span i) hCi (hcol_i_bd i) c
    have hbdry_i : ∀ x ∈ cellBoundary S, u_i i x = 0 := fun x hx => by
      dsimp only [u_i, uCont_i]; unfold normPhysModeScalar
      rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]
      simp
    have hbd_i := hNoise β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup
      (u_i i) (hu_i i) hbdry_i F_anc (BuF_anc_i i)
    have hsum_bd := eq_res2_RNoise_sum_bound_29 (h := h) (E_sc := E_sc) (H_sc := H_sc) hEsc_nn hL T
      (u_i i) F_anc (BuF_anc_i i)
      (fun c => adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero M T (F_anc c) (u_i i (subcellShiftSite R c (0, 0))))
      (fun c => (hi_bd c).1) (fun c => (hj_bd c).2.2.1)
    exact le_trans hbd_i hsum_bd
  have hcard_idx : ((Fintype.card (OrderedModeIdx M M_cut K_cut) : ℕ) : ℝ) ≤
      2 * (M.dim : ℝ) * (K_cut + 1) ^ 2 := by
    have h1 : Fintype.card (OrderedModeIdx M M_cut K_cut) =
        M.dim * (2 * (halfAnnulusInt M_cut K_cut).card) := by
      unfold OrderedModeIdx
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe]
    rw [h1]; push_cast
    have hc := halfAnnulusInt_card_le_29 (M_cut := M_cut) hK
    have h2 : (M.dim : ℝ) * (2 * ((halfAnnulusInt M_cut K_cut).card : ℝ)) ≤
        (M.dim : ℝ) * (2 * (K_cut + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by norm_num)) (Nat.cast_nonneg M.dim)
    linarith only [h2]
  have hterm_nn : 0 ≤ 9800000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg E_sc)) (sq_nonneg C_i)) (sq_nonneg C_j))
      (sq_nonneg (L : ℝ))
  calc ∑ i : OrderedModeIdx M M_cut K_cut, _
      ≤ ∑ _i : OrderedModeIdx M M_cut K_cut, (9800000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ => hsingle i
    _ = ((Fintype.card (OrderedModeIdx M M_cut K_cut) : ℕ) : ℝ) *
          (9800000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 * (M.dim : ℝ) * (K_cut + 1) ^ 2) *
          (9800000000 * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 / (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_idx hterm_nn
    _ = 19600000000 * (M.dim : ℝ) * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 := by
        rw [div_pow]; ring
    _ ≤ 20000000000 * (M.dim : ℝ) * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 := by
        have hnn : 0 ≤ (M.dim : ℝ) * E_sc ^ 2 * C_i ^ 2 * C_j ^ 2 * ((K_cut + 1) / (L : ℝ)) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg M.dim) (sq_nonneg E_sc)) (sq_nonneg C_i))
            (sq_nonneg C_j)) (sq_nonneg _)
        linarith only [hnn]

end PCMMassGap
