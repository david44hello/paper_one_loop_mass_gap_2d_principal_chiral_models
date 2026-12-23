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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1–2.3 Single-Mode `C¹`/Oscillation Bounds & Full `eq:res2` Column Bounds

Completes `eq:res2` (`v1.tex:515–537, 740–745`) on `jointCellMeasure M C` for ALL FOUR
normalized residual blocks (`ũ_i ∈ {f_i, p g_i}`, `F̃_j ∈ {d_S f_j, q d_S g_j}`):
1. **`abs_S_iterDiff_normPhysModeScalar_le`:** Pointwise finite-difference bound of arbitrary order
   `steps.length ≥ 1` directly from `cutoffChiReal_iterDiff_le`, `abs_iterDiffWeight_le_norm2Pi`,
   and `iterDiff_mul_eq_leibnizSplits` (ZERO calculus!).
2. **`single_physMode_C1_and_osc_le`:** Uniform subcell `staggeredCellC1Norm R`, subcell
   oscillation, anchor `ℓ²`, and `subcellSiteSup` bounds for ANY single mode (`f_j` or `q g_j`).
3. **`eq_res2_RDet_column_le`:** Exact deterministic `eq:res2` column bound
   `∑_i (R̃_det(i, j)(ω_ring))² ≤ (H_sc * C_det * √d * C_i * C_j * ((K + 4π m) / L))²`
   via `sum_sq_jointDerivRDet_le_of_riesz` + `physMode_subcell_osc_L2_le`!
4. **`eq_res2_RNoise_column_le`:** Exact `L²(jointCellMeasure M C)` noise `eq:res2` column bound
   `∑_i E[(R̃_noise(i, j))²] ≤ C_noise * d * E_sc² * C_i² * C_j² * (K / L)²`
   via `integral_jointDerivRNoise_sq_le_of_liu_5_1` + `adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero` (`nd = 0`)!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Pointwise `iterDiff` & Single-Mode `C¹`/Oscillation Bounds -/

/-- Pointwise bound on `|S * iterDiff δ steps (normPhysModeScalar m isG i) x y|` of ANY order
`1 ≤ steps.length` whenever `|δ| ≤ S⁻¹` and `4π m ≤ M_cut`! -/
public theorem abs_S_iterDiff_normPhysModeScalar_le
    {M : PCMGroupRep} {S m : ℕ} (hS : 1 ≤ S)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (isG : Bool) (i : OrderedModeIdx M M_cut K_cut)
    (δ : ℝ) (hδ : |δ| ≤ (S : ℝ)⁻¹)
    (steps : List (Fin 2)) (hsteps : 1 ≤ steps.length) (x y : ℝ) :
    |(S : ℝ) * iterDiff δ steps (normPhysModeScalar m isG i) x y| ≤
      (2 : ℝ) ^ steps.length * 32 * ((K_cut + 4 * Real.pi * (m : ℝ)) / (S : ℝ)) ^ (steps.length - 1) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set k := i.2.2.1; set p := norm2Pi k; set r := steps.length
  set K4m := K_cut + 4 * Real.pi * (m : ℝ)
  have hp_ge : M_cut ≤ p := by
    dsimp only [p]; rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos hp_ge
  have hp_le : p ≤ K_cut := by
    dsimp only [p]; rw [← freq2PiNorm_eq_norm2Pi]; exact mem_halfAnnulusInt_le_K hK i.2.2.2
  have hsc_pull : ∀ (s : List (Fin 2)) (α : ℝ) (f : ℝ → ℝ → ℝ) (u v : ℝ),
      iterDiff δ s (fun a b => α * f a b) u v = α * iterDiff δ s f u v := by
    intro s α f; induction s with
    | nil => intro u v; rfl
    | cons μ rest ih => intro u v; simp only [iterDiff]; rw [ih, ih]; ring
  have hfun : normPhysModeScalar m isG i = fun u v =>
      (Real.sqrt 2 * p⁻¹) * (cutoffChiReal m u v *
        (if isG then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * u + (k.2 : ℝ) * v))
         else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * u + (k.2 : ℝ) * v)))) := by
    funext u v; unfold normPhysModeScalar; ring
  rw [hfun, hsc_pull, iterDiff_mul_eq_leibnizSplits]
  have hterm_bd : ∀ t ∈ leibnizSplits steps,
      let pf := shiftAxes δ t.2.1 (x, y)
      |(S : ℝ) * (Real.sqrt 2 * p⁻¹ * (iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2 *
        iterDiff δ t.2.2 (fun u v => if isG then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * u + (k.2 : ℝ) * v))
          else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * u + (k.2 : ℝ) * v))) x y))| ≤
      32 * (K4m / (S : ℝ)) ^ (r - 1) := by
    intro t ht pf
    have hsum_len : t.1.length + t.2.2.length = r := leibnizSplits_sum_len steps t ht
    have hχ := cutoffChiReal_iterDiff_le m δ t.1 pf.1 pf.2
    have hph := iterDiff_modePhase_eq δ k 0 isG i.2.1 t.2.2 x y
    simp only [add_zero] at hph
    have hph_bd : |iterDiff δ t.2.2 (fun u v => if isG then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * u + (k.2 : ℝ) * v))
          else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * u + (k.2 : ℝ) * v))) x y| ≤
        (p * |δ|) ^ t.2.2.length := by
      rw [hph, abs_mul]
      have h1 : |(if isG then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + iterDiffPhase δ k t.2.2)
          else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * x + (k.2 : ℝ) * y) + iterDiffPhase δ k t.2.2))| ≤ 1 := by
        cases isG <;> cases i.2.1 <;> simp [modePhaseF, modePhaseG, Real.abs_cos_le_one, Real.abs_sin_le_one]
      exact (mul_le_mul (abs_iterDiffWeight_le_norm2Pi δ k t.2.2) h1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hprod_bd : (S : ℝ) * p⁻¹ * (4 * Real.pi * (m : ℝ) * |δ|) ^ t.1.length * (p * |δ|) ^ t.2.2.length ≤
        (K4m / (S : ℝ)) ^ (r - 1) := by
      have hSδ : (S : ℝ) * |δ| ≤ 1 := (mul_le_mul_of_nonneg_left hδ hS_pos.le).trans_eq (mul_inv_cancel₀ hS_pos.ne')
      have h4m_le : 4 * Real.pi * (m : ℝ) * |δ| ≤ K4m / (S : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (by linarith) hδ (abs_nonneg _) (by positivity)
      have hp_δ_le : p * |δ| ≤ K4m / (S : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]) hδ (abs_nonneg _) (by positivity)
      by_cases hb0 : t.2.2.length = 0
      · have ha_eq : t.1.length = r := by omega
        rw [hb0, pow_zero, mul_one, ha_eq]
        have hpow : (4 * Real.pi * (m : ℝ) * |δ|) ^ r =
            (4 * Real.pi * (m : ℝ) * |δ|) * (4 * Real.pi * (m : ℝ) * |δ|) ^ (r - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hsteps]
        rw [hpow]
        have hratio : 4 * Real.pi * (m : ℝ) * p⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hp_pos]; exact hMm.trans hp_ge
        calc (S : ℝ) * p⁻¹ * (4 * Real.pi * (m : ℝ) * |δ| * (4 * Real.pi * (m : ℝ) * |δ|) ^ (r - 1))
            = ((S : ℝ) * |δ|) * (4 * Real.pi * (m : ℝ) * p⁻¹) * (4 * Real.pi * (m : ℝ) * |δ|) ^ (r - 1) := by ring
          _ ≤ 1 * 1 * (K4m / (S : ℝ)) ^ (r - 1) := by gcongr
          _ = (K4m / (S : ℝ)) ^ (r - 1) := by ring
      · have hb1 : 1 ≤ t.2.2.length := Nat.one_le_iff_ne_zero.mpr hb0
        have hexp : t.1.length + (t.2.2.length - 1) = r - 1 := by omega
        have hpow : (p * |δ|) ^ t.2.2.length = (p * |δ|) * (p * |δ|) ^ (t.2.2.length - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hb1]
        rw [hpow]
        calc (S : ℝ) * p⁻¹ * (4 * Real.pi * (m : ℝ) * |δ|) ^ t.1.length * (p * |δ| * (p * |δ|) ^ (t.2.2.length - 1))
            = ((S : ℝ) * |δ|) * (p⁻¹ * p) * ((4 * Real.pi * (m : ℝ) * |δ|) ^ t.1.length * (p * |δ|) ^ (t.2.2.length - 1)) := by ring
          _ = ((S : ℝ) * |δ|) * 1 * ((4 * Real.pi * (m : ℝ) * |δ|) ^ t.1.length * (p * |δ|) ^ (t.2.2.length - 1)) := by
              rw [inv_mul_cancel₀ hp_pos.ne']
          _ ≤ 1 * 1 * ((K4m / (S : ℝ)) ^ t.1.length * (K4m / (S : ℝ)) ^ (t.2.2.length - 1)) := by gcongr
          _ = (K4m / (S : ℝ)) ^ (r - 1) := by rw [← pow_add, hexp]; ring
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hS_pos, abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_pos (inv_pos.mpr hp_pos)]
    calc (S : ℝ) * (Real.sqrt 2 * p⁻¹ * (|iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2| * _))
        ≤ (S : ℝ) * (2 * p⁻¹ * (16 * (4 * Real.pi * (m : ℝ) * |δ|) ^ t.1.length * (p * |δ|) ^ t.2.2.length)) := by gcongr
      _ = 32 * ((S : ℝ) * p⁻¹ * (4 * Real.pi * (m : ℝ) * |δ|) ^ t.1.length * (p * |δ|) ^ t.2.2.length) := by ring
      _ ≤ 32 * (K4m / (S : ℝ)) ^ (r - 1) := mul_le_mul_of_nonneg_left hprod_bd (by norm_num)
  have hlist_sum : ∀ (l : List ℝ) (B : ℝ), 0 ≤ B → (∀ x ∈ l, |x| ≤ B) → |l.sum| ≤ (l.length : ℝ) * B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hmem
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha : |a| ≤ B := hmem a (List.mem_cons_self ..)
      have hl : |l.sum| ≤ (l.length : ℝ) * B := ih fun x hx => hmem x (List.mem_cons_of_mem a hx)
      calc |a + l.sum| ≤ |a| + |l.sum| := abs_add_le _ _
        _ ≤ B + (l.length : ℝ) * B := add_le_add ha hl
        _ = ((l.length : ℝ) + 1) * B := by ring
  have hmul_sum : ∀ (α : ℝ) (l : List ℝ), α * l.sum = (l.map (α * ·)).sum := by
    intro α l; induction l with
    | nil => simp
    | cons a l ih => simp [mul_add, ih]
  rw [hmul_sum, hmul_sum, List.map_map, List.map_map]
  have hle := hlist_sum _ (32 * (K4m / (S : ℝ)) ^ (r - 1)) (by positivity) fun z hz => by
    rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
    exact hterm_bd t ht
  rw [List.length_map, leibnizSplits_length] at hle
  push_cast at hle; exact hle.trans_eq (by ring)

/-- Uniform single-mode `staggeredCellC1Norm R`, subcell oscillation, anchor `ℓ²`, and
`subcellSiteSup` bounds for ANY single mode `j` (`f_j` with `C_col = 1` or `q g_j` with `C_col = 2`)! -/
public theorem single_physMode_C1_and_osc_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (isG : Bool) (j : OrderedModeIdx M M_cut K_cut)
    (col_j : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hcol_span : col_j ∈ Submodule.span ℝ (Set.range T))
    {C_col : ℝ} (hCcol : 0 ≤ C_col) (hcol_bd : frobNormSq col_j ≤ C_col ^ 2)
    (c : Fin L × Fin L) :
    let S : ℕ := R * L
    let uCont : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun x y => ((normPhysModeScalar m isG j x y : ℝ) : ℂ) • col_j
    let u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun x => uCont ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
    let dSu_anc : Fin 2 × Fin M.dim → ℝ := centeredHalfStepCornerCoords M S L T uCont c
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    staggeredCellC1Norm R
      (fun q => (discreteGradField S u).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField S u).2 (subcellShiftSite R c q)) ≤ 700 * C_col ∧
    staggeredCellC1Norm R
      (fun q => (discreteGradField S u).1 (subcellShiftSite R c q) - (linCombPair T dSu_anc).1)
      (fun q => (discreteGradField S u).2 (subcellShiftSite R c q) - (linCombPair T dSu_anc).2) ≤
      1600 * C_col * α ∧
    dotProduct (dSu_anc ∘ finProdFinEquiv.symm) (dSu_anc ∘ finProdFinEquiv.symm) ≤ 10000 * C_col ^ 2 ∧
    subcellSiteSup R L c u ≤ 2 * M_cut⁻¹ * C_col := by
  intro S uCont u dSu_anc α
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS_eq : (S : ℝ) = (R : ℝ) * (L : ℝ) := by dsimp only [S]; push_cast; rfl
  have hSinv : |(S : ℝ)⁻¹| ≤ (S : ℝ)⁻¹ := by rw [abs_of_pos (inv_pos.mpr hS_pos)]
  have hhalf_δ : |(2 * (S : ℝ))⁻¹| ≤ (S : ℝ)⁻¹ := by
    rw [abs_of_pos (by positivity)]; exact inv_anti₀ hS_pos (by linarith)
  have hcol_rt : Real.sqrt (frobNormSq col_j) ≤ C_col := by
    calc Real.sqrt (frobNormSq col_j) ≤ Real.sqrt (C_col ^ 2) := Real.sqrt_le_sqrt hcol_bd
      _ = C_col := Real.sqrt_sq hCcol
  have hfrob_smul : ∀ (r : ℝ), Real.sqrt (frobNormSq (((r : ℝ) : ℂ) • col_j)) = |r| * Real.sqrt (frobNormSq col_j) := fun r => by
    have hsq : frobNormSq (((r : ℝ) : ℂ) • col_j) = r ^ 2 * frobNormSq col_j := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  have hshift_coord : ∀ q : LatticeSite,
      ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ) = (c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ) ∧
      ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ) = (c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ) := fun q => by
    unfold subcellShiftSite; dsimp only [S]
    constructor <;> (push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring)
  have hdS_pt : ∀ (μ : Fin 2) (q : LatticeSite),
      (if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c q)
       else (discreteGradField S u).2 (subcellShiftSite R c q)) =
      (((S : ℝ) * iterDiff (S : ℝ)⁻¹ [μ] (normPhysModeScalar m isG j)
        ((c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ))
        ((c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_j := fun μ q => by
    unfold discreteGradField u; dsimp only [uCont, iterDiff, axisShift2]
    have hq0 := hshift_coord q
    by_cases hμ : μ = 0
    · subst hμ; simp only [↓reduceIte]
      have hq1 := hshift_coord (q.1 + 1, q.2)
      have hsh1 : (subcellShiftSite R c q).1 + 1 = (subcellShiftSite R c (q.1 + 1, q.2)).1 := by
        unfold subcellShiftSite; omega
      rw [hsh1, hq0.1, hq0.2, hq1.1]
      have hx : (c.1.1 : ℝ) / (L : ℝ) + (((q.1 + 1 : ℤ) : ℝ) / (S : ℝ)) =
          (c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by push_cast; field_simp [hS_pos.ne']; ring
      rw [hx, ← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    · have hμ1 : μ = 1 := by omega
      subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      have hq2 := hshift_coord (q.1, q.2 + 1)
      have hsh2 : (subcellShiftSite R c q).2 + 1 = (subcellShiftSite R c (q.1, q.2 + 1)).2 := by
        unfold subcellShiftSite; omega
      rw [hsh2, hq0.1, hq0.2, hq2.2]
      have hy : (c.2.1 : ℝ) / (L : ℝ) + (((q.2 + 1 : ℤ) : ℝ) / (S : ℝ)) =
          (c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by push_cast; field_simp [hS_pos.ne']; ring
      rw [hy, ← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  have h1_bd : ∀ (μ : Fin 2) (q : LatticeSite),
      Real.sqrt (frobNormSq (if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c q)
        else (discreteGradField S u).2 (subcellShiftSite R c q))) ≤ 64 * C_col := fun μ q => by
    rw [hdS_pt μ q, hfrob_smul]
    have hb := abs_S_iterDiff_normPhysModeScalar_le hS hM_pos hK hMm isG j (S : ℝ)⁻¹ hSinv [μ] le_rfl
      ((c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ))
    simp only [List.length_singleton, pow_one, Nat.sub_self, pow_zero, mul_one] at hb
    calc _ ≤ (2 * 32) * C_col := mul_le_mul hb hcol_rt (Real.sqrt_nonneg _) (by norm_num)
      _ = 64 * C_col := by ring
  have h2_bd : ∀ (μ ν : Fin 2) (q : LatticeSite),
      (R : ℝ) * Real.sqrt (frobNormSq
        ((if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
            (discreteGradField S u).1 (subcellShiftSite R c q)
          else (discreteGradField S u).2 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
            (discreteGradField S u).2 (subcellShiftSite R c q)))) ≤ 128 * C_col * α := fun μ ν q => by
    have hrew : (if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
            (discreteGradField S u).1 (subcellShiftSite R c q)
          else (discreteGradField S u).2 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
            (discreteGradField S u).2 (subcellShiftSite R c q)) =
        (((S : ℝ) * iterDiff (S : ℝ)⁻¹ [ν, μ] (normPhysModeScalar m isG j)
          ((c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_j := by
      have ha := hdS_pt μ (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))
      have hb := hdS_pt μ q
      have hsub : (if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
              (discreteGradField S u).1 (subcellShiftSite R c q)
            else (discreteGradField S u).2 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
              (discreteGradField S u).2 (subcellShiftSite R c q)) =
          (if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0)))
           else (discreteGradField S u).2 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0)))) -
          (if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c q)
           else (discreteGradField S u).2 (subcellShiftSite R c q)) := by split_ifs <;> rfl
      rw [hsub, ha, hb, ← sub_smul, ← Complex.ofReal_sub]; congr 2
      dsimp only [iterDiff, axisShift2]
      by_cases hν : ν = 0
      · subst hν; simp only [↓reduceIte, Fin.zero_eq_one_iff, Nat.reduceEqDiff, add_zero]
        have hx : (c.1.1 : ℝ) / (L : ℝ) + (((q.1 + 1 : ℤ) : ℝ) / (S : ℝ)) =
            (c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by push_cast; field_simp [hS_pos.ne']; ring
        rw [hx]; ring
      · have hν1 : ν = 1 := by omega
        subst hν1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, add_zero]
        have hy : (c.2.1 : ℝ) / (L : ℝ) + (((q.2 + 1 : ℤ) : ℝ) / (S : ℝ)) =
            (c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by push_cast; field_simp [hS_pos.ne']; ring
        rw [hy]; ring
    rw [hrew, hfrob_smul]
    have hb := abs_S_iterDiff_normPhysModeScalar_le hS hM_pos hK hMm isG j (S : ℝ)⁻¹ hSinv [ν, μ] (by simp)
      ((c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ))
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one, pow_one] at hb
    have hRα : (R : ℝ) * ((K_cut + 4 * Real.pi * (m : ℝ)) / (S : ℝ)) = α := by
      dsimp only [α]; rw [hS_eq]; field_simp [hR_pos.ne', hL_pos.ne']
    calc (R : ℝ) * (_ * Real.sqrt (frobNormSq col_j))
        ≤ (R : ℝ) * (((2 : ℝ) ^ 2 * 32 * ((K_cut + 4 * Real.pi * (m : ℝ)) / (S : ℝ))) * C_col) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hb hcol_rt (Real.sqrt_nonneg _) (by positivity)) hR_pos.le
      _ = 128 * C_col * ((R : ℝ) * ((K_cut + 4 * Real.pi * (m : ℝ)) / (S : ℝ))) := by ring
      _ = 128 * C_col * α := by rw [hRα]
  have hsup_le : ∀ (s : Finset LatticeSite) (f : LatticeSite → ℝ) (B : ℝ),
      0 ≤ B → (∀ q ∈ s, f q ≤ B) → finsetSupNonneg s f ≤ B := fun s f B hB hf => by
    unfold finsetSupNonneg; split_ifs with hne
    · exact max_le hB (Finset.sup'_le hne _ hf)
    · exact hB
  -- Anchor representation `linCombPair T dSu_anc`
  have hanc_eq : ∀ μ : Fin 2,
      (if μ = 0 then (linCombPair T dSu_anc).1 else (linCombPair T dSu_anc).2) =
      (((S : ℝ) * (if μ = 0 then
          normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)) -
          normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ))
        else
          normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) -
          normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹)) : ℝ) : ℂ) • col_j := by
    intro μ
    let X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      (((S : ℝ) * (if μ = 0 then
          normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)) -
          normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ))
        else
          normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) -
          normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹)) : ℝ) : ℂ) • col_j
    have hX_mem : X ∈ Submodule.span ℝ (Set.range T) := Submodule.smul_mem _ _ hcol_span
    have hLHS : (if μ = 0 then (linCombPair T dSu_anc).1 else (linCombPair T dSu_anc).2) =
        ∑ b : Fin M.dim, ((frobInner (T b) X : ℝ) : ℂ) • T b := by
      unfold linCombPair dSu_anc centeredHalfStepCornerCoords
      by_cases hμ : μ = 0
      · subst hμ; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun b _ => ?_; congr 3
        dsimp only [uCont, X]; simp only [↓reduceIte]
        rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      · have hμ1 : μ = 1 := by omega
        subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        refine Finset.sum_congr rfl fun b _ => ?_; congr 3
        dsimp only [uCont, X]; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        rw [← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    rw [hLHS, ← eq_sum_frobInner_of_mem_span M T horth hX_mem]
  -- Bound all 4 conclusions!
  have hα_nn : 0 ≤ α := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Conclusion 1: `staggeredCellC1Norm R (d_S u) ≤ 700 * C_col`
    unfold staggeredCellC1Norm
    have hb0 : finsetSupNonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq ((discreteGradField S u).1 (subcellShiftSite R c q)))) ≤ 64 * C_col :=
      hsup_le _ _ _ (by positivity) fun q _ => by simpa using h1_bd 0 q
    have hb1 : finsetSupNonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq ((discreteGradField S u).2 (subcellShiftSite R c q)))) ≤ 64 * C_col :=
      hsup_le _ _ _ (by positivity) fun q _ => by simpa using h1_bd 1 q
    have hd_R : ∀ (s : Finset LatticeSite) (f : LatticeSite → ℝ),
        (∀ q ∈ s, (R : ℝ) * f q ≤ 128 * C_col * α) → (R : ℝ) * finsetSupNonneg s f ≤ 128 * C_col := fun s f hf => by
      have h1 : finsetSupNonneg s f ≤ 128 * C_col * α / (R : ℝ) :=
        hsup_le _ _ _ (by positivity) fun q hq => (le_div_iff₀' hR_pos).mpr (hf q hq)
      calc (R : ℝ) * finsetSupNonneg s f ≤ (R : ℝ) * (128 * C_col * α / (R : ℝ)) := mul_le_mul_of_nonneg_left h1 hR_pos.le
        _ = 128 * C_col * α := by field_simp [hR_pos.ne']
        _ ≤ 128 * C_col * 1 := mul_le_mul_of_nonneg_left hKL1 (by positivity)
        _ = 128 * C_col := mul_one _
    have hd00 := hd_R (validGridNeighbors (cellHorizEdges R) (1, 0)) _ fun q _ => by simpa using h2_bd 0 0 q
    have hd01 := hd_R (validGridNeighbors (cellHorizEdges R) (0, 1)) _ fun q _ => by simpa using h2_bd 0 1 q
    have hd10 := hd_R (validGridNeighbors (cellVertEdges R) (1, 0)) _ fun q _ => by simpa using h2_bd 1 0 q
    have hd11 := hd_R (validGridNeighbors (cellVertEdges R) (0, 1)) _ fun q _ => by simpa using h2_bd 1 1 q
    dsimp only; rw [mul_add, mul_add, mul_add]; linarith only [hb0, hb1, hd00, hd01, hd10, hd11, hCcol]
  · -- Conclusion 2: `staggeredCellC1Norm R (d_S u - linCombPair T dSu_anc) ≤ 1600 * C_col * α`
    have hosc_pt : ∀ (μ : Fin 2) (q : LatticeSite),
        (0 : ℤ) ≤ q.1 → q.1 ≤ (R : ℤ) → (0 : ℤ) ≤ q.2 → q.2 ≤ (R : ℤ) →
        Real.sqrt (frobNormSq
          ((if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c q) - (linCombPair T dSu_anc).1
            else (discreteGradField S u).2 (subcellShiftSite R c q) - (linCombPair T dSu_anc).2))) ≤
        512 * C_col * α := by
      intro μ q hq10 hq1R hq20 hq2R
      set p : ℕ := q.1.toNat; set s₀ : ℕ := q.2.toNat
      have hpR : p ≤ R := by omega
      have hsR : s₀ ≤ R := by omega
      have hq_eq : q = ((p : ℤ), (s₀ : ℤ)) := Prod.ext (by omega) (by omega)
      -- Telescope `H(p, s₀) = H(0, 0) + ∑_{r < p} Δ₁ + ∑_{t < s₀} Δ₂`!
      let H : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun w =>
        if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c w) - (linCombPair T dSu_anc).1
        else (discreteGradField S u).2 (subcellShiftSite R c w) - (linCombPair T dSu_anc).2
      have htel : H q = H (0, 0) + (∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0))) +
          ∑ t ∈ Finset.range s₀, (H (p, (t + 1 : ℕ)) - H (p, t)) := by
        rw [hq_eq]
        have h1 : (∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0))) = H (p, 0) - H (0, 0) := by
          simpa using Finset.sum_range_sub (fun r : ℕ => H ((r : ℤ), 0)) p
        have h2 : (∑ t ∈ Finset.range s₀, (H (p, (t + 1 : ℕ)) - H (p, t))) = H (p, s₀) - H (p, 0) := by
          simpa using Finset.sum_range_sub (fun t : ℕ => H (p, (t : ℤ))) s₀
        rw [h1, h2]; abel
      have h00_bd : Real.sqrt (frobNormSq (H (0, 0))) ≤ 256 * C_col * α := by
        have hrew : H (0, 0) =
            (((S : ℝ) * iterDiff (2 * (S : ℝ))⁻¹ [μ, μ] (normPhysModeScalar m isG j)
                ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) : ℝ) : ℂ) • col_j +
            (((S : ℝ) * iterDiff (2 * (S : ℝ))⁻¹ [μ, μ] (normPhysModeScalar m isG j)
                ((c.1.1 : ℝ) / (L : ℝ) + (if μ = 0 then -(2 * (S : ℝ))⁻¹ else 0))
                ((c.2.1 : ℝ) / (L : ℝ) + (if μ = 0 then 0 else -(2 * (S : ℝ))⁻¹)) : ℝ) : ℂ) • col_j := by
          have ha := hdS_pt μ (0, 0); have hb := hanc_eq μ
          have hsub : H (0, 0) = (if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c (0, 0))
              else (discreteGradField S u).2 (subcellShiftSite R c (0, 0))) -
              (if μ = 0 then (linCombPair T dSu_anc).1 else (linCombPair T dSu_anc).2) := by
            dsimp only [H]; split_ifs <;> rfl
          rw [hsub, ha, hb, ← sub_smul, ← add_smul, ← Complex.ofReal_sub, ← Complex.ofReal_add]; congr 2
          dsimp only [iterDiff, axisShift2]
          by_cases hμ : μ = 0
          · subst hμ; simp only [↓reduceIte, Int.cast_zero, zero_div, add_zero]
            have h1 : (c.1.1 : ℝ) / (L : ℝ) + (S : ℝ)⁻¹ = (c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹ + (2 * (S : ℝ))⁻¹ := by
              field_simp [hS_pos.ne']; ring
            have h2 : (c.1.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ + (2 * (S : ℝ))⁻¹ = (c.1.1 : ℝ) / (L : ℝ) := by ring
            have h3 : (c.1.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ = (c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹ := by ring
            rw [h1, h2, h3]; ring
          · have hμ1 : μ = 1 := by omega
            subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Int.cast_zero, zero_div, add_zero]
            have h1 : (c.2.1 : ℝ) / (L : ℝ) + (S : ℝ)⁻¹ = (c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹ + (2 * (S : ℝ))⁻¹ := by
              field_simp [hS_pos.ne']; ring
            have h2 : (c.2.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ + (2 * (S : ℝ))⁻¹ = (c.2.1 : ℝ) / (L : ℝ) := by ring
            have h3 : (c.2.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ = (c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹ := by ring
            rw [h1, h2, h3]; ring
        have hKS_le : (K_cut + 4 * Real.pi * (m : ℝ)) / (S : ℝ) ≤ α := by
          dsimp only [α]; rw [hS_eq]
          exact div_le_div_of_nonneg_left (by positivity) hL_pos (by nlinarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR])
        have hpt2 : ∀ u v : ℝ, Real.sqrt (frobNormSq ((((S : ℝ) * iterDiff (2 * (S : ℝ))⁻¹ [μ, μ]
            (normPhysModeScalar m isG j) u v : ℝ) : ℂ) • col_j)) ≤ 128 * C_col * α := fun u v => by
          rw [hfrob_smul]
          have hb := abs_S_iterDiff_normPhysModeScalar_le hS hM_pos hK hMm isG j (2 * (S : ℝ))⁻¹ hhalf_δ [μ, μ] (by simp) u v
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one, pow_one] at hb
          calc _ ≤ ((2 : ℝ) ^ 2 * 32 * ((K_cut + 4 * Real.pi * (m : ℝ)) / (S : ℝ))) * C_col :=
                mul_le_mul hb hcol_rt (Real.sqrt_nonneg _) (by positivity)
            _ ≤ ((2 : ℝ) ^ 2 * 32 * α) * C_col := by gcongr
            _ = 128 * C_col * α := by ring
        rw [hrew]
        have ha := hpt2 ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ))
        have hb := hpt2 ((c.1.1 : ℝ) / (L : ℝ) + if μ = 0 then -(2 * (S : ℝ))⁻¹ else 0)
          ((c.2.1 : ℝ) / (L : ℝ) + if μ = 0 then 0 else -(2 * (S : ℝ))⁻¹)
        exact (sqrt_frobNormSq_add_le _ _).trans (by linarith only [ha, hb])
      have hstep1 : ∀ r : ℕ, Real.sqrt (frobNormSq (H ((r + 1 : ℕ), 0) - H (r, 0))) ≤ 128 * C_col * α / (R : ℝ) := fun r => by
        rw [le_div_iff₀' hR_pos]
        have hsub : H ((r + 1 : ℕ), 0) - H (r, 0) =
            (if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c ((r : ℤ) + 1, 0)) - (discreteGradField S u).1 (subcellShiftSite R c (r, 0))
             else (discreteGradField S u).2 (subcellShiftSite R c ((r : ℤ) + 1, 0)) - (discreteGradField S u).2 (subcellShiftSite R c (r, 0))) := by
          dsimp only [H]; split_ifs <;> simp only [Nat.cast_add, Nat.cast_one] <;> abel
        rw [hsub]; simpa using h2_bd μ 0 (r, 0)
      have hstep2 : ∀ t : ℕ, Real.sqrt (frobNormSq (H (p, (t + 1 : ℕ)) - H (p, t))) ≤ 128 * C_col * α / (R : ℝ) := fun t => by
        rw [le_div_iff₀' hR_pos]
        have hsub : H (p, (t + 1 : ℕ)) - H (p, t) =
            (if μ = 0 then (discreteGradField S u).1 (subcellShiftSite R c (p, (t : ℤ) + 1)) - (discreteGradField S u).1 (subcellShiftSite R c (p, t))
             else (discreteGradField S u).2 (subcellShiftSite R c (p, (t : ℤ) + 1)) - (discreteGradField S u).2 (subcellShiftSite R c (p, t))) := by
          dsimp only [H]; split_ifs <;> simp only [Nat.cast_add, Nat.cast_one] <;> abel
        rw [hsub]; simpa using h2_bd μ 1 (p, t)
      have hs1 : Real.sqrt (frobNormSq (∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0)))) ≤ 128 * C_col * α := by
        calc _ ≤ ∑ r ∈ Finset.range p, Real.sqrt (frobNormSq (H ((r + 1 : ℕ), 0) - H (r, 0))) := sqrt_frobNormSq_sum_le _ _
          _ ≤ ∑ _r ∈ Finset.range p, (128 * C_col * α / (R : ℝ)) := Finset.sum_le_sum fun r _ => hstep1 r
          _ = (p : ℝ) * (128 * C_col * α / (R : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (R : ℝ) * (128 * C_col * α / (R : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hpR) (by positivity)
          _ = 128 * C_col * α := by field_simp [hR_pos.ne']
      have hs2 : Real.sqrt (frobNormSq (∑ t ∈ Finset.range s₀, (H (p, (t + 1 : ℕ)) - H (p, t)))) ≤ 128 * C_col * α := by
        calc _ ≤ ∑ t ∈ Finset.range s₀, Real.sqrt (frobNormSq (H (p, (t + 1 : ℕ)) - H (p, t))) := sqrt_frobNormSq_sum_le _ _
          _ ≤ ∑ _t ∈ Finset.range s₀, (128 * C_col * α / (R : ℝ)) := Finset.sum_le_sum fun t _ => hstep2 t
          _ = (s₀ : ℝ) * (128 * C_col * α / (R : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (R : ℝ) * (128 * C_col * α / (R : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hsR) (by positivity)
          _ = 128 * C_col * α := by field_simp [hR_pos.ne']
      change Real.sqrt (frobNormSq (H q)) ≤ _
      rw [htel]
      have t1 := sqrt_frobNormSq_add_le (H (0, 0) + ∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0)))
        (∑ t ∈ Finset.range s₀, (H (p, (t + 1 : ℕ)) - H (p, t)))
      have t2 := sqrt_frobNormSq_add_le (H (0, 0)) (∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0)))
      linarith
    unfold staggeredCellC1Norm
    have hsub_c : ∀ (A B C : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), (A - C) - (B - C) = A - B := fun _ _ _ => by abel
    simp_rw [hsub_c]
    have hb0 : finsetSupNonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq ((discreteGradField S u).1 (subcellShiftSite R c q) - (linCombPair T dSu_anc).1))) ≤ 512 * C_col * α :=
      hsup_le _ _ _ (by positivity) fun q hq => by
        unfold cellHorizEdges at hq; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hq
        simpa using hosc_pt 0 q (by omega) (by omega) (by omega) (by omega)
    have hb1 : finsetSupNonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq ((discreteGradField S u).2 (subcellShiftSite R c q) - (linCombPair T dSu_anc).2))) ≤ 512 * C_col * α :=
      hsup_le _ _ _ (by positivity) fun q hq => by
        unfold cellVertEdges at hq; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hq
        simpa using hosc_pt 1 q (by omega) (by omega) (by omega) (by omega)
    have hd_R : ∀ (s : Finset LatticeSite) (f : LatticeSite → ℝ),
        (∀ q ∈ s, (R : ℝ) * f q ≤ 128 * C_col * α) → (R : ℝ) * finsetSupNonneg s f ≤ 128 * C_col * α := fun s f hf => by
      have h1 : finsetSupNonneg s f ≤ 128 * C_col * α / (R : ℝ) :=
        hsup_le _ _ _ (by positivity) fun q hq => (le_div_iff₀' hR_pos).mpr (hf q hq)
      calc (R : ℝ) * finsetSupNonneg s f ≤ (R : ℝ) * (128 * C_col * α / (R : ℝ)) := mul_le_mul_of_nonneg_left h1 hR_pos.le
        _ = 128 * C_col * α := by field_simp [hR_pos.ne']
    have hd00 := hd_R (validGridNeighbors (cellHorizEdges R) (1, 0)) _ fun q _ => by simpa using h2_bd 0 0 q
    have hd01 := hd_R (validGridNeighbors (cellHorizEdges R) (0, 1)) _ fun q _ => by simpa using h2_bd 0 1 q
    have hd10 := hd_R (validGridNeighbors (cellVertEdges R) (1, 0)) _ fun q _ => by simpa using h2_bd 1 0 q
    have hd11 := hd_R (validGridNeighbors (cellVertEdges R) (0, 1)) _ fun q _ => by simpa using h2_bd 1 1 q
    rw [mul_add, mul_add, mul_add]; linarith only [hb0, hb1, hd00, hd01, hd10, hd11, mul_nonneg hCcol hα_nn]
  · -- Conclusion 3: `dotProduct (dSu_anc ∘ symm) (dSu_anc ∘ symm) ≤ 10000 * C_col²`
    have hdot_eq : dotProduct (dSu_anc ∘ finProdFinEquiv.symm) (dSu_anc ∘ finProdFinEquiv.symm) =
        frobNormSq (linCombPair T dSu_anc).1 + frobNormSq (linCombPair T dSu_anc).2 := by
      unfold dotProduct
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have hsq_μ : ∀ μ : Fin 2, (∑ b : Fin M.dim, dSu_anc (μ, b) * dSu_anc (μ, b)) =
          frobNormSq (if μ = 0 then (linCombPair T dSu_anc).1 else (linCombPair T dSu_anc).2) := fun μ => by
        have hmem : (if μ = 0 then (linCombPair T dSu_anc).1 else (linCombPair T dSu_anc).2) ∈
            Submodule.span ℝ (Set.range T) := by rw [hanc_eq μ]; exact Submodule.smul_mem _ _ hcol_span
        rw [← frobNormSq_eq_sum_frobInner_sq M T hskew horth _ hmem]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hcoord : frobInner (T b) (if μ = 0 then (linCombPair T dSu_anc).1 else (linCombPair T dSu_anc).2) = dSu_anc (μ, b) := by
          unfold linCombPair
          have hlin : ∀ (v : Fin M.dim → ℝ), frobInner (T b) (∑ a : Fin M.dim, ((v a : ℝ) : ℂ) • T a) = v b := fun v => by
            have hsum : ∀ s : Finset (Fin M.dim), frobInner (T b) (∑ a ∈ s, ((v a : ℝ) : ℂ) • T a) =
                ∑ a ∈ s, v a * frobInner (T b) (T a) := fun s => by
              classical induction s using Finset.induction_on with
              | empty => unfold frobInner; simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; unfold frobInner
                rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
                  smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
            rw [hsum Finset.univ, Finset.sum_eq_single b]
            · simp [horth b b]
            · intro a _ hab; simp [horth b a, Ne.symm hab]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          by_cases hμ : μ = 0
          · subst hμ; simp only [↓reduceIte]; exact hlin (fun a => dSu_anc (0, a))
          · have hμ1 : μ = 1 := by omega
            subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; exact hlin (fun a => dSu_anc (1, a))
        rw [hcoord, sq]
      simpa using congrArg₂ (· + ·) (hsq_μ 0) (hsq_μ 1)
    rw [hdot_eq]
    have hμ_sq : ∀ μ : Fin 2, frobNormSq (if μ = 0 then (linCombPair T dSu_anc).1 else (linCombPair T dSu_anc).2) ≤ 4096 * C_col ^ 2 := fun μ => by
      have hrt : Real.sqrt (frobNormSq (if μ = 0 then (linCombPair T dSu_anc).1 else (linCombPair T dSu_anc).2)) ≤ 64 * C_col := by
        rw [hanc_eq μ, hfrob_smul]
        have hstep : (if μ = 0 then
            normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)) -
            normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ))
          else
            normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) -
            normPhysModeScalar m isG j ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹)) =
          iterDiff (S : ℝ)⁻¹ [μ] (normPhysModeScalar m isG j)
            ((c.1.1 : ℝ) / (L : ℝ) - (if μ = 0 then (2 * (S : ℝ))⁻¹ else 0))
            ((c.2.1 : ℝ) / (L : ℝ) - (if μ = 0 then 0 else (2 * (S : ℝ))⁻¹)) := by
          dsimp only [iterDiff, axisShift2]
          by_cases hμ : μ = 0
          · subst hμ; simp only [↓reduceIte, sub_zero]
            have h1 : (c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹ + (S : ℝ)⁻¹ = (c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹ := by
              field_simp [hS_pos.ne']; ring
            rw [h1]
          · have hμ1 : μ = 1 := by omega
            subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, sub_zero]
            have h1 : (c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹ + (S : ℝ)⁻¹ = (c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹ := by
              field_simp [hS_pos.ne']; ring
            rw [h1]
        rw [hstep]
        have hb := abs_S_iterDiff_normPhysModeScalar_le hS hM_pos hK hMm isG j (S : ℝ)⁻¹ hSinv [μ] le_rfl
          ((c.1.1 : ℝ) / (L : ℝ) - (if μ = 0 then (2 * (S : ℝ))⁻¹ else 0))
          ((c.2.1 : ℝ) / (L : ℝ) - (if μ = 0 then 0 else (2 * (S : ℝ))⁻¹))
        simp only [List.length_singleton, pow_one, Nat.sub_self, pow_zero, mul_one] at hb
        calc _ ≤ (2 * 32) * C_col := mul_le_mul hb hcol_rt (Real.sqrt_nonneg _) (by norm_num)
          _ = 64 * C_col := by ring
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
      linarith [show (64 * C_col) ^ 2 = 4096 * C_col ^ 2 by ring]
    have h0 := hμ_sq 0; have h1 := hμ_sq 1
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
    nlinarith [sq_nonneg C_col]
  · -- Conclusion 4: `subcellSiteSup R L c u ≤ 2 * M_cut⁻¹ * C_col`
    unfold subcellSiteSup
    refine hsup_le _ _ _ (by positivity) fun q _ => ?_
    dsimp only [u, uCont]; rw [hfrob_smul]
    have hsc : |normPhysModeScalar m isG j (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)) (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ))| ≤ 2 * M_cut⁻¹ := by
      unfold normPhysModeScalar
      have hp_ge : M_cut ≤ norm2Pi j.2.2.1 := by
        rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1
      have hp_pos : 0 < norm2Pi j.2.2.1 := lt_of_lt_of_le hM_pos hp_ge
      have hχ01 : 0 ≤ cutoffChiReal m (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)) (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ)) ∧
          cutoffChiReal m (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)) (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ)) ≤ 1 := by
        unfold cutoffChiReal
        have h1 : ∀ t : ℝ, 0 ≤ 1 - Real.cos (Real.pi * t) ^ (2 * m) ∧ 1 - Real.cos (Real.pi * t) ^ (2 * m) ≤ 1 := fun t => by
          have hc : 0 ≤ Real.cos (Real.pi * t) ^ (2 * m) ∧ Real.cos (Real.pi * t) ^ (2 * m) ≤ 1 := by
            rw [pow_mul]; exact ⟨pow_nonneg (sq_nonneg _) m, pow_le_one₀ (sq_nonneg _)
              (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t), sq_nonneg (Real.sin (Real.pi * t))])⟩
          exact ⟨by linarith, by linarith⟩
        set x1 := (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ))
        set x2 := (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ))
        have h12 : (1 - Real.cos (Real.pi * x1) ^ (2 * m)) * (1 - Real.cos (Real.pi * x2) ^ (2 * m)) ≤ 1 :=
          (mul_le_mul (h1 x1).2 (h1 x2).2 (h1 x2).1 zero_le_one).trans_eq (one_mul 1)
        have h12_nn : 0 ≤ (1 - Real.cos (Real.pi * x1) ^ (2 * m)) * (1 - Real.cos (Real.pi * x2) ^ (2 * m)) :=
          mul_nonneg (h1 x1).1 (h1 x2).1
        exact ⟨sq_nonneg _, by nlinarith⟩
      set θq := 2 * Real.pi * ((j.2.2.1.1 : ℝ) * (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)) +
        (j.2.2.1.2 : ℝ) * (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ)))
      have hph1 : |(if isG then modePhaseG j.2.1 θq else modePhaseF j.2.1 θq)| ≤ 1 := by
        cases isG <;> cases j.2.1 <;> simp [modePhaseF, modePhaseG, Real.abs_cos_le_one, Real.abs_sin_le_one]
      have hrt2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos (inv_pos.mpr hp_pos),
        abs_of_nonneg hχ01.1]
      calc Real.sqrt 2 * (norm2Pi j.2.2.1)⁻¹ * cutoffChiReal m (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)) (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ)) * |(if isG then modePhaseG j.2.1 θq else modePhaseF j.2.1 θq)|
          ≤ 2 * M_cut⁻¹ * 1 * 1 := by
            have hinv := inv_anti₀ hM_pos hp_ge
            have hχ0 := hχ01.1
            have hχ1 := hχ01.2
            gcongr
        _ = 2 * M_cut⁻¹ := by ring
    exact mul_le_mul hsc hcol_rt (Real.sqrt_nonneg _) (by positivity)

end PCMMassGap
