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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1–2.3 Physical `eq:res2` Subcell-Oscillation `L²` & Column Bounds

Completes `ConcretePhysicalRes229.lean` to prove the exact `eq:res2` column bounds
(`v1.tex:515–537, 740–745`) for all four normalized residual combinations
(`ũ_i ∈ {f_i, p g_i}`, `F̃_j ∈ {d_S f_j, q d_S g_j}`):
1. **`physMode_iterDiff_grid_L2_le`:** Unified Parseval `L²` synthesis for `iterDiff δ steps`
   (`1 ≤ steps.length`) of any unit combination `∑_i d_i ũ_i` (both `isG = false` and `isG = true`)
   at ANY fixed offset `(δ₁, δ₂)`, using `cutoffChiReal_iterDiff_le`, `iterDiff_modePhase_eq`,
   `shifted_weighted_mode_parseval_L2`, and `iterDiff_mul_eq_leibnizSplits`.
2. **`physMode_subcell_osc_L2_le`:** Combines `discrete_rect_pointwise_le_telescoping R` with
   `physMode_iterDiff_grid_L2_le` (orders `r = 2, 3, 4` + corner shift `δ = (2 S)⁻¹`, `[μ, μ]`)
   and averages over `(r₁, r₂) ∈ Fin R × Fin R` to prove
   `L⁻² ∑_c (staggeredCellC1Norm R (d_S ũ_d - dSũ_d)_c)² ≤ C_osc * M.dim * ((K + 4π m) / L)² * ∑ d²`.
3. **`single_physMode_C1_and_osc_le`:** Uniform single-mode subcell `C¹` and oscillation bounds.
4. **`eq_res2_RDet_column_le` & `eq_res2_RNoise_column_le`:** End-to-end `eq:res2` column bounds
   `∑_i (R̃_det(i, j)(ω))² ≤ C * M.dim * H_sc² * (1 + m)² * ((K + 4π m) / L)²` and
   `∑_i E[(R̃_noise(i, j))²] ≤ C * M.dim * E_sc² * (1 + m)⁴ * (K / L)²`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Unified `iterDiff` Grid `L²` Synthesis for Both `f_i` and `p g_i` -/

/-- Normalized scalar profile `√2 * p⁻¹ * χ(x, y) * phase(σ, 2π k·(x, y))` shared by
BOTH `physModeF` (`isG = false`) and `p * physModeG` (`isG = true`). -/
noncomputable def normPhysModeScalar {M : PCMGroupRep} {M_cut K_cut : ℝ} (m : ℕ) (isG : Bool)
    (i : OrderedModeIdx M M_cut K_cut) (x y : ℝ) : ℝ :=
  let k := i.2.2.1
  let p := norm2Pi k
  Real.sqrt 2 * p⁻¹ * cutoffChiReal m x y *
    (if isG then modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * x + (k.2 : ℝ) * y))
     else modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * x + (k.2 : ℝ) * y)))

private lemma list_sum_eq_fin_sum (l : List ℝ) : l.sum = ∑ i : Fin l.length, l.get i := by
  rw [← List.sum_ofFn, List.ofFn_get]

/-- Unified Parseval `L²` synthesis for `iterDiff δ steps` (`1 ≤ steps.length`) of ANY linear
combination of `normPhysModeScalar m isG i` weighted by matrix colors `col i ∈ span(T)` with
`frobNormSq (col i) ≤ C_col²` (`col i = T i.1` with `C_col = 1` for `f_i`, or
`col i = physModeGColor M T A₁ A₂ i` with `C_col = 2` for `p g_i`)! -/
public theorem physMode_iterDiff_grid_L2_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {L m : ℕ} (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (halias : K_cut < Real.pi * (L : ℝ))
    (isG : Bool) (col : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hcol_span : ∀ i, col i ∈ Submodule.span ℝ (Set.range T))
    (_hcol_indep_σ : ∀ a k σ, col (a, (σ, k)) = col (a, (false, k)))
    {C_col : ℝ} (_hCcol : 0 ≤ C_col) (hcol_bd : ∀ i, frobNormSq (col i) ≤ C_col ^ 2)
    (δ δ₁ δ₂ : ℝ) (steps : List (Fin 2)) (hsteps : 1 ≤ steps.length)
    (d : OrderedModeIdx M M_cut K_cut → ℝ) :
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * iterDiff δ steps (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) : ℝ) : ℂ) • col i) ≤
      ((2 : ℝ) ^ steps.length * 16 * C_col) ^ 2 * (M.dim : ℝ) *
        (|δ| * ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ (steps.length - 1)) ^ 2 *
        ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  set r := steps.length
  set A_bd := |δ| * ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ (r - 1)
  have hA_nn : 0 ≤ A_bd := by positivity
  -- Step 1: Expand `frobNormSq` in the orthonormal basis `T b`, and split `a` via Cauchy–Schwarz!
  have hcoord : ∀ c : Fin L × Fin L,
      frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * iterDiff δ steps (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) : ℝ) : ℂ) • col i) =
      ∑ b : Fin M.dim, (∑ i : OrderedModeIdx M M_cut K_cut,
        d i * frobInner (T b) (col i) *
          iterDiff δ steps (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)) ^ 2 := by
    intro c
    have hmem : (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * iterDiff δ steps (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) : ℝ) : ℂ) • col i) ∈
        Submodule.span ℝ (Set.range T) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hcol_span i)
    rw [← frobNormSq_eq_sum_frobInner_sq M T hskew horth _ hmem]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have hlin : ∀ (s : Finset (OrderedModeIdx M M_cut K_cut)) (f : OrderedModeIdx M M_cut K_cut → ℝ),
        frobInner (T b) (∑ i ∈ s, ((f i : ℝ) : ℂ) • col i) = ∑ i ∈ s, f i * frobInner (T b) (col i) := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => unfold frobInner; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        unfold frobInner
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hlin Finset.univ]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Step 2: For a SINGLE fixed `(b, a)` pair and a SINGLE Leibniz term `t ∈ leibnizSplits steps`,
  -- apply `shifted_weighted_mode_parseval_L2`!
  let splits := leibnizSplits steps
  have hsplits_len : splits.length = 2 ^ r := leibnizSplits_length steps
  have hleib_pt : ∀ (i : OrderedModeIdx M M_cut K_cut) (c : Fin L × Fin L),
      iterDiff δ steps (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) =
      ∑ idx : Fin splits.length,
        let t := splits.get idx
        let pf := shiftAxes δ t.2.1 ((c.1.1 : ℝ) / (L : ℝ) + δ₁, (c.2.1 : ℝ) / (L : ℝ) + δ₂)
        let α_k := 2 * Real.pi * ((i.2.2.1.1 : ℝ) * δ₁ + (i.2.2.1.2 : ℝ) * δ₂)
        ((norm2Pi i.2.2.1)⁻¹ * iterDiffWeight δ i.2.2.1 t.2.2) *
          (iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2 * Real.sqrt 2 *
            (if isG then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
                (i.2.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ i.2.2.1 t.2.2))
             else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
                (i.2.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ i.2.2.1 t.2.2)))) := by
    intro i c
    have hsc_pull : ∀ (s : List (Fin 2)) (α : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ),
        iterDiff δ s (fun u v => α * f u v) x y = α * iterDiff δ s f x y := by
      intro s α f; induction s with
      | nil => intro x y; rfl
      | cons μ rest ih => intro x y; simp only [iterDiff]; rw [ih, ih]; ring
    have hfun : normPhysModeScalar m isG i = fun x y =>
        (Real.sqrt 2 * (norm2Pi i.2.2.1)⁻¹) *
          (cutoffChiReal m x y *
            (if isG then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * x + (i.2.2.1.2 : ℝ) * y))
             else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * x + (i.2.2.1.2 : ℝ) * y)))) := by
      funext x y; unfold normPhysModeScalar; ring
    rw [hfun, hsc_pull, iterDiff_mul_eq_leibnizSplits]
    have hmap_sum : (splits.map fun t =>
          let pf := shiftAxes δ t.2.1 ((c.1.1 : ℝ) / (L : ℝ) + δ₁, (c.2.1 : ℝ) / (L : ℝ) + δ₂)
          iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2 *
            iterDiff δ t.2.2 (fun x y => if isG then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * x + (i.2.2.1.2 : ℝ) * y))
              else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * x + (i.2.2.1.2 : ℝ) * y)))
              ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)).sum =
        ∑ idx : Fin splits.length,
          let t := splits.get idx
          let pf := shiftAxes δ t.2.1 ((c.1.1 : ℝ) / (L : ℝ) + δ₁, (c.2.1 : ℝ) / (L : ℝ) + δ₂)
          iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2 *
            iterDiff δ t.2.2 (fun x y => if isG then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * x + (i.2.2.1.2 : ℝ) * y))
              else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * x + (i.2.2.1.2 : ℝ) * y)))
              ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) := by
      rw [list_sum_eq_fin_sum]
      refine Finset.sum_bij (fun idx _ => ⟨idx.1, by simpa using idx.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun idx _ => by simp only [List.get_eq_getElem, List.getElem_map])
    rw [hmap_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    dsimp only
    set t := splits.get idx
    have hph := iterDiff_modePhase_eq δ i.2.2.1 0 isG i.2.1 t.2.2 ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)
    simp only [add_zero] at hph
    have harg : 2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ) + δ₁) +
          (i.2.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ) + δ₂)) + iterDiffPhase δ i.2.2.1 t.2.2 =
        2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
          (i.2.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) +
        (2 * Real.pi * ((i.2.2.1.1 : ℝ) * δ₁ + (i.2.2.1.2 : ℝ) * δ₂) + iterDiffPhase δ i.2.2.1 t.2.2) := by ring
    rw [hph, harg]; ring
  -- Step 3: Bound each fixed `(b, idx)` sum via `shifted_weighted_mode_parseval_L2`!
  have hterm_bd : ∀ (b : Fin M.dim) (idx : Fin splits.length),
      let t := splits.get idx
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ a : Fin M.dim,
        (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
          let pf := shiftAxes δ t.2.1 ((c.1.1 : ℝ) / (L : ℝ) + δ₁, (c.2.1 : ℝ) / (L : ℝ) + δ₂)
          let α_k := 2 * Real.pi * ((p.2.1.1 : ℝ) * δ₁ + (p.2.1.2 : ℝ) * δ₂)
          (d (a, p) * frobInner (T b) (col (a, p))) *
            ((norm2Pi p.2.1)⁻¹ * iterDiffWeight δ p.2.1 t.2.2) *
            (iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2 * Real.sqrt 2 *
              (if isG then modePhaseG p.1 (2 * Real.pi * ((p.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
                  (p.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ p.2.1 t.2.2))
               else modePhaseF p.1 (2 * Real.pi * ((p.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
                  (p.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ p.2.1 t.2.2))))) ^ 2 ≤
      (16 * A_bd) ^ 2 * ∑ i : OrderedModeIdx M M_cut K_cut, (d i * frobInner (T b) (col i)) ^ 2 := by
    intro b idx t
    have ht_mem : t ∈ leibnizSplits steps := List.get_mem splits idx
    have hsum_len : t.1.length + t.2.2.length = r := leibnizSplits_sum_len steps t ht_mem
    let χ_t : Fin L × Fin L → ℝ := fun c =>
      let pf := shiftAxes δ t.2.1 ((c.1.1 : ℝ) / (L : ℝ) + δ₁, (c.2.1 : ℝ) / (L : ℝ) + δ₂)
      iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2
    let C_χt : ℝ := 16 * (4 * Real.pi * (m : ℝ) * |δ|) ^ t.1.length
    have hχ_bd : ∀ c : Fin L × Fin L, |χ_t c| ≤ C_χt := fun c =>
      cutoffChiReal_iterDiff_le m δ t.1 _ _
    let W_t : ℝ := if t.2.2.length = 0 then M_cut⁻¹ else |δ| * (K_cut * |δ|) ^ (t.2.2.length - 1)
    have hW_nn : 0 ≤ W_t := by dsimp only [W_t]; split_ifs <;> positivity
    have hw_bd : ∀ k ∈ halfAnnulusInt M_cut K_cut, |(norm2Pi k)⁻¹ * iterDiffWeight δ k t.2.2| ≤ W_t := by
      intro k hk
      have hp_ge : M_cut ≤ norm2Pi k := by
        rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le hk).1
      have hp_pos : 0 < norm2Pi k := lt_of_lt_of_le hM_pos hp_ge
      have hp_le : norm2Pi k ≤ K_cut := by
        rw [← freq2PiNorm_eq_norm2Pi]; exact mem_halfAnnulusInt_le_K hK hk
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
      dsimp only [W_t]
      split_ifs with hb0
      · have hnil : t.2.2 = [] := List.eq_nil_of_length_eq_zero hb0
        rw [hnil]; simp only [iterDiffWeight, abs_one, mul_one]
        exact inv_anti₀ hM_pos hp_ge
      · have hb1 : 1 ≤ t.2.2.length := Nat.one_le_iff_ne_zero.mpr hb0
        have hw1 := abs_iterDiffWeight_le_norm2Pi δ k t.2.2
        have hpow_eq : (norm2Pi k * |δ|) ^ t.2.2.length =
            (norm2Pi k * |δ|) * (norm2Pi k * |δ|) ^ (t.2.2.length - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hb1]
        calc (norm2Pi k)⁻¹ * |iterDiffWeight δ k t.2.2|
            ≤ (norm2Pi k)⁻¹ * (norm2Pi k * |δ|) ^ t.2.2.length :=
              mul_le_mul_of_nonneg_left hw1 (by positivity)
          _ = |δ| * (norm2Pi k * |δ|) ^ (t.2.2.length - 1) := by rw [hpow_eq]; field_simp [hp_pos.ne']
          _ ≤ |δ| * (K_cut * |δ|) ^ (t.2.2.length - 1) := by gcongr
    have hprod_le : C_χt * W_t ≤ 16 * A_bd := by
      dsimp only [C_χt, W_t, A_bd]
      split_ifs with hb0
      · have ha_eq : t.1.length = r := by omega
        rw [ha_eq]
        have hpow_eq : (4 * Real.pi * (m : ℝ) * |δ|) ^ r =
            (4 * Real.pi * (m : ℝ) * |δ|) * (4 * Real.pi * (m : ℝ) * |δ|) ^ (r - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hsteps]
        rw [hpow_eq]
        have hratio : 4 * Real.pi * (m : ℝ) * M_cut⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hM_pos]; exact hMm
        have hbase : 4 * Real.pi * (m : ℝ) * |δ| ≤ (K_cut + 4 * Real.pi * (m : ℝ)) * |δ| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        calc 16 * (4 * Real.pi * (m : ℝ) * |δ| * (4 * Real.pi * (m : ℝ) * |δ|) ^ (r - 1)) * M_cut⁻¹
            = 16 * (4 * Real.pi * (m : ℝ) * M_cut⁻¹) * |δ| * (4 * Real.pi * (m : ℝ) * |δ|) ^ (r - 1) := by ring
          _ ≤ 16 * 1 * |δ| * ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ (r - 1) := by gcongr
          _ = 16 * (|δ| * ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ (r - 1)) := by ring
      · have hb1 : 1 ≤ t.2.2.length := Nat.one_le_iff_ne_zero.mpr hb0
        have hexp : t.1.length + (t.2.2.length - 1) = r - 1 := by omega
        have h1 : (4 * Real.pi * (m : ℝ) * |δ|) ^ t.1.length ≤
            ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ t.1.length :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) _
        have h2 : (K_cut * |δ|) ^ (t.2.2.length - 1) ≤
            ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ (t.2.2.length - 1) :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]) (abs_nonneg _)) _
        calc 16 * (4 * Real.pi * (m : ℝ) * |δ|) ^ t.1.length * (|δ| * (K_cut * |δ|) ^ (t.2.2.length - 1))
            ≤ 16 * ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ t.1.length *
                (|δ| * ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ (t.2.2.length - 1)) := by gcongr
          _ = 16 * (|δ| * (((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ t.1.length *
                ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ (t.2.2.length - 1))) := by ring
          _ = 16 * (|δ| * ((K_cut + 4 * Real.pi * (m : ℝ)) * |δ|) ^ (r - 1)) := by rw [← pow_add, hexp]
    have hparse := shifted_weighted_mode_parseval_L2 M hL_pos halias χ_t (by positivity) hχ_bd
      (fun k => (norm2Pi k)⁻¹ * iterDiffWeight δ k t.2.2)
      (fun k => 2 * Real.pi * ((k.1 : ℝ) * δ₁ + (k.2 : ℝ) * δ₂) + iterDiffPhase δ k t.2.2)
      hW_nn hw_bd isG (fun i => d i * frobInner (T b) (col i))
    have hsq_le : C_χt ^ 2 * W_t ^ 2 ≤ (16 * A_bd) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hprod_le 2
    exact hparse.trans (mul_le_mul_of_nonneg_right hsq_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Step 4: Combine over `a : Fin M.dim` (Cauchy–Schwarz) and `idx : Fin splits.length` (Cauchy–Schwarz),
  -- then sum over `b : Fin M.dim` using `∑ b, (frobInner (T b) (col i))² = frobNormSq (col i) ≤ C_col²`!
  simp_rw [hcoord, hleib_pt]
  have hcs_fin : ∀ {ι : Type} [Fintype ι] (f : ι → ℝ),
      (∑ x : ι, f x) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ x : ι, (f x) ^ 2 := fun f => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset _) (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h
  have hcell_cs : ∀ (c : Fin L × Fin L) (b : Fin M.dim),
      (∑ i : OrderedModeIdx M M_cut K_cut,
        d i * frobInner (T b) (col i) * ∑ idx : Fin splits.length,
          let t := splits.get idx
          let pf := shiftAxes δ t.2.1 ((c.1.1 : ℝ) / (L : ℝ) + δ₁, (c.2.1 : ℝ) / (L : ℝ) + δ₂)
          let α_k := 2 * Real.pi * ((i.2.2.1.1 : ℝ) * δ₁ + (i.2.2.1.2 : ℝ) * δ₂)
          ((norm2Pi i.2.2.1)⁻¹ * iterDiffWeight δ i.2.2.1 t.2.2) *
            (iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2 * Real.sqrt 2 *
              (if isG then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
                  (i.2.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ i.2.2.1 t.2.2))
               else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
                  (i.2.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ i.2.2.1 t.2.2))))) ^ 2 ≤
      ((2 : ℝ) ^ r * (M.dim : ℝ)) * ∑ idx : Fin splits.length, ∑ a : Fin M.dim,
        (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
          let t := splits.get idx
          let pf := shiftAxes δ t.2.1 ((c.1.1 : ℝ) / (L : ℝ) + δ₁, (c.2.1 : ℝ) / (L : ℝ) + δ₂)
          let α_k := 2 * Real.pi * ((p.2.1.1 : ℝ) * δ₁ + (p.2.1.2 : ℝ) * δ₂)
          (d (a, p) * frobInner (T b) (col (a, p))) *
            ((norm2Pi p.2.1)⁻¹ * iterDiffWeight δ p.2.1 t.2.2) *
            (iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2 * Real.sqrt 2 *
              (if isG then modePhaseG p.1 (2 * Real.pi * ((p.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
                  (p.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ p.2.1 t.2.2))
               else modePhaseF p.1 (2 * Real.pi * ((p.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
                  (p.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ p.2.1 t.2.2))))) ^ 2 := by
    intro c b
    let g : OrderedModeIdx M M_cut K_cut → Fin splits.length → ℝ := fun i idx =>
      let t := splits.get idx
      let pf := shiftAxes δ t.2.1 ((c.1.1 : ℝ) / (L : ℝ) + δ₁, (c.2.1 : ℝ) / (L : ℝ) + δ₂)
      let α_k := 2 * Real.pi * ((i.2.2.1.1 : ℝ) * δ₁ + (i.2.2.1.2 : ℝ) * δ₂)
      ((norm2Pi i.2.2.1)⁻¹ * iterDiffWeight δ i.2.2.1 t.2.2) *
        (iterDiff δ t.1 (cutoffChiReal m) pf.1 pf.2 * Real.sqrt 2 *
          (if isG then modePhaseG i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
              (i.2.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ i.2.2.1 t.2.2))
           else modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) +
              (i.2.2.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + (α_k + iterDiffPhase δ i.2.2.1 t.2.2))))
    have hreord : (∑ i : OrderedModeIdx M M_cut K_cut,
          d i * frobInner (T b) (col i) * ∑ idx : Fin splits.length, g i idx) =
        ∑ idx : Fin splits.length, ∑ a : Fin M.dim, ∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
          (d (a, p) * frobInner (T b) (col (a, p))) * g (a, p) idx := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Fintype.sum_prod_type]
    change (∑ i : OrderedModeIdx M M_cut K_cut, d i * frobInner (T b) (col i) * ∑ idx : Fin splits.length, g i idx) ^ 2 ≤ _
    rw [hreord]
    let inner : Fin splits.length → Fin M.dim → ℝ := fun idx a =>
      ∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut}, (d (a, p) * frobInner (T b) (col (a, p))) * g (a, p) idx
    have h1 := hcs_fin (fun idx : Fin splits.length => ∑ a : Fin M.dim, inner idx a)
    have h2 : ∀ idx : Fin splits.length, (∑ a : Fin M.dim, inner idx a) ^ 2 ≤
        (M.dim : ℝ) * ∑ a : Fin M.dim, (inner idx a) ^ 2 := fun idx => by
      simpa [Fintype.card_fin] using hcs_fin (fun a : Fin M.dim => inner idx a)
    have hcard_sp : (Fintype.card (Fin splits.length) : ℝ) = (2 : ℝ) ^ r := by
      rw [Fintype.card_fin, hsplits_len]; push_cast; rfl
    rw [hcard_sp] at h1
    change (∑ idx : Fin splits.length, ∑ a : Fin M.dim, inner idx a) ^ 2 ≤ _
    calc _ ≤ (2 : ℝ) ^ r * ∑ idx : Fin splits.length, ((M.dim : ℝ) * ∑ a : Fin M.dim, (inner idx a) ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ => h2 idx) (by positivity))
      _ = ((2 : ℝ) ^ r * (M.dim : ℝ)) * ∑ idx : Fin splits.length, ∑ a : Fin M.dim, (inner idx a) ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ = _ := by
          refine congrArg (((2 : ℝ) ^ r * (M.dim : ℝ)) * ·)
            (Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun a _ =>
              congrArg (· ^ 2) (Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm))
  have hsum_b : ∀ i : OrderedModeIdx M M_cut K_cut,
      (∑ b : Fin M.dim, (d i * frobInner (T b) (col i)) ^ 2) ≤ C_col ^ 2 * (d i) ^ 2 := fun i => by
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [frobNormSq_eq_sum_frobInner_sq M T hskew horth (col i) (hcol_span i)]
    rw [mul_comm (C_col ^ 2)]
    exact mul_le_mul_of_nonneg_left (hcol_bd i) (sq_nonneg _)
  calc ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ b : Fin M.dim, _
      ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ b : Fin M.dim,
          (((2 : ℝ) ^ r * (M.dim : ℝ)) * ∑ idx : Fin splits.length, ∑ a : Fin M.dim, _) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun b _ => hcell_cs c b) (by positivity)
    _ = ((2 : ℝ) ^ r * (M.dim : ℝ)) * ∑ b : Fin M.dim, ∑ idx : Fin splits.length,
          (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ a : Fin M.dim, _) := by
        simp_rw [← Finset.mul_sum]
        rw [mul_left_comm]; congr 1; congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ ≤ ((2 : ℝ) ^ r * (M.dim : ℝ)) * ∑ b : Fin M.dim, ∑ _idx : Fin splits.length,
          ((16 * A_bd) ^ 2 * ∑ i : OrderedModeIdx M M_cut K_cut, (d i * frobInner (T b) (col i)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun idx _ => hterm_bd b idx) (by positivity)
    _ = ((2 : ℝ) ^ r * (M.dim : ℝ)) * ((2 : ℝ) ^ r * (16 * A_bd) ^ 2) *
          ∑ i : OrderedModeIdx M M_cut K_cut, ∑ b : Fin M.dim, (d i * frobInner (T b) (col i)) ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsplits_len, nsmul_eq_mul,
          ← Finset.mul_sum]
        rw [Finset.sum_comm]; push_cast; ring
    _ ≤ ((2 : ℝ) ^ r * (M.dim : ℝ)) * ((2 : ℝ) ^ r * (16 * A_bd) ^ 2) *
          ∑ i : OrderedModeIdx M M_cut K_cut, (C_col ^ 2 * (d i) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsum_b i) (by positivity)
    _ = ((2 : ℝ) ^ r * 16 * C_col) ^ 2 * (M.dim : ℝ) * A_bd ^ 2 * ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
        rw [← Finset.mul_sum]; ring

end PCMMassGap
