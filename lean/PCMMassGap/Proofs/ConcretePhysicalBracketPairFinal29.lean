-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcreteFiveTermBridge29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcretePhysicalLattice29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcretePhysicalRes2Column29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Final29
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 Complete Ordered Bracket-Pair `L²` Bound (`eq:bracketpair`)

Proves `bracketpair_L2_sum_le_of_liu_6_5` (`v1.tex:699–739`) directly on `jointCellMeasure M C`
for ALL FOUR normalized physical blocks (`ũ_i ∈ {f_i, p_i g_i}`, `ṽ_j ∈ {f_j, q_j g_j}`) via the
rotation-only midpoint Fourier decomposition:
1. **`pure_noise_anchor_L2_le`:** Pure-noise anchor discrepancy bound
   `∫ p, (jointCurrentOfField M C h T 0 0 δ_anc p)² ≤ 2 (h + 1 + 2 d H_sc) L⁻² ∑_c ‖δ_anc c‖²`
   (NO `S²` factor!) via `integral_jointDerivRNoise_sq_le_of_liu_5_1` with `u = 0, F_anc = 0, BuF_anc = -δ_anc`.
2. **`endpoint_avg_normPhysMode_sub_mid_le`:** Pointwise bound
   `|p * ((ũ_i(z + δ e_μ) + ũ_i(z - δ e_μ)) / 2) - √2 χ(z) cos(π k_μ / S) φ_i(z)| ≤ 32 (π m p + 2 π² m²) / S²`
   directly from `cutoffChiReal_fourier_2d`.
3. **`bracketpair_L2_sum_le_of_liu_6_5`:** Combines (1) and (2) with `crude_jointCurrent_L2_le`,
   `carrier_weight_sum_le`, `halfAnnulus_ordered_pair_sums_le`, and
   `modeJointCurrent_ward_sum_le_of_liu_6_5`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Pure-Noise Anchor Discrepancy `L²` Bound (Zero `S²` Factor) -/

/-- Exact `L²(jointCellMeasure M C)` bound for a pure anchor-only discrepancy `δ_anc` (zero edge
field): specializes `integral_jointDerivRNoise_sq_le_of_liu_5_1` at `u = 0, F_anc = 0, BuF_anc = -δ_anc`,
paying ONLY `2 (h + 1 + 2 d H_sc) L⁻² ∑ c, ∑ j, (δ_anc c j)²` (ZERO `S²` or `R²` factor!). -/
public theorem pure_noise_anchor_L2_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_2 : ℝ, 0 < C_2 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ a, (T a)ᴴ = -T a) →
        (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) →
        (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) →
        (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T)) →
        (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) →
        concretePinnedHessianSup M β R ≤ h →
      ∀ (δ_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ),
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        (∫ p, (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) δ_anc p) ^ 2
          ∂(jointCellMeasure M C)) ≤
        2 * (h + 1 + 2 * (M.dim : ℝ) * H_sc) *
          (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ j : Fin 2 × Fin M.dim, (δ_anc c j) ^ 2) := by
  obtain ⟨C_8, C_2, _, hC2_pos, hNoise⟩ := integral_jointDerivRNoise_sq_le_of_liu_5_1 M hM hLiu
  refine ⟨C_2, hC2_pos, fun β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup δ_anc => ?_⟩
  intro H_sc
  have h0_lie : ∀ _x : LatticeSite, IsInLieAlg M (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    fun _ => ⟨by simp, fun _ => ⟨1, by simp⟩⟩
  have hbd := hNoise β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup
    (fun _ => 0) h0_lie (fun _ _ => rfl) (fun _ _ => 0) (fun c j => -δ_anc c j)
  -- Identify `jointCurrentOfField M C h T 0 0 δ_anc p = jointDerivRNoise M C T 0 ... 0 (-δ_anc) p`!
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  let eSymm : Fin (2 * M.dim) → Fin 2 × Fin M.dim := finProdFinEquiv.symm
  have hcur_eq : ∀ p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ),
      jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) δ_anc p =
      jointDerivRNoise M (h := h) C T (fun _ => 0) h0_lie (fun _ => 0) (fun _ _ => 0) (fun c j => -δ_anc c j) p := by
    intro p
    have hring0 : ringFieldCurrent M C (fun _ => 0) (fun _ => 0) p.1 = 0 := by
      unfold ringFieldCurrent
      have hpc0 : ∀ c, pinnedCellExpect M (restrictSubcell C p.1 c)
          (pinnedCellCurrentOfField M (restrictSubcell C p.1 c) (fun _ => 0) (fun _ => 0)) = 0 := fun c => by
        have hz : pinnedCellCurrentOfField M (restrictSubcell C p.1 c) (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
          funext ω; unfold pinnedCellCurrentOfField; simp
        rw [hz]; unfold pinnedCellExpect; simp
      simp_rw [hpc0, Finset.sum_const_zero, mul_zero]
    unfold jointCurrentOfField jointDerivRNoise
    rw [hring0, zero_add]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only
    have hneg0 : -((adMatrix M T 0).mulVec ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ eSymm)) -
        ((fun j : Fin 2 × Fin M.dim => -δ_anc c j) ∘ eSymm) = (δ_anc c) ∘ eSymm := by
      ext i; simp [eSymm, Function.comp_apply, Matrix.mulVec, dotProduct]
    have h0dot : dotProduct ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ eSymm)
        ((subcellSqrtDeriv M C h T (fun _ => 0) h0_lie p.1 c -
          (adMatrix M T 0 * subcellSqrtMat M C h T p.1 c - subcellSqrtMat M C h T p.1 c * adMatrix M T 0)).mulVec
          (fun i => p.2 (c, eSymm i))) = 0 := by
      simp [dotProduct, Function.comp_apply]
    change (∑ j : Fin 2 × Fin M.dim,
        (subcellSqrtMat M C h T p.1 c).mulVec ((δ_anc c) ∘ eSymm) (finProdFinEquiv j) * p.2 (c, j)) =
      dotProduct ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ eSymm)
        ((subcellSqrtDeriv M C h T (fun _ => 0) h0_lie p.1 c -
          (adMatrix M T 0 * subcellSqrtMat M C h T p.1 c - subcellSqrtMat M C h T p.1 c * adMatrix M T 0)).mulVec
          (fun i => p.2 (c, eSymm i))) +
      dotProduct (-((adMatrix M T 0).mulVec ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ eSymm)) -
          ((fun j : Fin 2 × Fin M.dim => -δ_anc c j) ∘ eSymm))
        ((subcellSqrtMat M C h T p.1 c).mulVec (fun i => p.2 (c, eSymm i)))
    rw [h0dot, zero_add, hneg0, ← Equiv.sum_comp finProdFinEquiv.symm]
    have hsym : ∀ i j, subcellSqrtMat M C h T p.1 c i j = subcellSqrtMat M C h T p.1 c j i := fun i j => by
      have h1 := congrFun (congrFun ((hspec c).1 p.1).eq j) i
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply, eSymm, Equiv.apply_symm_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring
  have hfun : (fun p => (jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) δ_anc p) ^ 2) =
      fun p => (jointDerivRNoise M (h := h) C T (fun _ => 0) h0_lie (fun _ => 0) (fun _ _ => 0) (fun c j => -δ_anc c j) p) ^ 2 :=
    funext fun p => congrArg (· ^ 2) (hcur_eq p)
  rw [hfun]
  refine hbd.trans_eq ?_
  dsimp only [H_sc]
  have hterm : ∀ (c : Fin L × Fin L) (K : ℝ),
      K ^ 2 * dotProduct ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ finProdFinEquiv.symm)
          ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ finProdFinEquiv.symm) +
        (h + 1 + 2 * (M.dim : ℝ) * (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2)) *
          dotProduct (-((adMatrix M T 0).mulVec ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ finProdFinEquiv.symm)) -
              ((fun j : Fin 2 × Fin M.dim => -δ_anc c j) ∘ finProdFinEquiv.symm))
            (-((adMatrix M T 0).mulVec ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ finProdFinEquiv.symm)) -
              ((fun j : Fin 2 × Fin M.dim => -δ_anc c j) ∘ finProdFinEquiv.symm)) =
      (h + 1 + 2 * (M.dim : ℝ) * (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2)) *
        ∑ j : Fin 2 × Fin M.dim, (δ_anc c j) ^ 2 := fun c K => by
    have hf0 : dotProduct ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ finProdFinEquiv.symm)
        ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ finProdFinEquiv.symm) = 0 := by simp [dotProduct]
    have hneg0 : -((adMatrix M T 0).mulVec ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ finProdFinEquiv.symm)) -
        ((fun j : Fin 2 × Fin M.dim => -δ_anc c j) ∘ finProdFinEquiv.symm) = (δ_anc c) ∘ finProdFinEquiv.symm := by
      ext i; simp [Function.comp_apply, Matrix.mulVec, dotProduct]
    rw [hf0, mul_zero, zero_add, hneg0]; congr 1
    unfold dotProduct; rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun j _ => by simp [sq]
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-! ### 2. Rotation-Only Midpoint Approximation & Exact Gradient Fourier Expansion -/

/-- Exact trig difference bound: `|cos(a + b) - cos a| ≤ |b| * (|a| + |b| / 2)` for all `a, b : ℝ`. -/
private lemma abs_cos_add_sub_cos_le_29 (a b : ℝ) :
    |Real.cos (a + b) - Real.cos a| ≤ |b| * (|a| + |b| / 2) := by
  have hid : Real.cos (a + b) - Real.cos a = -2 * Real.sin (a + b / 2) * Real.sin (b / 2) := by
    have h1 := Real.cos_add (a + b / 2) (b / 2)
    have h2 := Real.cos_sub (a + b / 2) (b / 2)
    have ha1 : a + b / 2 + b / 2 = a + b := by ring
    have ha2 : a + b / 2 - b / 2 = a := by ring
    rw [ha1] at h1; rw [ha2] at h2; linarith
  rw [hid, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs1 : |Real.sin (a + b / 2)| ≤ |a| + |b| / 2 :=
    Real.abs_sin_le_abs.trans ((abs_add_le a (b / 2)).trans_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]))
  have hs2 : |Real.sin (b / 2)| ≤ |b| / 2 :=
    Real.abs_sin_le_abs.trans_eq (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  calc 2 * |Real.sin (a + b / 2)| * |Real.sin (b / 2)|
      ≤ 2 * (|a| + |b| / 2) * (|b| / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num)) hs2 (abs_nonneg _) (by positivity)
    _ = |b| * (|a| + |b| / 2) := by ring

/-- **Rotation-only endpoint average approximation (`v1.tex:721–736`):**
at ANY midpoint `z = (z₁, z₂)` and axis `μ : Fin 2` (`δ = (2 S)⁻¹`), the normalized endpoint average
`p * ((normPhysModeScalar m isG i (z + δ e_μ) + normPhysModeScalar m isG i (z - δ e_μ)) / 2)`
differs from `√2 * cutoffChiReal m z₁ z₂ * Real.cos (π k_μ / S) * φ(σ, 2π k·z)` by at most
`32 * (π m p + 2 π² m²) / S²`! -/
public theorem endpoint_avg_normPhysMode_sub_mid_le
    {M : PCMGroupRep} {S m : ℕ} (hS : 1 ≤ S) (μ : Fin 2)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (isG : Bool)
    (i : OrderedModeIdx M M_cut K_cut) (z₁ z₂ : ℝ) :
    let k := i.2.2.1
    let p := norm2Pi k
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let a : ℝ := Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)
    let θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)
    let φ : ℝ → ℝ := fun t => if isG then modePhaseG i.2.1 t else modePhaseF i.2.1 t
    let u_avg : ℝ :=
      if μ = 0 then
        (normPhysModeScalar m isG i (z₁ + δ) z₂ + normPhysModeScalar m isG i (z₁ - δ) z₂) / 2
      else
        (normPhysModeScalar m isG i z₁ (z₂ + δ) + normPhysModeScalar m isG i z₁ (z₂ - δ)) / 2
    |p * u_avg - Real.sqrt 2 * cutoffChiReal m z₁ z₂ * Real.cos a * φ θ| ≤
      32 * (Real.pi * (m : ℝ) * p + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) / (S : ℝ) ^ 2 := by
  intro k p δ a θ φ u_avg
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hp_pos : 0 < p := lt_of_lt_of_le hM_pos (by
    dsimp only [p]; rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
  obtain ⟨c2, hc2_rep, hc2_l1⟩ := cutoffChiReal_fourier_2d m
  let br : ℤ × ℤ → ℝ := fun r => Real.pi * (if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ)) / (S : ℝ)
  let θr : ℤ × ℤ → ℝ := fun r => 2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂)
  -- Express `p * u_avg - √2 * χ(z) * cos a * φ θ` directly via `c2`!
  have hdiff_eq : p * u_avg - Real.sqrt 2 * cutoffChiReal m z₁ z₂ * Real.cos a * φ θ =
      Real.sqrt 2 * ∑ r ∈ cutoffBox2 m, c2 r *
        (((Real.cos (θr r + br r) * φ (θ + a) + Real.cos (θr r - br r) * φ (θ - a)) / 2) -
          Real.cos (θr r) * Real.cos a * φ θ) := by
    have hpu : p * u_avg = Real.sqrt 2 *
        ((if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ * φ (θ + a) + cutoffChiReal m (z₁ - δ) z₂ * φ (θ - a)
          else cutoffChiReal m z₁ (z₂ + δ) * φ (θ + a) + cutoffChiReal m z₁ (z₂ - δ) * φ (θ - a)) / 2) := by
      dsimp only [u_avg, φ]; unfold normPhysModeScalar
      have harg_p : (if μ = 0 then 2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂)
          else 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ))) = θ + a := by
        dsimp only [θ, a, δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
      have harg_m : (if μ = 0 then 2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂)
          else 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ))) = θ - a := by
        dsimp only [θ, a, δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
      have hp_ne : norm2Pi i.2.2.1 ≠ 0 := hp_pos.ne'
      by_cases hμ : μ = 0
      · simp only [hμ, ↓reduceIte] at harg_p harg_m ⊢
        rw [harg_p, harg_m]; dsimp only [p, k]; field_simp [hp_ne]
      · simp only [hμ, ↓reduceIte] at harg_p harg_m ⊢
        rw [harg_p, harg_m]; dsimp only [p, k]; field_simp [hp_ne]
    have hsh : ∀ r : ℤ × ℤ,
        (if μ = 0 then 2 * Real.pi * ((r.1 : ℝ) * (z₁ + δ) + (r.2 : ℝ) * z₂)
         else 2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * (z₂ + δ))) = θr r + br r ∧
        (if μ = 0 then 2 * Real.pi * ((r.1 : ℝ) * (z₁ - δ) + (r.2 : ℝ) * z₂)
         else 2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * (z₂ - δ))) = θr r - br r := fun r => by
      dsimp only [θr, br, δ]; split_ifs <;> constructor <;> field_simp [hS_pos.ne'] <;> ring
    rw [hpu, hc2_rep z₁ z₂]
    have hχpm : (if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ * φ (θ + a) + cutoffChiReal m (z₁ - δ) z₂ * φ (θ - a)
          else cutoffChiReal m z₁ (z₂ + δ) * φ (θ + a) + cutoffChiReal m z₁ (z₂ - δ) * φ (θ - a)) / 2 =
        ∑ r ∈ cutoffBox2 m, c2 r * ((Real.cos (θr r + br r) * φ (θ + a) + Real.cos (θr r - br r) * φ (θ - a)) / 2) := by
      by_cases hμ : μ = 0
      · simp only [hμ, ↓reduceIte] at hsh ⊢
        rw [hc2_rep (z₁ + δ) z₂, hc2_rep (z₁ - δ) z₂, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_; rw [(hsh r).1, (hsh r).2]; ring
      · simp only [hμ, ↓reduceIte] at hsh ⊢
        rw [hc2_rep z₁ (z₂ + δ), hc2_rep z₁ (z₂ - δ), Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_; rw [(hsh r).1, (hsh r).2]; ring
    rw [hχpm]; dsimp only [cutoffBox2]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by dsimp only [θr]; ring
  -- Bound each Fourier term by `|br r| * (|a| + |br r| / 2)`!
  have ha_le : |a| ≤ p / (2 * (S : ℝ)) := by
    dsimp only [a, p]; unfold norm2Pi
    rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]
    have hkμ : |(if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ))| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
      split_ifs
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.2 : ℝ)])
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1 : ℝ)])
    have h1 := mul_le_mul_of_nonneg_left hkμ Real.pi_pos.le
    calc Real.pi * |(if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ))| / (S : ℝ)
        ≤ Real.pi * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) / (S : ℝ) := div_le_div_of_nonneg_right h1 hS_pos.le
      _ = 2 * Real.pi * Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) / (2 * (S : ℝ)) := by ring
  have hterm : ∀ r ∈ cutoffBox2 m,
      |((Real.cos (θr r + br r) * φ (θ + a) + Real.cos (θr r - br r) * φ (θ - a)) / 2) -
        Real.cos (θr r) * Real.cos a * φ θ| ≤
      (Real.pi * (m : ℝ) * p + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) / (S : ℝ) ^ 2 := by
    intro r hr
    rcases Finset.mem_product.mp hr with ⟨hr1, hr2⟩
    rcases Finset.mem_Icc.mp hr1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hr2 with ⟨_, _⟩
    have hrμ : |(if μ = 0 then (r.1 : ℝ) else (r.2 : ℝ))| ≤ 2 * (m : ℝ) := by
      split_ifs <;> rw [abs_le] <;> constructor <;> exact_mod_cast (by omega : _)
    have hbr : |br r| ≤ 2 * Real.pi * (m : ℝ) / (S : ℝ) := by
      dsimp only [br]; rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, hrμ]) hS_pos.le
    -- Exact trig identity: `((cos(θr+b) φ(θ+a) + cos(θr-b) φ(θ-a))/2) - cos θr cos a φ θ`
    -- `= (cos(a + b) - cos a)/2 * [cos(θr + θ) or sin(θr + θ)] + (cos(a - b) - cos a)/2 * [...]`!
    have hbd_trig : |((Real.cos (θr r + br r) * φ (θ + a) + Real.cos (θr r - br r) * φ (θ - a)) / 2) -
        Real.cos (θr r) * Real.cos a * φ θ| ≤
        |Real.cos (a + br r) - Real.cos a| / 2 + |Real.cos (a + (-br r)) - Real.cos a| / 2 := by
      dsimp only [φ]
      have hsplit_c : ((Real.cos (θr r + br r) * Real.cos (θ + a) + Real.cos (θr r - br r) * Real.cos (θ - a)) / 2) -
          Real.cos (θr r) * Real.cos a * Real.cos θ =
          ((Real.cos (a + br r) - Real.cos a) / 2) * Real.cos (θr r + θ) +
          ((Real.cos (a + (-br r)) - Real.cos a) / 2) * Real.cos (θr r - θ) := by
        rw [Real.cos_add (θr r) (br r), Real.cos_sub (θr r) (br r),
            Real.cos_add θ a, Real.cos_sub θ a,
            Real.cos_add a (br r), Real.cos_add a (-br r), Real.cos_neg, Real.sin_neg,
            Real.cos_add (θr r) θ, Real.cos_sub (θr r) θ]; ring
      have hsplit_s : ((Real.cos (θr r + br r) * Real.sin (θ + a) + Real.cos (θr r - br r) * Real.sin (θ - a)) / 2) -
          Real.cos (θr r) * Real.cos a * Real.sin θ =
          ((Real.cos (a + br r) - Real.cos a) / 2) * Real.sin (θr r + θ) +
          ((Real.cos (a + (-br r)) - Real.cos a) / 2) * Real.sin (θ - θr r) := by
        rw [Real.cos_add (θr r) (br r), Real.cos_sub (θr r) (br r),
            Real.sin_add θ a, Real.sin_sub θ a,
            Real.cos_add a (br r), Real.cos_add a (-br r), Real.cos_neg, Real.sin_neg,
            Real.sin_add (θr r) θ, Real.sin_sub θ (θr r)]; ring
      have hcs_le : ∀ (u v x y : ℝ), |x| ≤ 1 → |y| ≤ 1 → |u / 2 * x + v / 2 * y| ≤ |u| / 2 + |v| / 2 := fun u v x y hx hy => by
        calc |u / 2 * x + v / 2 * y| ≤ |u / 2 * x| + |v / 2 * y| := abs_add_le _ _
          _ = (|u| / 2) * |x| + (|v| / 2) * |y| := by
              rw [abs_mul, abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (|u| / 2) * 1 + (|v| / 2) * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hx (by positivity)) (mul_le_mul_of_nonneg_left hy (by positivity))
          _ = |u| / 2 + |v| / 2 := by ring
      cases isG <;> cases i.2.1 <;> simp only [modePhaseF, modePhaseG, ↓reduceIte, Bool.false_eq_true]
      · rw [hsplit_c]; exact hcs_le _ _ _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      · rw [hsplit_s]; exact hcs_le _ _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      · rw [hsplit_s]; exact hcs_le _ _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      · have hneg_c : ((Real.cos (θr r + br r) * -Real.cos (θ + a) + Real.cos (θr r - br r) * -Real.cos (θ - a)) / 2) -
            Real.cos (θr r) * Real.cos a * -Real.cos θ =
            -(((Real.cos (θr r + br r) * Real.cos (θ + a) + Real.cos (θr r - br r) * Real.cos (θ - a)) / 2) -
              Real.cos (θr r) * Real.cos a * Real.cos θ) := by ring
        rw [hneg_c, abs_neg, hsplit_c]; exact hcs_le _ _ _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    have h1 := abs_cos_add_sub_cos_le_29 a (br r)
    have h2 := abs_cos_add_sub_cos_le_29 a (-br r)
    rw [abs_neg] at h2
    have h3 : |br r| * (|a| + |br r| / 2) ≤ (Real.pi * (m : ℝ) * p + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) / (S : ℝ) ^ 2 := by
      calc |br r| * (|a| + |br r| / 2)
          ≤ (2 * Real.pi * (m : ℝ) / (S : ℝ)) * (p / (2 * (S : ℝ)) + (2 * Real.pi * (m : ℝ) / (S : ℝ)) / 2) :=
            mul_le_mul hbr (add_le_add ha_le (div_le_div_of_nonneg_right hbr (by norm_num))) (by positivity) (by positivity)
        _ = (Real.pi * (m : ℝ) * p + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) / (S : ℝ) ^ 2 := by field_simp [hS_pos.ne']
    linarith
  have hrt2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [hdiff_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  calc Real.sqrt 2 * |∑ r ∈ cutoffBox2 m, _|
      ≤ 2 * ∑ r ∈ cutoffBox2 m, |c2 r| * ((Real.pi * (m : ℝ) * p + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) / (S : ℝ) ^ 2) := by
        refine mul_le_mul hrt2 ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_))
          (abs_nonneg _) (by norm_num)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hterm r hr) (abs_nonneg _)
    _ = 2 * (∑ r ∈ cutoffBox2 m, |c2 r|) * ((Real.pi * (m : ℝ) * p + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) / (S : ℝ) ^ 2) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ 2 * 16 * ((Real.pi * (m : ℝ) * p + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) / (S : ℝ) ^ 2) := by
        have hc2_l1' : ∑ r ∈ cutoffBox2 m, |c2 r| ≤ 16 := hc2_l1
        gcongr
    _ = 32 * (Real.pi * (m : ℝ) * p + 2 * Real.pi ^ 2 * (m : ℝ) ^ 2) / (S : ℝ) ^ 2 := by ring

end PCMMassGap
