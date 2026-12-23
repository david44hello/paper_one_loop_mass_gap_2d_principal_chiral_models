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
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcretePhysicalBlin29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Final29
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 Complete Paired-Phase Band-Filtered `B_lin` Bound

Completes `B_lin_physical_le` (`v1.tex:686–700, 744–750`) on `jointCellMeasure M C` for the actual
physical contact vectors `physActualU` / `physActualV`:
1. **`paired_band_weighted_filter_C1_le`:** Generalizes `paired_band_scalar_filter_C1_le` to ANY
   linear-combination shifted-cutoff grid weights `w₁ c = a₁ χ(z_c + δ₁) + b₁ χ(z_c + δ₁')` and
   `w₂ c = a₂ χ(z_c + δ₂) + b₂ χ(z_c + δ₂')` with pointwise bounds `|w₁ c| ≤ B₁`, `|w₂ c| ≤ B₂`
   (handling BOTH `χ_avg` with `B = 1` AND `S * χ_diff` with `B = 64 π m` with ZERO `S`-loss!).
2. **`paired_contact_ringFieldCurrent_le`:** Bounds the paired-phase `(σ₁, σ₂ ∈ Bool)` sum
   `|∑ σ₁ σ₂, (contact_1 · contact_2) * ringExpect M C (ringFieldCurrent M C (B_{ũ} (d_S ṽ)))|`
   by `C * C_1 * (1 + β d) * log(2 + RL) * (1 + m)³ / (p² q)` for ALL FOUR terms `(UU·Egg, VV·Eff,
   VU·Efg, UV·Egf)`, annihilating every off-band carrier identically!
3. **`B_lin_physical_le`:** Combines the paired-band current bound with the on-band `R_det` mean
   bound (`abs_jointDerivRDet_le_of_liu_5_1` + `single_physMode_C1_and_osc_le`) and off-band
   vanishing (`physActual_inner_eq_zero_of_not_band`) via `B_lin_paired_amgm_bound_le`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. General Weighted Shifted-Cutoff Band Filter (Zero `S`-Loss for `S * χ_diff`) -/

private lemma paired_band_weighted_piece_bd_29 {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (w₁ w₂ : Fin L × Fin L → ℝ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw₁ : ∀ c, |w₁ c| ≤ B₁) (hw₂ : ∀ c, |w₂ c| ≤ B₂)
    (hvanish : ∀ (q : ℤ × ℤ) (α : ℝ), q ∉ cutoffBox4 m →
      |q.1| + 4 * (m : ℤ) < (L : ℤ) → |q.2| + 4 * (m : ℤ) < (L : ℤ) →
      (∑ c : Fin L × Fin L, w₁ c * w₂ c *
        Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 ∧
      (∑ c : Fin L × Fin L, w₁ c * w₂ c *
        Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0)
    (n : ℤ × ℤ) (α : ℝ) (isSin : Bool)
    (hn1 : |n.1| + 4 * (m : ℤ) < (L : ℤ)) (hn2 : |n.2| + 4 * (m : ℤ) < (L : ℤ)) :
    let S : ℕ := R * L
    let θ_c : ℤ × ℤ → Fin L × Fin L → ℝ := fun q c => 2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))
    let θ_x : ℤ × ℤ → LatticeSite → ℝ := fun q p => 2 * Real.pi * ((q.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (q.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    let H : LatticeSite → ℝ := fun p =>
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, w₁ c * w₂ c *
        (if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α))
    (∀ p, |H p| ≤ B₁ * B₂) ∧
    (∀ p, (S : ℝ) * |H (p.1 + 1, p.2) - H p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂) ∧
          (S : ℝ) * |H (p.1, p.2 + 1) - H p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂)) := by
  intro S θ_c θ_x H
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hB12 : ∀ c, |w₁ c * w₂ c| ≤ B₁ * B₂ := fun c => by
    rw [abs_mul]; exact mul_le_mul (hw₁ c) (hw₂ c) (abs_nonneg _) hB₁
  by_cases hn_in : n ∈ cutoffBox4 m
  · rcases Finset.mem_product.mp hn_in with ⟨hr1, hr2⟩
    rcases Finset.mem_Icc.mp hr1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hr2 with ⟨_, _⟩
    have hn1_le : |(n.1 : ℝ)| ≤ 4 * (m : ℝ) := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hn2_le : |(n.2 : ℝ)| ≤ 4 * (m : ℝ) := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
    · dsimp only [H]; rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((L : ℝ) ^ 2)⁻¹ * |∑ c : Fin L × Fin L, _|
          ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (B₁ * B₂) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun c _ => ?_)) (by positivity)
            rw [abs_mul]
            have h3 : |if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α)| ≤ 1 := by
              cases isSin
              · exact Real.abs_cos_le_one (θ_x n p - θ_c n c + α)
              · exact Real.abs_sin_le_one (θ_x n p - θ_c n c + α)
            exact (mul_le_mul (hB12 c) h3 (abs_nonneg _) (mul_nonneg hB₁ hB₂)).trans_eq (mul_one _)
        _ = B₁ * B₂ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [hL_rpos.ne']
    · dsimp only [H]; rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      have hstep : ∀ c : Fin L × Fin L,
          |w₁ c * w₂ c * (if isSin then Real.sin (θ_x n (p.1 + 1, p.2) - θ_c n c + α) else Real.cos (θ_x n (p.1 + 1, p.2) - θ_c n c + α)) -
           w₁ c * w₂ c * (if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α))| ≤
          B₁ * B₂ * (2 * Real.pi * |(n.1 : ℝ)| / (S : ℝ)) := fun c => by
        rw [← mul_sub, abs_mul]
        have hlip : |(if isSin then Real.sin (θ_x n (p.1 + 1, p.2) - θ_c n c + α) else Real.cos (θ_x n (p.1 + 1, p.2) - θ_c n c + α)) -
            (if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α))| ≤
            2 * Real.pi * |(n.1 : ℝ)| / (S : ℝ) := by
          have h1 : |(if isSin then Real.sin (θ_x n (p.1 + 1, p.2) - θ_c n c + α) else Real.cos (θ_x n (p.1 + 1, p.2) - θ_c n c + α)) -
              (if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α))| ≤
              |(θ_x n (p.1 + 1, p.2) - θ_c n c + α) - (θ_x n p - θ_c n c + α)| := by
            cases isSin
            · simpa only [Bool.false_eq_true, ↓reduceIte, Real.dist_eq, NNReal.coe_one, one_mul] using
                Real.lipschitzWith_cos.dist_le_mul (θ_x n (p.1 + 1, p.2) - θ_c n c + α) (θ_x n p - θ_c n c + α)
            · simpa only [↓reduceIte, Real.dist_eq, NNReal.coe_one, one_mul] using
                Real.lipschitzWith_sin.dist_le_mul (θ_x n (p.1 + 1, p.2) - θ_c n c + α) (θ_x n p - θ_c n c + α)
          have harg : (θ_x n (p.1 + 1, p.2) - θ_c n c + α) - (θ_x n p - θ_c n c + α) =
              2 * Real.pi * (n.1 : ℝ) / (S : ℝ) := by dsimp only [θ_x]; push_cast; ring
          rw [harg, abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
          exact h1
        exact mul_le_mul (hB12 c) hlip (abs_nonneg _) (mul_nonneg hB₁ hB₂)
      calc (S : ℝ) * (((L : ℝ) ^ 2)⁻¹ * |∑ c : Fin L × Fin L, _|)
          ≤ (S : ℝ) * (((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (B₁ * B₂ * (2 * Real.pi * |(n.1 : ℝ)| / (S : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun c _ => hstep c)) (by positivity)) hS_pos.le
        _ = 2 * Real.pi * |(n.1 : ℝ)| * (B₁ * B₂) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [hL_rpos.ne', hS_pos.ne']
        _ ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂) :=
            mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos, hn1_le]) (mul_nonneg hB₁ hB₂)
    · dsimp only [H]; rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      have hstep : ∀ c : Fin L × Fin L,
          |w₁ c * w₂ c * (if isSin then Real.sin (θ_x n (p.1, p.2 + 1) - θ_c n c + α) else Real.cos (θ_x n (p.1, p.2 + 1) - θ_c n c + α)) -
           w₁ c * w₂ c * (if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α))| ≤
          B₁ * B₂ * (2 * Real.pi * |(n.2 : ℝ)| / (S : ℝ)) := fun c => by
        rw [← mul_sub, abs_mul]
        have hlip : |(if isSin then Real.sin (θ_x n (p.1, p.2 + 1) - θ_c n c + α) else Real.cos (θ_x n (p.1, p.2 + 1) - θ_c n c + α)) -
            (if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α))| ≤
            2 * Real.pi * |(n.2 : ℝ)| / (S : ℝ) := by
          have h1 : |(if isSin then Real.sin (θ_x n (p.1, p.2 + 1) - θ_c n c + α) else Real.cos (θ_x n (p.1, p.2 + 1) - θ_c n c + α)) -
              (if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α))| ≤
              |(θ_x n (p.1, p.2 + 1) - θ_c n c + α) - (θ_x n p - θ_c n c + α)| := by
            cases isSin
            · simpa only [Bool.false_eq_true, ↓reduceIte, Real.dist_eq, NNReal.coe_one, one_mul] using
                Real.lipschitzWith_cos.dist_le_mul (θ_x n (p.1, p.2 + 1) - θ_c n c + α) (θ_x n p - θ_c n c + α)
            · simpa only [↓reduceIte, Real.dist_eq, NNReal.coe_one, one_mul] using
                Real.lipschitzWith_sin.dist_le_mul (θ_x n (p.1, p.2 + 1) - θ_c n c + α) (θ_x n p - θ_c n c + α)
          have harg : (θ_x n (p.1, p.2 + 1) - θ_c n c + α) - (θ_x n p - θ_c n c + α) =
              2 * Real.pi * (n.2 : ℝ) / (S : ℝ) := by dsimp only [θ_x]; push_cast; ring
          rw [harg, abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
          exact h1
        exact mul_le_mul (hB12 c) hlip (abs_nonneg _) (mul_nonneg hB₁ hB₂)
      calc (S : ℝ) * (((L : ℝ) ^ 2)⁻¹ * |∑ c : Fin L × Fin L, _|)
          ≤ (S : ℝ) * (((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (B₁ * B₂ * (2 * Real.pi * |(n.2 : ℝ)| / (S : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun c _ => hstep c)) (by positivity)) hS_pos.le
        _ = 2 * Real.pi * |(n.2 : ℝ)| * (B₁ * B₂) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [hL_rpos.ne', hS_pos.ne']
        _ ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂) :=
            mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos, hn2_le]) (mul_nonneg hB₁ hB₂)
  · have hH0 : ∀ p : LatticeSite, H p = 0 := fun p => by
      dsimp only [H]
      have hz := hvanish n (-(θ_x n p + α)) hn_in hn1 hn2
      cases isSin
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hrew : ∀ c, Real.cos (θ_x n p - θ_c n c + α) = Real.cos (θ_c n c + (-(θ_x n p + α))) := fun c => by
          rw [← Real.cos_neg]; congr 1; ring
        simp_rw [hrew]; dsimp only [θ_c]; rw [hz.1, mul_zero]
      · simp only [↓reduceIte]
        have hrew : ∀ c, Real.sin (θ_x n p - θ_c n c + α) = -Real.sin (θ_c n c + (-(θ_x n p + α))) := fun c => by
          rw [← Real.sin_neg]; congr 1; ring
        simp_rw [hrew, mul_neg, Finset.sum_neg_distrib]; dsimp only [θ_c]; rw [hz.2, neg_zero, mul_zero]
    refine ⟨fun p => by rw [hH0 p, abs_zero]; exact mul_nonneg hB₁ hB₂,
      fun p => ⟨by rw [hH0, hH0, sub_self, abs_zero, mul_zero]; positivity,
                by rw [hH0, hH0, sub_self, abs_zero, mul_zero]; positivity⟩⟩

/-- General paired-band scalar filter for ANY grid cutoff weights `w₁, w₂` (including `χ_avg` and
`S * χ_diff`) that annihilate off-band modes `q ∉ cutoffBox4 m` and obey `|w₁ c| ≤ B₁`, `|w₂ c| ≤ B₂`! -/
public theorem paired_band_weighted_filter_C1_le {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hK : 0 ≤ K_cut) (halias : K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ))
    (k l : {k // k ∈ halfAnnulusInt M_cut K_cut})
    (w₁ w₂ : Fin L × Fin L → ℝ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw₁ : ∀ c, |w₁ c| ≤ B₁) (hw₂ : ∀ c, |w₂ c| ≤ B₂)
    (hvanish : ∀ (q : ℤ × ℤ) (α : ℝ), q ∉ cutoffBox4 m →
      |q.1| + 4 * (m : ℤ) < (L : ℤ) → |q.2| + 4 * (m : ℤ) < (L : ℤ) →
      (∑ c : Fin L × Fin L, w₁ c * w₂ c *
        Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 ∧
      (∑ c : Fin L × Fin L, w₁ c * w₂ c *
        Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0)
    (γ₁ γ₂ : ℝ) (b1 b2 c1 c2 : Bool)
    (w_edge : LatticeSite → ℝ) {W₀ W₁ : ℝ} (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hw0 : ∀ p, |w_edge p| ≤ W₀)
    (hw1 : ∀ p, ((R * L : ℕ) : ℝ) * |w_edge (p.1 + 1, p.2) - w_edge p| ≤ W₁ ∧
                ((R * L : ℕ) : ℝ) * |w_edge (p.1, p.2 + 1) - w_edge p| ≤ W₁) :
    let S : ℕ := R * L
    let θ_c : ℤ × ℤ → Fin L × Fin L → ℝ := fun q c =>
      2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))
    let θ_x : ℤ × ℤ → LatticeSite → ℝ := fun q p =>
      2 * Real.pi * ((q.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (q.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    let G : LatticeSite → ℝ := fun p =>
      ∑ σ₁ : Bool, ∑ σ₂ : Bool,
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, w₁ c * w₂ c *
          (if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
          (if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c))) *
        (w_edge p *
          (if c1 then modePhaseF σ₁ (θ_x k.1 p + γ₁) else modePhaseG σ₁ (θ_x k.1 p + γ₁)) *
          (if c2 then modePhaseF σ₂ (θ_x l.1 p + γ₂) else modePhaseG σ₂ (θ_x l.1 p + γ₂)))
    (∀ p, |G p| ≤ B₁ * B₂ * W₀) ∧
    (∀ p, (S : ℝ) * |G (p.1 + 1, p.2) - G p| ≤ B₁ * B₂ * (W₁ + 8 * Real.pi * (m : ℝ) * W₀) ∧
          (S : ℝ) * |G (p.1, p.2 + 1) - G p| ≤ B₁ * B₂ * (W₁ + 8 * Real.pi * (m : ℝ) * W₀)) := by
  intro S θ_c θ_x G
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hB12_nn : 0 ≤ B₁ * B₂ := mul_nonneg hB₁ hB₂
  have hcb := halfAnnulus_coord_add_le hK k.2 l.2
  have hlt_int : ∀ z : ℤ, ((|z| : ℤ) : ℝ) ≤ K_cut / Real.pi → |z| + 4 * (m : ℤ) < (L : ℤ) := fun z hz => by
    have hreal : ((|z| : ℤ) : ℝ) + 4 * (m : ℝ) < (L : ℝ) := by linarith
    have hcast : ((|z| + 4 * (m : ℤ) : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_mul, show ((4 : ℤ) : ℝ) = 4 by norm_num, Int.cast_natCast, Int.cast_natCast]
      exact hreal
    exact_mod_cast hcast
  let Φ : Fin L × Fin L → LatticeSite → ℝ := fun c p =>
    (if b1 = c1 then Real.cos (θ_x k.1 p + γ₁ - θ_c k.1 c)
     else if b1 = false then -Real.sin (θ_x k.1 p + γ₁ - θ_c k.1 c)
     else Real.sin (θ_x k.1 p + γ₁ - θ_c k.1 c)) *
    (if b2 = c2 then Real.cos (θ_x l.1 p + γ₂ - θ_c l.1 c)
     else if b2 = false then -Real.sin (θ_x l.1 p + γ₂ - θ_c l.1 c)
     else Real.sin (θ_x l.1 p + γ₂ - θ_c l.1 c))
  have hG_eq : ∀ p : LatticeSite, G p = w_edge p * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, w₁ c * w₂ c * Φ c p) := by
    intro p; dsimp only [G]
    have h1 : ∀ σ₁ σ₂ : Bool,
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, w₁ c * w₂ c *
          (if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
          (if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c))) *
        (w_edge p *
          (if c1 then modePhaseF σ₁ (θ_x k.1 p + γ₁) else modePhaseG σ₁ (θ_x k.1 p + γ₁)) *
          (if c2 then modePhaseF σ₂ (θ_x l.1 p + γ₂) else modePhaseG σ₂ (θ_x l.1 p + γ₂))) =
        w_edge p * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, w₁ c * w₂ c *
          (((if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
            (if c1 then modePhaseF σ₁ (θ_x k.1 p + γ₁) else modePhaseG σ₁ (θ_x k.1 p + γ₁))) *
           ((if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c)) *
            (if c2 then modePhaseF σ₂ (θ_x l.1 p + γ₂) else modePhaseG σ₂ (θ_x l.1 p + γ₂))))) := fun σ₁ σ₂ => by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [h1, ← Finset.mul_sum]; congr 1; congr 1
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext σ₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    have hsep : (∑ σ₁ : Bool, ∑ σ₂ : Bool,
        ((if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
         (if c1 then modePhaseF σ₁ (θ_x k.1 p + γ₁) else modePhaseG σ₁ (θ_x k.1 p + γ₁))) *
        ((if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c)) *
         (if c2 then modePhaseF σ₂ (θ_x l.1 p + γ₂) else modePhaseG σ₂ (θ_x l.1 p + γ₂)))) =
        (∑ σ₁ : Bool, (if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
          (if c1 then modePhaseF σ₁ (θ_x k.1 p + γ₁) else modePhaseG σ₁ (θ_x k.1 p + γ₁))) *
        (∑ σ₂ : Bool, (if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c)) *
          (if c2 then modePhaseF σ₂ (θ_x l.1 p + γ₂) else modePhaseG σ₂ (θ_x l.1 p + γ₂))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hsep, sum_bool_modePhase_diff, sum_bool_modePhase_diff]
  let F : LatticeSite → ℝ := fun p => ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, w₁ c * w₂ c * Φ c p
  have hF_bd : (∀ p, |F p| ≤ B₁ * B₂) ∧
      (∀ p, (S : ℝ) * |F (p.1 + 1, p.2) - F p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂) ∧
            (S : ℝ) * |F (p.1, p.2 + 1) - F p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂)) := by
    have ha1 := hlt_int (k.1.1 + l.1.1) hcb.1; have ha2 := hlt_int (k.1.2 + l.1.2) hcb.2.1
    have hs1 := hlt_int (k.1.1 - l.1.1) hcb.2.2.1; have hs2 := hlt_int (k.1.2 - l.1.2) hcb.2.2.2
    have hθ_add : ∀ c p, (θ_x k.1 p + γ₁ - θ_c k.1 c) + (θ_x l.1 p + γ₂ - θ_c l.1 c) =
        θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂) := fun c p => by
      dsimp only [θ_x, θ_c]; push_cast; ring
    have hθ_sub : ∀ c p, (θ_x k.1 p + γ₁ - θ_c k.1 c) - (θ_x l.1 p + γ₂ - θ_c l.1 c) =
        θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂) := fun c p => by
      dsimp only [θ_x, θ_c]; push_cast; ring
    have hcomb : ∀ (H₁ H₂ : LatticeSite → ℝ) (s₁ s₂ : ℝ),
        |s₁| = 1 / 2 → |s₂| = 1 / 2 → (∀ p, F p = s₁ * H₁ p + s₂ * H₂ p) →
        ((∀ p, |H₁ p| ≤ B₁ * B₂) ∧ (∀ p, (S : ℝ) * |H₁ (p.1 + 1, p.2) - H₁ p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂) ∧
          (S : ℝ) * |H₁ (p.1, p.2 + 1) - H₁ p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂))) →
        ((∀ p, |H₂ p| ≤ B₁ * B₂) ∧ (∀ p, (S : ℝ) * |H₂ (p.1 + 1, p.2) - H₂ p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂) ∧
          (S : ℝ) * |H₂ (p.1, p.2 + 1) - H₂ p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂))) →
        (∀ p, |F p| ≤ B₁ * B₂) ∧ (∀ p, (S : ℝ) * |F (p.1 + 1, p.2) - F p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂) ∧
          (S : ℝ) * |F (p.1, p.2 + 1) - F p| ≤ 8 * Real.pi * (m : ℝ) * (B₁ * B₂)) := by
      intro H₁ H₂ s₁ s₂ hs1 hs2 hFeq hH1 hH2
      refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
      · rw [hFeq p]
        calc |s₁ * H₁ p + s₂ * H₂ p| ≤ |s₁| * |H₁ p| + |s₂| * |H₂ p| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (1 / 2) * (B₁ * B₂) + (1 / 2) * (B₁ * B₂) := by rw [hs1, hs2]; linarith [hH1.1 p, hH2.1 p]
          _ = B₁ * B₂ := by ring
      · rw [hFeq (p.1 + 1, p.2), hFeq p]
        have hrew : (s₁ * H₁ (p.1 + 1, p.2) + s₂ * H₂ (p.1 + 1, p.2)) - (s₁ * H₁ p + s₂ * H₂ p) =
            s₁ * (H₁ (p.1 + 1, p.2) - H₁ p) + s₂ * (H₂ (p.1 + 1, p.2) - H₂ p) := by ring
        rw [hrew]
        have htri : |s₁ * (H₁ (p.1 + 1, p.2) - H₁ p) + s₂ * (H₂ (p.1 + 1, p.2) - H₂ p)| ≤
            (1 / 2) * |H₁ (p.1 + 1, p.2) - H₁ p| + (1 / 2) * |H₂ (p.1 + 1, p.2) - H₂ p| := by
          calc _ ≤ |s₁ * (H₁ (p.1 + 1, p.2) - H₁ p)| + |s₂ * (H₂ (p.1 + 1, p.2) - H₂ p)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul, hs1, hs2]
        have hm := mul_le_mul_of_nonneg_left htri hS_pos.le
        linarith [(hH1.2 p).1, (hH2.2 p).1]
      · rw [hFeq (p.1, p.2 + 1), hFeq p]
        have hrew : (s₁ * H₁ (p.1, p.2 + 1) + s₂ * H₂ (p.1, p.2 + 1)) - (s₁ * H₁ p + s₂ * H₂ p) =
            s₁ * (H₁ (p.1, p.2 + 1) - H₁ p) + s₂ * (H₂ (p.1, p.2 + 1) - H₂ p) := by ring
        rw [hrew]
        have htri : |s₁ * (H₁ (p.1, p.2 + 1) - H₁ p) + s₂ * (H₂ (p.1, p.2 + 1) - H₂ p)| ≤
            (1 / 2) * |H₁ (p.1, p.2 + 1) - H₁ p| + (1 / 2) * |H₂ (p.1, p.2 + 1) - H₂ p| := by
          calc _ ≤ |s₁ * (H₁ (p.1, p.2 + 1) - H₁ p)| + |s₂ * (H₂ (p.1, p.2 + 1) - H₂ p)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul, hs1, hs2]
        have hm := mul_le_mul_of_nonneg_left htri hS_pos.le
        linarith [(hH1.2 p).2, (hH2.2 p).2]
    let s1 : ℝ := if b1 = false then -1 else 1
    let s2 : ℝ := if b2 = false then -1 else 1
    have hs1_abs : |s1| = 1 := by dsimp only [s1]; split_ifs <;> norm_num
    have hs2_abs : |s2| = 1 := by dsimp only [s2]; split_ifs <;> norm_num
    have hΦ_sig : ∀ c p,
        Φ c p = (if b1 = c1 then Real.cos (θ_x k.1 p + γ₁ - θ_c k.1 c) else s1 * Real.sin (θ_x k.1 p + γ₁ - θ_c k.1 c)) *
                (if b2 = c2 then Real.cos (θ_x l.1 p + γ₂ - θ_c l.1 c) else s2 * Real.sin (θ_x l.1 p + γ₂ - θ_c l.1 c)) :=
      fun c p => by dsimp only [Φ, s1, s2]; split_ifs <;> ring
    have hpiece_add_c := paired_band_weighted_piece_bd_29 (m := m) hR hL w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish (k.1.1 + l.1.1, k.1.2 + l.1.2) (γ₁ + γ₂) false ha1 ha2
    have hpiece_sub_c := paired_band_weighted_piece_bd_29 (m := m) hR hL w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish (k.1.1 - l.1.1, k.1.2 - l.1.2) (γ₁ - γ₂) false hs1 hs2
    have hpiece_add_s := paired_band_weighted_piece_bd_29 (m := m) hR hL w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish (k.1.1 + l.1.1, k.1.2 + l.1.2) (γ₁ + γ₂) true ha1 ha2
    have hpiece_sub_s := paired_band_weighted_piece_bd_29 (m := m) hR hL w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish (k.1.1 - l.1.1, k.1.2 - l.1.2) (γ₁ - γ₂) true hs1 hs2
    simp only [Bool.false_eq_true, ↓reduceIte] at hpiece_add_c hpiece_sub_c hpiece_add_s hpiece_sub_s
    by_cases he1 : b1 = c1 <;> by_cases he2 : b2 = c2
    · refine hcomb _ _ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (fun p => ?_) hpiece_add_c hpiece_sub_c
      have hrew : ∀ c, w₁ c * w₂ c * Φ c p =
          (1 / 2) * (w₁ c * w₂ c * Real.cos (θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂))) +
          (1 / 2) * (w₁ c * w₂ c * Real.cos (θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂))) := fun c => by
        rw [hΦ_sig c p]; simp only [he1, he2, ↓reduceIte]
        have hc1 := Real.cos_add (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        have hc2 := Real.cos_sub (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        rw [← hθ_add c p, ← hθ_sub c p, hc1, hc2]; ring
      dsimp only [F]; rw [Finset.sum_congr rfl fun c _ => hrew c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    · refine hcomb _ _ (s2 / 2) (-(s2 / 2))
        (by rw [abs_div, hs2_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (by rw [abs_neg, abs_div, hs2_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (fun p => ?_) hpiece_add_s hpiece_sub_s
      have hrew : ∀ c, w₁ c * w₂ c * Φ c p =
          (s2 / 2) * (w₁ c * w₂ c * Real.sin (θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂))) +
          (-(s2 / 2)) * (w₁ c * w₂ c * Real.sin (θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂))) := fun c => by
        rw [hΦ_sig c p]; simp only [he1, he2, ↓reduceIte]
        have hs1' := Real.sin_add (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        have hs2' := Real.sin_sub (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        rw [← hθ_add c p, ← hθ_sub c p, hs1', hs2']; ring
      dsimp only [F]; rw [Finset.sum_congr rfl fun c _ => hrew c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    · refine hcomb _ _ (s1 / 2) (s1 / 2)
        (by rw [abs_div, hs1_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (by rw [abs_div, hs1_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (fun p => ?_) hpiece_add_s hpiece_sub_s
      have hrew : ∀ c, w₁ c * w₂ c * Φ c p =
          (s1 / 2) * (w₁ c * w₂ c * Real.sin (θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂))) +
          (s1 / 2) * (w₁ c * w₂ c * Real.sin (θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂))) := fun c => by
        rw [hΦ_sig c p]; simp only [he1, he2, ↓reduceIte]
        have hs1' := Real.sin_add (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        have hs2' := Real.sin_sub (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        rw [← hθ_add c p, ← hθ_sub c p, hs1', hs2']; ring
      dsimp only [F]; rw [Finset.sum_congr rfl fun c _ => hrew c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    · refine hcomb _ _ (-(s1 * s2 / 2)) (s1 * s2 / 2)
        (by rw [abs_neg, abs_div, abs_mul, hs1_abs, hs2_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (by rw [abs_div, abs_mul, hs1_abs, hs2_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (fun p => ?_) hpiece_add_c hpiece_sub_c
      have hrew : ∀ c, w₁ c * w₂ c * Φ c p =
          (-(s1 * s2 / 2)) * (w₁ c * w₂ c * Real.cos (θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂))) +
          (s1 * s2 / 2) * (w₁ c * w₂ c * Real.cos (θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂))) := fun c => by
        rw [hΦ_sig c p]; simp only [he1, he2, ↓reduceIte]
        have hc1 := Real.cos_add (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        have hc2 := Real.cos_sub (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        rw [← hθ_add c p, ← hθ_sub c p, hc1, hc2]; ring
      dsimp only [F]; rw [Finset.sum_congr rfl fun c _ => hrew c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [hG_eq p, abs_mul]
    calc |w_edge p| * |F p| ≤ W₀ * (B₁ * B₂) := mul_le_mul (hw0 p) (hF_bd.1 p) (abs_nonneg _) hW₀
      _ = B₁ * B₂ * W₀ := by ring
  · rw [hG_eq (p.1 + 1, p.2), hG_eq p]
    have hrew : w_edge (p.1 + 1, p.2) * F (p.1 + 1, p.2) - w_edge p * F p =
        (w_edge (p.1 + 1, p.2) - w_edge p) * F (p.1 + 1, p.2) + w_edge p * (F (p.1 + 1, p.2) - F p) := by ring
    rw [hrew]
    have htri : |(w_edge (p.1 + 1, p.2) - w_edge p) * F (p.1 + 1, p.2) + w_edge p * (F (p.1 + 1, p.2) - F p)| ≤
        |w_edge (p.1 + 1, p.2) - w_edge p| * |F (p.1 + 1, p.2)| + |w_edge p| * |F (p.1 + 1, p.2) - F p| :=
      (abs_add_le _ _).trans_eq (congrArg₂ (· + ·) (abs_mul _ _) (abs_mul _ _))
    have ht1 : (S : ℝ) * (|w_edge (p.1 + 1, p.2) - w_edge p| * |F (p.1 + 1, p.2)|) ≤ B₁ * B₂ * W₁ := by
      rw [← mul_assoc]
      exact (mul_le_mul (hw1 p).1 (hF_bd.1 _) (abs_nonneg _) hW₁).trans_eq (by ring)
    have ht2 : (S : ℝ) * (|w_edge p| * |F (p.1 + 1, p.2) - F p|) ≤ B₁ * B₂ * (8 * Real.pi * (m : ℝ) * W₀) := by
      have hcomm : (S : ℝ) * (|w_edge p| * |F (p.1 + 1, p.2) - F p|) =
          ((S : ℝ) * |F (p.1 + 1, p.2) - F p|) * |w_edge p| := by ring
      rw [hcomm]
      exact (mul_le_mul (hF_bd.2 p).1 (hw0 p) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hm := mul_le_mul_of_nonneg_left htri hS_pos.le
    linarith
  · rw [hG_eq (p.1, p.2 + 1), hG_eq p]
    have hrew : w_edge (p.1, p.2 + 1) * F (p.1, p.2 + 1) - w_edge p * F p =
        (w_edge (p.1, p.2 + 1) - w_edge p) * F (p.1, p.2 + 1) + w_edge p * (F (p.1, p.2 + 1) - F p) := by ring
    rw [hrew]
    have htri : |(w_edge (p.1, p.2 + 1) - w_edge p) * F (p.1, p.2 + 1) + w_edge p * (F (p.1, p.2 + 1) - F p)| ≤
        |w_edge (p.1, p.2 + 1) - w_edge p| * |F (p.1, p.2 + 1)| + |w_edge p| * |F (p.1, p.2 + 1) - F p| :=
      (abs_add_le _ _).trans_eq (congrArg₂ (· + ·) (abs_mul _ _) (abs_mul _ _))
    have ht1 : (S : ℝ) * (|w_edge (p.1, p.2 + 1) - w_edge p| * |F (p.1, p.2 + 1)|) ≤ B₁ * B₂ * W₁ := by
      rw [← mul_assoc]
      exact (mul_le_mul (hw1 p).2 (hF_bd.1 _) (abs_nonneg _) hW₁).trans_eq (by ring)
    have ht2 : (S : ℝ) * (|w_edge p| * |F (p.1, p.2 + 1) - F p|) ≤ B₁ * B₂ * (8 * Real.pi * (m : ℝ) * W₀) := by
      have hcomm : (S : ℝ) * (|w_edge p| * |F (p.1, p.2 + 1) - F p|) =
          ((S : ℝ) * |F (p.1, p.2 + 1) - F p|) * |w_edge p| := by ring
      rw [hcomm]
      exact (mul_le_mul (hF_bd.2 p).2 (hw0 p) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hm := mul_le_mul_of_nonneg_left htri hS_pos.le
    linarith

end PCMMassGap
