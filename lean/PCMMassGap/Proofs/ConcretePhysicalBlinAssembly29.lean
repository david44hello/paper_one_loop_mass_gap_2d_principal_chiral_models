-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcretePhysicalRes229
public import PCMMassGap.Proofs.ConcretePhysicalBlin29
public import PCMMassGap.Proofs.ConcretePhysicalBlinFinal29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Final29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Columns29
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 Complete Paired-Phase Band-Filtered `B_lin` Assembly

Completes the full `B_lin` bound (`v1.tex:686–700, 744–750`) on `jointCellMeasure M C` for the
actual physical contact vectors `physActualU` / `physActualV`:
1. **`ringExpect_ringFieldCurrent_linear_sum`:** Pulls any finite linear combination
   `∑ i, c i * ringExpect M C (ringFieldCurrent M C (F₁ i) (F₂ i))` inside `ringExpect` & `ringFieldCurrent`.
2. **`paired_contact_ringFieldCurrent_le`:** Bounds the `(σ₁, σ₂ ∈ Bool)` paired-phase sum of
   `(contact inner) * ringExpect(ringFieldCurrent(B_{u(σ₁)} (d_S v(σ₂))))` for ALL FOUR blocks
   (`UU·gg`, `VV·ff`, `VU·fg`, `UV·gf`) via `paired_band_weighted_filter_C1_le`,
   `staggeredCellC1Norm_scalar_mat_le`, and `abs_ringExpect_ringFieldCurrent_le_of_liu_5_1`.
3. **`B_lin_physical_le`:** Combines (2) with the pointwise on-band `R_det` bound
   (`abs_jointDerivRDet_le_of_liu_5_1` + `single_physMode_C1_and_osc_le`) and off-band contact
   vanishing (`physActual_inner_eq_zero_of_not_band`) to bound the full ordered `B_lin` sum!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Linearity of `ringExpect` on `ringFieldCurrent` & Cutoff Difference Bounds -/

private lemma cutoffChiReal_bounds_01_29 (m : ℕ) (z₁ z₂ : ℝ) :
    0 ≤ cutoffChiReal m z₁ z₂ ∧ cutoffChiReal m z₁ z₂ ≤ 1 := by
  unfold cutoffChiReal
  have h1 : ∀ t : ℝ, 0 ≤ 1 - Real.cos t ^ (2 * m) ∧ 1 - Real.cos t ^ (2 * m) ≤ 1 := fun t => by
    have hsq : 0 ≤ Real.cos t ^ 2 ∧ Real.cos t ^ 2 ≤ 1 :=
      ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]⟩
    have hp : 0 ≤ Real.cos t ^ (2 * m) ∧ Real.cos t ^ (2 * m) ≤ 1 := by
      rw [pow_mul]; exact ⟨pow_nonneg hsq.1 m, pow_le_one₀ hsq.1 hsq.2⟩
    constructor <;> linarith
  have ha := h1 (Real.pi * z₁); have hb := h1 (Real.pi * z₂)
  exact ⟨sq_nonneg _, by nlinarith [mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 zero_le_one]⟩

private lemma centered_prod_diff_eq_29 (S a_p a_m b_p b_m : ℝ) :
    S * (a_p * b_p - a_m * b_m) =
      ((a_p + a_m) / 2) * (S * (b_p - b_m)) + (S * (a_p - a_m)) * ((b_p + b_m) / 2) := by
  ring

public theorem ringExpect_ringFieldCurrent_linear_sum {ι : Type*} (s : Finset ι)
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (C : PinnedCellData M β (R * L))
    (c : ι → ℝ) (F₁ F₂ : ι → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    (∑ i ∈ s, c i * ringExpect M C (ringFieldCurrent M C (F₁ i) (F₂ i))) =
      ringExpect M C (ringFieldCurrent M C
        (fun p => ∑ i ∈ s, ((c i : ℝ) : ℂ) • F₁ i p)
        (fun p => ∑ i ∈ s, ((c i : ℝ) : ℂ) • F₂ i p)) := by
  have hbmW := ringWeight_bm M C
  obtain ⟨CW, hCW⟩ := hbmW.2
  have hint : ∀ i ∈ s, Integrable (fun ω => ringWeight M C ω * (c i * ringFieldCurrent M C (F₁ i) (F₂ i) ω))
      (M.productHaar {x // x ∈ ringSites R L}) := fun i _ => by
    have hsm := ringSmooth_ringFieldCurrent M C (F₁ i) (F₂ i)
    have hmeas : AEStronglyMeasurable (ringFieldCurrent M C (F₁ i) (F₂ i)) (M.productHaar {x // x ∈ ringSites R L}) :=
      (ringSmooth_continuous M R L hsm).aestronglyMeasurable
    obtain ⟨CF, hCF⟩ := ringSmooth_bounded M R L hsm
    refine Integrable.of_bound (hbmW.1.mul (hmeas.const_mul (c i)))
      (max 0 CW * (|c i| * max 0 CF)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs (c i), Real.norm_eq_abs (ringFieldCurrent M C (F₁ i) (F₂ i) ω)]
    exact mul_le_mul (le_trans (hCW ω) (le_max_right _ _))
      (mul_le_mul_of_nonneg_left (le_trans (hCF ω) (le_max_right _ _)) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_left _ _)
  unfold ringExpect
  have hpull : (∑ i ∈ s, c i * ((pinnedCellZ M C)⁻¹ * ∫ ω, ringWeight M C ω * ringFieldCurrent M C (F₁ i) (F₂ i) ω
        ∂(M.productHaar {x // x ∈ ringSites R L}))) =
      (pinnedCellZ M C)⁻¹ * ∑ i ∈ s, c i * ∫ ω, ringWeight M C ω * ringFieldCurrent M C (F₁ i) (F₂ i) ω
        ∂(M.productHaar {x // x ∈ ringSites R L}) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hpull]; congr 1
  have hpush : (∑ i ∈ s, c i * ∫ ω, ringWeight M C ω * ringFieldCurrent M C (F₁ i) (F₂ i) ω
        ∂(M.productHaar {x // x ∈ ringSites R L})) =
      ∑ i ∈ s, ∫ ω, ringWeight M C ω * (c i * ringFieldCurrent M C (F₁ i) (F₂ i) ω)
        ∂(M.productHaar {x // x ∈ ringSites R L}) :=
    Finset.sum_congr rfl fun i _ => by
      rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [hpush, ← integral_finsetSum s hint]
  congr 1; funext ω
  rw [← Finset.mul_sum, ringFieldCurrent_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => (ringFieldCurrent_smul M C (c i) (F₁ i) (F₂ i) ω).symm

/-- Linear combinations of shifted cutoffs `w₁ c = a₁ χ(z_c + δ e_μ) + b₁ χ(z_c - δ e_μ)` and
`w₂ c = a₂ χ(z_c + δ e_μ) + b₂ χ(z_c - δ e_μ)` annihilate every off-band `q ∉ cutoffBox4 m`! -/
private lemma shifted_chi_lincomb_vanish_29 {L m : ℕ} (hL : 0 < L)
    (μ : Fin 2) (δ a₁ b₁ a₂ b₂ : ℝ) :
    let w₁ : Fin L × Fin L → ℝ := fun c =>
      let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
      if μ = 0 then a₁ * cutoffChiReal m (z₁ + δ) z₂ + b₁ * cutoffChiReal m (z₁ - δ) z₂
      else a₁ * cutoffChiReal m z₁ (z₂ + δ) + b₁ * cutoffChiReal m z₁ (z₂ - δ)
    let w₂ : Fin L × Fin L → ℝ := fun c =>
      let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
      if μ = 0 then a₂ * cutoffChiReal m (z₁ + δ) z₂ + b₂ * cutoffChiReal m (z₁ - δ) z₂
      else a₂ * cutoffChiReal m z₁ (z₂ + δ) + b₂ * cutoffChiReal m z₁ (z₂ - δ)
    ∀ (q : ℤ × ℤ) (α : ℝ), q ∉ cutoffBox4 m →
      |q.1| + 4 * (m : ℤ) < (L : ℤ) → |q.2| + 4 * (m : ℤ) < (L : ℤ) →
      (∑ c : Fin L × Fin L, w₁ c * w₂ c *
        Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 ∧
      (∑ c : Fin L × Fin L, w₁ c * w₂ c *
        Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 := by
  intro w₁ w₂ q α hq h1 h2
  have hz := fun δ₁ δ₂ δ₁' δ₂' => grid_sum_shifted_chi_prod_trig_eq_zero hL δ₁ δ₂ δ₁' δ₂' α q hq h1 h2
  by_cases hμ : μ = 0
  · have hpp := hz δ 0 δ 0; have hpm := hz δ 0 (-δ) 0; have hmp := hz (-δ) 0 δ 0; have hmm := hz (-δ) 0 (-δ) 0
    simp only [add_zero, ← sub_eq_add_neg] at hpp hpm hmp hmm
    constructor
    · have hrew : ∀ c : Fin L × Fin L, w₁ c * w₂ c *
          Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
          (a₁ * a₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (a₁ * b₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (b₁ * a₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (b₁ * b₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) := fun c => by
        dsimp only [w₁, w₂]; simp only [hμ, ↓reduceIte]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hpp.1, hpm.1, hmp.1, hmm.1]; ring
    · have hrew : ∀ c : Fin L × Fin L, w₁ c * w₂ c *
          Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
          (a₁ * a₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (a₁ * b₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (b₁ * a₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (b₁ * b₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) *
            Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) := fun c => by
        dsimp only [w₁, w₂]; simp only [hμ, ↓reduceIte]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hpp.2, hpm.2, hmp.2, hmm.2]; ring
  · have hpp := hz 0 δ 0 δ; have hpm := hz 0 δ 0 (-δ); have hmp := hz 0 (-δ) 0 δ; have hmm := hz 0 (-δ) 0 (-δ)
    simp only [add_zero, ← sub_eq_add_neg] at hpp hpm hmp hmm
    constructor
    · have hrew : ∀ c : Fin L × Fin L, w₁ c * w₂ c *
          Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
          (a₁ * a₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) *
            Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (a₁ * b₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) *
            Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (b₁ * a₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) *
            Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (b₁ * b₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) *
            Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) := fun c => by
        dsimp only [w₁, w₂]; simp only [hμ, ↓reduceIte]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hpp.1, hpm.1, hmp.1, hmm.1]; ring
    · have hrew : ∀ c : Fin L × Fin L, w₁ c * w₂ c *
          Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
          (a₁ * a₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) *
            Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (a₁ * b₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) *
            Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (b₁ * a₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) *
            Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
          (b₁ * b₂) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) *
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) *
            Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) := fun c => by
        dsimp only [w₁, w₂]; simp only [hμ, ↓reduceIte]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hpp.2, hpm.2, hmp.2, hmm.2]; ring

/-- Pointwise & `S`-difference bounds for `χ(z + s e_ν)` and `S * (χ(z + S⁻¹ e_ν) - χ(z))`. -/
private lemma cutoffChi_edge_C1_bounds_29 {S m : ℕ} (hS : 1 ≤ S) (ν : Fin 2) (s : ℝ) :
    let χs : LatticeSite → ℝ := fun p =>
      if ν = 0 then cutoffChiReal m ((p.1 : ℝ) / (S : ℝ) + s) ((p.2 : ℝ) / (S : ℝ))
      else cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ) + s)
    let χd : LatticeSite → ℝ := fun p =>
      if ν = 0 then (S : ℝ) * (cutoffChiReal m (((p.1 : ℝ) + 1) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) -
        cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)))
      else (S : ℝ) * (cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) (((p.2 : ℝ) + 1) / (S : ℝ)) -
        cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)))
    (∀ p, |χs p| ≤ 1) ∧
    (∀ p, (S : ℝ) * |χs (p.1 + 1, p.2) - χs p| ≤ 64 * Real.pi * (m : ℝ) ∧
          (S : ℝ) * |χs (p.1, p.2 + 1) - χs p| ≤ 64 * Real.pi * (m : ℝ)) ∧
    (∀ p, |χd p| ≤ 64 * Real.pi * (m : ℝ)) ∧
    (∀ p, (S : ℝ) * |χd (p.1 + 1, p.2) - χd p| ≤ 256 * Real.pi ^ 2 * (m : ℝ) ^ 2 ∧
          (S : ℝ) * |χd (p.1, p.2 + 1) - χd p| ≤ 256 * Real.pi ^ 2 * (m : ℝ) ^ 2) := by
  intro χs χd
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hlip_step : ∀ (x₁ y₁ x₂ y₂ : ℝ), |x₂ - x₁| + |y₂ - y₁| = (S : ℝ)⁻¹ →
      (S : ℝ) * |cutoffChiReal m x₂ y₂ - cutoffChiReal m x₁ y₁| ≤ 64 * Real.pi * (m : ℝ) := fun x₁ y₁ x₂ y₂ hd => by
    have hl := cutoffChiReal_lipschitz m x₁ y₁ x₂ y₂
    rw [hd] at hl
    calc (S : ℝ) * |cutoffChiReal m x₂ y₂ - cutoffChiReal m x₁ y₁|
        ≤ (S : ℝ) * (64 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hl hS_pos.le
      _ = 64 * Real.pi * (m : ℝ) := by field_simp [hS_pos.ne']
  have hd_step : ∀ (a : ℝ), |(a + 1) / (S : ℝ) - a / (S : ℝ)| = (S : ℝ)⁻¹ := fun a => by
    rw [show (a + 1) / (S : ℝ) - a / (S : ℝ) = (S : ℝ)⁻¹ by field_simp [hS_pos.ne']; ring,
      abs_of_pos (inv_pos.mpr hS_pos)]
  have hd_step_s : ∀ (a : ℝ), |((a + 1) / (S : ℝ) + s) - (a / (S : ℝ) + s)| = (S : ℝ)⁻¹ := fun a => by
    rw [show ((a + 1) / (S : ℝ) + s) - (a / (S : ℝ) + s) = (S : ℝ)⁻¹ by field_simp [hS_pos.ne']; ring,
      abs_of_pos (inv_pos.mpr hS_pos)]
  have hiter2 : ∀ (ρ : Fin 2) (x y : ℝ),
      (S : ℝ) ^ 2 * |iterDiff (S : ℝ)⁻¹ [ρ, ν] (cutoffChiReal m) x y| ≤ 256 * Real.pi ^ 2 * (m : ℝ) ^ 2 := fun ρ x y => by
    have h2 := cutoffChiReal_iterDiff_le m (S : ℝ)⁻¹ [ρ, ν] x y
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
      abs_of_pos (inv_pos.mpr hS_pos)] at h2
    calc (S : ℝ) ^ 2 * |iterDiff (S : ℝ)⁻¹ [ρ, ν] (cutoffChiReal m) x y|
        ≤ (S : ℝ) ^ 2 * (16 * (4 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = 256 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by field_simp [hS_pos.ne']; ring
  refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩, fun p => ?_, fun p => ⟨?_, ?_⟩⟩
  · dsimp only [χs]; split_ifs
    · have h := cutoffChiReal_bounds_01_29 m ((p.1 : ℝ) / (S : ℝ) + s) ((p.2 : ℝ) / (S : ℝ))
      rw [abs_of_nonneg h.1]; exact h.2
    · have h := cutoffChiReal_bounds_01_29 m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ) + s)
      rw [abs_of_nonneg h.1]; exact h.2
  · dsimp only [χs]; split_ifs
    · push_cast; exact hlip_step _ _ _ _ (by rw [hd_step_s, sub_self, abs_zero, add_zero])
    · push_cast; exact hlip_step _ _ _ _ (by rw [hd_step, sub_self, abs_zero, add_zero])
  · dsimp only [χs]; split_ifs
    · push_cast; exact hlip_step _ _ _ _ (by rw [sub_self, abs_zero, zero_add, hd_step])
    · push_cast; exact hlip_step _ _ _ _ (by rw [sub_self, abs_zero, zero_add, hd_step_s])
  · dsimp only [χd]; split_ifs
    · rw [abs_mul, abs_of_pos hS_pos]
      exact hlip_step _ _ _ _ (by rw [hd_step, sub_self, abs_zero, add_zero])
    · rw [abs_mul, abs_of_pos hS_pos]
      exact hlip_step _ _ _ _ (by rw [sub_self, abs_zero, zero_add, hd_step])
  · have hrew : χd (p.1 + 1, p.2) - χd p = (S : ℝ) * iterDiff (S : ℝ)⁻¹ [0, ν] (cutoffChiReal m)
        ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) := by
      dsimp only [χd, iterDiff, axisShift2]
      by_cases hν : ν = 0
      · subst hν; simp only [↓reduceIte]; push_cast
        have h1 : ((p.1 : ℝ) + 1) / (S : ℝ) = (p.1 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by field_simp [hS_pos.ne']
        have h2 : ((p.1 : ℝ) + 1 + 1) / (S : ℝ) = (p.1 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ + (S : ℝ)⁻¹ := by field_simp [hS_pos.ne']
        rw [h1, h2]; ring
      · have hν1 : ν = 1 := by omega
        subst hν1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; push_cast
        have h1 : ((p.1 : ℝ) + 1) / (S : ℝ) = (p.1 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by field_simp [hS_pos.ne']
        have h2 : ((p.2 : ℝ) + 1) / (S : ℝ) = (p.2 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by field_simp [hS_pos.ne']
        rw [h1, h2]; ring
    rw [hrew, abs_mul, abs_of_pos hS_pos, ← mul_assoc, ← sq]
    exact hiter2 0 _ _
  · have hrew : χd (p.1, p.2 + 1) - χd p = (S : ℝ) * iterDiff (S : ℝ)⁻¹ [1, ν] (cutoffChiReal m)
        ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) := by
      dsimp only [χd, iterDiff, axisShift2]
      by_cases hν : ν = 0
      · subst hν; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; push_cast
        have h1 : ((p.1 : ℝ) + 1) / (S : ℝ) = (p.1 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by field_simp [hS_pos.ne']
        have h2 : ((p.2 : ℝ) + 1) / (S : ℝ) = (p.2 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by field_simp [hS_pos.ne']
        rw [h1, h2]; ring
      · have hν1 : ν = 1 := by omega
        subst hν1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]; push_cast
        have h1 : ((p.2 : ℝ) + 1) / (S : ℝ) = (p.2 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by field_simp [hS_pos.ne']
        have h2 : ((p.2 : ℝ) + 1 + 1) / (S : ℝ) = (p.2 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ + (S : ℝ)⁻¹ := by field_simp [hS_pos.ne']
        rw [h1, h2]; ring
    rw [hrew, abs_mul, abs_of_pos hS_pos, ← mul_assoc, ← sq]
    exact hiter2 1 _ _

/-! ### 2. Single-Channel Paired-Phase Band-Filtered Edge Current Bound -/

/-- Exact scalar expansion of `((u(x+e_ν)+u(x))/2) * (S * (v(x+e_ν)-v(x)))` for normalized physical
mode scalars `normPhysModeScalar m isG_u (a₁, σ₁, k)` and `normPhysModeScalar m isG_v (a₂, σ₂, l)`
into 6 clean `(w_edge, phase)` pieces (2 endpoints of `u` × 3 pieces of `d_S v`)! -/
private lemma paired_weighted_bracket_C1_le_29 {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (halias : K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ))
    (k l : {k // k ∈ halfAnnulusInt M_cut K_cut})
    (w₁ w₂ : Fin L × Fin L → ℝ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw₁ : ∀ c, |w₁ c| ≤ B₁) (hw₂ : ∀ c, |w₂ c| ≤ B₂)
    (hvanish : ∀ (q : ℤ × ℤ) (α : ℝ), q ∉ cutoffBox4 m →
      |q.1| + 4 * (m : ℤ) < (L : ℤ) → |q.2| + 4 * (m : ℤ) < (L : ℤ) →
      (∑ c : Fin L × Fin L, w₁ c * w₂ c *
        Real.cos (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 ∧
      (∑ c : Fin L × Fin L, w₁ c * w₂ c *
        Real.sin (2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0)
    (b1 b2 isG_u isG_v : Bool) (ν : Fin 2) :
    let S : ℕ := R * L
    let θ_c : ℤ × ℤ → Fin L × Fin L → ℝ := fun q c =>
      2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))
    let θ_x : ℤ × ℤ → LatticeSite → ℝ := fun q p =>
      2 * Real.pi * ((q.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (q.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    let p_k := norm2Pi k.1
    let q_l := norm2Pi l.1
    let u_sc : Bool → LatticeSite → ℝ := fun σ p =>
      Real.sqrt 2 * p_k⁻¹ * cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) *
        (if isG_u then modePhaseG σ (θ_x k.1 p) else modePhaseF σ (θ_x k.1 p))
    let v_sc : Bool → LatticeSite → ℝ := fun σ p =>
      Real.sqrt 2 * q_l⁻¹ * cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) *
        (if isG_v then modePhaseG σ (θ_x l.1 p) else modePhaseF σ (θ_x l.1 p))
    let step : LatticeSite → LatticeSite := fun p => if ν = 0 then (p.1 + 1, p.2) else (p.1, p.2 + 1)
    let G : LatticeSite → ℝ := fun p =>
      ∑ σ₁ : Bool, ∑ σ₂ : Bool,
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, w₁ c * w₂ c *
          (if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
          (if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c))) *
        (((u_sc σ₁ (step p) + u_sc σ₁ p) / 2) * ((S : ℝ) * (v_sc σ₂ (step p) - v_sc σ₂ p)))
    (∀ p, |G p| ≤ 68 * B₁ * B₂ / p_k) ∧
    (∀ p, (S : ℝ) * |G (p.1 + 1, p.2) - G p| ≤ 3000 * Real.pi * (m : ℝ) * (B₁ * B₂) / p_k ∧
          (S : ℝ) * |G (p.1, p.2 + 1) - G p| ≤ 3000 * Real.pi * (m : ℝ) * (B₁ * B₂) / p_k) := by
  intro S θ_c θ_x p_k q_l u_sc v_sc step G
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hp_pos : 0 < p_k := lt_of_lt_of_le hM_pos (by dsimp only [p_k]; rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le k.2).1)
  have hq_ge : M_cut ≤ q_l := by dsimp only [q_l]; rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le l.2).1
  have hq_pos : 0 < q_l := lt_of_lt_of_le hM_pos hq_ge
  have hB12 : 0 ≤ B₁ * B₂ := mul_nonneg hB₁ hB₂
  -- Phase steps along axis `ν`
  let a₁ : ℝ := 2 * Real.pi * (if ν = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / (S : ℝ)
  let a₂ : ℝ := Real.pi * (if ν = 0 then (l.1.1 : ℝ) else (l.1.2 : ℝ)) / (S : ℝ)
  let s_l : ℝ := 2 * (S : ℝ) * Real.sin a₂ / q_l
  have hsl_le : |s_l| ≤ 1 := by
    dsimp only [s_l, a₂, q_l]; rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (S : ℝ))]
    calc 2 * (S : ℝ) * |Real.sin _| ≤ 2 * (S : ℝ) * |Real.pi * (if ν = 0 then (l.1.1 : ℝ) else (l.1.2 : ℝ)) / (S : ℝ)| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
      _ = 2 * Real.pi * |(if ν = 0 then (l.1.1 : ℝ) else (l.1.2 : ℝ))| := by
          rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]; field_simp [hS_pos.ne']
      _ ≤ norm2Pi l.1 := by
          unfold norm2Pi; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs
          · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (l.1.2 : ℝ)])
          · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (l.1.1 : ℝ)])
  -- Cutoff edge functions
  let χ0 : LatticeSite → ℝ := fun p => cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ))
  let χ1 : LatticeSite → ℝ := fun p =>
    if ν = 0 then cutoffChiReal m ((p.1 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹) ((p.2 : ℝ) / (S : ℝ))
    else cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹)
  let χd : LatticeSite → ℝ := fun p =>
    if ν = 0 then (S : ℝ) * (cutoffChiReal m (((p.1 : ℝ) + 1) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) -
      cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)))
    else (S : ℝ) * (cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) (((p.2 : ℝ) + 1) / (S : ℝ)) -
      cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)))
  have hχ0_eq : ∀ p, χ0 p = (if ν = 0 then cutoffChiReal m ((p.1 : ℝ) / (S : ℝ) + 0) ((p.2 : ℝ) / (S : ℝ))
      else cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ) + 0)) := fun p => by
    dsimp only [χ0]; split_ifs <;> simp
  have hχ1_step : ∀ p, cutoffChiReal m (((step p).1 : ℝ) / (S : ℝ)) (((step p).2 : ℝ) / (S : ℝ)) = χ1 p := fun p => by
    dsimp only [step, χ1]; split_ifs <;> (push_cast; congr 1; field_simp [hS_pos.ne'])
  have hχd_eq : ∀ p, (S : ℝ) * (χ1 p - χ0 p) = χd p := fun p => by
    dsimp only [χ1, χ0, χd]; split_ifs <;> (congr 2; field_simp [hS_pos.ne'])
  have hc0 := cutoffChi_edge_C1_bounds_29 (m := m) hS ν 0
  have hc1 := cutoffChi_edge_C1_bounds_29 (m := m) hS ν (S : ℝ)⁻¹
  have hχ0_bd : (∀ p, |χ0 p| ≤ 1) ∧
      (∀ p, (S : ℝ) * |χ0 (p.1 + 1, p.2) - χ0 p| ≤ 64 * Real.pi * (m : ℝ) ∧
            (S : ℝ) * |χ0 (p.1, p.2 + 1) - χ0 p| ≤ 64 * Real.pi * (m : ℝ)) := by
    simp_rw [hχ0_eq]; exact ⟨hc0.1, hc0.2.1⟩
  have hχ1_bd : (∀ p, |χ1 p| ≤ 1) ∧
      (∀ p, (S : ℝ) * |χ1 (p.1 + 1, p.2) - χ1 p| ≤ 64 * Real.pi * (m : ℝ) ∧
            (S : ℝ) * |χ1 (p.1, p.2 + 1) - χ1 p| ≤ 64 * Real.pi * (m : ℝ)) := ⟨hc1.1, hc1.2.1⟩
  have hχd_bd : (∀ p, |χd p| ≤ 64 * Real.pi * (m : ℝ)) ∧
      (∀ p, (S : ℝ) * |χd (p.1 + 1, p.2) - χd p| ≤ 256 * Real.pi ^ 2 * (m : ℝ) ^ 2 ∧
            (S : ℝ) * |χd (p.1, p.2 + 1) - χd p| ≤ 256 * Real.pi ^ 2 * (m : ℝ) ^ 2) := ⟨hc1.2.2.1, hc1.2.2.2⟩
  -- Product rule helper for `w_edge = A * B`
  have hprod_C1 : ∀ (f g : LatticeSite → ℝ) {A₀ A₁ B₀ B₁ : ℝ}, 0 ≤ A₀ → 0 ≤ A₁ → 0 ≤ B₀ → 0 ≤ B₁ →
      (∀ p, |f p| ≤ A₀) → (∀ p, (S : ℝ) * |f (p.1 + 1, p.2) - f p| ≤ A₁ ∧ (S : ℝ) * |f (p.1, p.2 + 1) - f p| ≤ A₁) →
      (∀ p, |g p| ≤ B₀) → (∀ p, (S : ℝ) * |g (p.1 + 1, p.2) - g p| ≤ B₁ ∧ (S : ℝ) * |g (p.1, p.2 + 1) - g p| ≤ B₁) →
      (∀ p, |f p * g p| ≤ A₀ * B₀) ∧
      (∀ p, (S : ℝ) * |f (p.1 + 1, p.2) * g (p.1 + 1, p.2) - f p * g p| ≤ A₁ * B₀ + A₀ * B₁ ∧
            (S : ℝ) * |f (p.1, p.2 + 1) * g (p.1, p.2 + 1) - f p * g p| ≤ A₁ * B₀ + A₀ * B₁) := by
    intro f g A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ hf0 hf1 hg0 hg1
    refine ⟨fun p => by rw [abs_mul]; exact mul_le_mul (hf0 p) (hg0 p) (abs_nonneg _) hA₀, fun p => ⟨?_, ?_⟩⟩
    · have hrew : f (p.1 + 1, p.2) * g (p.1 + 1, p.2) - f p * g p =
          (f (p.1 + 1, p.2) - f p) * g (p.1 + 1, p.2) + f p * (g (p.1 + 1, p.2) - g p) := by ring
      rw [hrew]
      have ht : |(f (p.1 + 1, p.2) - f p) * g (p.1 + 1, p.2) + f p * (g (p.1 + 1, p.2) - g p)| ≤
          |f (p.1 + 1, p.2) - f p| * |g (p.1 + 1, p.2)| + |f p| * |g (p.1 + 1, p.2) - g p| := by
        calc _ ≤ |(f (p.1 + 1, p.2) - f p) * g (p.1 + 1, p.2)| + |f p * (g (p.1 + 1, p.2) - g p)| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul]
      have h1 : (S : ℝ) * (|f (p.1 + 1, p.2) - f p| * |g (p.1 + 1, p.2)|) ≤ A₁ * B₀ := by
        rw [← mul_assoc]; exact mul_le_mul (hf1 p).1 (hg0 (p.1 + 1, p.2)) (abs_nonneg _) hA₁
      have h2 : (S : ℝ) * (|f p| * |g (p.1 + 1, p.2) - g p|) ≤ A₀ * B₁ := by
        rw [show (S : ℝ) * (|f p| * |g (p.1 + 1, p.2) - g p|) = |f p| * ((S : ℝ) * |g (p.1 + 1, p.2) - g p|) by ring]
        exact mul_le_mul (hf0 p) (hg1 p).1 (by positivity) hA₀
      linarith [mul_le_mul_of_nonneg_left ht hS_pos.le]
    · have hrew : f (p.1, p.2 + 1) * g (p.1, p.2 + 1) - f p * g p =
          (f (p.1, p.2 + 1) - f p) * g (p.1, p.2 + 1) + f p * (g (p.1, p.2 + 1) - g p) := by ring
      rw [hrew]
      have ht : |(f (p.1, p.2 + 1) - f p) * g (p.1, p.2 + 1) + f p * (g (p.1, p.2 + 1) - g p)| ≤
          |f (p.1, p.2 + 1) - f p| * |g (p.1, p.2 + 1)| + |f p| * |g (p.1, p.2 + 1) - g p| := by
        calc _ ≤ |(f (p.1, p.2 + 1) - f p) * g (p.1, p.2 + 1)| + |f p * (g (p.1, p.2 + 1) - g p)| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul]
      have h1 : (S : ℝ) * (|f (p.1, p.2 + 1) - f p| * |g (p.1, p.2 + 1)|) ≤ A₁ * B₀ := by
        rw [← mul_assoc]; exact mul_le_mul (hf1 p).2 (hg0 (p.1, p.2 + 1)) (abs_nonneg _) hA₁
      have h2 : (S : ℝ) * (|f p| * |g (p.1, p.2 + 1) - g p|) ≤ A₀ * B₁ := by
        rw [show (S : ℝ) * (|f p| * |g (p.1, p.2 + 1) - g p|) = |f p| * ((S : ℝ) * |g (p.1, p.2 + 1) - g p|) by ring]
        exact mul_le_mul (hf0 p) (hg1 p).2 (by positivity) hA₀
      linarith [mul_le_mul_of_nonneg_left ht hS_pos.le]
  -- Exact decomposition of `((u_sc σ₁ (step p) + u_sc σ₁ p)/2) * (S * (v_sc σ₂ (step p) - v_sc σ₂ p))`
  let sgn_v : ℝ := if isG_v then 1 else -1
  let c2_deriv : Bool := isG_v
  have hθ_step : ∀ (q : ℤ × ℤ) (p : LatticeSite),
      θ_x q (step p) = θ_x q p + 2 * Real.pi * (if ν = 0 then (q.1 : ℝ) else (q.2 : ℝ)) / (S : ℝ) := fun q p => by
    dsimp only [θ_x, step]; split_ifs <;> (push_cast; field_simp [hS_pos.ne']; ring)
  have hphase_v_diff : ∀ (σ : Bool) (t : ℝ),
      (if isG_v then modePhaseG σ (t + 2 * a₂) else modePhaseF σ (t + 2 * a₂)) -
      (if isG_v then modePhaseG σ t else modePhaseF σ t) =
      2 * Real.sin a₂ * sgn_v * (if c2_deriv then modePhaseF σ (t + a₂) else modePhaseG σ (t + a₂)) := fun σ t => by
    have hcos : Real.cos (t + 2 * a₂) - Real.cos t = -2 * Real.sin a₂ * Real.sin (t + a₂) := by
      have h1 := Real.cos_add (t + a₂) a₂; have h2 := Real.cos_sub (t + a₂) a₂
      rw [show t + a₂ + a₂ = t + 2 * a₂ by ring] at h1; rw [show t + a₂ - a₂ = t by ring] at h2; linarith
    have hsin : Real.sin (t + 2 * a₂) - Real.sin t = 2 * Real.sin a₂ * Real.cos (t + a₂) := by
      have h1 := Real.sin_add (t + a₂) a₂; have h2 := Real.sin_sub (t + a₂) a₂
      rw [show t + a₂ + a₂ = t + 2 * a₂ by ring] at h1; rw [show t + a₂ - a₂ = t by ring] at h2; linarith
    dsimp only [sgn_v, c2_deriv]
    cases isG_v <;> cases σ <;> simp only [modePhaseF, modePhaseG, ↓reduceIte, Bool.false_eq_true] <;> linarith [hcos, hsin]
  -- Define the 6 filtered pieces `G_j` (`j = 1..6`) via `paired_band_weighted_filter_C1_le`!
  let wA1 : LatticeSite → ℝ := fun p => p_k⁻¹ * (χ1 p * ((χ1 p + χ0 p) / 2 * (sgn_v * s_l)))
  let wA0 : LatticeSite → ℝ := fun p => p_k⁻¹ * (χ0 p * ((χ1 p + χ0 p) / 2 * (sgn_v * s_l)))
  let wB1 : LatticeSite → ℝ := fun p => p_k⁻¹ * (χ1 p * (χd p / (2 * q_l)))
  let wB0 : LatticeSite → ℝ := fun p => p_k⁻¹ * (χ0 p * (χd p / (2 * q_l)))
  let mkG : (LatticeSite → ℝ) → ℝ → ℝ → Bool → Bool → LatticeSite → ℝ := fun we γ₁ γ₂ c1 c2 p =>
    ∑ σ₁ : Bool, ∑ σ₂ : Bool,
      (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, w₁ c * w₂ c *
        (if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
        (if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c))) *
      (we p *
        (if c1 then modePhaseF σ₁ (θ_x k.1 p + γ₁) else modePhaseG σ₁ (θ_x k.1 p + γ₁)) *
        (if c2 then modePhaseF σ₂ (θ_x l.1 p + γ₂) else modePhaseG σ₂ (θ_x l.1 p + γ₂)))
  have hG_decomp : ∀ p : LatticeSite,
      G p = mkG wA1 a₁ a₂ (!isG_u) c2_deriv p + mkG wA0 0 a₂ (!isG_u) c2_deriv p +
            mkG wB1 a₁ (2 * a₂) (!isG_u) (!isG_v) p + mkG wB1 a₁ 0 (!isG_u) (!isG_v) p +
            mkG wB0 0 (2 * a₂) (!isG_u) (!isG_v) p + mkG wB0 0 0 (!isG_u) (!isG_v) p := by
    intro p; dsimp only [G, mkG]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
    have hnot : ∀ (b : Bool) (t : ℝ),
        (if (!b) then modePhaseF σ₁ t else modePhaseG σ₁ t) = (if b then modePhaseG σ₁ t else modePhaseF σ₁ t) :=
      fun b t => by cases b <;> simp
    have hnot2 : ∀ (b : Bool) (t : ℝ),
        (if (!b) then modePhaseF σ₂ t else modePhaseG σ₂ t) = (if b then modePhaseG σ₂ t else modePhaseF σ₂ t) :=
      fun b t => by cases b <;> simp
    simp_rw [hnot, hnot2, add_zero]
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add]; congr 1
    dsimp only [u_sc, v_sc, wA1, wA0, wB1, wB0]
    rw [hχ1_step p, hθ_step k.1 p, hθ_step l.1 p]
    have ha2_2 : 2 * Real.pi * (if ν = 0 then (l.1.1 : ℝ) else (l.1.2 : ℝ)) / (S : ℝ) = 2 * a₂ := by
      dsimp only [a₂]; ring
    rw [ha2_2]
    set φu1 := if isG_u then modePhaseG σ₁ (θ_x k.1 p + a₁) else modePhaseF σ₁ (θ_x k.1 p + a₁)
    set φu0 := if isG_u then modePhaseG σ₁ (θ_x k.1 p) else modePhaseF σ₁ (θ_x k.1 p)
    set φv1 := if isG_v then modePhaseG σ₂ (θ_x l.1 p + 2 * a₂) else modePhaseF σ₂ (θ_x l.1 p + 2 * a₂)
    set φv0 := if isG_v then modePhaseG σ₂ (θ_x l.1 p) else modePhaseF σ₂ (θ_x l.1 p)
    set φvd := if c2_deriv then modePhaseF σ₂ (θ_x l.1 p + a₂) else modePhaseG σ₂ (θ_x l.1 p + a₂)
    have hvdiff : (S : ℝ) * (χ1 p * φv1 - χ0 p * φv0) =
        ((χ1 p + χ0 p) / 2) * ((2 * (S : ℝ) * Real.sin a₂) * sgn_v * φvd) +
        χd p * ((φv1 + φv0) / 2) := by
      have hp := centered_prod_diff_eq_29 (S : ℝ) (χ1 p) (χ0 p) φv1 φv0
      rw [hp, hχd_eq p, hphase_v_diff σ₂ (θ_x l.1 p)]; ring
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hfac : ((Real.sqrt 2 * p_k⁻¹ * χ1 p * φu1 + Real.sqrt 2 * p_k⁻¹ * χ0 p * φu0) / 2) *
        ((S : ℝ) * (Real.sqrt 2 * q_l⁻¹ * χ1 p * φv1 - Real.sqrt 2 * q_l⁻¹ * χ0 p * φv0)) =
        p_k⁻¹ * (χ1 p * φu1 + χ0 p * φu0) * (q_l⁻¹ * ((S : ℝ) * (χ1 p * φv1 - χ0 p * φv0))) := by
      have h1 : Real.sqrt 2 * p_k⁻¹ * χ1 p * φu1 + Real.sqrt 2 * p_k⁻¹ * χ0 p * φu0 =
          Real.sqrt 2 * p_k⁻¹ * (χ1 p * φu1 + χ0 p * φu0) := by ring
      have h2 : (S : ℝ) * (Real.sqrt 2 * q_l⁻¹ * χ1 p * φv1 - Real.sqrt 2 * q_l⁻¹ * χ0 p * φv0) =
          Real.sqrt 2 * q_l⁻¹ * ((S : ℝ) * (χ1 p * φv1 - χ0 p * φv0)) := by ring
      rw [h1, h2]
      calc (Real.sqrt 2 * p_k⁻¹ * (χ1 p * φu1 + χ0 p * φu0) / 2) *
              (Real.sqrt 2 * q_l⁻¹ * ((S : ℝ) * (χ1 p * φv1 - χ0 p * φv0)))
          = ((Real.sqrt 2 * Real.sqrt 2) / 2) * (p_k⁻¹ * (χ1 p * φu1 + χ0 p * φu0)) *
              (q_l⁻¹ * ((S : ℝ) * (χ1 p * φv1 - χ0 p * φv0))) := by ring
        _ = _ := by rw [hsq2]; ring
    rw [hfac, hvdiff]
    dsimp only [s_l]; field_simp [hp_pos.ne', hq_pos.ne']; ring
  -- C¹ bounds on `wA1, wA0` (`W₀ = p_k⁻¹`, `W₁ = 128 π m / p_k`) and `wB1, wB0` (`W₀ = 8 / p_k`, `W₁ = 640 π m / p_k`)
  have havg_C1 : (∀ p, |((χ1 p + χ0 p) / 2) * (sgn_v * s_l)| ≤ 1) ∧
      (∀ p, (S : ℝ) * |((χ1 (p.1 + 1, p.2) + χ0 (p.1 + 1, p.2)) / 2) * (sgn_v * s_l) -
              ((χ1 p + χ0 p) / 2) * (sgn_v * s_l)| ≤ 64 * Real.pi * (m : ℝ) ∧
            (S : ℝ) * |((χ1 (p.1, p.2 + 1) + χ0 (p.1, p.2 + 1)) / 2) * (sgn_v * s_l) -
              ((χ1 p + χ0 p) / 2) * (sgn_v * s_l)| ≤ 64 * Real.pi * (m : ℝ)) := by
    have hss : |sgn_v * s_l| ≤ 1 := by
      rw [abs_mul, show |sgn_v| = 1 by dsimp only [sgn_v]; split_ifs <;> norm_num, one_mul]; exact hsl_le
    refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
    · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |χ1 p + χ0 p| / 2 ≤ 1 := by linarith [abs_add_le (χ1 p) (χ0 p), hχ1_bd.1 p, hχ0_bd.1 p]
      exact (mul_le_mul h1 hss (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    · rw [← sub_mul, abs_mul, ← mul_assoc]
      have h1 : (S : ℝ) * |(χ1 (p.1 + 1, p.2) + χ0 (p.1 + 1, p.2)) / 2 - (χ1 p + χ0 p) / 2| ≤ 64 * Real.pi * (m : ℝ) := by
        rw [show (χ1 (p.1 + 1, p.2) + χ0 (p.1 + 1, p.2)) / 2 - (χ1 p + χ0 p) / 2 =
            ((χ1 (p.1 + 1, p.2) - χ1 p) + (χ0 (p.1 + 1, p.2) - χ0 p)) / 2 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have ht := mul_le_mul_of_nonneg_left (abs_add_le (χ1 (p.1 + 1, p.2) - χ1 p) (χ0 (p.1 + 1, p.2) - χ0 p)) hS_pos.le
        linarith [(hχ1_bd.2 p).1, (hχ0_bd.2 p).1]
      exact (mul_le_mul h1 hss (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    · rw [← sub_mul, abs_mul, ← mul_assoc]
      have h1 : (S : ℝ) * |(χ1 (p.1, p.2 + 1) + χ0 (p.1, p.2 + 1)) / 2 - (χ1 p + χ0 p) / 2| ≤ 64 * Real.pi * (m : ℝ) := by
        rw [show (χ1 (p.1, p.2 + 1) + χ0 (p.1, p.2 + 1)) / 2 - (χ1 p + χ0 p) / 2 =
            ((χ1 (p.1, p.2 + 1) - χ1 p) + (χ0 (p.1, p.2 + 1) - χ0 p)) / 2 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have ht := mul_le_mul_of_nonneg_left (abs_add_le (χ1 (p.1, p.2 + 1) - χ1 p) (χ0 (p.1, p.2 + 1) - χ0 p)) hS_pos.le
        linarith [(hχ1_bd.2 p).2, (hχ0_bd.2 p).2]
      exact (mul_le_mul h1 hss (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hχd_q_C1 : (∀ p, |χd p / (2 * q_l)| ≤ 8) ∧
      (∀ p, (S : ℝ) * |χd (p.1 + 1, p.2) / (2 * q_l) - χd p / (2 * q_l)| ≤ 32 * Real.pi * (m : ℝ) ∧
            (S : ℝ) * |χd (p.1, p.2 + 1) / (2 * q_l) - χd p / (2 * q_l)| ≤ 32 * Real.pi * (m : ℝ)) := by
    have h4pi_q : 4 * Real.pi * (m : ℝ) ≤ q_l := hMm.trans hq_ge
    refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
    · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * q_l), div_le_iff₀ (by positivity)]
      linarith [hχd_bd.1 p, h4pi_q]
    · rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * q_l), ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h1 := (hχd_bd.2 p).1
      have h2 := mul_le_mul_of_nonneg_left h4pi_q (by positivity : 0 ≤ 64 * Real.pi * (m : ℝ))
      have h3 : 64 * Real.pi * (m : ℝ) * (4 * Real.pi * (m : ℝ)) = 256 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by ring
      have h4 : 64 * Real.pi * (m : ℝ) * q_l = 32 * Real.pi * (m : ℝ) * (2 * q_l) := by ring
      linarith only [h1, h2, h3, h4]
    · rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * q_l), ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h1 := (hχd_bd.2 p).2
      have h2 := mul_le_mul_of_nonneg_left h4pi_q (by positivity : 0 ≤ 64 * Real.pi * (m : ℝ))
      have h3 : 64 * Real.pi * (m : ℝ) * (4 * Real.pi * (m : ℝ)) = 256 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by ring
      have h4 : 64 * Real.pi * (m : ℝ) * q_l = 32 * Real.pi * (m : ℝ) * (2 * q_l) := by ring
      linarith only [h1, h2, h3, h4]
  have hscale_C1 : ∀ (f : LatticeSite → ℝ) {A₀ A₁ : ℝ},
      (∀ p, |f p| ≤ A₀) →
      (∀ p, (S : ℝ) * |f (p.1 + 1, p.2) - f p| ≤ A₁ ∧ (S : ℝ) * |f (p.1, p.2 + 1) - f p| ≤ A₁) →
      (∀ p, |p_k⁻¹ * f p| ≤ A₀ / p_k) ∧
      (∀ p, (S : ℝ) * |p_k⁻¹ * f (p.1 + 1, p.2) - p_k⁻¹ * f p| ≤ A₁ / p_k ∧
            (S : ℝ) * |p_k⁻¹ * f (p.1, p.2 + 1) - p_k⁻¹ * f p| ≤ A₁ / p_k) := fun f A₀ A₁ h0 h1 =>
    ⟨fun p => by rw [abs_mul, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_eq_div]; exact div_le_div_of_nonneg_right (h0 p) hp_pos.le,
     fun p => ⟨by rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp_pos), mul_left_comm, inv_mul_eq_div]; exact div_le_div_of_nonneg_right (h1 p).1 hp_pos.le,
               by rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp_pos), mul_left_comm, inv_mul_eq_div]; exact div_le_div_of_nonneg_right (h1 p).2 hp_pos.le⟩⟩
  have hA1_C1 := hscale_C1 _ (hprod_C1 χ1 _ zero_le_one (by positivity) zero_le_one (by positivity)
    hχ1_bd.1 hχ1_bd.2 havg_C1.1 havg_C1.2).1 (hprod_C1 χ1 _ zero_le_one (by positivity) zero_le_one (by positivity)
    hχ1_bd.1 hχ1_bd.2 havg_C1.1 havg_C1.2).2
  have hA0_C1 := hscale_C1 _ (hprod_C1 χ0 _ zero_le_one (by positivity) zero_le_one (by positivity)
    hχ0_bd.1 hχ0_bd.2 havg_C1.1 havg_C1.2).1 (hprod_C1 χ0 _ zero_le_one (by positivity) zero_le_one (by positivity)
    hχ0_bd.1 hχ0_bd.2 havg_C1.1 havg_C1.2).2
  have hB1_C1 := hscale_C1 _ (hprod_C1 χ1 _ zero_le_one (by positivity) (by norm_num) (by positivity)
    hχ1_bd.1 hχ1_bd.2 hχd_q_C1.1 hχd_q_C1.2).1 (hprod_C1 χ1 _ zero_le_one (by positivity) (by norm_num) (by positivity)
    hχ1_bd.1 hχ1_bd.2 hχd_q_C1.1 hχd_q_C1.2).2
  have hB0_C1 := hscale_C1 _ (hprod_C1 χ0 _ zero_le_one (by positivity) (by norm_num) (by positivity)
    hχ0_bd.1 hχ0_bd.2 hχd_q_C1.1 hχd_q_C1.2).1 (hprod_C1 χ0 _ zero_le_one (by positivity) (by norm_num) (by positivity)
    hχ0_bd.1 hχ0_bd.2 hχd_q_C1.1 hχd_q_C1.2).2
  -- Apply `paired_band_weighted_filter_C1_le` to all 6 terms!
  have hG1 := paired_band_weighted_filter_C1_le (m := m) hR hL hK halias k l w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish
    a₁ a₂ b1 b2 (!isG_u) c2_deriv wA1 (by positivity) (by positivity) hA1_C1.1 hA1_C1.2
  have hG2 := paired_band_weighted_filter_C1_le (m := m) hR hL hK halias k l w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish
    0 a₂ b1 b2 (!isG_u) c2_deriv wA0 (by positivity) (by positivity) hA0_C1.1 hA0_C1.2
  have hG3 := paired_band_weighted_filter_C1_le (m := m) hR hL hK halias k l w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish
    a₁ (2 * a₂) b1 b2 (!isG_u) (!isG_v) wB1 (by positivity) (by positivity) hB1_C1.1 hB1_C1.2
  have hG4 := paired_band_weighted_filter_C1_le (m := m) hR hL hK halias k l w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish
    a₁ 0 b1 b2 (!isG_u) (!isG_v) wB1 (by positivity) (by positivity) hB1_C1.1 hB1_C1.2
  have hG5 := paired_band_weighted_filter_C1_le (m := m) hR hL hK halias k l w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish
    0 (2 * a₂) b1 b2 (!isG_u) (!isG_v) wB0 (by positivity) (by positivity) hB0_C1.1 hB0_C1.2
  have hG6 := paired_band_weighted_filter_C1_le (m := m) hR hL hK halias k l w₁ w₂ hB₁ hB₂ hw₁ hw₂ hvanish
    0 0 b1 b2 (!isG_u) (!isG_v) wB0 (by positivity) (by positivity) hB0_C1.1 hB0_C1.2
  have h6_sum : ∀ x1 x2 x3 x4 x5 x6 : ℝ, |x1 + x2 + x3 + x4 + x5 + x6| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| :=
    fun x1 x2 x3 x4 x5 x6 => by
      linarith [abs_add_le (x1 + x2 + x3 + x4 + x5) x6, abs_add_le (x1 + x2 + x3 + x4) x5,
        abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
  have hB12_p : 0 ≤ B₁ * B₂ / p_k := div_nonneg hB12 hp_pos.le
  have hm_p : 0 ≤ Real.pi * (m : ℝ) * (B₁ * B₂) / p_k := by positivity
  refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [hG_decomp p]
    have htri : |mkG wA1 a₁ a₂ (!isG_u) c2_deriv p + mkG wA0 0 a₂ (!isG_u) c2_deriv p +
        mkG wB1 a₁ (2 * a₂) (!isG_u) (!isG_v) p + mkG wB1 a₁ 0 (!isG_u) (!isG_v) p +
        mkG wB0 0 (2 * a₂) (!isG_u) (!isG_v) p + mkG wB0 0 0 (!isG_u) (!isG_v) p| ≤
        |mkG wA1 a₁ a₂ (!isG_u) c2_deriv p| + |mkG wA0 0 a₂ (!isG_u) c2_deriv p| +
        |mkG wB1 a₁ (2 * a₂) (!isG_u) (!isG_v) p| + |mkG wB1 a₁ 0 (!isG_u) (!isG_v) p| +
        |mkG wB0 0 (2 * a₂) (!isG_u) (!isG_v) p| + |mkG wB0 0 0 (!isG_u) (!isG_v) p| :=
      h6_sum _ _ _ _ _ _
    have h1 := hG1.1 p; have h2 := hG2.1 p; have h3 := hG3.1 p
    have h4 := hG4.1 p; have h5 := hG5.1 p; have h6 := hG6.1 p
    have hr : B₁ * B₂ * (1 * 1 / p_k) + B₁ * B₂ * (1 * 1 / p_k) +
        B₁ * B₂ * (1 * 8 / p_k) + B₁ * B₂ * (1 * 8 / p_k) +
        B₁ * B₂ * (1 * 8 / p_k) + B₁ * B₂ * (1 * 8 / p_k) = 34 * (B₁ * B₂ / p_k) := by ring
    have h68 : 68 * B₁ * B₂ / p_k = 68 * (B₁ * B₂ / p_k) := by ring
    linarith only [htri, h1, h2, h3, h4, h5, h6, hr, h68, hB12_p]
  · rw [hG_decomp (p.1 + 1, p.2), hG_decomp p]
    have hrew : ∀ a1 a2 a3 a4 a5 a6 b1' b2' b3' b4' b5' b6' : ℝ,
        (a1 + a2 + a3 + a4 + a5 + a6) - (b1' + b2' + b3' + b4' + b5' + b6') =
        (a1 - b1') + (a2 - b2') + (a3 - b3') + (a4 - b4') + (a5 - b5') + (a6 - b6') := by intros; ring
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left (h6_sum _ _ _ _ _ _) hS_pos.le).trans ?_
    have h1 := (hG1.2 p).1; have h2 := (hG2.2 p).1; have h3 := (hG3.2 p).1
    have h4 := (hG4.2 p).1; have h5 := (hG5.2 p).1; have h6 := (hG6.2 p).1
    have hr : B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 1 + 1 * (64 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 1 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 1 + 1 * (64 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 1 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 8 + 1 * (32 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 8 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 8 + 1 * (32 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 8 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 8 + 1 * (32 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 8 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 8 + 1 * (32 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 8 / p_k)) = 2704 * (Real.pi * (m : ℝ) * (B₁ * B₂) / p_k) := by ring
    have h3000 : 3000 * Real.pi * (m : ℝ) * (B₁ * B₂) / p_k = 3000 * (Real.pi * (m : ℝ) * (B₁ * B₂) / p_k) := by ring
    linarith only [h1, h2, h3, h4, h5, h6, hr, h3000, hm_p]
  · rw [hG_decomp (p.1, p.2 + 1), hG_decomp p]
    have hrew : ∀ a1 a2 a3 a4 a5 a6 b1' b2' b3' b4' b5' b6' : ℝ,
        (a1 + a2 + a3 + a4 + a5 + a6) - (b1' + b2' + b3' + b4' + b5' + b6') =
        (a1 - b1') + (a2 - b2') + (a3 - b3') + (a4 - b4') + (a5 - b5') + (a6 - b6') := by intros; ring
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left (h6_sum _ _ _ _ _ _) hS_pos.le).trans ?_
    have h1 := (hG1.2 p).2; have h2 := (hG2.2 p).2; have h3 := (hG3.2 p).2
    have h4 := (hG4.2 p).2; have h5 := (hG5.2 p).2; have h6 := (hG6.2 p).2
    have hr : B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 1 + 1 * (64 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 1 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 1 + 1 * (64 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 1 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 8 + 1 * (32 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 8 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 8 + 1 * (32 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 8 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 8 + 1 * (32 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 8 / p_k)) +
        B₁ * B₂ * ((64 * Real.pi * (m : ℝ) * 8 + 1 * (32 * Real.pi * (m : ℝ))) / p_k +
          8 * Real.pi * (m : ℝ) * (1 * 8 / p_k)) = 2704 * (Real.pi * (m : ℝ) * (B₁ * B₂) / p_k) := by ring
    have h3000 : 3000 * Real.pi * (m : ℝ) * (B₁ * B₂) / p_k = 3000 * (Real.pi * (m : ℝ) * (B₁ * B₂) / p_k) := by ring
    linarith only [h1, h2, h3, h4, h5, h6, hr, h3000, hm_p]

private lemma physActual_chan_split_29
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (isV : Bool) (a : Fin M.dim) (q : {k // k ∈ halfAnnulusInt M_cut K_cut}) (μ : Fin 2) (b : Fin M.dim) :
    let S : ℕ := R * L
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let θ_c : ℤ × ℤ → Fin L × Fin L → ℝ := fun q c =>
      2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))
    let bw : ℝ := if isV then 2 / norm2Pi q.1 else 1
    ∃ (aA bA aB bB : ℝ) (phA phB : Bool),
      let wA : Fin L × Fin L → ℝ := fun c =>
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        if μ = 0 then aA * cutoffChiReal m (z₁ + δ) z₂ + bA * cutoffChiReal m (z₁ - δ) z₂
        else aA * cutoffChiReal m z₁ (z₂ + δ) + bA * cutoffChiReal m z₁ (z₂ - δ)
      let wB : Fin L × Fin L → ℝ := fun c =>
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        if μ = 0 then aB * cutoffChiReal m (z₁ + δ) z₂ + bB * cutoffChiReal m (z₁ - δ) z₂
        else aB * cutoffChiReal m z₁ (z₂ + δ) + bB * cutoffChiReal m z₁ (z₂ - δ)
      (∀ c, |wA c| ≤ 2 * bw) ∧ (∀ c, |wB c| ≤ 32 * bw) ∧
      (∀ σ c, (if isV then physActualV M T A₁ A₂ R L m (a, (σ, q)) (c, (μ, b))
               else physActualU M T R L m (a, (σ, q)) (c, (μ, b))) =
        (L : ℝ)⁻¹ * (wA c * (if phA then modePhaseF σ (θ_c q.1 c) else modePhaseG σ (θ_c q.1 c)) +
                     wB c * (if phB then modePhaseF σ (θ_c q.1 c) else modePhaseG σ (θ_c q.1 c)))) := by
  intro S δ θ_c bw
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hcol_V_bd : |frobInner (T b) (physModeGColor M T A₁ A₂ (a, (false, q)))| ≤ 2 := by
    have h4 := frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos (a, (false, q))
    have hT1 : frobNormSq (T b) = 1 := by unfold frobNormSq; simp [horth]
    have hcs : |frobInner (T b) (physModeGColor M T A₁ A₂ (a, (false, q)))| ≤
        Real.sqrt (frobNormSq (physModeGColor M T A₁ A₂ (a, (false, q)))) := by
      set X := T b; set Y := physModeGColor M T A₁ A₂ (a, (false, q))
      have hsq : frobInner X Y ^ 2 ≤ frobNormSq Y := by
        have hnn : 0 ≤ frobNormSq (Y - ((frobInner X Y : ℝ) : ℂ) • X) := frobNormSq_nonneg _
        have hexp_f : frobNormSq (Y - ((frobInner X Y : ℝ) : ℂ) • X) = frobNormSq Y - frobInner X Y ^ 2 := by
          have hsym : frobInner Y X = frobInner X Y := by
            unfold frobInner
            have htr := Matrix.trace_conjTranspose (Yᴴ * X)
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at htr
            simpa [Complex.star_def] using (congrArg Complex.re htr).symm
          have hsm : ∀ (c : ℝ) (P Q : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
              frobInner P (((c : ℝ) : ℂ) • Q) = c * frobInner P Q ∧
              frobInner (((c : ℝ) : ℂ) • P) Q = c * frobInner P Q := fun c P Q => by
            unfold frobInner; constructor
            · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
            · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.star_def,
                Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
          unfold frobNormSq; unfold frobInner
          rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
            Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
          change frobInner Y Y - frobInner Y (((frobInner X Y : ℝ) : ℂ) • X) -
            (frobInner (((frobInner X Y : ℝ) : ℂ) • X) Y -
             frobInner (((frobInner X Y : ℝ) : ℂ) • X) (((frobInner X Y : ℝ) : ℂ) • X)) = _
          rw [(hsm _ Y X).1, (hsm _ X Y).2, (hsm _ X _).2, (hsm _ X X).1, hsym,
            show frobInner X X = 1 from hT1]
          unfold frobInner; ring
        linarith only [hnn, hexp_f]
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    calc _ ≤ Real.sqrt 4 := hcs.trans (Real.sqrt_le_sqrt h4)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hχ_avg_bd : ∀ c : Fin L × Fin L,
      |if μ = 0 then (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
          (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
       else (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
          (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)| ≤ 1 := fun c => by
    split_ifs
    · have ha := cutoffChiReal_bounds_01_29 m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ))
      have hb := cutoffChiReal_bounds_01_29 m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
      rw [abs_of_nonneg (by linarith)]; linarith
    · have ha := cutoffChiReal_bounds_01_29 m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ)
      have hb := cutoffChiReal_bounds_01_29 m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)
      rw [abs_of_nonneg (by linarith)]; linarith
  have hχ_diff_bd : ∀ c : Fin L × Fin L,
      |if μ = 0 then (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
          (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
       else (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
          (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)| ≤
      64 * Real.pi * (m : ℝ) := fun c => by
    split_ifs
    · have hlip := cutoffChiReal_lipschitz m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
        ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ))
      have hd : |((c.1.1 : ℝ) / (L : ℝ) + δ) - ((c.1.1 : ℝ) / (L : ℝ) - δ)| +
          |(c.2.1 : ℝ) / (L : ℝ) - (c.2.1 : ℝ) / (L : ℝ)| = (S : ℝ)⁻¹ := by
        rw [sub_self, abs_zero, add_zero]
        have h2d : ((c.1.1 : ℝ) / (L : ℝ) + δ) - ((c.1.1 : ℝ) / (L : ℝ) - δ) = (S : ℝ)⁻¹ := by
          dsimp only [δ]; field_simp [hS_pos.ne']; ring
        rw [h2d, abs_of_pos (inv_pos.mpr hS_pos)]
      rw [hd] at hlip
      have hrew : (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
          (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) =
          (S : ℝ) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) -
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))) := by ring
      rw [hrew, abs_mul, abs_of_pos hS_pos]
      calc (S : ℝ) * |_| ≤ (S : ℝ) * (64 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hlip hS_pos.le
        _ = 64 * Real.pi * (m : ℝ) := by field_simp [hS_pos.ne']
    · have hlip := cutoffChiReal_lipschitz m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)
        ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ)
      have hd : |(c.1.1 : ℝ) / (L : ℝ) - (c.1.1 : ℝ) / (L : ℝ)| +
          |((c.2.1 : ℝ) / (L : ℝ) + δ) - ((c.2.1 : ℝ) / (L : ℝ) - δ)| = (S : ℝ)⁻¹ := by
        rw [sub_self, abs_zero, zero_add]
        have h2d : ((c.2.1 : ℝ) / (L : ℝ) + δ) - ((c.2.1 : ℝ) / (L : ℝ) - δ) = (S : ℝ)⁻¹ := by
          dsimp only [δ]; field_simp [hS_pos.ne']; ring
        rw [h2d, abs_of_pos (inv_pos.mpr hS_pos)]
      rw [hd] at hlip
      have hrew : (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
          (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) =
          (S : ℝ) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) -
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) := by ring
      rw [hrew, abs_mul, abs_of_pos hS_pos]
      calc (S : ℝ) * |_| ≤ (S : ℝ) * (64 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hlip hS_pos.le
        _ = 64 * Real.pi * (m : ℝ) := by field_simp [hS_pos.ne']
  have hq_ge' : M_cut ≤ norm2Pi q.1 := by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le q.2).1
  have hqp : 0 < norm2Pi q.1 := lt_of_lt_of_le hM_pos hq_ge'
  have hsinc_le : |2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ)) / norm2Pi q.1| ≤ 1 := by
    rw [abs_div, abs_of_pos hqp, div_le_one hqp, abs_mul, abs_of_pos (by positivity : 0 < 2 * (S : ℝ))]
    calc 2 * (S : ℝ) * |Real.sin _|
        ≤ 2 * (S : ℝ) * |Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ)| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
      _ = 2 * Real.pi * |(if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ))| := by
          rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]; field_simp [hS_pos.ne']
      _ ≤ norm2Pi q.1 := by
          unfold norm2Pi; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs
          · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q.1.2 : ℝ)])
          · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q.1.1 : ℝ)])
  have hmode_eq : ∀ (σ : Bool) (c : Fin L × Fin L),
      discreteRealMode L q.1 σ c = Real.sqrt 2 * modePhaseF σ (θ_c q.1 c) ∧
      discreteRealModeOpp L q.1 σ c = Real.sqrt 2 * modePhaseG σ (θ_c q.1 c) := fun σ c => by
    unfold discreteRealMode discreteRealModeOpp; dsimp only [θ_c]
    have harg : 2 * Real.pi * ((q.1.1 : ℝ) * (c.1 : ℕ) + (q.1.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ) =
        2 * Real.pi * ((q.1.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.1.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) := by
      field_simp [hL_rpos.ne']
    rw [harg]; cases σ <;> simp [modePhaseF, modePhaseG]
  have hrt2 : Real.sqrt 2 ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcos_q : |Real.cos (Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ)) / norm2Pi q.1| *
      (64 * Real.pi * (m : ℝ)) ≤ 16 := by
    rw [abs_div, abs_of_pos hqp]
    have h1 : |Real.cos (Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ))| ≤ 1 := Real.abs_cos_le_one _
    have h2 : 4 * Real.pi * (m : ℝ) ≤ norm2Pi q.1 := hMm.trans hq_ge'
    rw [div_mul_eq_mul_div, div_le_iff₀ hqp]
    calc |Real.cos (Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ))| * (64 * Real.pi * (m : ℝ))
        ≤ 1 * (64 * Real.pi * (m : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 16 * norm2Pi q.1 := by linarith only [h2]
  cases isV
  · simp only [Bool.false_eq_true, ↓reduceIte] at bw ⊢
    let ind : ℝ := if b = a then 1 else 0
    let αq := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ)) / norm2Pi q.1
    let βq := Real.cos (Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ)) / norm2Pi q.1
    refine ⟨-(ind * Real.sqrt 2 * αq) / 2, -(ind * Real.sqrt 2 * αq) / 2,
            ind * Real.sqrt 2 * βq * (S : ℝ), -(ind * Real.sqrt 2 * βq * (S : ℝ)), false, true, ?_, ?_, ?_⟩
    · intro c
      have hind : |ind| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
      have hrew : (if μ = 0 then
          (-(ind * Real.sqrt 2 * αq) / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
          (-(ind * Real.sqrt 2 * αq) / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
        else
          (-(ind * Real.sqrt 2 * αq) / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
          (-(ind * Real.sqrt 2 * αq) / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) =
        -(ind * Real.sqrt 2 * αq) *
          (if μ = 0 then (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
              (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
           else (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
              (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) := by split_ifs <;> ring
      rw [hrew, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have h1 : |ind| * Real.sqrt 2 * |αq| ≤ 2 := by
        calc |ind| * Real.sqrt 2 * |αq| ≤ 1 * 2 * 1 :=
              mul_le_mul (mul_le_mul hind hrt2 (Real.sqrt_nonneg 2) zero_le_one) hsinc_le (abs_nonneg _) (by norm_num)
          _ = 2 := by norm_num
      exact (mul_le_mul h1 (hχ_avg_bd c) (abs_nonneg _) (by norm_num)).trans_eq rfl
    · intro c
      have hind : |ind| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
      have hrew : (if μ = 0 then
          (ind * Real.sqrt 2 * βq * (S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
          (-(ind * Real.sqrt 2 * βq * (S : ℝ))) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
        else
          (ind * Real.sqrt 2 * βq * (S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
          (-(ind * Real.sqrt 2 * βq * (S : ℝ))) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) =
        (ind * Real.sqrt 2 * βq) *
          (if μ = 0 then (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
              (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
           else (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
              (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) := by split_ifs <;> ring
      rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have h1 : |ind| * Real.sqrt 2 ≤ 2 := (mul_le_mul hind hrt2 (Real.sqrt_nonneg 2) zero_le_one).trans_eq (one_mul _)
      calc |ind| * Real.sqrt 2 * |βq| * |_|
          = (|ind| * Real.sqrt 2) * (|βq| * |_|) := by ring
        _ ≤ 2 * (|βq| * (64 * Real.pi * (m : ℝ))) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left (hχ_diff_bd c) (abs_nonneg _)) (by positivity) (by norm_num)
        _ ≤ 2 * 16 := mul_le_mul_of_nonneg_left hcos_q (by norm_num)
        _ = 32 * 1 := by norm_num
    · intro σ c
      rw [physActualU_eq_split M T horth hR hL, (hmode_eq σ c).1, (hmode_eq σ c).2]
      dsimp only [ind, αq, βq, S, δ]
      by_cases hba : b = a
      · simp only [hba, ↓reduceIte, Bool.false_eq_true]; split_ifs <;> ring
      · simp only [hba, ↓reduceIte, Bool.false_eq_true]; split_ifs <;> ring
  · simp only [↓reduceIte] at bw ⊢
    let ccol : ℝ := frobInner (T b) (physModeGColor M T A₁ A₂ (a, (false, q)))
    let αq := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ)) / norm2Pi q.1
    let βq := Real.cos (Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ)) / norm2Pi q.1
    refine ⟨(ccol / norm2Pi q.1) * Real.sqrt 2 * αq / 2, (ccol / norm2Pi q.1) * Real.sqrt 2 * αq / 2,
            (ccol / norm2Pi q.1) * Real.sqrt 2 * βq * (S : ℝ), -((ccol / norm2Pi q.1) * Real.sqrt 2 * βq * (S : ℝ)), true, false, ?_, ?_, ?_⟩
    · intro c
      have hcc : |ccol / norm2Pi q.1| ≤ 2 / norm2Pi q.1 := by
        rw [abs_div, abs_of_pos hqp]; exact div_le_div_of_nonneg_right hcol_V_bd hqp.le
      have hrew : (if μ = 0 then
          ((ccol / norm2Pi q.1) * Real.sqrt 2 * αq / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
          ((ccol / norm2Pi q.1) * Real.sqrt 2 * αq / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
        else
          ((ccol / norm2Pi q.1) * Real.sqrt 2 * αq / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
          ((ccol / norm2Pi q.1) * Real.sqrt 2 * αq / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) =
        ((ccol / norm2Pi q.1) * Real.sqrt 2 * αq) *
          (if μ = 0 then (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
              (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
           else (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
              (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) := by split_ifs <;> ring
      rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have h1 : |ccol / norm2Pi q.1| * Real.sqrt 2 * |αq| ≤ 2 * (2 / norm2Pi q.1) := by
        calc _ ≤ (2 / norm2Pi q.1) * 2 * 1 :=
              mul_le_mul (mul_le_mul hcc hrt2 (Real.sqrt_nonneg 2) (by positivity)) hsinc_le (abs_nonneg _) (by positivity)
          _ = 2 * (2 / norm2Pi q.1) := by ring
      exact (mul_le_mul h1 (hχ_avg_bd c) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    · intro c
      have hcc : |ccol / norm2Pi q.1| ≤ 2 / norm2Pi q.1 := by
        rw [abs_div, abs_of_pos hqp]; exact div_le_div_of_nonneg_right hcol_V_bd hqp.le
      have hrew : (if μ = 0 then
          ((ccol / norm2Pi q.1) * Real.sqrt 2 * βq * (S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
          (-((ccol / norm2Pi q.1) * Real.sqrt 2 * βq * (S : ℝ))) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
        else
          ((ccol / norm2Pi q.1) * Real.sqrt 2 * βq * (S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
          (-((ccol / norm2Pi q.1) * Real.sqrt 2 * βq * (S : ℝ))) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) =
        ((ccol / norm2Pi q.1) * Real.sqrt 2 * βq) *
          (if μ = 0 then (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
              (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
           else (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
              (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) := by split_ifs <;> ring
      rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have h1 : |ccol / norm2Pi q.1| * Real.sqrt 2 ≤ 2 * (2 / norm2Pi q.1) :=
        (mul_le_mul hcc hrt2 (Real.sqrt_nonneg 2) (by positivity)).trans_eq (mul_comm _ _)
      calc _ = (|ccol / norm2Pi q.1| * Real.sqrt 2) * (|βq| * |_|) := by ring
        _ ≤ (2 * (2 / norm2Pi q.1)) * (|βq| * (64 * Real.pi * (m : ℝ))) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left (hχ_diff_bd c) (abs_nonneg _)) (by positivity) (by positivity)
        _ ≤ (2 * (2 / norm2Pi q.1)) * 16 := mul_le_mul_of_nonneg_left hcos_q (by positivity)
        _ = 32 * (2 / norm2Pi q.1) := by ring
    · intro σ c
      rw [physActualV_eq_split M T A₁ A₂ hR hL, (hmode_eq σ c).1, (hmode_eq σ c).2]
      have hcol_eq : physModeGColor M T A₁ A₂ (a, (σ, q)) = physModeGColor M T A₁ A₂ (a, (false, q)) := rfl
      rw [hcol_eq]; dsimp only [ccol, αq, βq, S, δ]
      simp only [↓reduceIte, Bool.false_eq_true]
      split_ifs <;> field_simp [hqp.ne'] <;> ring

/-- **PAIRED-PHASE CONTACT × CURRENT BOUND FOR ALL FOUR BLOCKS (`v1.tex:686–700`):**
for ANY fixed `(a₁, a₂, k, l)` and ANY choice `(isV_1, isV_2, isG_u, isG_v)` (covering `UU·gg`,
`VV·ff`, `VU·fg`, `UV·gf` simultaneously!), summing over `(σ₁, σ₂) ∈ Bool × Bool` BEFORE applying
`abs_ringExpect_ringFieldCurrent_le_of_liu_5_1` gives
`|∑ σ₁ σ₂, ⟨W₁(σ₁), W₂(σ₂)⟩ * ringExpect M C (ringFieldCurrent M C (B_{u(σ₁)} (d_S v(σ₂))))| ≤
  C * C_1 * (1 + β d) * log(2 + S) * (1 + π m) * (B_W1 * B_W2) * (C_u * C_v) / p_k`! -/
public theorem paired_contact_ringFieldCurrent_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_1 : ℝ, 0 < C_1 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R L m : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ a, (T a)ᴴ = -T a) →
        (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) →
        (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) →
        (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) →
      ∀ (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        A₁ ∈ Submodule.span ℝ (Set.range T) →
        A₂ ∈ Submodule.span ℝ (Set.range T) →
        frobNormSq A₁ + frobNormSq A₂ = 1 →
      ∀ {M_cut K_cut : ℝ}, 0 < M_cut → 0 ≤ K_cut →
        4 * Real.pi * (m : ℝ) ≤ M_cut →
        K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ) →
      ∀ (a₁ a₂ : Fin M.dim) (k l : {k // k ∈ halfAnnulusInt M_cut K_cut})
        (isV₁ isV₂ isG_u isG_v : Bool)
        (col_u col_v : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hcol_u : col_u ∈ Submodule.span ℝ (Set.range T))
        (_hcol_v : col_v ∈ Submodule.span ℝ (Set.range T))
        {C_u C_v : ℝ}, 0 ≤ C_u → 0 ≤ C_v →
        frobNormSq col_u ≤ C_u ^ 2 → frobNormSq col_v ≤ C_v ^ 2 →
        let S : ℕ := R * L
        let W₁ : Bool → CellNoiseIdx M L → ℝ := fun σ idx =>
          if isV₁ then physActualV M T A₁ A₂ R L m (a₁, (σ, k)) idx
          else physActualU M T R L m (a₁, (σ, k)) idx
        let W₂ : Bool → CellNoiseIdx M L → ℝ := fun σ idx =>
          if isV₂ then physActualV M T A₁ A₂ R L m (a₂, (σ, l)) idx
          else physActualU M T R L m (a₂, (σ, l)) idx
        let u : Bool → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun σ p =>
          ((normPhysModeScalar m isG_u (a₁, (σ, k)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_u
        let v : Bool → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun σ p =>
          ((normPhysModeScalar m isG_v (a₂, (σ, l)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_v
        let bw₁ : ℝ := if isV₁ then 2 / norm2Pi k.1 else 1
        let bw₂ : ℝ := if isV₂ then 2 / norm2Pi l.1 else 1
        |∑ σ₁ : Bool, ∑ σ₂ : Bool,
          (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
            ringExpect M C (ringFieldCurrent M C
              (endpointAvgBracketField (u σ₁) (discreteGradField S (v σ₂)).1 (discreteGradField S (v σ₂)).2).1
              (endpointAvgBracketField (u σ₁) (discreteGradField S (v σ₂)).1 (discreteGradField S (v σ₂)).2).2)| ≤
          60000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
            (1 + Real.pi * (m : ℝ)) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1 := by
  obtain ⟨C_1, hC1_pos, hcur1⟩ := abs_ringExpect_ringFieldCurrent_le_of_liu_5_1 M hM hLiu
  refine ⟨C_1, hC1_pos, fun β hβ R L m hR hL C T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ hunit
      M_cut K_cut hM_pos hK hMm halias a₁ a₂ k l isV₁ isV₂ isG_u isG_v col_u col_v
      hcol_u hcol_v C_u C_v hCu hCv hCu_bd hCv_bd => ?_⟩
  intro S W₁ W₂ u v bw₁ bw₂
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hp_ge : M_cut ≤ norm2Pi k.1 := by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le k.2).1
  have hq_ge : M_cut ≤ norm2Pi l.1 := by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le l.2).1
  have hp_pos : 0 < norm2Pi k.1 := lt_of_lt_of_le hM_pos hp_ge
  have hq_pos : 0 < norm2Pi l.1 := lt_of_lt_of_le hM_pos hq_ge
  -- Pull `(σ₁, σ₂)` sum inside `ringExpect` & `ringFieldCurrent`!
  let X := matAd col_v col_u
  have hX_span : X ∈ Submodule.span ℝ (Set.range T) := matAd_mem_span_of_closed T hclosed hcol_v hcol_u
  have hX_norm : Real.sqrt (frobNormSq X) ≤ 2 * (C_u * C_v) := by
    have h1 := sqrt_frobNormSq_matAd_le col_v col_u
    have hu_rt : Real.sqrt (frobNormSq col_u) ≤ C_u := (Real.sqrt_le_sqrt hCu_bd).trans_eq (Real.sqrt_sq hCu)
    have hv_rt : Real.sqrt (frobNormSq col_v) ≤ C_v := (Real.sqrt_le_sqrt hCv_bd).trans_eq (Real.sqrt_sq hCv)
    have hmul := mul_le_mul hv_rt hu_rt (Real.sqrt_nonneg _) hCv
    linarith
  -- Express `endpointAvgBracketField (u σ₁) (d_S (v σ₂))` as scalar * `X`!
  let θ_c : ℤ × ℤ → Fin L × Fin L → ℝ := fun q c =>
    2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))
  let θ_x : ℤ × ℤ → LatticeSite → ℝ := fun q p =>
    2 * Real.pi * ((q.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (q.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
  let u_sc : Bool → LatticeSite → ℝ := fun σ p =>
    Real.sqrt 2 * (norm2Pi k.1)⁻¹ * cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) *
      (if isG_u then modePhaseG σ (θ_x k.1 p) else modePhaseF σ (θ_x k.1 p))
  let v_sc : Bool → LatticeSite → ℝ := fun σ p =>
    Real.sqrt 2 * (norm2Pi l.1)⁻¹ * cutoffChiReal m ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) *
      (if isG_v then modePhaseG σ (θ_x l.1 p) else modePhaseF σ (θ_x l.1 p))
  let Bsc : Fin 2 → Bool → Bool → LatticeSite → ℝ := fun ν σ₁ σ₂ p =>
    let step : LatticeSite := if ν = 0 then (p.1 + 1, p.2) else (p.1, p.2 + 1)
    ((u_sc σ₁ step + u_sc σ₁ p) / 2) * ((S : ℝ) * (v_sc σ₂ step - v_sc σ₂ p))
  have hB_eq : ∀ (σ₁ σ₂ : Bool) (p : LatticeSite),
      (endpointAvgBracketField (u σ₁) (discreteGradField S (v σ₂)).1 (discreteGradField S (v σ₂)).2).1 p =
        ((Bsc 0 σ₁ σ₂ p : ℝ) : ℂ) • X ∧
      (endpointAvgBracketField (u σ₁) (discreteGradField S (v σ₂)).1 (discreteGradField S (v σ₂)).2).2 p =
        ((Bsc 1 σ₁ σ₂ p : ℝ) : ℂ) • X := fun σ₁ σ₂ p => by
    have hmatAd_smul : ∀ (r₁ r₂ : ℝ),
        matAd (((r₁ : ℝ) : ℂ) • col_v) (((r₂ : ℝ) : ℂ) • col_u) = (((r₁ * r₂ : ℝ) : ℂ)) • X := fun r₁ r₂ => by
      dsimp only [X]; unfold matAd
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul, mul_comm (r₂ : ℂ) (r₁ : ℂ), ← smul_sub, ← Complex.ofReal_mul]
    have husc : ∀ q, u σ₁ q = ((u_sc σ₁ q : ℝ) : ℂ) • col_u := fun q => by
      dsimp only [u, u_sc, θ_x]; unfold normPhysModeScalar; rfl
    have hvsc : ∀ q, v σ₂ q = ((v_sc σ₂ q : ℝ) : ℂ) • col_v := fun q => by
      dsimp only [v, v_sc, θ_x]; unfold normPhysModeScalar; rfl
    unfold endpointAvgBracketField discreteGradField; dsimp only [Bsc]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    constructor
    · rw [husc, husc, hvsc, hvsc, ← add_smul, ← sub_smul, smul_smul, smul_smul,
        ← Complex.ofReal_add, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, hmatAd_smul]
      congr 2; ring
    · rw [husc, husc, hvsc, hvsc, ← add_smul, ← sub_smul, smul_smul, smul_smul,
        ← Complex.ofReal_add, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, hmatAd_smul]
      congr 2; ring
  let g_tot : Fin 2 → LatticeSite → ℝ := fun ν p =>
    ∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) * Bsc ν σ₁ σ₂ p
  have hsum_eq :
      (∑ σ₁ : Bool, ∑ σ₂ : Bool,
        (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
          ringExpect M C (ringFieldCurrent M C
            (endpointAvgBracketField (u σ₁) (discreteGradField S (v σ₂)).1 (discreteGradField S (v σ₂)).2).1
            (endpointAvgBracketField (u σ₁) (discreteGradField S (v σ₂)).1 (discreteGradField S (v σ₂)).2).2)) =
      ringExpect M C (ringFieldCurrent M C (fun p => ((g_tot 0 p : ℝ) : ℂ) • X) (fun p => ((g_tot 1 p : ℝ) : ℂ) • X)) := by
    rw [← Fintype.sum_prod_type', ringExpect_ringFieldCurrent_linear_sum]
    congr 1; congr 1
    · funext p; dsimp only [g_tot]; rw [← Fintype.sum_prod_type', Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun s _ => by rw [(hB_eq s.1 s.2 p).1, smul_smul, ← Complex.ofReal_mul]
    · funext p; dsimp only [g_tot]; rw [← Fintype.sum_prod_type', Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun s _ => by rw [(hB_eq s.1 s.2 p).2, smul_smul, ← Complex.ofReal_mul]
  rw [hsum_eq]
  have hlie : ∀ ν p, IsInLieAlg M (((g_tot ν p : ℝ) : ℂ) • X) := fun ν p =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ hX_span)
  refine (hcur1 β hβ R L hR hL C _ _ (hlie 0) (hlie 1)).trans ?_
  -- Bound `g_tot ν` using `physActualU_eq_split` / `physActualV_eq_split` + `paired_weighted_bracket_C1_le_29`!
  let δ : ℝ := (2 * (S : ℝ))⁻¹
  have hχ_avg_bd : ∀ (μ : Fin 2) (c : Fin L × Fin L),
      |(if μ = 0 then (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
            (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
        else (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
            (1 / 2) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ))| ≤ 1 := fun μ c => by
    split_ifs
    · have h1 := cutoffChiReal_bounds_01_29 m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ))
      have h2 := cutoffChiReal_bounds_01_29 m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h1 := cutoffChiReal_bounds_01_29 m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ)
      have h2 := cutoffChiReal_bounds_01_29 m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)
      rw [abs_of_nonneg (by linarith)]; linarith
  have hχ_diff_bd : ∀ (μ : Fin 2) (c : Fin L × Fin L),
      |(if μ = 0 then (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
            (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
        else (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
            (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ))| ≤
      64 * Real.pi * (m : ℝ) := fun μ c => by
    split_ifs
    · have hrew : (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) +
          (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ)) =
          (S : ℝ) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ)) -
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))) := by ring
      rw [hrew, abs_mul, abs_of_pos hS_pos]
      have hl := cutoffChiReal_lipschitz m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
        ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ))
      have h2d : ((c.1.1 : ℝ) / (L : ℝ) + δ) - ((c.1.1 : ℝ) / (L : ℝ) - δ) = (S : ℝ)⁻¹ := by
        dsimp only [δ]
        rw [show ((c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) - ((c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) =
          2 * (2 * (S : ℝ))⁻¹ by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
      have hd : |((c.1.1 : ℝ) / (L : ℝ) + δ) - ((c.1.1 : ℝ) / (L : ℝ) - δ)| +
          |(c.2.1 : ℝ) / (L : ℝ) - (c.2.1 : ℝ) / (L : ℝ)| = (S : ℝ)⁻¹ := by
        rw [sub_self, abs_zero, add_zero, h2d, abs_of_pos (inv_pos.mpr hS_pos)]
      rw [hd] at hl
      exact (mul_le_mul_of_nonneg_left hl hS_pos.le).trans_eq (by
        rw [← mul_assoc, mul_comm (S : ℝ), mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one])
    · have hrew : (S : ℝ) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) +
          (-(S : ℝ)) * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ) =
          (S : ℝ) * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ) -
            cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)) := by ring
      rw [hrew, abs_mul, abs_of_pos hS_pos]
      have hl := cutoffChiReal_lipschitz m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)
        ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ)
      have h2d : ((c.2.1 : ℝ) / (L : ℝ) + δ) - ((c.2.1 : ℝ) / (L : ℝ) - δ) = (S : ℝ)⁻¹ := by
        dsimp only [δ]
        rw [show ((c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) - ((c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) =
          2 * (2 * (S : ℝ))⁻¹ by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
      have hd : |(c.1.1 : ℝ) / (L : ℝ) - (c.1.1 : ℝ) / (L : ℝ)| +
          |((c.2.1 : ℝ) / (L : ℝ) + δ) - ((c.2.1 : ℝ) / (L : ℝ) - δ)| = (S : ℝ)⁻¹ := by
        rw [sub_self, abs_zero, zero_add, h2d, abs_of_pos (inv_pos.mpr hS_pos)]
      rw [hd] at hl
      exact (mul_le_mul_of_nonneg_left hl hS_pos.le).trans_eq (by
        rw [← mul_assoc, mul_comm (S : ℝ), mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one])
  -- Uniform single-channel `(μ, b)` split for `W₁` and `W₂`:
  -- `W_r(σ, (c, (μ, b))) = L⁻¹ * (w_r0(μ,b,c) * φ_r0(σ, θ_c) + w_r1(μ,b,c) * φ_r1(σ, θ_c))`
  -- with `|w_r0| ≤ √2 * bw_r`, `|w_r1| ≤ 16 * √2 * bw_r`!
  have hcol_V_bd : ∀ (a : Fin M.dim) (q : {k // k ∈ halfAnnulusInt M_cut K_cut}) (b : Fin M.dim),
      |frobInner (T b) (physModeGColor M T A₁ A₂ (a, (false, q)))| ≤ 2 := fun a q b => by
    have hcs := abs_frobInner_le_sqrt_mul (T b) (physModeGColor M T A₁ A₂ (a, (false, q)))
    have hT1 : frobNormSq (T b) = 1 := by unfold frobNormSq; simp [horth]
    have h4 := frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos (a, (false, q))
    rw [hT1, Real.sqrt_one, one_mul] at hcs
    exact hcs.trans ((Real.sqrt_le_sqrt h4).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]))
  have hsinc_le : ∀ (q : {k // k ∈ halfAnnulusInt M_cut K_cut}) (μ : Fin 2),
      |2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ)) / norm2Pi q.1| ≤ 1 := fun q μ => by
    have hqp : 0 < norm2Pi q.1 := lt_of_lt_of_le hM_pos (by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le q.2).1)
    rw [abs_div, abs_of_pos hqp, div_le_one hqp, abs_mul, abs_of_pos (by positivity : 0 < 2 * (S : ℝ))]
    calc 2 * (S : ℝ) * |Real.sin _| ≤ 2 * (S : ℝ) * |Real.pi * (if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ)) / (S : ℝ)| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
      _ = 2 * Real.pi * |(if μ = 0 then (q.1.1 : ℝ) else (q.1.2 : ℝ))| := by
          rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos]; field_simp [hS_pos.ne']
      _ ≤ norm2Pi q.1 := by
          unfold norm2Pi; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs
          · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q.1.2 : ℝ)])
          · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q.1.1 : ℝ)])
  have hmode_eq : ∀ (q : ℤ × ℤ) (σ : Bool) (c : Fin L × Fin L),
      discreteRealMode L q σ c = Real.sqrt 2 * modePhaseF σ (θ_c q c) ∧
      discreteRealModeOpp L q σ c = Real.sqrt 2 * modePhaseG σ (θ_c q c) := fun q σ c => by
    unfold discreteRealMode discreteRealModeOpp; dsimp only [θ_c]
    have harg : 2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ) =
        2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) := by
      field_simp [hL_rpos.ne']
    rw [harg]; cases σ <;> simp [modePhaseF, modePhaseG]
  have hchan_split := fun isV a q μ b =>
    physActual_chan_split_29 M T horth A₁ A₂ hunit (m := m) (M_cut := M_cut) (K_cut := K_cut) hR hL hM_pos hMm isV a q μ b
  -- Now bound `g_tot ν` pointwise and its `S`-differences by summing over `(μ, b)` (`2 * M.dim` channels, 4 sub-terms each)!
  have hgtot_bd : ∀ ν : Fin 2,
      (∀ p, |g_tot ν p| ≤ 157216 * (M.dim : ℝ) * (bw₁ * bw₂) / norm2Pi k.1) ∧
      (∀ p, (S : ℝ) * |g_tot ν (p.1 + 1, p.2) - g_tot ν p| ≤
              6936000 * (M.dim : ℝ) * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1 ∧
            (S : ℝ) * |g_tot ν (p.1, p.2 + 1) - g_tot ν p| ≤
              6936000 * (M.dim : ℝ) * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1) := by
    intro ν
    have hbw1 : 0 ≤ bw₁ := by dsimp only [bw₁]; split_ifs <;> positivity
    have hbw2 : 0 ≤ bw₂ := by dsimp only [bw₂]; split_ifs <;> positivity
    let chanG : Fin 2 × Fin M.dim → LatticeSite → ℝ := fun mb p =>
      ∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ c : Fin L × Fin L, W₁ σ₁ (c, mb) * W₂ σ₂ (c, mb)) * Bsc ν σ₁ σ₂ p
    have hgtot_sum : ∀ p, g_tot ν p = ∑ mb : Fin 2 × Fin M.dim, chanG mb p := fun p => by
      dsimp only [g_tot, chanG]
      have h1 : ∀ σ₁ σ₂, (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) * Bsc ν σ₁ σ₂ p =
          ∑ mb : Fin 2 × Fin M.dim, (∑ c : Fin L × Fin L, W₁ σ₁ (c, mb) * W₂ σ₂ (c, mb)) * Bsc ν σ₁ σ₂ p := fun σ₁ σ₂ => by
        unfold CellNoiseIdx; rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
      simp_rw [h1]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext mb; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun mb _ => Finset.sum_comm
    have hchan_bd : ∀ mb : Fin 2 × Fin M.dim,
        (∀ p, |chanG mb p| ≤ 78608 * (bw₁ * bw₂) / norm2Pi k.1) ∧
        (∀ p, (S : ℝ) * |chanG mb (p.1 + 1, p.2) - chanG mb p| ≤
                3468000 * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1 ∧
              (S : ℝ) * |chanG mb (p.1, p.2 + 1) - chanG mb p| ≤
                3468000 * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1) := by
      intro ⟨μ, b⟩
      obtain ⟨aA1, bA1, aB1, bB1, phA1, phB1, hwA1, hwB1, hW1_eq⟩ := hchan_split isV₁ a₁ k μ b
      obtain ⟨aA2, bA2, aB2, bB2, phA2, phB2, hwA2, hwB2, hW2_eq⟩ := hchan_split isV₂ a₂ l μ b
      let wA1 : Fin L × Fin L → ℝ := fun c =>
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        if μ = 0 then aA1 * cutoffChiReal m (z₁ + δ) z₂ + bA1 * cutoffChiReal m (z₁ - δ) z₂
        else aA1 * cutoffChiReal m z₁ (z₂ + δ) + bA1 * cutoffChiReal m z₁ (z₂ - δ)
      let wB1 : Fin L × Fin L → ℝ := fun c =>
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        if μ = 0 then aB1 * cutoffChiReal m (z₁ + δ) z₂ + bB1 * cutoffChiReal m (z₁ - δ) z₂
        else aB1 * cutoffChiReal m z₁ (z₂ + δ) + bB1 * cutoffChiReal m z₁ (z₂ - δ)
      let wA2 : Fin L × Fin L → ℝ := fun c =>
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        if μ = 0 then aA2 * cutoffChiReal m (z₁ + δ) z₂ + bA2 * cutoffChiReal m (z₁ - δ) z₂
        else aA2 * cutoffChiReal m z₁ (z₂ + δ) + bA2 * cutoffChiReal m z₁ (z₂ - δ)
      let wB2 : Fin L × Fin L → ℝ := fun c =>
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        if μ = 0 then aB2 * cutoffChiReal m (z₁ + δ) z₂ + bB2 * cutoffChiReal m (z₁ - δ) z₂
        else aB2 * cutoffChiReal m z₁ (z₂ + δ) + bB2 * cutoffChiReal m z₁ (z₂ - δ)
      have hvAA := shifted_chi_lincomb_vanish_29 (m := m) hL_pos μ δ aA1 bA1 aA2 bA2
      have hvAB := shifted_chi_lincomb_vanish_29 (m := m) hL_pos μ δ aA1 bA1 aB2 bB2
      have hvBA := shifted_chi_lincomb_vanish_29 (m := m) hL_pos μ δ aB1 bB1 aA2 bA2
      have hvBB := shifted_chi_lincomb_vanish_29 (m := m) hL_pos μ δ aB1 bB1 aB2 bB2
      have hAA := paired_weighted_bracket_C1_le_29 (m := m) hR hL hM_pos hK hMm halias k l wA1 wA2
        (by positivity) (by positivity) hwA1 hwA2 hvAA phA1 phA2 isG_u isG_v ν
      have hAB := paired_weighted_bracket_C1_le_29 (m := m) hR hL hM_pos hK hMm halias k l wA1 wB2
        (by positivity) (by positivity) hwA1 hwB2 hvAB phA1 phB2 isG_u isG_v ν
      have hBA := paired_weighted_bracket_C1_le_29 (m := m) hR hL hM_pos hK hMm halias k l wB1 wA2
        (by positivity) (by positivity) hwB1 hwA2 hvBA phB1 phA2 isG_u isG_v ν
      have hBB := paired_weighted_bracket_C1_le_29 (m := m) hR hL hM_pos hK hMm halias k l wB1 wB2
        (by positivity) (by positivity) hwB1 hwB2 hvBB phB1 phB2 isG_u isG_v ν
      let piece : (Fin L × Fin L → ℝ) → (Fin L × Fin L → ℝ) → Bool → Bool → LatticeSite → ℝ := fun u1 u2 b1 b2 p =>
        ∑ σ₁ : Bool, ∑ σ₂ : Bool,
          (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, u1 c * u2 c *
            (if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
            (if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c))) * Bsc ν σ₁ σ₂ p
      have hchan_eq : ∀ p, chanG (μ, b) p =
          piece wA1 wA2 phA1 phA2 p + piece wA1 wB2 phA1 phB2 p +
          piece wB1 wA2 phB1 phA2 p + piece wB1 wB2 phB1 phB2 p := fun p => by
        dsimp only [chanG, piece]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
        rw [← add_mul, ← add_mul, ← add_mul]; congr 1
        have hc : ∀ c : Fin L × Fin L, W₁ σ₁ (c, (μ, b)) * W₂ σ₂ (c, (μ, b)) =
            ((L : ℝ) ^ 2)⁻¹ *
              (wA1 c * wA2 c * (if phA1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
                (if phA2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c)) +
               wA1 c * wB2 c * (if phA1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
                (if phB2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c)) +
               wB1 c * wA2 c * (if phB1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
                (if phA2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c)) +
               wB1 c * wB2 c * (if phB1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
                (if phB2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c))) := fun c => by
          dsimp only [W₁, W₂]; rw [hW1_eq σ₁ c, hW2_eq σ₂ c, ← inv_pow]; ring
        simp_rw [hc, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      have h4_tri : ∀ x1 x2 x3 x4 : ℝ, |x1 + x2 + x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| := fun x1 x2 x3 x4 => by
        linarith [abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
      refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
      · rw [hchan_eq p]
        have h1 := hAA.1 p; have h2 := hAB.1 p; have h3 := hBA.1 p; have h4 := hBB.1 p
        have htri := h4_tri (piece wA1 wA2 phA1 phA2 p) (piece wA1 wB2 phA1 phB2 p)
          (piece wB1 wA2 phB1 phA2 p) (piece wB1 wB2 phB1 phB2 p)
        have hr : 68 * (2 * bw₁) * (2 * bw₂) / norm2Pi k.1 + 68 * (2 * bw₁) * (32 * bw₂) / norm2Pi k.1 +
            68 * (32 * bw₁) * (2 * bw₂) / norm2Pi k.1 + 68 * (32 * bw₁) * (32 * bw₂) / norm2Pi k.1 =
            78608 * (bw₁ * bw₂) / norm2Pi k.1 := by ring
        linarith only [htri, h1, h2, h3, h4, hr]
      · rw [hchan_eq (p.1 + 1, p.2), hchan_eq p]
        have hrew : ∀ a1 a2 a3 a4 b1' b2' b3' b4' : ℝ,
            (a1 + a2 + a3 + a4) - (b1' + b2' + b3' + b4') = (a1 - b1') + (a2 - b2') + (a3 - b3') + (a4 - b4') := by intros; ring
        rw [hrew]
        have htri := mul_le_mul_of_nonneg_left (h4_tri
          (piece wA1 wA2 phA1 phA2 (p.1 + 1, p.2) - piece wA1 wA2 phA1 phA2 p)
          (piece wA1 wB2 phA1 phB2 (p.1 + 1, p.2) - piece wA1 wB2 phA1 phB2 p)
          (piece wB1 wA2 phB1 phA2 (p.1 + 1, p.2) - piece wB1 wA2 phB1 phA2 p)
          (piece wB1 wB2 phB1 phB2 (p.1 + 1, p.2) - piece wB1 wB2 phB1 phB2 p)) hS_pos.le
        have h1 := (hAA.2 p).1; have h2 := (hAB.2 p).1; have h3 := (hBA.2 p).1; have h4 := (hBB.2 p).1
        have hr : 3000 * Real.pi * (m : ℝ) * (2 * bw₁ * (2 * bw₂)) / norm2Pi k.1 +
            3000 * Real.pi * (m : ℝ) * (2 * bw₁ * (32 * bw₂)) / norm2Pi k.1 +
            3000 * Real.pi * (m : ℝ) * (32 * bw₁ * (2 * bw₂)) / norm2Pi k.1 +
            3000 * Real.pi * (m : ℝ) * (32 * bw₁ * (32 * bw₂)) / norm2Pi k.1 =
            3468000 * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1 := by ring
        linarith only [htri, h1, h2, h3, h4, hr]
      · rw [hchan_eq (p.1, p.2 + 1), hchan_eq p]
        have hrew : ∀ a1 a2 a3 a4 b1' b2' b3' b4' : ℝ,
            (a1 + a2 + a3 + a4) - (b1' + b2' + b3' + b4') = (a1 - b1') + (a2 - b2') + (a3 - b3') + (a4 - b4') := by intros; ring
        rw [hrew]
        have htri := mul_le_mul_of_nonneg_left (h4_tri
          (piece wA1 wA2 phA1 phA2 (p.1, p.2 + 1) - piece wA1 wA2 phA1 phA2 p)
          (piece wA1 wB2 phA1 phB2 (p.1, p.2 + 1) - piece wA1 wB2 phA1 phB2 p)
          (piece wB1 wA2 phB1 phA2 (p.1, p.2 + 1) - piece wB1 wA2 phB1 phA2 p)
          (piece wB1 wB2 phB1 phB2 (p.1, p.2 + 1) - piece wB1 wB2 phB1 phB2 p)) hS_pos.le
        have h1 := (hAA.2 p).2; have h2 := (hAB.2 p).2; have h3 := (hBA.2 p).2; have h4 := (hBB.2 p).2
        have hr : 3000 * Real.pi * (m : ℝ) * (2 * bw₁ * (2 * bw₂)) / norm2Pi k.1 +
            3000 * Real.pi * (m : ℝ) * (2 * bw₁ * (32 * bw₂)) / norm2Pi k.1 +
            3000 * Real.pi * (m : ℝ) * (32 * bw₁ * (2 * bw₂)) / norm2Pi k.1 +
            3000 * Real.pi * (m : ℝ) * (32 * bw₁ * (32 * bw₂)) / norm2Pi k.1 =
            3468000 * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1 := by ring
        linarith only [htri, h1, h2, h3, h4, hr]
    refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
    · rw [hgtot_sum p]
      calc |∑ mb, chanG mb p| ≤ ∑ mb : Fin 2 × Fin M.dim, (78608 * (bw₁ * bw₂) / norm2Pi k.1) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun mb _ => (hchan_bd mb).1 p)
        _ = 157216 * (M.dim : ℝ) * (bw₁ * bw₂) / norm2Pi k.1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    · rw [hgtot_sum (p.1 + 1, p.2), hgtot_sum p, ← Finset.sum_sub_distrib]
      calc (S : ℝ) * |∑ mb, _| ≤ ∑ mb : Fin 2 × Fin M.dim, (S : ℝ) * |chanG mb (p.1 + 1, p.2) - chanG mb p| := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hS_pos.le
        _ ≤ ∑ _mb : Fin 2 × Fin M.dim, (3468000 * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1) :=
            Finset.sum_le_sum fun mb _ => (hchan_bd mb).2 p |>.1
        _ = 6936000 * (M.dim : ℝ) * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    · rw [hgtot_sum (p.1, p.2 + 1), hgtot_sum p, ← Finset.sum_sub_distrib]
      calc (S : ℝ) * |∑ mb, _| ≤ ∑ mb : Fin 2 × Fin M.dim, (S : ℝ) * |chanG mb (p.1, p.2 + 1) - chanG mb p| := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hS_pos.le
        _ ≤ ∑ _mb : Fin 2 × Fin M.dim, (3468000 * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1) :=
            Finset.sum_le_sum fun mb _ => (hchan_bd mb).2 p |>.2
        _ = 6936000 * (M.dim : ℝ) * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
  have hbw1 : 0 ≤ bw₁ := by dsimp only [bw₁]; split_ifs <;> positivity
  have hbw2 : 0 ≤ bw₂ := by dsimp only [bw₂]; split_ifs <;> positivity
  have hC1_bd := staggeredCellC1Norm_scalar_mat_le S (g_tot 0) (g_tot 1) X
    (by positivity) (by positivity) (fun p => ⟨(hgtot_bd 0).1 p, (hgtot_bd 1).1 p⟩)
    (fun p => ⟨((hgtot_bd 0).2 p).1, ((hgtot_bd 0).2 p).2, ((hgtot_bd 1).2 p).1, ((hgtot_bd 1).2 p).2⟩)
  have hlog_nn : 0 ≤ Real.log (2 + (S : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS; linarith)
  have hpref_nn : 0 ≤ C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) := by positivity
  have hfinal_C1 : staggeredCellC1Norm S (fun p => ((g_tot 0 p : ℝ) : ℂ) • X) (fun p => ((g_tot 1 p : ℝ) : ℂ) • X) ≤
      60000000 * (M.dim : ℝ) * (1 + Real.pi * (m : ℝ)) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1 := by
    have h1 := hC1_bd.trans (mul_le_mul_of_nonneg_left hX_norm (by positivity))
    have hnn : 0 ≤ (M.dim : ℝ) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1 := by positivity
    have hnn_m : 0 ≤ (M.dim : ℝ) * Real.pi * (m : ℝ) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1 := by positivity
    have hrew : (2 * (157216 * (M.dim : ℝ) * (bw₁ * bw₂) / norm2Pi k.1) +
        4 * (6936000 * (M.dim : ℝ) * Real.pi * (m : ℝ) * (bw₁ * bw₂) / norm2Pi k.1)) * (2 * (C_u * C_v)) =
        628864 * ((M.dim : ℝ) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1) +
        55488000 * ((M.dim : ℝ) * Real.pi * (m : ℝ) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1) := by ring
    have hrhs : 60000000 * (M.dim : ℝ) * (1 + Real.pi * (m : ℝ)) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1 =
        60000000 * ((M.dim : ℝ) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1) +
        60000000 * ((M.dim : ℝ) * Real.pi * (m : ℝ) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1) := by ring
    linarith [h1, hrew, hrhs, hnn, hnn_m]
  calc C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
        staggeredCellC1Norm S (fun p => ((g_tot 0 p : ℝ) : ℂ) • X) (fun p => ((g_tot 1 p : ℝ) : ℂ) • X)
      ≤ C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
        (60000000 * (M.dim : ℝ) * (1 + Real.pi * (m : ℝ)) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1) :=
        mul_le_mul_of_nonneg_left hfinal_C1 hpref_nn
    _ = _ := by ring

/-! ### 3. Complete Ordered `B_lin` Bound (`B_lin_physical_le`) -/

/-- On-band neighbor count: for fixed `k`, at most `2 * (8 * m + 1) ^ 2` lattice modes `l` in
`halfAnnulusInt M_cut K_cut` satisfy `InCutoffBand m k l`. -/
private lemma card_onBand_neighbors_le_29 {M_cut K_cut : ℝ} (m : ℕ) (k : ℤ × ℤ) :
    (((halfAnnulusInt M_cut K_cut).filter (fun l => InCutoffBand m k l)).card : ℝ) ≤
      2 * (8 * (m : ℝ) + 1) ^ 2 := by
  have hsub : (halfAnnulusInt M_cut K_cut).filter (fun l => InCutoffBand m k l) ⊆
      (cutoffBox4 m).image (fun r => (r.1 - k.1, r.2 - k.2)) ∪
      (cutoffBox4 m).image (fun r => (k.1 - r.1, k.2 - r.2)) := by
    intro l hl
    rcases (Finset.mem_filter.mp hl).2 with hsub | hadd
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k.1 - l.1, k.2 - l.2), hsub, Prod.ext (by dsimp only; ring) (by dsimp only; ring)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(k.1 + l.1, k.2 + l.2), hadd, Prod.ext (by dsimp only; ring) (by dsimp only; ring)⟩)
  have hcard : ((halfAnnulusInt M_cut K_cut).filter (fun l => InCutoffBand m k l)).card ≤
      2 * (cutoffBox4 m).card := by
    calc _ ≤ ((cutoffBox4 m).image (fun r => (r.1 - k.1, r.2 - k.2)) ∪
              (cutoffBox4 m).image (fun r => (k.1 - r.1, k.2 - r.2))).card := Finset.card_le_card hsub
      _ ≤ ((cutoffBox4 m).image (fun r => (r.1 - k.1, r.2 - k.2))).card +
          ((cutoffBox4 m).image (fun r => (k.1 - r.1, k.2 - r.2))).card := Finset.card_union_le _ _
      _ ≤ (cutoffBox4 m).card + (cutoffBox4 m).card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (cutoffBox4 m).card := by ring
  have hbox : (cutoffBox4 m).card = (8 * m + 1) * (8 * m + 1) := by
    unfold cutoffBox4; rw [Finset.card_product, Int.card_Icc]
    have h1 : (4 * (m : ℤ) + 1 - -(4 * (m : ℤ))).toNat = 8 * m + 1 := by omega
    rw [h1]
  rw [hbox] at hcard
  have hr : (((halfAnnulusInt M_cut K_cut).filter (fun l => InCutoffBand m k l)).card : ℝ) ≤
      ((2 * ((8 * m + 1) * (8 * m + 1)) : ℕ) : ℝ) := by exact_mod_cast hcard
  push_cast at hr; linarith [show (2 : ℝ) * ((8 * (m : ℝ) + 1) * (8 * (m : ℝ) + 1)) = 2 * (8 * (m : ℝ) + 1) ^ 2 by ring]

/-- Sum of `(norm2Pi k * norm2Pi l)⁻¹` over all on-band pairs `(k, l)` in `halfAnnulusInt`
is at most `(8 * m + 1) ^ 2 * annulus2PiT M_cut K_cut`. -/
private lemma sum_onBand_inv_prod_le_29 {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (m : ℕ) :
    (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
      ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
        if InCutoffBand m k.1 l.1 then (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0) ≤
      (8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut := by
  have hT_half : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (norm2Pi k.1 ^ 2)⁻¹) =
      annulus2PiT M_cut K_cut / 2 := by
    have heven : ∀ k : ℤ × ℤ, (freq2PiNormSq (-k.1, -k.2))⁻¹ = (freq2PiNormSq k)⁻¹ := fun k => by
      unfold freq2PiNormSq freqNormSq; push_cast; rw [neg_sq, neg_sq]
    have hsum := sum_annulusInt_eq_two_mul_half (M := M_cut) (K := K_cut) (fun k => (freq2PiNormSq k)⁻¹) heven
    have hsq : ∀ k : ℤ × ℤ, norm2Pi k ^ 2 = freq2PiNormSq k := fun k => by
      rw [← freq2PiNorm_eq_norm2Pi]; unfold freq2PiNorm
      exact Real.sq_sqrt (by unfold freq2PiNormSq freqNormSq; positivity)
    simp_rw [hsq]
    rw [Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k => (freq2PiNormSq k)⁻¹)]
    unfold annulus2PiT; linarith
  have hamgm : ∀ k l : {k // k ∈ halfAnnulusInt M_cut K_cut},
      (if InCutoffBand m k.1 l.1 then (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0) ≤
        (1 / 2) * (if InCutoffBand m k.1 l.1 then (norm2Pi k.1 ^ 2)⁻¹ else 0) +
        (1 / 2) * (if InCutoffBand m k.1 l.1 then (norm2Pi l.1 ^ 2)⁻¹ else 0) := fun k l => by
    split_ifs
    · have hp : 0 < norm2Pi k.1 := lt_of_lt_of_le hM_pos (by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le k.2).1)
      have hq : 0 < norm2Pi l.1 := lt_of_lt_of_le hM_pos (by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le l.2).1)
      have hsq : 0 ≤ ((norm2Pi k.1)⁻¹ - (norm2Pi l.1)⁻¹) ^ 2 := sq_nonneg _
      rw [mul_inv, ← inv_pow, ← inv_pow]; nlinarith
    · norm_num
  have hband_sym : ∀ k l : ℤ × ℤ, InCutoffBand m k l ↔ InCutoffBand m l k := fun k l => by
    unfold InCutoffBand cutoffBox4
    simp only [Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rintro (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have h1 : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
        if InCutoffBand m k.1 l.1 then (norm2Pi k.1 ^ 2)⁻¹ else 0) ≤
      (8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut := by
    have hrow : ∀ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        (∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, if InCutoffBand m k.1 l.1 then (norm2Pi k.1 ^ 2)⁻¹ else 0) ≤
        2 * (8 * (m : ℝ) + 1) ^ 2 * (norm2Pi k.1 ^ 2)⁻¹ := fun k => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (((Finset.univ.filter fun l : {k // k ∈ halfAnnulusInt M_cut K_cut} => InCutoffBand m k.1 l.1).card : ℕ) : ℝ) =
          (((halfAnnulusInt M_cut K_cut).filter (fun l => InCutoffBand m k.1 l)).card : ℝ) := by
        congr 1
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
        · intro x _ y _ hxy; exact Subtype.ext hxy
        · intro l hl; exact ⟨⟨l, (Finset.mem_filter.mp hl).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, rfl⟩
      rw [hc]
      exact mul_le_mul_of_nonneg_right (card_onBand_neighbors_le_29 m k.1) (by positivity)
    calc _ ≤ ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, 2 * (8 * (m : ℝ) + 1) ^ 2 * (norm2Pi k.1 ^ 2)⁻¹ :=
          Finset.sum_le_sum fun k _ => hrow k
      _ = 2 * (8 * (m : ℝ) + 1) ^ 2 * ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (norm2Pi k.1 ^ 2)⁻¹ := by
          rw [← Finset.mul_sum]
      _ = (8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut := by rw [hT_half]; ring
  have h2 : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
        if InCutoffBand m k.1 l.1 then (norm2Pi l.1 ^ 2)⁻¹ else 0) =
      ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
        if InCutoffBand m k.1 l.1 then (norm2Pi k.1 ^ 2)⁻¹ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by simp only [hband_sym k.1 l.1]
  calc _ ≤ ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ((1 / 2) * (if InCutoffBand m k.1 l.1 then (norm2Pi k.1 ^ 2)⁻¹ else 0) +
         (1 / 2) * (if InCutoffBand m k.1 l.1 then (norm2Pi l.1 ^ 2)⁻¹ else 0)) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hamgm k l
    _ = (1 / 2) * (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
            if InCutoffBand m k.1 l.1 then (norm2Pi k.1 ^ 2)⁻¹ else 0) +
        (1 / 2) * (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
            if InCutoffBand m k.1 l.1 then (norm2Pi l.1 ^ 2)⁻¹ else 0) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut := by rw [h2]; linarith

private lemma abs_ringExpect_le_of_pointwise_29 (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L) (C : PinnedCellData M β (R * L))
    (f : ({x // x ∈ ringSites R L} → M.G) → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hmeas : AEStronglyMeasurable f (M.productHaar {x // x ∈ ringSites R L}))
    (hpt : ∀ ω, |f ω| ≤ B) :
    |ringExpect M C f| ≤ B := by
  have hZ_pos : 0 < pinnedCellZ M C := pinnedCellZ_pos M C
  have hZ_eq := pinnedCellZ_eq_integral_ringWeight M hR hL C
  have hbmW := ringWeight_bm M C; obtain ⟨CW, hCW⟩ := hbmW.2
  have hI_f : Integrable (fun ω => ringWeight M C ω * f ω) (M.productHaar {x // x ∈ ringSites R L}) :=
    Integrable.of_bound (hbmW.1.mul hmeas) (max 0 CW * B)
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs (f ω)]; exact mul_le_mul (le_trans (hCW ω) (le_max_right _ _)) (hpt ω) (abs_nonneg _) (le_max_left _ _))
  have hI_b : Integrable (fun ω => ringWeight M C ω * B) (M.productHaar {x // x ∈ ringSites R L}) :=
    (Integrable.of_bound hbmW.1 (max 0 CW) (Filter.Eventually.of_forall fun ω => le_trans (hCW ω) (le_max_right _ _))).mul_const B
  unfold ringExpect; rw [abs_mul, abs_inv, abs_of_pos hZ_pos]
  have hint : |∫ ω, ringWeight M C ω * f ω ∂(M.productHaar {x // x ∈ ringSites R L})| ≤ pinnedCellZ M C * B := by
    calc _ ≤ ∫ ω, |ringWeight M C ω * f ω| ∂(M.productHaar {x // x ∈ ringSites R L}) := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => ringWeight M C ω * f ω)
      _ ≤ ∫ ω, ringWeight M C ω * B ∂(M.productHaar {x // x ∈ ringSites R L}) :=
            integral_mono hI_f.abs hI_b fun ω => by
              dsimp only; rw [abs_mul, abs_of_pos (ringWeight_pos M C ω)]
              exact mul_le_mul_of_nonneg_left (hpt ω) (ringWeight_pos M C ω).le
      _ = pinnedCellZ M C * B := by rw [integral_mul_const, ← hZ_eq]
  calc (pinnedCellZ M C)⁻¹ * |_| ≤ (pinnedCellZ M C)⁻¹ * (pinnedCellZ M C * B) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hZ_pos.le)
    _ = B := by field_simp [hZ_pos.ne']

/-- Helper: uniform mean `jointDerivRDet` bound for a single normalized physical pair `(u, v)`. -/
private lemma abs_ringExpect_jointDerivRDet_normPhys_le_29
    (M : PCMGroupRep) {β : ℝ} (hβ : 0 < β) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    {C_2 : ℝ} (_hC2_pos : 0 < C_2)
    (hRdet : ∀ (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
        (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e)) →
        (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e)) →
        (∀ e, IsInLieAlg M (F₁ e)) → (∀ e, IsInLieAlg M (F₂ e)) →
        (∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)) →
        (∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)) →
        (∀ c q, IsInLieAlg M (F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)) →
        (∀ c q, IsInLieAlg M (F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) →
        ∀ ω_ring, |jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ ω_ring| ≤
          (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
            (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (staggeredCellC1Norm R
                  (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
                  (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
               staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
                  (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2))))
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (isG_u isG_v : Bool) (i j : OrderedModeIdx M M_cut K_cut)
    (col_u col_v : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hcol_u : col_u ∈ Submodule.span ℝ (Set.range T))
    (hcol_v : col_v ∈ Submodule.span ℝ (Set.range T))
    {C_u C_v : ℝ} (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v)
    (hCu_bd : frobNormSq col_u ≤ C_u ^ 2) (hCv_bd : frobNormSq col_v ≤ C_v ^ 2) :
    let S : ℕ := R * L
    let uCont : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x y => ((normPhysModeScalar m isG_u i x y : ℝ) : ℂ) • col_u
    let vCont : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x y => ((normPhysModeScalar m isG_v j x y : ℝ) : ℂ) • col_v
    let u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun p => uCont ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ))
    let v : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun p => vCont ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ))
    let du := centeredHalfStepCornerCoords M S L T uCont
    let dv := centeredHalfStepCornerCoords M S L T vCont
    |ringExpect M C (jointDerivRDet M C T u du dv (discreteGradField S v).1 (discreteGradField S v).2)| ≤
      2240000 * (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) * C_u * C_v *
        ((K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)) := by
  intro S uCont vCont u v du dv
  set H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
  set α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hHsc_nn : 0 ≤ H_sc := by positivity
  have hα_nn : 0 ≤ α := by positivity
  have hBnn : 0 ≤ 2240000 * H_sc * C_u * C_v * α := by positivity
  have hpt : ∀ ω_ring, |jointDerivRDet M C T u du dv (discreteGradField S v).1 (discreteGradField S v).2 ω_ring| ≤
      2240000 * H_sc * C_u * C_v * α := fun ω_ring => by
    have hu_b := fun c => single_physMode_C1_and_osc_le M T hskew horth hR hL hM_pos hK hMm hKL1 isG_u i col_u hcol_u hCu hCu_bd c
    have hv_b := fun c => single_physMode_C1_and_osc_le M T hskew horth hR hL hM_pos hK hMm hKL1 isG_v j col_v hcol_v hCv hCv_bd c
    have hspan_u : ∀ x, u x ∈ Submodule.span ℝ (Set.range T) := fun x => Submodule.smul_mem _ _ hcol_u
    have hspan_v : ∀ x, v x ∈ Submodule.span ℝ (Set.range T) := fun x => Submodule.smul_mem _ _ hcol_v
    have hd_span : ∀ (w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ x, w x ∈ Submodule.span ℝ (Set.range T)) →
        ∀ e, (discreteGradField S w).1 e ∈ Submodule.span ℝ (Set.range T) ∧
             (discreteGradField S w).2 e ∈ Submodule.span ℝ (Set.range T) := fun w hw e => by
      unfold discreteGradField
      exact ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (hw _) (hw _)),
             Submodule.smul_mem _ _ (Submodule.sub_mem _ (hw _) (hw _))⟩
    have hlc_span : ∀ (a : Fin 2 × Fin M.dim → ℝ),
        (linCombPair T a).1 ∈ Submodule.span ℝ (Set.range T) ∧
        (linCombPair T a).2 ∈ Submodule.span ℝ (Set.range T) := fun a => by
      unfold linCombPair; dsimp only
      exact ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b)),
             Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))⟩
    have hbd := hRdet u du dv (discreteGradField S v).1 (discreteGradField S v).2
      (fun e => isInLieAlg_of_mem_span_29 M T hskew horth hexp (hd_span _ hspan_u e).1)
      (fun e => isInLieAlg_of_mem_span_29 M T hskew horth hexp (hd_span _ hspan_u e).2)
      (fun e => isInLieAlg_of_mem_span_29 M T hskew horth hexp (hd_span _ hspan_v e).1)
      (fun e => isInLieAlg_of_mem_span_29 M T hskew horth hexp (hd_span _ hspan_v e).2)
      (fun c q => isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.sub_mem _ (hd_span _ hspan_u _).1 (hlc_span _).1))
      (fun c q => isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.sub_mem _ (hd_span _ hspan_u _).2 (hlc_span _).2))
      (fun c q => isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.sub_mem _ (hd_span _ hspan_v _).1 (hlc_span _).1))
      (fun c q => isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.sub_mem _ (hd_span _ hspan_v _).2 (hlc_span _).2))
      ω_ring
    refine hbd.trans ?_
    have hcell_bd : ∀ c : Fin L × Fin L,
        staggeredCellC1Norm R
            (fun q => (discreteGradField S u).1 (subcellShiftSite R c q) - (linCombPair T (du c)).1)
            (fun q => (discreteGradField S u).2 (subcellShiftSite R c q) - (linCombPair T (du c)).2) *
          staggeredCellC1Norm R (fun q => (discreteGradField S v).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField S v).2 (subcellShiftSite R c q)) +
        staggeredCellC1Norm R (fun _ => (linCombPair T (du c)).1) (fun _ => (linCombPair T (du c)).2) *
          staggeredCellC1Norm R
            (fun q => (discreteGradField S v).1 (subcellShiftSite R c q) - (linCombPair T (dv c)).1)
            (fun q => (discreteGradField S v).2 (subcellShiftSite R c q) - (linCombPair T (dv c)).2) ≤
        2240000 * C_u * C_v * α := fun c => by
      have hC1_nn : ∀ (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ), 0 ≤ staggeredCellC1Norm R F₁ F₂ := fun F₁ F₂ => by
        have h0 : ∀ (s : Finset LatticeSite) (f : LatticeSite → ℝ), 0 ≤ finsetSupNonneg s f := fun s f => by
          unfold finsetSupNonneg; split_ifs; exact le_max_left _ _; exact le_rfl
        unfold staggeredCellC1Norm; have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        nlinarith [h0 (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (F₁ p))),
          h0 (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (F₂ p))),
          h0 (validGridNeighbors (cellHorizEdges R) (1, 0)) (fun p => Real.sqrt (frobNormSq (F₁ (p.1 + 1, p.2) - F₁ p))),
          h0 (validGridNeighbors (cellHorizEdges R) (0, 1)) (fun p => Real.sqrt (frobNormSq (F₁ (p.1, p.2 + 1) - F₁ p))),
          h0 (validGridNeighbors (cellVertEdges R) (1, 0)) (fun p => Real.sqrt (frobNormSq (F₂ (p.1 + 1, p.2) - F₂ p))),
          h0 (validGridNeighbors (cellVertEdges R) (0, 1)) (fun p => Real.sqrt (frobNormSq (F₂ (p.1, p.2 + 1) - F₂ p)))]
      have hdu_C1 : staggeredCellC1Norm R (fun _ => (linCombPair T (du c)).1) (fun _ => (linCombPair T (du c)).2) ≤ 700 * C_u := by
        have hle_sum : staggeredCellC1Norm R (fun _ => (linCombPair T (du c)).1) (fun _ => (linCombPair T (du c)).2) ≤
            Real.sqrt (frobNormSq (linCombPair T (du c)).1) + Real.sqrt (frobNormSq (linCombPair T (du c)).2) := by
          unfold staggeredCellC1Norm
          have hsup0 : ∀ (s : Finset LatticeSite) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
              finsetSupNonneg s (fun _ => Real.sqrt (frobNormSq (A - A))) = 0 := fun s A => by
            have hz : Real.sqrt (frobNormSq (A - A)) = 0 := by rw [sub_self]; simp [frobNormSq, frobInner]
            simp_rw [hz]; unfold finsetSupNonneg; split_ifs; rw [Finset.sup'_const, max_self]; rfl
          have hsupc : ∀ (s : Finset LatticeSite) (r : ℝ), 0 ≤ r → finsetSupNonneg s (fun _ => r) ≤ r := fun s r hr => by
            unfold finsetSupNonneg; split_ifs; rw [Finset.sup'_const]; exact max_le hr le_rfl; exact hr
          rw [hsup0, hsup0, hsup0, hsup0]
          linarith [hsupc (cellHorizEdges R) (Real.sqrt (frobNormSq (linCombPair T (du c)).1)) (Real.sqrt_nonneg _),
            hsupc (cellVertEdges R) (Real.sqrt (frobNormSq (linCombPair T (du c)).2)) (Real.sqrt_nonneg _)]
        have hfn_eq : frobNormSq (linCombPair T (du c)).1 + frobNormSq (linCombPair T (du c)).2 =
            dotProduct ((du c) ∘ finProdFinEquiv.symm) ((du c) ∘ finProdFinEquiv.symm) := by
          have hf1 : ∀ a : Fin M.dim → ℝ, frobNormSq (∑ b : Fin M.dim, ((a b : ℝ) : ℂ) • T b) = ∑ b, (a b) ^ 2 := fun a => by
            unfold frobNormSq frobInner
            rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_eq_single b]
            · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
                smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
              have hb := horth b b; unfold frobInner at hb; simp at hb; rw [hb]; ring
            · intro b' _ hb'
              rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
                smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
              have hb := horth b b'; unfold frobInner at hb; simp [Ne.symm hb'] at hb; rw [hb]; ring
            · intro h; exact absurd (Finset.mem_univ b) h
          unfold linCombPair; dsimp only; rw [hf1, hf1]
          unfold dotProduct; rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
          simp only [Function.comp_apply, Equiv.symm_apply_apply, sq]
        have hsq2 : (Real.sqrt (frobNormSq (linCombPair T (du c)).1) + Real.sqrt (frobNormSq (linCombPair T (du c)).2)) ^ 2 ≤ (700 * C_u) ^ 2 := by
          have ha := Real.sq_sqrt (frobNormSq_nonneg (linCombPair T (du c)).1)
          have hb := Real.sq_sqrt (frobNormSq_nonneg (linCombPair T (du c)).2)
          have hab : (Real.sqrt (frobNormSq (linCombPair T (du c)).1) + Real.sqrt (frobNormSq (linCombPair T (du c)).2)) ^ 2 ≤
              2 * (frobNormSq (linCombPair T (du c)).1 + frobNormSq (linCombPair T (du c)).2) := by
            nlinarith [sq_nonneg (Real.sqrt (frobNormSq (linCombPair T (du c)).1) - Real.sqrt (frobNormSq (linCombPair T (du c)).2))]
          rw [hfn_eq] at hab
          nlinarith [(hu_b c).2.2.1, sq_nonneg C_u]
        have hrt := Real.sqrt_le_sqrt hsq2
        rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
        exact hle_sum.trans hrt
      have hm1 := mul_le_mul (hu_b c).2.1 (hv_b c).1 (hC1_nn _ _) (by positivity)
      have hm2 := mul_le_mul hdu_C1 (hv_b c).2.1 (hC1_nn _ _) (by positivity)
      linarith
    calc H_sc * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, _)
        ≤ H_sc * (((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (2240000 * C_u * C_v * α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell_bd c) (by positivity)) hHsc_nn
      _ = 2240000 * H_sc * C_u * C_v * α := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [hL_rpos.ne']
  have hmeas_rd : AEStronglyMeasurable (jointDerivRDet M C T u du dv (discreteGradField S v).1 (discreteGradField S v).2)
      (M.productHaar {x // x ∈ ringSites R L}) := by
    have hu_lie : ∀ x, IsInLieAlg M (u x) := fun x => isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ hcol_u)
    have hu_bdry : ∀ x ∈ cellBoundary S, u x = 0 := fun x hx => by
      dsimp only [u, uCont]; unfold normPhysModeScalar
      rw [cutoffChiReal_eq_zero_of_mem_cellBoundary (Nat.mul_pos hR hL) hx]; simp
    have hsm_diff : RingSmooth M R L (fun ω =>
        ringDeriv M u hu_lie (ringFieldCurrent M C (discreteGradField S v).1 (discreteGradField S v).2) ω -
        ringFieldCurrent M C
          (endpointAvgBracketField u (discreteGradField S v).1 (discreteGradField S v).2).1
          (endpointAvgBracketField u (discreteGradField S v).1 (discreteGradField S v).2).2 ω) :=
      ringSmooth_sub M R L
        (ringSmooth_ringDeriv M u hu_lie (ringSmooth_ringFieldCurrent M C _ _))
        (ringSmooth_ringFieldCurrent M C _ _)
    have hsm_bilin : ∀ c : Fin L × Fin L, RingSmooth M R L (fun ω =>
        dotProduct ((dv c) ∘ finProdFinEquiv.symm)
          ((cellHessianMat M (restrictSubcell C ω c) T).mulVec ((du c) ∘ finProdFinEquiv.symm))) := fun c => by
      have heq : (fun ω => dotProduct ((dv c) ∘ finProdFinEquiv.symm)
            ((cellHessianMat M (restrictSubcell C ω c) T).mulVec ((du c) ∘ finProdFinEquiv.symm))) =
          fun ω => ∑ i : Fin (2 * M.dim), ∑ j : Fin (2 * M.dim),
            (dv c (finProdFinEquiv.symm i) * du c (finProdFinEquiv.symm j)) *
              cellHessianMat M (restrictSubcell C ω c) T i j := by
        funext ω; simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      exact ringSmooth_sum M R L _ _ fun i _ => ringSmooth_sum M R L _ _ fun j _ =>
        ringSmooth_mul M R L (ringSmooth_const M R L _) (ringSmooth_cellHessianMat M C T c i j)
    have heq_rd : jointDerivRDet M C T u du dv (discreteGradField S v).1 (discreteGradField S v).2 =
        fun ω => (ringDeriv M u hu_lie (ringFieldCurrent M C (discreteGradField S v).1 (discreteGradField S v).2) ω -
          ringFieldCurrent M C
            (endpointAvgBracketField u (discreteGradField S v).1 (discreteGradField S v).2).1
            (endpointAvgBracketField u (discreteGradField S v).1 (discreteGradField S v).2).2 ω) -
          ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct ((dv c) ∘ finProdFinEquiv.symm)
            ((cellHessianMat M (restrictSubcell C ω c) T).mulVec ((du c) ∘ finProdFinEquiv.symm)) := by
      funext ω
      have hd := (hasDerivAt_ringFieldCurrent_ringRot M hR hL C u (discreteGradField S v).1 (discreteGradField S v).2 hu_lie hu_bdry ω).deriv
      unfold jointDerivRDet ringDeriv
      rw [hd, Finset.sum_sub_distrib, mul_sub]; ring
    rw [heq_rd]
    exact (ringSmooth_continuous M R L (ringSmooth_sub M R L hsm_diff
      (ringSmooth_mul M R L (ringSmooth_const M R L _) (ringSmooth_sum M R L _ _ fun c _ => hsm_bilin c)))).aestronglyMeasurable
  exact abs_ringExpect_le_of_pointwise_29 M hR hL C _ hBnn hmeas_rd hpt

private lemma B_lin_single_block_le_29
    (M : PCMGroupRep)
    {β : ℝ} (hβ : 0 < β) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut C_1 C_2 : ℝ} (hC1_pos : 0 < C_1) (hC2_pos : 0 < C_2)
    (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
    (halias : K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ))
    (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (hpair_cur : ∀ (a₁ a₂ : Fin M.dim) (k l : {k // k ∈ halfAnnulusInt M_cut K_cut})
      (isV₁ isV₂ isG_u isG_v : Bool)
      (col_u col_v : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      col_u ∈ Submodule.span ℝ (Set.range T) → col_v ∈ Submodule.span ℝ (Set.range T) →
      ∀ {C_u C_v : ℝ}, 0 ≤ C_u → 0 ≤ C_v →
        frobNormSq col_u ≤ C_u ^ 2 → frobNormSq col_v ≤ C_v ^ 2 →
      let S : ℕ := R * L
      let bw₁ : ℝ := if isV₁ then 2 / norm2Pi k.1 else 1
      let bw₂ : ℝ := if isV₂ then 2 / norm2Pi l.1 else 1
      let W₁ : Bool → CellNoiseIdx M L → ℝ := fun σ idx =>
        if isV₁ then physActualV M T A₁ A₂ R L m (a₁, (σ, k)) idx else physActualU M T R L m (a₁, (σ, k)) idx
      let W₂ : Bool → CellNoiseIdx M L → ℝ := fun σ idx =>
        if isV₂ then physActualV M T A₁ A₂ R L m (a₂, (σ, l)) idx else physActualU M T R L m (a₂, (σ, l)) idx
      let uu : Bool → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun σ p =>
        ((normPhysModeScalar m isG_u (a₁, (σ, k)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_u
      let vv : Bool → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun σ p =>
        ((normPhysModeScalar m isG_v (a₂, (σ, l)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_v
      |∑ σ₁ : Bool, ∑ σ₂ : Bool,
        (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
          ringExpect M C (ringFieldCurrent M C
            (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).1
            (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).2)| ≤
        60000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
          (1 + Real.pi * (m : ℝ)) * (bw₁ * bw₂) * (C_u * C_v) / norm2Pi k.1)
    (hRdet : ∀ (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
        (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e)) →
        (∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e)) →
        (∀ e, IsInLieAlg M (F₁ e)) → (∀ e, IsInLieAlg M (F₂ e)) →
        (∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)) →
        (∀ c q, IsInLieAlg M ((discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2)) →
        (∀ c q, IsInLieAlg M (F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)) →
        (∀ c q, IsInLieAlg M (F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2)) →
        ∀ ω_ring, |jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ ω_ring| ≤
          (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
            (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              (staggeredCellC1Norm R
                  (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).1)
                  (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q) - (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) +
               staggeredCellC1Norm R (fun _ => (linCombPair T (dSu_anc c)).1) (fun _ => (linCombPair T (dSu_anc c)).2) *
                staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).1)
                  (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T (F_anc c)).2))))
    (isV₁ isV₂ isG_u isG_v : Bool)
    (a₁ a₂ : Fin M.dim) (k l : {k // k ∈ halfAnnulusInt M_cut K_cut})
    (hpar1 : isV₁ = !isG_u) (hpar2 : isV₂ = !isG_v) :
    let S : ℕ := R * L
    let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let U := physActualU M T R L m (M_cut := M_cut) (K_cut := K_cut)
    let V := physActualV M T A₁ A₂ R L m (M_cut := M_cut) (K_cut := K_cut)
    let f_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i p => physModeF M T S m i p
    let g_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i p => physModeG M T A₁ A₂ S m i p
    let dSf : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun i => centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun i => centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let W₁ : Bool → CellNoiseIdx M L → ℝ := fun σ => if isV₁ then V (a₁, (σ, k)) else U (a₁, (σ, k))
    let W₂ : Bool → CellNoiseIdx M L → ℝ := fun σ => if isV₂ then V (a₂, (σ, l)) else U (a₂, (σ, l))
    let uu : Bool → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun σ =>
      if isG_u then g_i (a₁, (σ, k)) else f_i (a₁, (σ, k))
    let du : Bool → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun σ =>
      if isG_u then dSg (a₁, (σ, k)) else dSf (a₁, (σ, k))
    let vv : Bool → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun σ =>
      if isG_v then g_i (a₂, (σ, l)) else f_i (a₂, (σ, l))
    let dv : Bool → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun σ =>
      if isG_v then dSg (a₂, (σ, l)) else dSf (a₂, (σ, l))
    |∑ σ₁ : Bool, ∑ σ₂ : Bool,
      (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
        (ringExpect M C (ringFieldCurrent M C
            (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).1
            (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).2) +
         ringExpect M C (jointDerivRDet M C T (uu σ₁) (du σ₁) (dv σ₂)
            (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2))| ≤
      if InCutoffBand m k.1 l.1 then
        (240000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
            (1 + Real.pi * (m : ℝ)) / M_cut +
         4 * 10 ^ 11 * H_sc * α) * (norm2Pi k.1 * norm2Pi l.1)⁻¹
      else 0 := by
  intro S H_sc α U V f_i g_i dSf dSg W₁ W₂ uu du vv dv
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hHsc_nn : 0 ≤ H_sc := by positivity
  have hα_nn : 0 ≤ α := by positivity
  have hlogS_nn : 0 ≤ Real.log (2 + (S : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS; linarith)
  have hK_lt_piL : K_cut < Real.pi * (L : ℝ) := by
    have h1 : K_cut / Real.pi < (L : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [(div_lt_iff₀ Real.pi_pos).mp h1]
  by_cases hband : InCutoffBand m k.1 l.1
  · simp only [hband, ↓reduceIte]
    have hp_ge : M_cut ≤ norm2Pi k.1 := by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le k.2).1
    have hq_ge : M_cut ≤ norm2Pi l.1 := by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le l.2).1
    have hp_pos : 0 < norm2Pi k.1 := lt_of_lt_of_le hM_pos hp_ge
    have hq_pos : 0 < norm2Pi l.1 := lt_of_lt_of_le hM_pos hq_ge
    let col_u : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      if isG_u then (((norm2Pi k.1)⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ (a₁, (false, k)) else T a₁
    let col_v : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      if isG_v then (((norm2Pi l.1)⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ (a₂, (false, l)) else T a₂
    let C_u : ℝ := if isG_u then 2 / norm2Pi k.1 else 1
    let C_v : ℝ := if isG_v then 2 / norm2Pi l.1 else 1
    have hcol_u_span : col_u ∈ Submodule.span ℝ (Set.range T) := by
      dsimp only [col_u]; split_ifs
      · unfold physModeGColor
        exact Submodule.smul_mem _ _ (matAd_mem_span_of_closed T hclosed
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
          (Submodule.subset_span (Set.mem_range_self a₁)))
      · exact Submodule.subset_span (Set.mem_range_self a₁)
    have hcol_v_span : col_v ∈ Submodule.span ℝ (Set.range T) := by
      dsimp only [col_v]; split_ifs
      · unfold physModeGColor
        exact Submodule.smul_mem _ _ (matAd_mem_span_of_closed T hclosed
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
          (Submodule.subset_span (Set.mem_range_self a₂)))
      · exact Submodule.subset_span (Set.mem_range_self a₂)
    have hCu_bd : frobNormSq col_u ≤ C_u ^ 2 := by
      dsimp only [col_u, C_u]; split_ifs
      · have h4 := frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos (a₁, (false, k))
        have hsc : frobNormSq ((((norm2Pi k.1)⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ (a₁, (false, k))) =
            ((norm2Pi k.1)⁻¹) ^ 2 * frobNormSq (physModeGColor M T A₁ A₂ (a₁, (false, k))) := by
          unfold frobNormSq frobInner
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hsc, div_pow, inv_pow, div_eq_mul_inv]; nlinarith [h4, inv_nonneg.mpr (sq_nonneg (norm2Pi k.1))]
      · unfold frobNormSq; simp [horth]
    have hCv_bd : frobNormSq col_v ≤ C_v ^ 2 := by
      dsimp only [col_v, C_v]; split_ifs
      · have h4 := frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos (a₂, (false, l))
        have hsc : frobNormSq ((((norm2Pi l.1)⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ (a₂, (false, l))) =
            ((norm2Pi l.1)⁻¹) ^ 2 * frobNormSq (physModeGColor M T A₁ A₂ (a₂, (false, l))) := by
          unfold frobNormSq frobInner
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hsc, div_pow, inv_pow, div_eq_mul_inv]; nlinarith [h4, inv_nonneg.mpr (sq_nonneg (norm2Pi l.1))]
      · unfold frobNormSq; simp [horth]
    have huu_eq : ∀ σ p, uu σ p = ((normPhysModeScalar m isG_u (a₁, (σ, k)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_u := fun σ p => by
      dsimp only [uu, col_u, f_i, g_i]; cases isG_u
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold physModeF physModeFCont normPhysModeScalar
        simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]; unfold physModeG physModeGCont normPhysModeScalar
        simp only [↓reduceIte]
        have hcol : physModeGColor M T A₁ A₂ (a₁, (σ, k)) = physModeGColor M T A₁ A₂ (a₁, (false, k)) := rfl
        rw [hcol, smul_smul, ← Complex.ofReal_mul]; congr 2; ring
    have hvv_eq : ∀ σ p, vv σ p = ((normPhysModeScalar m isG_v (a₂, (σ, l)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_v := fun σ p => by
      dsimp only [vv, col_v, f_i, g_i]; cases isG_v
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold physModeF physModeFCont normPhysModeScalar
        simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]; unfold physModeG physModeGCont normPhysModeScalar
        simp only [↓reduceIte]
        have hcol : physModeGColor M T A₁ A₂ (a₂, (σ, l)) = physModeGColor M T A₁ A₂ (a₂, (false, l)) := rfl
        rw [hcol, smul_smul, ← Complex.ofReal_mul]; congr 2; ring
    have hdu_eq : ∀ σ, du σ = centeredHalfStepCornerCoords M S L T
        (fun x y => ((normPhysModeScalar m isG_u (a₁, (σ, k)) x y : ℝ) : ℂ) • col_u) := fun σ => by
      funext c idx; dsimp only [du, dSf, dSg, col_u]; cases isG_u
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold centeredHalfStepCornerCoords physModeFCont normPhysModeScalar
        simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]; unfold centeredHalfStepCornerCoords physModeGCont normPhysModeScalar
        simp only [↓reduceIte]
        have h1 : ∀ x y : ℝ, ((((Real.sqrt 2 * (norm2Pi k.1 ^ 2)⁻¹ * cutoffChiReal m x y *
            modePhaseG σ (2 * Real.pi * ((k.1.1 : ℝ) * x + (k.1.2 : ℝ) * y)) : ℝ) : ℂ)) •
            physModeGColor M T A₁ A₂ (a₁, (σ, k))) =
            ((((Real.sqrt 2 * (norm2Pi k.1)⁻¹ * cutoffChiReal m x y *
              modePhaseG σ (2 * Real.pi * ((k.1.1 : ℝ) * x + (k.1.2 : ℝ) * y)) : ℝ) : ℂ)) •
              ((((norm2Pi k.1)⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ (a₁, (false, k)))) := fun x y => by
          have hcol : physModeGColor M T A₁ A₂ (a₁, (σ, k)) = physModeGColor M T A₁ A₂ (a₁, (false, k)) := rfl
          rw [hcol, smul_smul, ← Complex.ofReal_mul]; congr 2; ring
        simp_rw [h1]
    have hdv_eq : ∀ σ, dv σ = centeredHalfStepCornerCoords M S L T
        (fun x y => ((normPhysModeScalar m isG_v (a₂, (σ, l)) x y : ℝ) : ℂ) • col_v) := fun σ => by
      funext c idx; dsimp only [dv, dSf, dSg, col_v]; cases isG_v
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold centeredHalfStepCornerCoords physModeFCont normPhysModeScalar
        simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]; unfold centeredHalfStepCornerCoords physModeGCont normPhysModeScalar
        simp only [↓reduceIte]
        have h1 : ∀ x y : ℝ, ((((Real.sqrt 2 * (norm2Pi l.1 ^ 2)⁻¹ * cutoffChiReal m x y *
            modePhaseG σ (2 * Real.pi * ((l.1.1 : ℝ) * x + (l.1.2 : ℝ) * y)) : ℝ) : ℂ)) •
            physModeGColor M T A₁ A₂ (a₂, (σ, l))) =
            ((((Real.sqrt 2 * (norm2Pi l.1)⁻¹ * cutoffChiReal m x y *
              modePhaseG σ (2 * Real.pi * ((l.1.1 : ℝ) * x + (l.1.2 : ℝ) * y)) : ℝ) : ℂ)) •
              ((((norm2Pi l.1)⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ (a₂, (false, l)))) := fun x y => by
          have hcol : physModeGColor M T A₁ A₂ (a₂, (σ, l)) = physModeGColor M T A₁ A₂ (a₂, (false, l)) := rfl
          rw [hcol, smul_smul, ← Complex.ofReal_mul]; congr 2; ring
        simp_rw [h1]
    -- Split into current part + `R_det` part!
    have hsplit : (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
          (ringExpect M C (ringFieldCurrent M C
              (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).1
              (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).2) +
           ringExpect M C (jointDerivRDet M C T (uu σ₁) (du σ₁) (dv σ₂)
              (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2))) =
        (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
          ringExpect M C (ringFieldCurrent M C
            (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).1
            (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).2)) +
        (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
          ringExpect M C (jointDerivRDet M C T (uu σ₁) (du σ₁) (dv σ₂)
            (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    -- Part A: Current bound via `paired_contact_ringFieldCurrent_le`!
    have hcur_bd : |∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
          ringExpect M C (ringFieldCurrent M C
            (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).1
            (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).2)| ≤
        240000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
          (1 + Real.pi * (m : ℝ)) / M_cut * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by
      have h1 := hpair_cur a₁ a₂ k l isV₁ isV₂ isG_u isG_v col_u col_v hcol_u_span hcol_v_span
        (by dsimp only [C_u]; split_ifs <;> positivity) (by dsimp only [C_v]; split_ifs <;> positivity)
        hCu_bd hCv_bd
      have hrew_cur : (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
            ringExpect M C (ringFieldCurrent M C
              (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).1
              (endpointAvgBracketField (uu σ₁) (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2).2)) =
          ∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L,
              (if isV₁ then physActualV M T A₁ A₂ R L m (a₁, (σ₁, k)) idx else physActualU M T R L m (a₁, (σ₁, k)) idx) *
              (if isV₂ then physActualV M T A₁ A₂ R L m (a₂, (σ₂, l)) idx else physActualU M T R L m (a₂, (σ₂, l)) idx)) *
            ringExpect M C (ringFieldCurrent M C
              (endpointAvgBracketField (fun p => ((normPhysModeScalar m isG_u (a₁, (σ₁, k)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_u)
                (discreteGradField S (fun p => ((normPhysModeScalar m isG_v (a₂, (σ₂, l)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_v)).1
                (discreteGradField S (fun p => ((normPhysModeScalar m isG_v (a₂, (σ₂, l)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_v)).2).1
              (endpointAvgBracketField (fun p => ((normPhysModeScalar m isG_u (a₁, (σ₁, k)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_u)
                (discreteGradField S (fun p => ((normPhysModeScalar m isG_v (a₂, (σ₂, l)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_v)).1
                (discreteGradField S (fun p => ((normPhysModeScalar m isG_v (a₂, (σ₂, l)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_v)).2).2) := by
        refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
        have hu_f : uu σ₁ = fun p => ((normPhysModeScalar m isG_u (a₁, (σ₁, k)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_u := funext (huu_eq σ₁)
        have hv_f : vv σ₂ = fun p => ((normPhysModeScalar m isG_v (a₂, (σ₂, l)) ((p.1 : ℝ) / (S : ℝ)) ((p.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_v := funext (hvv_eq σ₂)
        rw [hu_f, hv_f]; dsimp only [W₁, W₂, U, V]; cases isV₁ <;> cases isV₂ <;> rfl
      rw [hrew_cur]
      refine h1.trans ?_
      have hbw_prod : ((if isV₁ then 2 / norm2Pi k.1 else (1 : ℝ)) * (if isV₂ then 2 / norm2Pi l.1 else 1)) *
          (C_u * C_v) / norm2Pi k.1 = 4 / norm2Pi k.1 * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by
        subst hpar1; subst hpar2; dsimp only [C_u, C_v]
        cases isG_u <;> cases isG_v <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
          (field_simp [hp_pos.ne', hq_pos.ne']; ring)
      have hinv_le : (norm2Pi k.1)⁻¹ ≤ M_cut⁻¹ := inv_anti₀ hM_pos hp_ge
      calc 60000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
            (1 + Real.pi * (m : ℝ)) * ((if isV₁ then 2 / norm2Pi k.1 else 1) * (if isV₂ then 2 / norm2Pi l.1 else 1)) *
            (C_u * C_v) / norm2Pi k.1
          = 60000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
              (1 + Real.pi * (m : ℝ)) * (((if isV₁ then 2 / norm2Pi k.1 else 1) * (if isV₂ then 2 / norm2Pi l.1 else 1)) *
              (C_u * C_v) / norm2Pi k.1) := by ring
        _ = 240000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
              (1 + Real.pi * (m : ℝ)) * (norm2Pi k.1)⁻¹ * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by rw [hbw_prod]; ring
        _ ≤ 240000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
              (1 + Real.pi * (m : ℝ)) * M_cut⁻¹ * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by
            have hnn1 : 0 ≤ 240000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
                (1 + Real.pi * (m : ℝ)) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hnn1) (by positivity)
        _ = _ := by ring
    -- Part B: Pointwise `R_det` mean bound via `abs_jointDerivRDet_le_of_liu_5_1` + `single_physMode_C1_and_osc_le`!
    have hrdet_bd : |∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
          ringExpect M C (jointDerivRDet M C T (uu σ₁) (du σ₁) (dv σ₂)
            (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2)| ≤
        4 * 10 ^ 11 * H_sc * α * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by
      have hW_norm : ∀ (isV : Bool) (a : Fin M.dim) (q : {k // k ∈ halfAnnulusInt M_cut K_cut}) (σ : Bool),
          ∑ idx : CellNoiseIdx M L,
            (if isV then V (a, (σ, q)) idx else U (a, (σ, q)) idx) ^ 2 ≤
          (if isV then (200 / norm2Pi q.1) ^ 2 else 100 ^ 2) := by
        intro isV a q σ
        have hq_ge' : M_cut ≤ norm2Pi q.1 := by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le q.2).1
        have hqp : 0 < norm2Pi q.1 := lt_of_lt_of_le hM_pos hq_ge'
        have hxm : 128 * Real.pi * (m : ℝ) / M_cut ≤ 32 := by
          rw [div_le_iff₀ hM_pos]; linarith
        cases isV
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsyn := physActualU_parseval_synthesis M T horth (m := m) hR hL hM_pos hK_lt_piL
            (fun j => if j = (a, (σ, q)) then (1 : ℝ) else 0)
          have h1 : ∀ idx, (∑ j : OrderedModeIdx M M_cut K_cut,
              (if j = (a, (σ, q)) then (1 : ℝ) else 0) * physActualU M T R L m j idx) =
              U (a, (σ, q)) idx := fun idx => by
            rw [Finset.sum_eq_single (a, (σ, q))]
            · simp [U]
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [h1] at hsyn
          have h2 : (∑ j : OrderedModeIdx M M_cut K_cut, ((if j = (a, (σ, q)) then (1 : ℝ) else 0) ^ 2)) = 1 := by
            rw [Finset.sum_eq_single (a, (σ, q))] <;> simp
          rw [h2, mul_one] at hsyn
          exact hsyn.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        · simp only [↓reduceIte]
          -- Direct bound from `single_physMode_C1_and_osc_le` (`dotProduct (dSg c) (dSg c) ≤ 10000 * (2/q)²`)!
          let col_q : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
            (((norm2Pi q.1)⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ (a, (false, q))
          have hcq_span : col_q ∈ Submodule.span ℝ (Set.range T) := by
            dsimp only [col_q]; unfold physModeGColor
            exact Submodule.smul_mem _ _ (matAd_mem_span_of_closed T hclosed
              (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
              (Submodule.subset_span (Set.mem_range_self a)))
          have hcq_bd : frobNormSq col_q ≤ (2 / norm2Pi q.1) ^ 2 := by
            have h4 := frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos (a, (false, q))
            have hsc : frobNormSq col_q = ((norm2Pi q.1)⁻¹) ^ 2 * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, q))) := by
              dsimp only [col_q]; unfold frobNormSq frobInner
              rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
                smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
                Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
            rw [hsc, div_pow, inv_pow, div_eq_mul_inv]; nlinarith [h4, inv_nonneg.mpr (sq_nonneg (norm2Pi q.1))]
          have hcell_q : ∀ c : Fin L × Fin L,
              (∑ j : Fin 2 × Fin M.dim, (V (a, (σ, q)) (c, j)) ^ 2) ≤ ((L : ℝ) ^ 2)⁻¹ * (10000 * (2 / norm2Pi q.1) ^ 2) := fun c => by
            have hs := (single_physMode_C1_and_osc_le M T hskew horth hR hL hM_pos hK hMm hKL1
              true (a, (σ, q)) col_q hcq_span (by positivity) hcq_bd c).2.2.1
            have heq_V : ∀ j : Fin 2 × Fin M.dim, V (a, (σ, q)) (c, j) =
                (L : ℝ)⁻¹ * centeredHalfStepCornerCoords M S L T
                  (fun x y => ((normPhysModeScalar m true (a, (σ, q)) x y : ℝ) : ℂ) • col_q) c j := fun j => by
              dsimp only [V]; unfold physActualV centeredHalfStepCornerCoords physModeGCont normPhysModeScalar
              simp only [↓reduceIte]; congr 1; dsimp only [col_q]
              have h1 : ∀ x y : ℝ, ((((Real.sqrt 2 * (norm2Pi q.1 ^ 2)⁻¹ * cutoffChiReal m x y *
                  modePhaseG σ (2 * Real.pi * ((q.1.1 : ℝ) * x + (q.1.2 : ℝ) * y)) : ℝ) : ℂ)) •
                  physModeGColor M T A₁ A₂ (a, (σ, q))) =
                  ((((Real.sqrt 2 * (norm2Pi q.1)⁻¹ * cutoffChiReal m x y *
                    modePhaseG σ (2 * Real.pi * ((q.1.1 : ℝ) * x + (q.1.2 : ℝ) * y)) : ℝ) : ℂ)) •
                    ((((norm2Pi q.1)⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ (a, (false, q)))) := fun x y => by
                have hcol : physModeGColor M T A₁ A₂ (a, (σ, q)) = physModeGColor M T A₁ A₂ (a, (false, q)) := rfl
                rw [hcol, smul_smul, ← Complex.ofReal_mul]; congr 2; ring
              simp_rw [h1]; rfl
            simp_rw [heq_V, mul_pow, inv_pow, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdot : (∑ j : Fin 2 × Fin M.dim,
                centeredHalfStepCornerCoords M S L T
                  (fun x y => ((normPhysModeScalar m true (a, (σ, q)) x y : ℝ) : ℂ) • col_q) c j ^ 2) =
                dotProduct ((centeredHalfStepCornerCoords M S L T
                  (fun x y => ((normPhysModeScalar m true (a, (σ, q)) x y : ℝ) : ℂ) • col_q) c) ∘ finProdFinEquiv.symm)
                  ((centeredHalfStepCornerCoords M S L T
                  (fun x y => ((normPhysModeScalar m true (a, (σ, q)) x y : ℝ) : ℂ) • col_q) c) ∘ finProdFinEquiv.symm) := by
              unfold dotProduct; rw [← Equiv.sum_comp finProdFinEquiv]
              refine Finset.sum_congr rfl fun j _ => by simp [sq]
            rw [hdot]; exact hs
          rw [Fintype.sum_prod_type]
          calc ∑ c : Fin L × Fin L, ∑ j : Fin 2 × Fin M.dim, (V (a, (σ, q)) (c, j)) ^ 2
              ≤ ∑ _c : Fin L × Fin L, (((L : ℝ) ^ 2)⁻¹ * (10000 * (2 / norm2Pi q.1) ^ 2)) :=
                Finset.sum_le_sum fun c _ => hcell_q c
            _ = (200 / norm2Pi q.1) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
                push_cast; field_simp [hL_rpos.ne']; ring
      have hterm_rdet : ∀ σ₁ σ₂ : Bool,
          |(∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
            ringExpect M C (jointDerivRDet M C T (uu σ₁) (du σ₁) (dv σ₂)
              (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2)| ≤
          10 ^ 11 * H_sc * α * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := fun σ₁ σ₂ => by
        -- Inner product Cauchy–Schwarz bound
        have hinner_bd : |∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx| ≤
            (if isV₁ then 200 / norm2Pi k.1 else 100) * (if isV₂ then 200 / norm2Pi l.1 else 100) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (CellNoiseIdx M L)) (W₁ σ₁) (W₂ σ₂)
          have h1 : ∑ idx : CellNoiseIdx M L, (W₁ σ₁ idx) ^ 2 ≤ (if isV₁ then 200 / norm2Pi k.1 else 100) ^ 2 := by
            have h0 := hW_norm isV₁ a₁ k σ₁; cases isV₁ <;> simpa [W₁] using h0
          have h2 : ∑ idx : CellNoiseIdx M L, (W₂ σ₂ idx) ^ 2 ≤ (if isV₂ then 200 / norm2Pi l.1 else 100) ^ 2 := by
            have h0 := hW_norm isV₂ a₂ l σ₂; cases isV₂ <;> simpa [W₂] using h0
          have hsq : (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) ^ 2 ≤
              ((if isV₁ then 200 / norm2Pi k.1 else 100) * (if isV₂ then 200 / norm2Pi l.1 else 100)) ^ 2 := by
            rw [mul_pow]; exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by split_ifs <;> positivity))
          have hr := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by split_ifs <;> positivity)] at hr
        -- Mean `jointDerivRDet` bound via `abs_ringExpect_jointDerivRDet_normPhys_le_29`!
        have hmean_rdet : |ringExpect M C (jointDerivRDet M C T (uu σ₁) (du σ₁) (dv σ₂)
              (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2)| ≤
            2240000 * H_sc * C_u * C_v * α := by
          have huu_f : uu σ₁ = fun x => ((normPhysModeScalar m isG_u (a₁, (σ₁, k)) ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_u := funext (huu_eq σ₁)
          have hvv_f : vv σ₂ = fun x => ((normPhysModeScalar m isG_v (a₂, (σ₂, l)) ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_v := funext (hvv_eq σ₂)
          rw [huu_f, hvv_f, hdu_eq σ₁, hdv_eq σ₂]
          exact abs_ringExpect_jointDerivRDet_normPhys_le_29 M hβ hR hL C T hskew horth hexp hC2_pos
            hRdet hM_pos hK hMm hKL1 isG_u isG_v
            (a₁, (σ₁, k)) (a₂, (σ₂, l)) col_u col_v hcol_u_span hcol_v_span
            (by dsimp only [C_u]; split_ifs <;> positivity) (by dsimp only [C_v]; split_ifs <;> positivity)
            hCu_bd hCv_bd
        have hprod_eq : (if isV₁ then 200 / norm2Pi k.1 else (100 : ℝ)) * (if isV₂ then 200 / norm2Pi l.1 else 100) *
            (C_u * C_v) = 40000 * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by
          subst hpar1; subst hpar2; dsimp only [C_u, C_v]
          cases isG_u <;> cases isG_v <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
            (field_simp [hp_pos.ne', hq_pos.ne']; ring)
        rw [abs_mul]
        calc |∑ idx, W₁ σ₁ idx * W₂ σ₂ idx| * |ringExpect M C _|
            ≤ ((if isV₁ then 200 / norm2Pi k.1 else 100) * (if isV₂ then 200 / norm2Pi l.1 else 100)) *
                (2240000 * H_sc * C_u * C_v * α) :=
              mul_le_mul hinner_bd hmean_rdet (abs_nonneg _) (by split_ifs <;> positivity)
          _ = 2240000 * H_sc * α * (((if isV₁ then 200 / norm2Pi k.1 else 100) * (if isV₂ then 200 / norm2Pi l.1 else 100)) * (C_u * C_v)) := by ring
          _ = 89600000000 * H_sc * α * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by rw [hprod_eq]; ring
          _ ≤ 10 ^ 11 * H_sc * α * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by
              have hnn : 0 ≤ H_sc * α * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by positivity
              linarith only [hnn]
      calc |∑ σ₁ : Bool, ∑ σ₂ : Bool, _|
          ≤ ∑ σ₁ : Bool, ∑ σ₂ : Bool,
              |(∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) *
                ringExpect M C (jointDerivRDet M C T (uu σ₁) (du σ₁) (dv σ₂)
                  (discreteGradField S (vv σ₂)).1 (discreteGradField S (vv σ₂)).2)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _σ₁ : Bool, ∑ _σ₂ : Bool, (10 ^ 11 * H_sc * α * (norm2Pi k.1 * norm2Pi l.1)⁻¹) :=
            Finset.sum_le_sum fun σ₁ _ => Finset.sum_le_sum fun σ₂ _ => hterm_rdet σ₁ σ₂
        _ = 4 * 10 ^ 11 * H_sc * α * (norm2Pi k.1 * norm2Pi l.1)⁻¹ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; ring
    exact (abs_add_le _ _).trans ((add_le_add hcur_bd hrdet_bd).trans_eq (by ring))
  · simp only [hband, ↓reduceIte]
    have hz := fun σ₁ σ₂ => physActual_inner_eq_zero_of_not_band M T horth A₁ A₂ hR hL hK halias
      (a₁, (σ₁, k)) (a₂, (σ₂, l)) hband
    have h0 : ∀ σ₁ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, W₁ σ₁ idx * W₂ σ₂ idx) = 0 := fun σ₁ σ₂ => by
      dsimp only [W₁, W₂, U, V]
      cases isV₁ <;> cases isV₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (hz σ₁ σ₂).1
      · exact (hz σ₁ σ₂).2.2.2
      · exact (hz σ₁ σ₂).2.2.1
      · exact (hz σ₁ σ₂).2.1
    simp_rw [h0, zero_mul, Finset.sum_const_zero, abs_zero]; exact le_rfl

/-- **COMPLETE ORDERED `B_lin` PHYSICAL BOUND (`v1.tex:686–700, 744–750`):**
bounds the FULL ordered linear cross-term `B_lin` for the actual physical contact vectors
`physActualU`, `physActualV` and the actual physical mean residuals `E[Egg], E[Eff], E[Efg], E[Egf]`! -/
public theorem B_lin_physical_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_1 C_2 : ℝ, 0 < C_1 ∧ 0 < C_2 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L m : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ a, (T a)ᴴ = -T a) →
        (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) →
        (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) →
        (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) →
      ∀ (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        A₁ ∈ Submodule.span ℝ (Set.range T) →
        A₂ ∈ Submodule.span ℝ (Set.range T) →
        frobNormSq A₁ + frobNormSq A₂ = 1 →
      ∀ {M_cut K_cut : ℝ}, 0 < M_cut → 0 ≤ K_cut →
        4 * Real.pi * (m : ℝ) ≤ M_cut →
        K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ) →
        (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1 →
        let S : ℕ := R * L
        let v : ℝ := h + 1
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
        let U := physActualU M T R L m (M_cut := M_cut) (K_cut := K_cut)
        let V := physActualV M T A₁ A₂ R L m (M_cut := M_cut) (K_cut := K_cut)
        let f_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun i p => physModeF M T S m i p
        let g_i : OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun i p => physModeG M T A₁ A₂ S m i p
        let dSf : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
          fun i => centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
        let dSg : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
          fun i => centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
        let Emean : (OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
                    (OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) →
                    (OrderedModeIdx M M_cut K_cut → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
                    (OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) →
                    OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ :=
          fun u du w dw i j =>
            ringExpect M C (ringFieldCurrent M C
              (endpointAvgBracketField (u i) (discreteGradField S (w j)).1 (discreteGradField S (w j)).2).1
              (endpointAvgBracketField (u i) (discreteGradField S (w j)).1 (discreteGradField S (w j)).2).2) +
            ringExpect M C (jointDerivRDet M C T (u i) (du i) (dw j)
              (discreteGradField S (w j)).1 (discreteGradField S (w j)).2)
        let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
          if orderedModeFreq j < orderedModeFreq i then 2
          else if orderedModeFreq i = orderedModeFreq j then 1 else 0
        (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut, w i j *
          (v * (∑ idx : CellNoiseIdx M L, U i idx * U j idx) * Emean g_i dSg g_i dSg i j +
           v * (∑ idx : CellNoiseIdx M L, V i idx * V j idx) * Emean f_i dSf f_i dSf i j +
           v * (∑ idx : CellNoiseIdx M L, V i idx * U j idx) * Emean f_i dSf g_i dSg i j +
           v * (∑ idx : CellNoiseIdx M L, U i idx * V j idx) * Emean g_i dSg f_i dSf i j)) ≤
          4 * 10 ^ 12 * (M.dim : ℝ) ^ 2 * v * (8 * (m : ℝ) + 1) ^ 2 *
            ((M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) * (1 + Real.pi * (m : ℝ)) / M_cut +
             H_sc * α) * annulus2PiT M_cut K_cut := by
  obtain ⟨C_1, hC1_pos, hpair_cur⟩ := paired_contact_ringFieldCurrent_le M hM hLiu
  obtain ⟨C_2, hC2_pos, hRdet⟩ := abs_jointDerivRDet_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  refine ⟨C_1, C_2, hC1_pos, hC2_pos, fun β h hβ hh R L m hR hL C T hskew horth hexp hclosed
      A₁ A₂ hA₁ hA₂ hunit M_cut K_cut hM_pos hK hMm halias hKL1 => ?_⟩
  intro S v H_sc α U V f_i g_i dSf dSg Emean w
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hv_nn : 0 ≤ v := by dsimp only [v]; linarith
  have hHsc_nn : 0 ≤ H_sc := by positivity
  have hα_nn : 0 ≤ α := by positivity
  have hlogS_nn : 0 ≤ Real.log (2 + (S : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (S : ℝ) := Nat.one_le_cast.mpr hS; linarith)
  have hK_lt_piL : K_cut < Real.pi * (L : ℝ) := by
    have h1 : K_cut / Real.pi < (L : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [(div_lt_iff₀ Real.pi_pos).mp h1]
  have hblock := fun isV₁ isV₂ isG_u isG_v a₁ a₂ k l hpar1 hpar2 =>
    B_lin_single_block_le_29 M hβ hR hL C T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ hunit
      hC1_pos hC2_pos hM_pos hK hMm halias hKL1
      (hpair_cur β hβ R L m hR hL C T hskew horth hexp hclosed A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm halias)
      (hRdet β hβ R L hR hL C T hskew horth hexp)
      isV₁ isV₂ isG_u isG_v a₁ a₂ k l hpar1 hpar2
  -- Sum all 4 blocks over `(a₁, k, a₂, l)`!
  have hw_indep : ∀ (a₁ a₂ : Fin M.dim) (σ₁ σ₂ : Bool) (k l : {k // k ∈ halfAnnulusInt M_cut K_cut}),
      w (a₁, (σ₁, k)) (a₂, (σ₂, l)) = w (a₁, (false, k)) (a₂, (false, l)) := fun a₁ a₂ σ₁ σ₂ k l => by
    dsimp only [w]; unfold orderedModeFreq; rfl
  have hw_bd : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 2 := fun i j => by
    dsimp only [w]; split_ifs <;> norm_num
  have hsum_4_abs : ∀ (t1 t2 t3 t4 : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ),
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut, w i j *
        (v * t1 i j + v * t2 i j + v * t3 i j + v * t4 i j)) =
      ∑ a₁ : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ∑ a₂ : Fin M.dim, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
          (w (a₁, (false, k)) (a₂, (false, l)) * v) *
            ((∑ σ₁ : Bool, ∑ σ₂ : Bool, t1 (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
             (∑ σ₁ : Bool, ∑ σ₂ : Bool, t2 (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
             (∑ σ₁ : Bool, ∑ σ₂ : Bool, t3 (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
             (∑ σ₁ : Bool, ∑ σ₂ : Bool, t4 (a₁, (σ₁, k)) (a₂, (σ₂, l)))) := by
    intro t1 t2 t3 t4
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hin : ∀ σ₁ : Bool,
        (∑ j : OrderedModeIdx M M_cut K_cut, w (a₁, (σ₁, k)) j *
          (v * t1 (a₁, (σ₁, k)) j + v * t2 (a₁, (σ₁, k)) j + v * t3 (a₁, (σ₁, k)) j + v * t4 (a₁, (σ₁, k)) j)) =
        ∑ a₂ : Fin M.dim, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut}, ∑ σ₂ : Bool,
          (w (a₁, (false, k)) (a₂, (false, l)) * v) *
            (t1 (a₁, (σ₁, k)) (a₂, (σ₂, l)) + t2 (a₁, (σ₁, k)) (a₂, (σ₂, l)) +
             t3 (a₁, (σ₁, k)) (a₂, (σ₂, l)) + t4 (a₁, (σ₁, k)) (a₂, (σ₂, l))) := fun σ₁ => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [hw_indep a₁ a₂ σ₁ σ₂ k l]; ring
    rw [Finset.sum_congr rfl fun σ₁ _ => hin σ₁, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum_4 :
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut, w i j *
        (v * (∑ idx : CellNoiseIdx M L, U i idx * U j idx) * Emean g_i dSg g_i dSg i j +
         v * (∑ idx : CellNoiseIdx M L, V i idx * V j idx) * Emean f_i dSf f_i dSf i j +
         v * (∑ idx : CellNoiseIdx M L, V i idx * U j idx) * Emean f_i dSf g_i dSg i j +
         v * (∑ idx : CellNoiseIdx M L, U i idx * V j idx) * Emean g_i dSg f_i dSf i j)) =
      ∑ a₁ : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ∑ a₂ : Fin M.dim, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
          (w (a₁, (false, k)) (a₂, (false, l)) * v) *
            ((∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, U (a₁, (σ₁, k)) idx * U (a₂, (σ₂, l)) idx) *
                Emean g_i dSg g_i dSg (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
             (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, V (a₁, (σ₁, k)) idx * V (a₂, (σ₂, l)) idx) *
                Emean f_i dSf f_i dSf (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
             (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, V (a₁, (σ₁, k)) idx * U (a₂, (σ₂, l)) idx) *
                Emean f_i dSf g_i dSg (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
             (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, U (a₁, (σ₁, k)) idx * V (a₂, (σ₂, l)) idx) *
                Emean g_i dSg f_i dSf (a₁, (σ₁, k)) (a₂, (σ₂, l)))) := by
    have h := hsum_4_abs
      (fun i j => (∑ idx : CellNoiseIdx M L, U i idx * U j idx) * Emean g_i dSg g_i dSg i j)
      (fun i j => (∑ idx : CellNoiseIdx M L, V i idx * V j idx) * Emean f_i dSf f_i dSf i j)
      (fun i j => (∑ idx : CellNoiseIdx M L, V i idx * U j idx) * Emean f_i dSf g_i dSg i j)
      (fun i j => (∑ idx : CellNoiseIdx M L, U i idx * V j idx) * Emean g_i dSg f_i dSf i j)
    simpa only [mul_assoc] using h
  rw [hsum_4]
  set P_lin : ℝ := 240000000 * (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
      (1 + Real.pi * (m : ℝ)) / M_cut + 4 * 10 ^ 11 * H_sc * α
  have hP_nn : 0 ≤ P_lin := by positivity
  have hterm_le : ∀ (a₁ a₂ : Fin M.dim) (k l : {k // k ∈ halfAnnulusInt M_cut K_cut}),
      (w (a₁, (false, k)) (a₂, (false, l)) * v) *
        ((∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, U (a₁, (σ₁, k)) idx * U (a₂, (σ₂, l)) idx) *
            Emean g_i dSg g_i dSg (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
         (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, V (a₁, (σ₁, k)) idx * V (a₂, (σ₂, l)) idx) *
            Emean f_i dSf f_i dSf (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
         (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, V (a₁, (σ₁, k)) idx * U (a₂, (σ₂, l)) idx) *
            Emean f_i dSf g_i dSg (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
         (∑ σ₁ : Bool, ∑ σ₂ : Bool, (∑ idx : CellNoiseIdx M L, U (a₁, (σ₁, k)) idx * V (a₂, (σ₂, l)) idx) *
            Emean g_i dSg f_i dSf (a₁, (σ₁, k)) (a₂, (σ₂, l)))) ≤
      (8 * v * P_lin) * (if InCutoffBand m k.1 l.1 then (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0) := fun a₁ a₂ k l => by
    have b1 := hblock false false true true a₁ a₂ k l rfl rfl
    have b2 := hblock true true false false a₁ a₂ k l rfl rfl
    have b3 := hblock true false false true a₁ a₂ k l rfl rfl
    have b4 := hblock false true true false a₁ a₂ k l rfl rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at b1 b2 b3 b4
    have h4 : (∑ σ₁, ∑ σ₂, (∑ idx, U (a₁, (σ₁, k)) idx * U (a₂, (σ₂, l)) idx) * Emean g_i dSg g_i dSg (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
        (∑ σ₁, ∑ σ₂, (∑ idx, V (a₁, (σ₁, k)) idx * V (a₂, (σ₂, l)) idx) * Emean f_i dSf f_i dSf (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
        (∑ σ₁, ∑ σ₂, (∑ idx, V (a₁, (σ₁, k)) idx * U (a₂, (σ₂, l)) idx) * Emean f_i dSf g_i dSg (a₁, (σ₁, k)) (a₂, (σ₂, l))) +
        (∑ σ₁, ∑ σ₂, (∑ idx, U (a₁, (σ₁, k)) idx * V (a₂, (σ₂, l)) idx) * Emean g_i dSg f_i dSf (a₁, (σ₁, k)) (a₂, (σ₂, l))) ≤
        4 * (if InCutoffBand m k.1 l.1 then P_lin * (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0) := by
      have l1 := (le_abs_self _).trans b1; have l2 := (le_abs_self _).trans b2
      have l3 := (le_abs_self _).trans b3; have l4 := (le_abs_self _).trans b4
      dsimp only [P_lin]; linarith only [l1, l2, l3, l4]
    have hwv_nn : 0 ≤ w (a₁, (false, k)) (a₂, (false, l)) * v := mul_nonneg (hw_bd _ _).1 hv_nn
    have hwv_le : w (a₁, (false, k)) (a₂, (false, l)) * v ≤ 2 * v := mul_le_mul_of_nonneg_right (hw_bd _ _).2 hv_nn
    have h4_nn : 0 ≤ 4 * (if InCutoffBand m k.1 l.1 then P_lin * (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0) := by
      split_ifs
      · exact mul_nonneg (by norm_num) (mul_nonneg hP_nn (inv_nonneg.mpr (mul_nonneg (by unfold norm2Pi; positivity) (by unfold norm2Pi; positivity))))
      · norm_num
    calc _ ≤ (w (a₁, (false, k)) (a₂, (false, l)) * v) *
              (4 * (if InCutoffBand m k.1 l.1 then P_lin * (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0)) :=
            mul_le_mul_of_nonneg_left h4 hwv_nn
      _ ≤ (2 * v) * (4 * (if InCutoffBand m k.1 l.1 then P_lin * (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0)) :=
            mul_le_mul_of_nonneg_right hwv_le h4_nn
      _ = (8 * v * P_lin) * (if InCutoffBand m k.1 l.1 then (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0) := by
            split_ifs <;> ring
  have hsum_bd :
      (∑ a₁ : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ∑ a₂ : Fin M.dim, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
          (8 * v * P_lin) * (if InCutoffBand m k.1 l.1 then (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0)) ≤
      (M.dim : ℝ) ^ 2 * (8 * v * P_lin) * ((8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut) := by
    have hpull : (∑ a₁ : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ∑ a₂ : Fin M.dim, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
          (8 * v * P_lin) * (if InCutoffBand m k.1 l.1 then (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0)) =
        (M.dim : ℝ) ^ 2 * (8 * v * P_lin) *
          (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
            if InCutoffBand m k.1 l.1 then (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0) := by
      let c0 : ℝ := 8 * v * P_lin
      let g : {k // k ∈ halfAnnulusInt M_cut K_cut} → {k // k ∈ halfAnnulusInt M_cut K_cut} → ℝ :=
        fun k l => if InCutoffBand m k.1 l.1 then (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0
      change (∑ _a₁ : Fin M.dim, ∑ k, ∑ _a₂ : Fin M.dim, ∑ l, c0 * g k l) =
        (M.dim : ℝ) ^ 2 * c0 * ∑ k, ∑ l, g k l
      have h1 : ∀ k, (∑ _a₂ : Fin M.dim, ∑ l, c0 * g k l) = (M.dim : ℝ) * (c0 * ∑ l, g k l) := fun k => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have h2 : (∑ k, ∑ _a₂ : Fin M.dim, ∑ l, c0 * g k l) =
          (M.dim : ℝ) * (c0 * ∑ k, ∑ l, g k l) := by
        rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun _ _ => h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (sum_onBand_inv_prod_le_29 hM_pos m) (by positivity)
  have hT_nn : 0 ≤ annulus2PiT M_cut K_cut :=
    Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  calc _ ≤ ∑ a₁ : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
            ∑ a₂ : Fin M.dim, ∑ l : {k // k ∈ halfAnnulusInt M_cut K_cut},
              (8 * v * P_lin) * (if InCutoffBand m k.1 l.1 then (norm2Pi k.1 * norm2Pi l.1)⁻¹ else 0) :=
        Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun a₂ _ => Finset.sum_le_sum fun l _ => hterm_le a₁ a₂ k l
    _ ≤ (M.dim : ℝ) ^ 2 * (8 * v * P_lin) * ((8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut) := hsum_bd
    _ ≤ 4 * 10 ^ 12 * (M.dim : ℝ) ^ 2 * v * (8 * (m : ℝ) + 1) ^ 2 *
          ((M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) * (1 + Real.pi * (m : ℝ)) / M_cut +
           H_sc * α) * annulus2PiT M_cut K_cut := by
        set Q_lin : ℝ := (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
            (1 + Real.pi * (m : ℝ)) / M_cut + H_sc * α
        have hP_le : 8 * P_lin ≤ 4 * 10 ^ 12 * Q_lin := by
          set a1 : ℝ := (M.dim : ℝ) * C_1 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
              (1 + Real.pi * (m : ℝ)) / M_cut
          have h1 : 0 ≤ a1 := by dsimp only [a1]; positivity
          have h2 : 0 ≤ H_sc * α := mul_nonneg hHsc_nn hα_nn
          have hP_eq : P_lin = 240000000 * a1 + 4 * 10 ^ 11 * (H_sc * α) := by dsimp only [P_lin, a1]; ring
          have hQ_eq : Q_lin = a1 + H_sc * α := rfl
          linarith only [hP_eq, hQ_eq, h1, h2]
        have hfactor_nn : 0 ≤ (M.dim : ℝ) ^ 2 * v * ((8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hP_le hfactor_nn
        have hL : (M.dim : ℝ) ^ 2 * (8 * v * P_lin) * ((8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut) =
            (M.dim : ℝ) ^ 2 * v * ((8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut) * (8 * P_lin) := by ring
        have hR : (M.dim : ℝ) ^ 2 * v * ((8 * (m : ℝ) + 1) ^ 2 * annulus2PiT M_cut K_cut) * (4 * 10 ^ 12 * Q_lin) =
            4 * 10 ^ 12 * (M.dim : ℝ) ^ 2 * v * (8 * (m : ℝ) + 1) ^ 2 * Q_lin * annulus2PiT M_cut K_cut := by ring
        change _ ≤ 4 * 10 ^ 12 * (M.dim : ℝ) ^ 2 * v * (8 * (m : ℝ) + 1) ^ 2 * Q_lin * annulus2PiT M_cut K_cut
        linarith only [hmul, hL, hR]

end PCMMassGap
