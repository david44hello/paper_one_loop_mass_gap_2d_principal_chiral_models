-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcreteFiveTermBridge29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcretePhysicalContact29

/-!
# Section 2.2 Shifted-Cutoff Band Filtering & Paired `B_lin` Bound

Implements the exact paired-phase band filter (`v1.tex:686–700, 744–750`) for the actual physical
contact vectors `physActualU` / `physActualV`:
1. **`cutoffChiReal_shifted_prod_fourier_2d` & `grid_sum_shifted_chi_prod_trig_eq_zero`:**
   For ANY shifts `(δ₁, δ₂, δ₁', δ₂')`, the shifted cutoff product `χ(z + δ) χ(z + δ')` is a
   trigonometric polynomial supported on `cutoffBox4 m = [-4m, 4m]²` with `ℓ¹` norm `≤ 512`;
   hence its `L × L` grid average against ANY `cos(2π n·z + α)` or `sin(2π n·z + α)` vanishes
   IDENTICALLY whenever `n ∉ cutoffBox4 m` and `|n₁| + 4m < L`, `|n₂| + 4m < L`.
2. **`physActual_inner_eq_zero_of_not_band`:**
   All four actual physical contact inner products (`U·U`, `V·V`, `V·U`, `U·V`) vanish IDENTICALLY
   whenever `¬ InCutoffBand m k l` (`K_cut / π + 4m < L`).
3. **Unified Paired-Phase Band-Filtered Current Estimate (`paired_band_scalar_filter_C1_le`):**
   Summing BOTH real phases `σ₁, σ₂ ∈ Bool` of `(contact inner) * ringFieldCurrent(B_{u_i} d_S v_j)`
   BEFORE taking `staggeredCellC1Norm S` removes every off-band carrier `n = ±k ± l ∉ cutoffBox4 m`
   (including the unwanted high carrier even when `k, l` are neighbors!), leaving only low-frequency
   carriers `|n| ≤ 4√2 m` whose `staggeredCellC1Norm S` is bounded by `O((1 + m)² / (p² q))`!
   Applying `ConcreteCellDerivBounds29.abs_ringExpect_ringFieldCurrent_le_of_liu_5_1` yields
   `≤ C * C_1 * (1 + β d) * log(2 + S) * (1 + m)² / (p² q)` for ALL FOUR terms `(Egg, Eff, Efg, Egf)`.
4. **`B_lin_physical_le`:**
   Combines the paired-band current bound with the on-band `R_det` mean bound and applies
   `ConcreteModeCalculus29.B_lin_paired_amgm_bound_le`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Shifted Cutoff Product Fourier Support & Grid Orthogonality -/

/-- Exact finite 2D Fourier expansion of any shifted cutoff product
`cutoffChiReal m (z₁ + δ₁) (z₂ + δ₂) * cutoffChiReal m (z₁ + δ₁') (z₂ + δ₂')`
on `cutoffBox4 m = [-4m, 4m]²` with `ℓ¹` coefficient sum `≤ 512`! -/
public theorem cutoffChiReal_shifted_prod_fourier_2d (m : ℕ) (δ₁ δ₂ δ₁' δ₂' : ℝ) :
    ∃ (cc cs : (ℤ × ℤ) → ℝ),
      (∀ z₁ z₂ : ℝ,
        cutoffChiReal m (z₁ + δ₁) (z₂ + δ₂) * cutoffChiReal m (z₁ + δ₁') (z₂ + δ₂') =
          ∑ r ∈ cutoffBox4 m,
            (cc r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂)) +
             cs r * Real.sin (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂)))) ∧
      (∑ r ∈ cutoffBox4 m, (|cc r| + |cs r|)) ≤ 512 := by
  obtain ⟨c2, hc2_rep, hc2_l1⟩ := cutoffChiReal_fourier_2d m
  let α : ℤ × ℤ → ℝ := fun p => 2 * Real.pi * ((p.1 : ℝ) * δ₁ + (p.2 : ℝ) * δ₂)
  let β : ℤ × ℤ → ℝ := fun q => 2 * Real.pi * ((q.1 : ℝ) * δ₁' + (q.2 : ℝ) * δ₂')
  let cc : ℤ × ℤ → ℝ := fun r =>
    ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
      ((if (p.1 + q.1, p.2 + q.2) = r then (c2 p * c2 q / 2) * Real.cos (α p + β q) else 0) +
       (if (p.1 - q.1, p.2 - q.2) = r then (c2 p * c2 q / 2) * Real.cos (α p - β q) else 0))
  let cs : ℤ × ℤ → ℝ := fun r =>
    ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
      ((if (p.1 + q.1, p.2 + q.2) = r then -((c2 p * c2 q / 2) * Real.sin (α p + β q)) else 0) +
       (if (p.1 - q.1, p.2 - q.2) = r then -((c2 p * c2 q / 2) * Real.sin (α p - β q)) else 0))
  have hmem_add : ∀ p ∈ cutoffBox2 m, ∀ q ∈ cutoffBox2 m, (p.1 + q.1, p.2 + q.2) ∈ cutoffBox4 m := by
    intro p hp q hq
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩; rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hp2 with ⟨_, _⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hmem_sub : ∀ p ∈ cutoffBox2 m, ∀ q ∈ cutoffBox2 m, (p.1 - q.1, p.2 - q.2) ∈ cutoffBox4 m := by
    intro p hp q hq
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩; rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hp2 with ⟨_, _⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨_, _⟩; rcases Finset.mem_Icc.mp hq2 with ⟨_, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine ⟨cc, cs, ?_, ?_⟩
  · intro z₁ z₂
    rw [hc2_rep (z₁ + δ₁) (z₂ + δ₂), hc2_rep (z₁ + δ₁') (z₂ + δ₂'), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have htrig : ∀ p q : ℤ × ℤ,
        c2 p * Real.cos (2 * Real.pi * ((p.1 : ℝ) * (z₁ + δ₁) + (p.2 : ℝ) * (z₂ + δ₂))) *
          (c2 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * (z₁ + δ₁') + (q.2 : ℝ) * (z₂ + δ₂')))) =
        ((c2 p * c2 q / 2) * Real.cos (α p + β q)) *
          Real.cos (2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂)) +
        (-((c2 p * c2 q / 2) * Real.sin (α p + β q))) *
          Real.sin (2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂)) +
        (((c2 p * c2 q / 2) * Real.cos (α p - β q)) *
          Real.cos (2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂)) +
         (-((c2 p * c2 q / 2) * Real.sin (α p - β q))) *
          Real.sin (2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂))) := by
      intro p q
      set A := 2 * Real.pi * ((p.1 : ℝ) * z₁ + (p.2 : ℝ) * z₂)
      set B := 2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂)
      have h1 : 2 * Real.pi * ((p.1 : ℝ) * (z₁ + δ₁) + (p.2 : ℝ) * (z₂ + δ₂)) = A + α p := by
        dsimp only [A, α]; ring
      have h2 : 2 * Real.pi * ((q.1 : ℝ) * (z₁ + δ₁') + (q.2 : ℝ) * (z₂ + δ₂')) = B + β q := by
        dsimp only [B, β]; ring
      have h3 : 2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂) = A + B := by
        dsimp only [A, B]; push_cast; ring
      have h4 : 2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂) = A - B := by
        dsimp only [A, B]; push_cast; ring
      rw [h1, h2, h3, h4]
      have hprod : Real.cos (A + α p) * Real.cos (B + β q) =
          (Real.cos ((A + B) + (α p + β q)) + Real.cos ((A - B) + (α p - β q))) / 2 := by
        have hp : (A + α p) + (B + β q) = (A + B) + (α p + β q) := by ring
        have hm : (A + α p) - (B + β q) = (A - B) + (α p - β q) := by ring
        have hcA := Real.cos_add (A + α p) (B + β q)
        have hcS := Real.cos_sub (A + α p) (B + β q)
        rw [hp] at hcA; rw [hm] at hcS; linarith
      have hc1 := Real.cos_add (A + B) (α p + β q)
      have hc2 := Real.cos_add (A - B) (α p - β q)
      calc c2 p * Real.cos (A + α p) * (c2 q * Real.cos (B + β q))
          = (c2 p * c2 q) * (Real.cos (A + α p) * Real.cos (B + β q)) := by ring
        _ = (c2 p * c2 q / 2) * (Real.cos ((A + B) + (α p + β q)) + Real.cos ((A - B) + (α p - β q))) := by
            rw [hprod]; ring
        _ = _ := by rw [hc1, hc2]; ring
    simp_rw [htrig]
    symm
    rw [Finset.sum_add_distrib]
    dsimp only [cc, cs]
    simp_rw [Finset.sum_mul]
    have hswap1 :
        (∑ r ∈ cutoffBox4 m, ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
          ((if (p.1 + q.1, p.2 + q.2) = r then (c2 p * c2 q / 2) * Real.cos (α p + β q) else 0) +
           (if (p.1 - q.1, p.2 - q.2) = r then (c2 p * c2 q / 2) * Real.cos (α p - β q) else 0)) *
            Real.cos (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))) =
        ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
          (((c2 p * c2 q / 2) * Real.cos (α p + β q)) *
            Real.cos (2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂)) +
           ((c2 p * c2 q / 2) * Real.cos (α p - β q)) *
            Real.cos (2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂))) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq => ?_
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq (cutoffBox4 m) (p.1 + q.1, p.2 + q.2),
          Finset.sum_ite_eq (cutoffBox4 m) (p.1 - q.1, p.2 - q.2),
          ite_eq_left_iff.mpr (fun h => absurd (hmem_add p hp q hq) h),
          ite_eq_left_iff.mpr (fun h => absurd (hmem_sub p hp q hq) h)]
    have hswap2 :
        (∑ r ∈ cutoffBox4 m, ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
          ((if (p.1 + q.1, p.2 + q.2) = r then -((c2 p * c2 q / 2) * Real.sin (α p + β q)) else 0) +
           (if (p.1 - q.1, p.2 - q.2) = r then -((c2 p * c2 q / 2) * Real.sin (α p - β q)) else 0)) *
            Real.sin (2 * Real.pi * ((r.1 : ℝ) * z₁ + (r.2 : ℝ) * z₂))) =
        ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
          ((-((c2 p * c2 q / 2) * Real.sin (α p + β q))) *
            Real.sin (2 * Real.pi * ((((p.1 + q.1 : ℤ) : ℝ)) * z₁ + (((p.2 + q.2 : ℤ) : ℝ)) * z₂)) +
           (-((c2 p * c2 q / 2) * Real.sin (α p - β q))) *
            Real.sin (2 * Real.pi * ((((p.1 - q.1 : ℤ) : ℝ)) * z₁ + (((p.2 - q.2 : ℤ) : ℝ)) * z₂))) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq => ?_
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq (cutoffBox4 m) (p.1 + q.1, p.2 + q.2),
          Finset.sum_ite_eq (cutoffBox4 m) (p.1 - q.1, p.2 - q.2),
          ite_eq_left_iff.mpr (fun h => absurd (hmem_add p hp q hq) h),
          ite_eq_left_iff.mpr (fun h => absurd (hmem_sub p hp q hq) h)]
    rw [hswap1, hswap2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  · have hc_le : ∀ x : ℝ, |Real.cos x| ≤ 1 := Real.abs_cos_le_one
    have hs_le : ∀ x : ℝ, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
    have hsum_c : (∑ r ∈ cutoffBox4 m, |cc r|) ≤ 256 := by
      calc (∑ r ∈ cutoffBox4 m, |cc r|)
          ≤ ∑ r ∈ cutoffBox4 m, ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
              ((if (p.1 + q.1, p.2 + q.2) = r then |c2 p * c2 q / 2| else 0) +
               (if (p.1 - q.1, p.2 - q.2) = r then |c2 p * c2 q / 2| else 0)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            dsimp only [cc]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ =>
                (abs_add_le _ _).trans (add_le_add ?_ ?_)))
            · split_ifs
              · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hc_le _)
              · simp
            · split_ifs
              · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hc_le _)
              · simp
        _ = ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m, ∑ r ∈ cutoffBox4 m,
              ((if (p.1 + q.1, p.2 + q.2) = r then |c2 p * c2 q / 2| else 0) +
               (if (p.1 - q.1, p.2 - q.2) = r then |c2 p * c2 q / 2| else 0)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ ≤ ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m, (|c2 p * c2 q / 2| + |c2 p * c2 q / 2|) := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
            gcongr <;> (split_ifs; exact le_rfl; exact abs_nonneg _)
        _ = (∑ p ∈ cutoffBox2 m, |c2 p|) * (∑ q ∈ cutoffBox2 m, |c2 q|) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        _ ≤ 16 * 16 := mul_le_mul hc2_l1 hc2_l1 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
        _ = 256 := by norm_num
    have hsum_s : (∑ r ∈ cutoffBox4 m, |cs r|) ≤ 256 := by
      calc (∑ r ∈ cutoffBox4 m, |cs r|)
          ≤ ∑ r ∈ cutoffBox4 m, ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m,
              ((if (p.1 + q.1, p.2 + q.2) = r then |c2 p * c2 q / 2| else 0) +
               (if (p.1 - q.1, p.2 - q.2) = r then |c2 p * c2 q / 2| else 0)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            dsimp only [cs]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ =>
                (abs_add_le _ _).trans (add_le_add ?_ ?_)))
            · split_ifs
              · rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hs_le _)
              · simp
            · split_ifs
              · rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hs_le _)
              · simp
        _ = ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m, ∑ r ∈ cutoffBox4 m,
              ((if (p.1 + q.1, p.2 + q.2) = r then |c2 p * c2 q / 2| else 0) +
               (if (p.1 - q.1, p.2 - q.2) = r then |c2 p * c2 q / 2| else 0)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ ≤ ∑ p ∈ cutoffBox2 m, ∑ q ∈ cutoffBox2 m, (|c2 p * c2 q / 2| + |c2 p * c2 q / 2|) := by
            refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
            gcongr <;> (split_ifs; exact le_rfl; exact abs_nonneg _)
        _ = (∑ p ∈ cutoffBox2 m, |c2 p|) * (∑ q ∈ cutoffBox2 m, |c2 q|) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        _ ≤ 16 * 16 := mul_le_mul hc2_l1 hc2_l1 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
        _ = 256 := by norm_num
    rw [Finset.sum_add_distrib]; linarith

/-- Grid orthogonality helper on `Fin L × Fin L` for nonzero `q` with `|q.1| < L, |q.2| < L`. -/
private lemma grid_cos_sin_zero_of_lt {L : ℕ} (hL : 0 < L) (q : ℤ × ℤ)
    (hq1 : |q.1| < (L : ℤ)) (hq2 : |q.2| < (L : ℤ)) (hne : q ≠ (0, 0)) :
    (∑ c : Fin L × Fin L,
      Real.cos (2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ))) = 0 ∧
    (∑ c : Fin L × Fin L,
      Real.sin (2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ))) = 0 := by
  have hndiv : ¬((L : ℤ) ∣ q.1 ∧ (L : ℤ) ∣ q.2) := by
    rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    have hL_pos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have hk1_0 : k1 = 0 := by
      rw [hk1, abs_mul, abs_of_pos hL_pos] at hq1
      have h1 : |k1| = 0 := by nlinarith [abs_nonneg k1]
      exact abs_eq_zero.mp h1
    have hk2_0 : k2 = 0 := by
      rw [hk2, abs_mul, abs_of_pos hL_pos] at hq2
      have h2 : |k2| = 0 := by nlinarith [abs_nonneg k2]
      exact abs_eq_zero.mp h2
    exact hne (Prod.ext (by rw [hk1, hk1_0, mul_zero]) (by rw [hk2, hk2_0, mul_zero]))
  have hexp : (∑ c : Fin L × Fin L, Complex.exp (2 * Real.pi * Complex.I *
      ((q.1 : ℂ) * (c.1 : ℕ) + (q.2 : ℂ) * (c.2 : ℕ)) / (L : ℂ))) = 0 := by
    rw [sum_grid_exp_two_pi_I hL q]; simp [hndiv]
  have hre : (∑ c : Fin L × Fin L, Complex.exp (Complex.I *
      ((2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ) : ℝ) : ℂ))).re = 0 := by
    have hfun : (fun c : Fin L × Fin L => Complex.exp (Complex.I *
          ((2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ) : ℝ) : ℂ))) =
        fun c => Complex.exp (2 * Real.pi * Complex.I *
          ((q.1 : ℂ) * (c.1 : ℕ) + (q.2 : ℂ) * (c.2 : ℕ)) / (L : ℂ)) := by
      funext c; congr 1; push_cast; ring
    rw [hfun, hexp]; simp
  have him : (∑ c : Fin L × Fin L, Complex.exp (Complex.I *
      ((2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ) : ℝ) : ℂ))).im = 0 := by
    have hfun : (fun c : Fin L × Fin L => Complex.exp (Complex.I *
          ((2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ) : ℝ) : ℂ))) =
        fun c => Complex.exp (2 * Real.pi * Complex.I *
          ((q.1 : ℂ) * (c.1 : ℕ) + (q.2 : ℂ) * (c.2 : ℕ)) / (L : ℂ)) := by
      funext c; congr 1; push_cast; ring
    rw [hfun, hexp]; simp
  rw [Complex.re_sum] at hre; rw [Complex.im_sum] at him
  have hre' : (∑ c : Fin L × Fin L,
      Real.cos (2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ))) = 0 := by
    refine Eq.trans ?_ hre
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re]
  have him' : (∑ c : Fin L × Fin L,
      Real.sin (2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ))) = 0 := by
    refine Eq.trans ?_ him
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im]
  exact ⟨hre', him'⟩

/-- **Exact off-band grid annihilation for ANY shifted cutoff product**:
whenever `n ∉ cutoffBox4 m` and `|n.1| + 4m < L`, `|n.2| + 4m < L`, the `L × L` grid sum of
`cutoffChiReal m (z₁ + δ₁) (z₂ + δ₂) * cutoffChiReal m (z₁ + δ₁') (z₂ + δ₂') * cos/sin(2π n·z + α)`
vanishes IDENTICALLY! -/
public theorem grid_sum_shifted_chi_prod_trig_eq_zero {L m : ℕ} (hL : 0 < L)
    (δ₁ δ₂ δ₁' δ₂' α : ℝ) (n : ℤ × ℤ)
    (hn_out : n ∉ cutoffBox4 m)
    (hn1 : |n.1| + 4 * (m : ℤ) < (L : ℤ)) (hn2 : |n.2| + 4 * (m : ℤ) < (L : ℤ)) :
    (∑ c : Fin L × Fin L,
      cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) *
      cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂') *
      Real.cos (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 ∧
    (∑ c : Fin L × Fin L,
      cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) *
      cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂') *
      Real.sin (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 := by
  obtain ⟨cc, cs, hrep, _⟩ := cutoffChiReal_shifted_prod_fourier_2d m δ₁ δ₂ δ₁' δ₂'
  have hgrid_pm : ∀ r ∈ cutoffBox4 m,
      ((∑ c : Fin L × Fin L, Real.cos (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ))) = 0 ∧
       (∑ c : Fin L × Fin L, Real.sin (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ))) = 0) ∧
      ((∑ c : Fin L × Fin L, Real.cos (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ))) = 0 ∧
       (∑ c : Fin L × Fin L, Real.sin (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ))) = 0) := by
    intro r hr
    rcases Finset.mem_product.mp hr with ⟨hr1, hr2⟩
    rcases Finset.mem_Icc.mp hr1 with ⟨hr1l, hr1u⟩
    rcases Finset.mem_Icc.mp hr2 with ⟨hr2l, hr2u⟩
    have hne_add : (n.1 + r.1, n.2 + r.2) ≠ (0, 0) := by
      intro heq
      have h1 : n.1 = -r.1 := by have := congrArg Prod.fst heq; dsimp only at this; omega
      have h2 : n.2 = -r.2 := by have := congrArg Prod.snd heq; dsimp only at this; omega
      exact hn_out (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    have hne_sub : (n.1 - r.1, n.2 - r.2) ≠ (0, 0) := by
      intro heq
      have h1 : n.1 = r.1 := by have := congrArg Prod.fst heq; dsimp only at this; omega
      have h2 : n.2 = r.2 := by have := congrArg Prod.snd heq; dsimp only at this; omega
      exact hn_out (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    have ha1 : |n.1 + r.1| < (L : ℤ) := by
      have h1 := abs_add_le n.1 r.1; have h2 : |r.1| ≤ 4 * (m : ℤ) := abs_le.mpr ⟨by omega, by omega⟩; omega
    have ha2 : |n.2 + r.2| < (L : ℤ) := by
      have h1 := abs_add_le n.2 r.2; have h2 : |r.2| ≤ 4 * (m : ℤ) := abs_le.mpr ⟨by omega, by omega⟩; omega
    have hs1 : |n.1 - r.1| < (L : ℤ) := by
      have h1 := abs_sub n.1 r.1; have h2 : |r.1| ≤ 4 * (m : ℤ) := abs_le.mpr ⟨by omega, by omega⟩; omega
    have hs2 : |n.2 - r.2| < (L : ℤ) := by
      have h1 := abs_sub n.2 r.2; have h2 : |r.2| ≤ 4 * (m : ℤ) := abs_le.mpr ⟨by omega, by omega⟩; omega
    exact ⟨grid_cos_sin_zero_of_lt hL (n.1 + r.1, n.2 + r.2) ha1 ha2 hne_add,
      grid_cos_sin_zero_of_lt hL (n.1 - r.1, n.2 - r.2) hs1 hs2 hne_sub⟩
  have hsingle : ∀ r ∈ cutoffBox4 m,
      (∑ c : Fin L × Fin L,
        Real.cos (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
        Real.cos (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 ∧
      (∑ c : Fin L × Fin L,
        Real.sin (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
        Real.cos (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 ∧
      (∑ c : Fin L × Fin L,
        Real.cos (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
        Real.sin (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 ∧
      (∑ c : Fin L × Fin L,
        Real.sin (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
        Real.sin (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) = 0 := by
    intro r hr
    obtain ⟨⟨hca, hsa⟩, ⟨hcs, hss⟩⟩ := hgrid_pm r hr
    have hargA : ∀ c : Fin L × Fin L,
        2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) +
          2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) =
        2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ) := fun c => by
      push_cast; ring
    have hargS : ∀ c : Fin L × Fin L,
        2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) -
          2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) =
        2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ) := fun c => by
      push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hrew : ∀ c : Fin L × Fin L,
          Real.cos (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
          Real.cos (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
          (Real.cos α / 2) * Real.cos (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
          (-Real.sin α / 2) * Real.sin (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
          ((Real.cos α / 2) * Real.cos (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
           (-Real.sin α / 2) * Real.sin (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ))) := fun c => by
        rw [← hargA c, ← hargS c, Real.cos_add, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hca, hsa, hcs, hss]; ring
    · have hrew : ∀ c : Fin L × Fin L,
          Real.sin (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
          Real.cos (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
          (Real.cos α / 2) * Real.sin (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
          (Real.sin α / 2) * Real.cos (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
          ((-Real.cos α / 2) * Real.sin (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
           (-Real.sin α / 2) * Real.cos (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ))) := fun c => by
        rw [← hargA c, ← hargS c, Real.cos_add, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hca, hsa, hcs, hss]; ring
    · have hrew : ∀ c : Fin L × Fin L,
          Real.cos (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
          Real.sin (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
          (Real.cos α / 2) * Real.sin (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
          (Real.sin α / 2) * Real.cos (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
          ((Real.cos α / 2) * Real.sin (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
           (Real.sin α / 2) * Real.cos (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ))) := fun c => by
        rw [← hargA c, ← hargS c, Real.sin_add, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hca, hsa, hcs, hss]; ring
    · have hrew : ∀ c : Fin L × Fin L,
          Real.sin (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
          Real.sin (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
          (-Real.cos α / 2) * Real.cos (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
          (Real.sin α / 2) * Real.sin (2 * Real.pi * ((((n.1 + r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 + r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
          ((Real.cos α / 2) * Real.cos (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ)) +
           (-Real.sin α / 2) * Real.sin (2 * Real.pi * ((((n.1 - r.1 : ℤ) : ℝ)) * (c.1 : ℕ) + (((n.2 - r.2 : ℤ) : ℝ)) * (c.2 : ℕ)) / (L : ℝ))) := fun c => by
        rw [← hargA c, ← hargS c, Real.sin_add, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hca, hsa, hcs, hss]; ring
  constructor
  · simp_rw [hrep, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hsplit : ∀ c : Fin L × Fin L,
        (cc r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) +
         cs r * Real.sin (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))))) *
          Real.cos (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
        cc r * (Real.cos (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
          Real.cos (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
        cs r * (Real.sin (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
          Real.cos (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) :=
      fun _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [(hsingle r hr).1, (hsingle r hr).2.1]; ring
  · simp_rw [hrep, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hsplit : ∀ c : Fin L × Fin L,
        (cc r * Real.cos (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) +
         cs r * Real.sin (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))))) *
          Real.sin (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α) =
        cc r * (Real.cos (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
          Real.sin (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) +
        cs r * (Real.sin (2 * Real.pi * ((r.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (r.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))) *
          Real.sin (2 * Real.pi * ((n.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (n.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) + α)) :=
      fun _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [(hsingle r hr).2.2.1, (hsingle r hr).2.2.2]; ring

/-! ### 2. Exact Off-Band Vanishing of Actual Physical Contact Inner Products -/

/-- Frequency coordinate bound `|k.1| + |l.1| ≤ K_cut / π` for `k, l ∈ halfAnnulusInt M_cut K_cut`. -/
public lemma halfAnnulus_coord_add_le {M_cut K_cut : ℝ} (hK : 0 ≤ K_cut)
    {k l : ℤ × ℤ} (hk : k ∈ halfAnnulusInt M_cut K_cut) (hl : l ∈ halfAnnulusInt M_cut K_cut) :
    ((|k.1 + l.1| : ℤ) : ℝ) ≤ K_cut / Real.pi ∧
    ((|k.2 + l.2| : ℤ) : ℝ) ≤ K_cut / Real.pi ∧
    ((|k.1 - l.1| : ℤ) : ℝ) ≤ K_cut / Real.pi ∧
    ((|k.2 - l.2| : ℤ) : ℝ) ≤ K_cut / Real.pi := by
  have h1 : ∀ p ∈ halfAnnulusInt M_cut K_cut, |(p.1 : ℝ)| ≤ K_cut / (2 * Real.pi) ∧ |(p.2 : ℝ)| ≤ K_cut / (2 * Real.pi) := by
    intro p hp
    have hle := mem_halfAnnulusInt_le_K hK hp
    rw [freq2PiNorm_eq_norm2Pi] at hle; unfold norm2Pi at hle
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hrt : Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ K_cut / (2 * Real.pi) := (le_div_iff₀ h2pi).mpr (by linarith)
    refine ⟨?_, ?_⟩
    · calc |(p.1 : ℝ)| = Real.sqrt ((p.1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.2 : ℝ)])
        _ ≤ K_cut / (2 * Real.pi) := hrt
    · calc |(p.2 : ℝ)| = Real.sqrt ((p.2 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (p.1 : ℝ)])
        _ ≤ K_cut / (2 * Real.pi) := hrt
  have hk1 := h1 k hk; have hl1 := h1 l hl
  have hhalf : K_cut / (2 * Real.pi) + K_cut / (2 * Real.pi) = K_cut / Real.pi := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · push_cast; linarith [abs_add_le (k.1 : ℝ) (l.1 : ℝ), hk1.1, hl1.1, hhalf]
  · push_cast; linarith [abs_add_le (k.2 : ℝ) (l.2 : ℝ), hk1.2, hl1.2, hhalf]
  · push_cast; linarith [abs_sub (k.1 : ℝ) (l.1 : ℝ), hk1.1, hl1.1, hhalf]
  · push_cast; linarith [abs_sub (k.2 : ℝ) (l.2 : ℝ), hk1.2, hl1.2, hhalf]

/-- **All four actual physical contact inner products vanish identically off-band (`¬ InCutoffBand m k l`)!** -/
public theorem physActual_inner_eq_zero_of_not_band
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hK : 0 ≤ K_cut) (halias : K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ))
    (i j : OrderedModeIdx M M_cut K_cut)
    (hfar : ¬ InCutoffBand m i.2.2.1 j.2.2.1) :
    (∑ idx : CellNoiseIdx M L, physActualU M T R L m i idx * physActualU M T R L m j idx) = 0 ∧
    (∑ idx : CellNoiseIdx M L, physActualV M T A₁ A₂ R L m i idx * physActualV M T A₁ A₂ R L m j idx) = 0 ∧
    (∑ idx : CellNoiseIdx M L, physActualV M T A₁ A₂ R L m i idx * physActualU M T R L m j idx) = 0 ∧
    (∑ idx : CellNoiseIdx M L, physActualU M T R L m i idx * physActualV M T A₁ A₂ R L m j idx) = 0 := by
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  set k := i.2.2.1; set l := j.2.2.1
  have hk_out_sub : (k.1 - l.1, k.2 - l.2) ∉ cutoffBox4 m := fun h => hfar (Or.inl h)
  have hk_out_add : (k.1 + l.1, k.2 + l.2) ∉ cutoffBox4 m := fun h => hfar (Or.inr h)
  have hcb := halfAnnulus_coord_add_le hK i.2.2.2 j.2.2.2
  have hlt_int : ∀ z : ℤ, ((|z| : ℤ) : ℝ) ≤ K_cut / Real.pi → |z| + 4 * (m : ℤ) < (L : ℤ) := fun z hz => by
    have hreal : ((|z| : ℤ) : ℝ) + 4 * (m : ℝ) < (L : ℝ) := by linarith
    have hcast : ((|z| + 4 * (m : ℤ) : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_mul, show ((4 : ℤ) : ℝ) = 4 by norm_num, Int.cast_natCast, Int.cast_natCast]
      exact hreal
    exact_mod_cast hcast
  have ha1 := hlt_int (k.1 + l.1) hcb.1; have ha2 := hlt_int (k.2 + l.2) hcb.2.1
  have hs1 := hlt_int (k.1 - l.1) hcb.2.2.1; have hs2 := hlt_int (k.2 - l.2) hcb.2.2.2
  -- Helper: for ANY shifts `δ₁, δ₂, δ₁', δ₂'` and ANY pair of real modes (F or G), the `c`-sum is 0!
  have hmode_prod_zero : ∀ (δ₁ δ₂ δ₁' δ₂' : ℝ) (b1 b2 : Bool),
      let φ1 : Fin L × Fin L → ℝ := fun c => if b1 then discreteRealMode L k i.2.1 c else discreteRealModeOpp L k i.2.1 c
      let φ2 : Fin L × Fin L → ℝ := fun c => if b2 then discreteRealMode L l j.2.1 c else discreteRealModeOpp L l j.2.1 c
      ∑ c : Fin L × Fin L,
        cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) *
        cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂') *
        (φ1 c * φ2 c) = 0 := by
    intro δ₁ δ₂ δ₁' δ₂' b1 b2 φ1 φ2
    have hzero_add :
        (∑ c : Fin L × Fin L,
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) *
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂') *
          Real.cos (2 * Real.pi * ((((k.1 + l.1 : ℤ) : ℝ)) * ((c.1.1 : ℝ) / (L : ℝ)) + (((k.2 + l.2 : ℤ) : ℝ)) * ((c.2.1 : ℝ) / (L : ℝ))))) = 0 ∧
        (∑ c : Fin L × Fin L,
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) *
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂') *
          Real.sin (2 * Real.pi * ((((k.1 + l.1 : ℤ) : ℝ)) * ((c.1.1 : ℝ) / (L : ℝ)) + (((k.2 + l.2 : ℤ) : ℝ)) * ((c.2.1 : ℝ) / (L : ℝ))))) = 0 := by
      simpa only [add_zero] using
        grid_sum_shifted_chi_prod_trig_eq_zero hL δ₁ δ₂ δ₁' δ₂' 0 (k.1 + l.1, k.2 + l.2) hk_out_add ha1 ha2
    have hzero_sub :
        (∑ c : Fin L × Fin L,
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) *
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂') *
          Real.cos (2 * Real.pi * ((((k.1 - l.1 : ℤ) : ℝ)) * ((c.1.1 : ℝ) / (L : ℝ)) + (((k.2 - l.2 : ℤ) : ℝ)) * ((c.2.1 : ℝ) / (L : ℝ))))) = 0 ∧
        (∑ c : Fin L × Fin L,
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) *
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂') *
          Real.sin (2 * Real.pi * ((((k.1 - l.1 : ℤ) : ℝ)) * ((c.1.1 : ℝ) / (L : ℝ)) + (((k.2 - l.2 : ℤ) : ℝ)) * ((c.2.1 : ℝ) / (L : ℝ))))) = 0 := by
      simpa only [add_zero] using
        grid_sum_shifted_chi_prod_trig_eq_zero hL δ₁ δ₂ δ₁' δ₂' 0 (k.1 - l.1, k.2 - l.2) hk_out_sub hs1 hs2
    have hcs_prod : ∀ (s1 s2 : Bool) (c : Fin L × Fin L),
        let θk : ℝ := 2 * Real.pi * ((k.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (k.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))
        let θl : ℝ := 2 * Real.pi * ((l.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (l.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))
        let θa : ℝ := 2 * Real.pi * ((((k.1 + l.1 : ℤ) : ℝ)) * ((c.1.1 : ℝ) / (L : ℝ)) + (((k.2 + l.2 : ℤ) : ℝ)) * ((c.2.1 : ℝ) / (L : ℝ)))
        let θs : ℝ := 2 * Real.pi * ((((k.1 - l.1 : ℤ) : ℝ)) * ((c.1.1 : ℝ) / (L : ℝ)) + (((k.2 - l.2 : ℤ) : ℝ)) * ((c.2.1 : ℝ) / (L : ℝ)))
        (if s1 then Real.sin θk else Real.cos θk) * (if s2 then Real.sin θl else Real.cos θl) =
          if s1 = false ∧ s2 = false then (Real.cos θa + Real.cos θs) / 2
          else if s1 = true ∧ s2 = true then (Real.cos θs - Real.cos θa) / 2
          else if s1 = true ∧ s2 = false then (Real.sin θa + Real.sin θs) / 2
          else (Real.sin θa - Real.sin θs) / 2 := by
      intro s1 s2 c θk θl θa θs
      have hA : θa = θk + θl := by dsimp only [θa, θk, θl]; push_cast; ring
      have hS : θs = θk - θl := by dsimp only [θs, θk, θl]; push_cast; ring
      rw [hA, hS]
      cases s1 <;> cases s2 <;> simp [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    have htrig_zero : ∀ (s1 s2 : Bool),
        ∑ c : Fin L × Fin L,
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) *
          cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂') *
          ((if s1 then Real.sin (2 * Real.pi * ((k.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (k.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))))
            else Real.cos (2 * Real.pi * ((k.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (k.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))))) *
           (if s2 then Real.sin (2 * Real.pi * ((l.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (l.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))))
            else Real.cos (2 * Real.pi * ((l.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (l.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))))) = 0 := by
      intro s1 s2
      simp_rw [hcs_prod s1 s2]
      cases s1 <;> cases s2 <;> simp only [↓reduceIte, and_self, and_false, false_and, Bool.false_eq_true, Bool.true_eq_false]
      · have h1 : ∀ (a b c : ℝ), a * ((b + c) / 2) = (a * b + a * c) / 2 := fun _ _ _ => by ring
        simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hzero_add.1, hzero_sub.1]; ring
      · have h1 : ∀ (a b c : ℝ), a * ((b - c) / 2) = (a * b - a * c) / 2 := fun _ _ _ => by ring
        simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, hzero_add.2, hzero_sub.2]; ring
      · have h1 : ∀ (a b c : ℝ), a * ((b + c) / 2) = (a * b + a * c) / 2 := fun _ _ _ => by ring
        simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hzero_add.2, hzero_sub.2]; ring
      · have h1 : ∀ (a b c : ℝ), a * ((b - c) / 2) = (a * b - a * c) / 2 := fun _ _ _ => by ring
        simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, hzero_sub.1, hzero_add.1]; ring
    -- Reduce `φ1 c * φ2 c` to `± 2 * (sin/cos) * (sin/cos)`!
    have hθ_rew : ∀ (q : ℤ × ℤ) (c : Fin L × Fin L),
        2 * Real.pi * ((q.1 : ℝ) * (c.1 : ℕ) + (q.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ) =
        2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ))) := fun q c => by ring
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpp : ∀ (x y z : ℝ), x * ((Real.sqrt 2 * y) * (Real.sqrt 2 * z)) = 2 * (x * (y * z)) := fun x y z => by
      calc _ = (Real.sqrt 2 * Real.sqrt 2) * (x * (y * z)) := by ring
        _ = 2 * (x * (y * z)) := by rw [hsq2]
    have htrig_ff := htrig_zero false false; simp only [Bool.false_eq_true, ↓reduceIte] at htrig_ff
    have htrig_ft := htrig_zero false true; simp only [Bool.false_eq_true, ↓reduceIte] at htrig_ft
    have htrig_tf := htrig_zero true false; simp only [Bool.false_eq_true, ↓reduceIte] at htrig_tf
    have htrig_tt := htrig_zero true true; simp only [↓reduceIte] at htrig_tt
    cases b1 <;> cases b2 <;> cases hi : i.2.1 <;> cases hj : j.2.1 <;>
      simp only [φ1, φ2, ↓reduceIte, Bool.false_eq_true, discreteRealMode, discreteRealModeOpp, hi, hj, hθ_rew,
        neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib,
        hpp, ← Finset.mul_sum, htrig_ff, htrig_ft, htrig_tf, htrig_tt, mul_zero, neg_zero]
  -- Helper: any product of `physActualU`/`physActualV` at fixed `(μ, b)` is a linear combination of `hmode_prod_zero`!
  let δ : ℝ := (2 * ((R * L : ℕ) : ℝ))⁻¹
  have hchi_comb_zero : ∀ (μ : Fin 2) (c1 c2 c3 c4 : ℝ) (b1 b2 : Bool),
      let φ1 : Fin L × Fin L → ℝ := fun c => if b1 then discreteRealMode L k i.2.1 c else discreteRealModeOpp L k i.2.1 c
      let φ2 : Fin L × Fin L → ℝ := fun c => if b2 then discreteRealMode L l j.2.1 c else discreteRealModeOpp L l j.2.1 c
      (∑ c : Fin L × Fin L,
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
        let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
        let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
        (c1 * χp + c2 * χm) * (c3 * χp + c4 * χm) * (φ1 c * φ2 c)) = 0 := by
    intro μ c1 c2 c3 c4 b1 b2 φ1 φ2
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte]
      have hrew : ∀ c : Fin L × Fin L,
          let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
          (c1 * cutoffChiReal m (z₁ + δ) z₂ + c2 * cutoffChiReal m (z₁ - δ) z₂) *
          (c3 * cutoffChiReal m (z₁ + δ) z₂ + c4 * cutoffChiReal m (z₁ - δ) z₂) * (φ1 c * φ2 c) =
          (c1 * c3) * (cutoffChiReal m (z₁ + δ) (z₂ + 0) * cutoffChiReal m (z₁ + δ) (z₂ + 0) * (φ1 c * φ2 c)) +
          (c1 * c4) * (cutoffChiReal m (z₁ + δ) (z₂ + 0) * cutoffChiReal m (z₁ + -δ) (z₂ + 0) * (φ1 c * φ2 c)) +
          ((c2 * c3) * (cutoffChiReal m (z₁ + -δ) (z₂ + 0) * cutoffChiReal m (z₁ + δ) (z₂ + 0) * (φ1 c * φ2 c)) +
           (c2 * c4) * (cutoffChiReal m (z₁ + -δ) (z₂ + 0) * cutoffChiReal m (z₁ + -δ) (z₂ + 0) * (φ1 c * φ2 c))) := fun c => by
        simp only [add_zero, sub_eq_add_neg]; ring
      have hz := fun d1 d2 d1' d2' => hmode_prod_zero d1 d2 d1' d2' b1 b2
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hz, hz, hz, hz]; ring
    · simp only [hμ, ↓reduceIte]
      have hrew : ∀ c : Fin L × Fin L,
          let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
          (c1 * cutoffChiReal m z₁ (z₂ + δ) + c2 * cutoffChiReal m z₁ (z₂ - δ)) *
          (c3 * cutoffChiReal m z₁ (z₂ + δ) + c4 * cutoffChiReal m z₁ (z₂ - δ)) * (φ1 c * φ2 c) =
          (c1 * c3) * (cutoffChiReal m (z₁ + 0) (z₂ + δ) * cutoffChiReal m (z₁ + 0) (z₂ + δ) * (φ1 c * φ2 c)) +
          (c1 * c4) * (cutoffChiReal m (z₁ + 0) (z₂ + δ) * cutoffChiReal m (z₁ + 0) (z₂ + -δ) * (φ1 c * φ2 c)) +
          ((c2 * c3) * (cutoffChiReal m (z₁ + 0) (z₂ + -δ) * cutoffChiReal m (z₁ + 0) (z₂ + δ) * (φ1 c * φ2 c)) +
           (c2 * c4) * (cutoffChiReal m (z₁ + 0) (z₂ + -δ) * cutoffChiReal m (z₁ + 0) (z₂ + -δ) * (φ1 c * φ2 c))) := fun c => by
        simp only [add_zero, sub_eq_add_neg]; ring
      have hz := fun d1 d2 d1' d2' => hmode_prod_zero d1 d2 d1' d2' b1 b2
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hz, hz, hz, hz]; ring
  -- Now finish all four inner products by summing `c` FIRST!
  have hsum_c_first : ∀ f : CellNoiseIdx M L → ℝ,
      (∀ μ b, ∑ c : Fin L × Fin L, f (c, (μ, b)) = 0) → ∑ idx : CellNoiseIdx M L, f idx = 0 := fun f hf => by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => hf p.1 p.2
  refine ⟨hsum_c_first _ fun μ b => ?_, hsum_c_first _ fun μ b => ?_,
          hsum_c_first _ fun μ b => ?_, hsum_c_first _ fun μ b => ?_⟩
  · simp_rw [physActualU_eq_split M T horth hR hL]
    by_cases hbi : b = i.1
    · by_cases hbj : b = j.1
      · subst hbi
        simp only [hbj, ↓reduceIte]
        let S : ℕ := R * L
        set αi := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)) / norm2Pi k
        set βi := Real.cos (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)) / norm2Pi k
        set αj := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) / (S : ℝ)) / norm2Pi l
        set βj := Real.cos (Real.pi * (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) / (S : ℝ)) / norm2Pi l
        have hrew : ∀ c : Fin L × Fin L,
            let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
            let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
            let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
            ((L : ℝ)⁻¹ * (((χp + χm) / 2 * αi) * (-discreteRealModeOpp L k i.2.1 c) + ((S : ℝ) * (χp - χm) * βi) * discreteRealMode L k i.2.1 c)) *
            ((L : ℝ)⁻¹ * (((χp + χm) / 2 * αj) * (-discreteRealModeOpp L l j.2.1 c) + ((S : ℝ) * (χp - χm) * βj) * discreteRealMode L l j.2.1 c)) =
            ((L : ℝ) ^ 2)⁻¹ * (
              ((αi / 2 * χp + αi / 2 * χm) * (αj / 2 * χp + αj / 2 * χm) * (discreteRealModeOpp L k i.2.1 c * discreteRealModeOpp L l j.2.1 c)) +
              ((-(αi / 2) * χp + -(αi / 2) * χm) * (((S : ℝ) * βj) * χp + -((S : ℝ) * βj) * χm) * (discreteRealModeOpp L k i.2.1 c * discreteRealMode L l j.2.1 c)) +
              ((((S : ℝ) * βi) * χp + -((S : ℝ) * βi) * χm) * (-(αj / 2) * χp + -(αj / 2) * χm) * (discreteRealMode L k i.2.1 c * discreteRealModeOpp L l j.2.1 c)) +
              ((((S : ℝ) * βi) * χp + -((S : ℝ) * βi) * χm) * (((S : ℝ) * βj) * χp + -((S : ℝ) * βj) * χm) * (discreteRealMode L k i.2.1 c * discreteRealMode L l j.2.1 c))) := fun c => by
          rw [← inv_pow]; ring
        rw [Finset.sum_congr rfl fun c _ => hrew c, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have z1 := hchi_comb_zero μ (αi / 2) (αi / 2) (αj / 2) (αj / 2) false false
        have z2 := hchi_comb_zero μ (-(αi / 2)) (-(αi / 2)) ((S : ℝ) * βj) (-((S : ℝ) * βj)) false true
        have z3 := hchi_comb_zero μ ((S : ℝ) * βi) (-((S : ℝ) * βi)) (-(αj / 2)) (-(αj / 2)) true false
        have z4 := hchi_comb_zero μ ((S : ℝ) * βi) (-((S : ℝ) * βi)) ((S : ℝ) * βj) (-((S : ℝ) * βj)) true true
        simp only [Bool.false_eq_true, ↓reduceIte] at z1 z2 z3 z4
        rw [z1, z2, z3, z4]; ring
      · simp only [hbj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp [hbi]
  · simp_rw [physActualV_eq_split M T A₁ A₂ hR hL]
    let S : ℕ := R * L
    set ci := frobInner (T b) (physModeGColor M T A₁ A₂ i)
    set cj := frobInner (T b) (physModeGColor M T A₁ A₂ j)
    set αi := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)) / norm2Pi k ^ 2
    set βi := Real.cos (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)) / norm2Pi k ^ 2
    set αj := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) / (S : ℝ)) / norm2Pi l ^ 2
    set βj := Real.cos (Real.pi * (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) / (S : ℝ)) / norm2Pi l ^ 2
    have hrew : ∀ c : Fin L × Fin L,
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
        let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
        ((L : ℝ)⁻¹ * ci * (((χp + χm) / 2 * αi) * discreteRealMode L k i.2.1 c + ((S : ℝ) * (χp - χm) * βi) * discreteRealModeOpp L k i.2.1 c)) *
        ((L : ℝ)⁻¹ * cj * (((χp + χm) / 2 * αj) * discreteRealMode L l j.2.1 c + ((S : ℝ) * (χp - χm) * βj) * discreteRealModeOpp L l j.2.1 c)) =
        (((L : ℝ) ^ 2)⁻¹ * ci * cj) * (
          ((αi / 2 * χp + αi / 2 * χm) * (αj / 2 * χp + αj / 2 * χm) * (discreteRealMode L k i.2.1 c * discreteRealMode L l j.2.1 c)) +
          ((αi / 2 * χp + αi / 2 * χm) * (((S : ℝ) * βj) * χp + -((S : ℝ) * βj) * χm) * (discreteRealMode L k i.2.1 c * discreteRealModeOpp L l j.2.1 c)) +
          ((((S : ℝ) * βi) * χp + -((S : ℝ) * βi) * χm) * (αj / 2 * χp + αj / 2 * χm) * (discreteRealModeOpp L k i.2.1 c * discreteRealMode L l j.2.1 c)) +
          ((((S : ℝ) * βi) * χp + -((S : ℝ) * βi) * χm) * (((S : ℝ) * βj) * χp + -((S : ℝ) * βj) * χm) * (discreteRealModeOpp L k i.2.1 c * discreteRealModeOpp L l j.2.1 c))) := fun c => by
      rw [← inv_pow]; ring
    rw [Finset.sum_congr rfl fun c _ => hrew c, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have z1 := hchi_comb_zero μ (αi / 2) (αi / 2) (αj / 2) (αj / 2) true true
    have z2 := hchi_comb_zero μ (αi / 2) (αi / 2) ((S : ℝ) * βj) (-((S : ℝ) * βj)) true false
    have z3 := hchi_comb_zero μ ((S : ℝ) * βi) (-((S : ℝ) * βi)) (αj / 2) (αj / 2) false true
    have z4 := hchi_comb_zero μ ((S : ℝ) * βi) (-((S : ℝ) * βi)) ((S : ℝ) * βj) (-((S : ℝ) * βj)) false false
    simp only [Bool.false_eq_true, ↓reduceIte] at z1 z2 z3 z4
    rw [z1, z2, z3, z4]; ring
  · simp_rw [physActualV_eq_split M T A₁ A₂ hR hL, physActualU_eq_split M T horth hR hL]
    by_cases hbj : b = j.1
    · subst hbj
      simp only [↓reduceIte]
      let S : ℕ := R * L
      set ci := frobInner (T j.1) (physModeGColor M T A₁ A₂ i)
      set αi := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)) / norm2Pi k ^ 2
      set βi := Real.cos (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)) / norm2Pi k ^ 2
      set αj := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) / (S : ℝ)) / norm2Pi l
      set βj := Real.cos (Real.pi * (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) / (S : ℝ)) / norm2Pi l
      have hrew : ∀ c : Fin L × Fin L,
          let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
          let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
          let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
          ((L : ℝ)⁻¹ * ci * (((χp + χm) / 2 * αi) * discreteRealMode L k i.2.1 c + ((S : ℝ) * (χp - χm) * βi) * discreteRealModeOpp L k i.2.1 c)) *
          ((L : ℝ)⁻¹ * (((χp + χm) / 2 * αj) * (-discreteRealModeOpp L l j.2.1 c) + ((S : ℝ) * (χp - χm) * βj) * discreteRealMode L l j.2.1 c)) =
          (((L : ℝ) ^ 2)⁻¹ * ci) * (
            ((αi / 2 * χp + αi / 2 * χm) * (-(αj / 2) * χp + -(αj / 2) * χm) * (discreteRealMode L k i.2.1 c * discreteRealModeOpp L l j.2.1 c)) +
            ((αi / 2 * χp + αi / 2 * χm) * (((S : ℝ) * βj) * χp + -((S : ℝ) * βj) * χm) * (discreteRealMode L k i.2.1 c * discreteRealMode L l j.2.1 c)) +
            ((((S : ℝ) * βi) * χp + -((S : ℝ) * βi) * χm) * (-(αj / 2) * χp + -(αj / 2) * χm) * (discreteRealModeOpp L k i.2.1 c * discreteRealModeOpp L l j.2.1 c)) +
            ((((S : ℝ) * βi) * χp + -((S : ℝ) * βi) * χm) * (((S : ℝ) * βj) * χp + -((S : ℝ) * βj) * χm) * (discreteRealModeOpp L k i.2.1 c * discreteRealMode L l j.2.1 c))) := fun c => by
        rw [← inv_pow]; ring
      rw [Finset.sum_congr rfl fun c _ => hrew c, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have z1 := hchi_comb_zero μ (αi / 2) (αi / 2) (-(αj / 2)) (-(αj / 2)) true false
      have z2 := hchi_comb_zero μ (αi / 2) (αi / 2) ((S : ℝ) * βj) (-((S : ℝ) * βj)) true true
      have z3 := hchi_comb_zero μ ((S : ℝ) * βi) (-((S : ℝ) * βi)) (-(αj / 2)) (-(αj / 2)) false false
      have z4 := hchi_comb_zero μ ((S : ℝ) * βi) (-((S : ℝ) * βi)) ((S : ℝ) * βj) (-((S : ℝ) * βj)) false true
      simp only [Bool.false_eq_true, ↓reduceIte] at z1 z2 z3 z4
      rw [z1, z2, z3, z4]; ring
    · simp [hbj]
  · simp_rw [physActualU_eq_split M T horth hR hL, physActualV_eq_split M T A₁ A₂ hR hL]
    by_cases hbi : b = i.1
    · subst hbi
      simp only [↓reduceIte]
      let S : ℕ := R * L
      set cj := frobInner (T i.1) (physModeGColor M T A₁ A₂ j)
      set αi := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)) / norm2Pi k
      set βi := Real.cos (Real.pi * (if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)) / (S : ℝ)) / norm2Pi k
      set αj := 2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) / (S : ℝ)) / norm2Pi l ^ 2
      set βj := Real.cos (Real.pi * (if μ = 0 then (l.1 : ℝ) else (l.2 : ℝ)) / (S : ℝ)) / norm2Pi l ^ 2
      have hrew : ∀ c : Fin L × Fin L,
          let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ); let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
          let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
          let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
          ((L : ℝ)⁻¹ * (((χp + χm) / 2 * αi) * (-discreteRealModeOpp L k i.2.1 c) + ((S : ℝ) * (χp - χm) * βi) * discreteRealMode L k i.2.1 c)) *
          ((L : ℝ)⁻¹ * cj * (((χp + χm) / 2 * αj) * discreteRealMode L l j.2.1 c + ((S : ℝ) * (χp - χm) * βj) * discreteRealModeOpp L l j.2.1 c)) =
          (((L : ℝ) ^ 2)⁻¹ * cj) * (
            ((-(αi / 2) * χp + -(αi / 2) * χm) * (αj / 2 * χp + αj / 2 * χm) * (discreteRealModeOpp L k i.2.1 c * discreteRealMode L l j.2.1 c)) +
            ((-(αi / 2) * χp + -(αi / 2) * χm) * (((S : ℝ) * βj) * χp + -((S : ℝ) * βj) * χm) * (discreteRealModeOpp L k i.2.1 c * discreteRealModeOpp L l j.2.1 c)) +
            ((((S : ℝ) * βi) * χp + -((S : ℝ) * βi) * χm) * (αj / 2 * χp + αj / 2 * χm) * (discreteRealMode L k i.2.1 c * discreteRealMode L l j.2.1 c)) +
            ((((S : ℝ) * βi) * χp + -((S : ℝ) * βi) * χm) * (((S : ℝ) * βj) * χp + -((S : ℝ) * βj) * χm) * (discreteRealMode L k i.2.1 c * discreteRealModeOpp L l j.2.1 c))) := fun c => by
        rw [← inv_pow]; ring
      rw [Finset.sum_congr rfl fun c _ => hrew c, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have z1 := hchi_comb_zero μ (-(αi / 2)) (-(αi / 2)) (αj / 2) (αj / 2) false true
      have z2 := hchi_comb_zero μ (-(αi / 2)) (-(αi / 2)) ((S : ℝ) * βj) (-((S : ℝ) * βj)) false false
      have z3 := hchi_comb_zero μ ((S : ℝ) * βi) (-((S : ℝ) * βi)) (αj / 2) (αj / 2) true true
      have z4 := hchi_comb_zero μ ((S : ℝ) * βi) (-((S : ℝ) * βi)) ((S : ℝ) * βj) (-((S : ℝ) * βj)) true false
      simp only [Bool.false_eq_true, ↓reduceIte] at z1 z2 z3 z4
      rw [z1, z2, z3, z4]; ring
    · simp [hbi]

/-! ### 3. Unified Paired-Band Filtered Current Bound (`v1.tex:686–700`) -/

/-- Exact `Bool`-phase dot-product identities: summing ANY pair of `modePhaseF`/`modePhaseG`
over `σ : Bool` depends ONLY on the phase difference `θ₂ - θ₁`! -/
public lemma sum_bool_modePhase_diff (b1 b2 : Bool) (θ₁ θ₂ : ℝ) :
    (∑ σ : Bool, (if b1 then modePhaseF σ θ₁ else modePhaseG σ θ₁) *
        (if b2 then modePhaseF σ θ₂ else modePhaseG σ θ₂)) =
      if b1 = b2 then Real.cos (θ₂ - θ₁)
      else if b1 = false then -Real.sin (θ₂ - θ₁) else Real.sin (θ₂ - θ₁) := by
  cases b1 <;> cases b2 <;> rw [Fintype.sum_bool] <;>
    simp only [modePhaseF, modePhaseG, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Real.cos_sub, Real.sin_sub] <;> ring

/-- Exact `staggeredCellC1Norm S` bound for a scalar-modulated single matrix field
`F_ν(p) = (g_ν(p) : ℂ) • X` when `|g_ν(p)| ≤ A_0` and `S * |g_ν(p + e_μ) - g_ν(p)| ≤ A_1`! -/
public lemma staggeredCellC1Norm_scalar_mat_le {N : ℕ} (S : ℕ)
    (g₁ g₂ : LatticeSite → ℝ) (X : Matrix (Fin N) (Fin N) ℂ)
    {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (h0 : ∀ p, |g₁ p| ≤ A₀ ∧ |g₂ p| ≤ A₀)
    (h1 : ∀ p, (S : ℝ) * |g₁ (p.1 + 1, p.2) - g₁ p| ≤ A₁ ∧
               (S : ℝ) * |g₁ (p.1, p.2 + 1) - g₁ p| ≤ A₁ ∧
               (S : ℝ) * |g₂ (p.1 + 1, p.2) - g₂ p| ≤ A₁ ∧
               (S : ℝ) * |g₂ (p.1, p.2 + 1) - g₂ p| ≤ A₁) :
    staggeredCellC1Norm S (fun p => ((g₁ p : ℝ) : ℂ) • X) (fun p => ((g₂ p : ℝ) : ℂ) • X) ≤
      (2 * A₀ + 4 * A₁) * Real.sqrt (frobNormSq X) := by
  have hsc : ∀ (r : ℝ), Real.sqrt (frobNormSq (((r : ℝ) : ℂ) • X)) = |r| * Real.sqrt (frobNormSq X) := fun r => by
    have hsq : frobNormSq (((r : ℝ) : ℂ) • X) = r ^ 2 * frobNormSq X := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  have hsup_le : ∀ (s : Finset LatticeSite) (f : LatticeSite → ℝ) (B : ℝ),
      0 ≤ B → (∀ a ∈ s, f a ≤ B) → finsetSupNonneg s f ≤ B := fun s f B hB hf => by
    unfold finsetSupNonneg; split_ifs with hne
    · exact max_le hB (Finset.sup'_le hne _ hf)
    · exact hB
  have hXnn : 0 ≤ Real.sqrt (frobNormSq X) := Real.sqrt_nonneg _
  have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hsub_smul : ∀ (a b : ℝ), ((a : ℝ) : ℂ) • X - ((b : ℝ) : ℂ) • X = (((a - b : ℝ) : ℂ)) • X := fun a b => by
    rw [← sub_smul, Complex.ofReal_sub]
  unfold staggeredCellC1Norm
  have hb1 : finsetSupNonneg (cellHorizEdges S) (fun p => Real.sqrt (frobNormSq (((g₁ p : ℝ) : ℂ) • X))) ≤
      A₀ * Real.sqrt (frobNormSq X) :=
    hsup_le (cellHorizEdges S) (fun p => Real.sqrt (frobNormSq (((g₁ p : ℝ) : ℂ) • X))) _
      (mul_nonneg hA₀ hXnn) fun p _ => by rw [hsc]; exact mul_le_mul_of_nonneg_right (h0 p).1 hXnn
  have hb2 : finsetSupNonneg (cellVertEdges S) (fun p => Real.sqrt (frobNormSq (((g₂ p : ℝ) : ℂ) • X))) ≤
      A₀ * Real.sqrt (frobNormSq X) :=
    hsup_le (cellVertEdges S) (fun p => Real.sqrt (frobNormSq (((g₂ p : ℝ) : ℂ) • X))) _
      (mul_nonneg hA₀ hXnn) fun p _ => by rw [hsc]; exact mul_le_mul_of_nonneg_right (h0 p).2 hXnn
  have hd_le : ∀ (s : Finset LatticeSite) (f : LatticeSite → ℝ) (δ : LatticeSite),
      (∀ p, (S : ℝ) * |f (p.1 + δ.1, p.2 + δ.2) - f p| ≤ A₁) →
      (S : ℝ) * finsetSupNonneg s (fun p => Real.sqrt (frobNormSq (((f (p.1 + δ.1, p.2 + δ.2) : ℝ) : ℂ) • X - ((f p : ℝ) : ℂ) • X))) ≤
        A₁ * Real.sqrt (frobNormSq X) := fun s f δ hfd => by
    unfold finsetSupNonneg; split_ifs with hne
    · by_cases hS0 : (S : ℝ) = 0
      · rw [hS0, zero_mul]; exact mul_nonneg hA₁ hXnn
      · have hSpos : 0 < (S : ℝ) := lt_of_le_of_ne hS_nn (Ne.symm hS0)
        rw [← le_div_iff₀' hSpos]
        refine max_le (div_nonneg (mul_nonneg hA₁ hXnn) hSpos.le) (Finset.sup'_le hne _ fun p _ => ?_)
        rw [hsub_smul, hsc, le_div_iff₀' hSpos, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hfd p) hXnn
    · rw [mul_zero]; exact mul_nonneg hA₁ hXnn
  have hd1 := hd_le (validGridNeighbors (cellHorizEdges S) (1, 0)) g₁ (1, 0) fun p => by simpa only [add_zero] using (h1 p).1
  have hd2 := hd_le (validGridNeighbors (cellHorizEdges S) (0, 1)) g₁ (0, 1) fun p => by simpa only [add_zero] using (h1 p).2.1
  have hd3 := hd_le (validGridNeighbors (cellVertEdges S) (1, 0)) g₂ (1, 0) fun p => by simpa only [add_zero] using (h1 p).2.2.1
  have hd4 := hd_le (validGridNeighbors (cellVertEdges S) (0, 1)) g₂ (0, 1) fun p => by simpa only [add_zero] using (h1 p).2.2.2
  simp only [add_zero] at hd1 hd2 hd3 hd4
  linarith

private lemma paired_band_piece_bd_29
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (δ₁ δ₂ δ₁' δ₂' : ℝ) (n : ℤ × ℤ) (α : ℝ) (isSin : Bool)
    (hn1 : |n.1| + 4 * (m : ℤ) < (L : ℤ)) (hn2 : |n.2| + 4 * (m : ℤ) < (L : ℤ)) :
    let S : ℕ := R * L
    let χ₁ : Fin L × Fin L → ℝ := fun c => cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)
    let χ₂ : Fin L × Fin L → ℝ := fun c => cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂')
    let θ_c : ℤ × ℤ → Fin L × Fin L → ℝ := fun q c => 2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))
    let θ_x : ℤ × ℤ → LatticeSite → ℝ := fun q p => 2 * Real.pi * ((q.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (q.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    let H : LatticeSite → ℝ := fun p =>
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, χ₁ c * χ₂ c *
        (if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α))
    (∀ p, |H p| ≤ 1) ∧
    (∀ p, (S : ℝ) * |H (p.1 + 1, p.2) - H p| ≤ 8 * Real.pi * (m : ℝ) ∧
          (S : ℝ) * |H (p.1, p.2 + 1) - H p| ≤ 8 * Real.pi * (m : ℝ)) := by
  intro S χ₁ χ₂ θ_c θ_x H
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hχ_01 : ∀ x y : ℝ, 0 ≤ cutoffChiReal m x y ∧ cutoffChiReal m x y ≤ 1 := fun x y => by
    unfold cutoffChiReal
    have h1 : 0 ≤ 1 - Real.cos (Real.pi * x) ^ (2 * m) ∧ 1 - Real.cos (Real.pi * x) ^ (2 * m) ≤ 1 := by
      have hc : 0 ≤ Real.cos (Real.pi * x) ^ (2 * m) ∧ Real.cos (Real.pi * x) ^ (2 * m) ≤ 1 := by
        rw [pow_mul]
        exact ⟨pow_nonneg (sq_nonneg _) m, pow_le_one₀ (sq_nonneg _)
          (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x), sq_nonneg (Real.sin (Real.pi * x))])⟩
      exact ⟨by linarith, by linarith⟩
    have h2 : 0 ≤ 1 - Real.cos (Real.pi * y) ^ (2 * m) ∧ 1 - Real.cos (Real.pi * y) ^ (2 * m) ≤ 1 := by
      have hc : 0 ≤ Real.cos (Real.pi * y) ^ (2 * m) ∧ Real.cos (Real.pi * y) ^ (2 * m) ≤ 1 := by
        rw [pow_mul]
        exact ⟨pow_nonneg (sq_nonneg _) m, pow_le_one₀ (sq_nonneg _)
          (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * y), sq_nonneg (Real.sin (Real.pi * y))])⟩
      exact ⟨by linarith, by linarith⟩
    have h12 : (1 - Real.cos (Real.pi * x) ^ (2 * m)) * (1 - Real.cos (Real.pi * y) ^ (2 * m)) ≤ 1 :=
      (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
    have h12_nn : 0 ≤ (1 - Real.cos (Real.pi * x) ^ (2 * m)) * (1 - Real.cos (Real.pi * y) ^ (2 * m)) :=
      mul_nonneg h1.1 h2.1
    exact ⟨sq_nonneg _, by nlinarith⟩
  by_cases hn_in : n ∈ cutoffBox4 m
  · rcases Finset.mem_product.mp hn_in with ⟨hr1, hr2⟩
    rcases Finset.mem_Icc.mp hr1 with ⟨hr1l, hr1u⟩; rcases Finset.mem_Icc.mp hr2 with ⟨hr2l, hr2u⟩
    have hn1_le : |(n.1 : ℝ)| ≤ 4 * (m : ℝ) := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hn2_le : |(n.2 : ℝ)| ≤ 4 * (m : ℝ) := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
    · dsimp only [H]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((L : ℝ) ^ 2)⁻¹ * |∑ c : Fin L × Fin L, _|
          ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, |χ₁ c * χ₂ c *
              (if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
            rw [abs_mul, abs_mul]
            have h1 := hχ_01 ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)
            have h2 := hχ_01 ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂')
            have h3 : |if isSin then Real.sin (θ_x n p - θ_c n c + α) else Real.cos (θ_x n p - θ_c n c + α)| ≤ 1 := by
              cases isSin; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
            rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]
            have h12 : χ₁ c * χ₂ c ≤ 1 := (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
            exact (mul_le_mul h12 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
            push_cast; field_simp [hL_rpos.ne']
    · dsimp only [H]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      have hstep : ∀ c : Fin L × Fin L,
          |χ₁ c * χ₂ c * (if isSin then Real.sin (θ_x n (p.1 + 1, p.2) - θ_c n c + α)
            else Real.cos (θ_x n (p.1 + 1, p.2) - θ_c n c + α)) -
           χ₁ c * χ₂ c * (if isSin then Real.sin (θ_x n p - θ_c n c + α)
            else Real.cos (θ_x n p - θ_c n c + α))| ≤ 2 * Real.pi * |(n.1 : ℝ)| / (S : ℝ) := fun c => by
        rw [← mul_sub, abs_mul]
        have h1 := hχ_01 ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)
        have h2 := hχ_01 ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂')
        have hχ1 : |χ₁ c * χ₂ c| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
          exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
        have hlip : |(if isSin then Real.sin (θ_x n (p.1 + 1, p.2) - θ_c n c + α)
              else Real.cos (θ_x n (p.1 + 1, p.2) - θ_c n c + α)) -
            (if isSin then Real.sin (θ_x n p - θ_c n c + α)
              else Real.cos (θ_x n p - θ_c n c + α))| ≤
            |(θ_x n (p.1 + 1, p.2) - θ_c n c + α) - (θ_x n p - θ_c n c + α)| := by
          cases isSin
          · simpa only [Bool.false_eq_true, ↓reduceIte, Real.dist_eq, NNReal.coe_one, one_mul] using
              Real.lipschitzWith_cos.dist_le_mul (θ_x n (p.1 + 1, p.2) - θ_c n c + α) (θ_x n p - θ_c n c + α)
          · simpa only [↓reduceIte, Real.dist_eq, NNReal.coe_one, one_mul] using
              Real.lipschitzWith_sin.dist_le_mul (θ_x n (p.1 + 1, p.2) - θ_c n c + α) (θ_x n p - θ_c n c + α)
        have harg : (θ_x n (p.1 + 1, p.2) - θ_c n c + α) - (θ_x n p - θ_c n c + α) =
            2 * Real.pi * (n.1 : ℝ) / (S : ℝ) := by dsimp only [θ_x]; push_cast; ring
        rw [harg, abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlip
        exact (mul_le_mul hχ1 hlip (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc (S : ℝ) * (((L : ℝ) ^ 2)⁻¹ * |∑ c : Fin L × Fin L, _|)
          ≤ (S : ℝ) * (((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (2 * Real.pi * |(n.1 : ℝ)| / (S : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun c _ => hstep c)) (by positivity)) hS_pos.le
        _ = 2 * Real.pi * |(n.1 : ℝ)| := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [hL_rpos.ne', hS_pos.ne']
        _ ≤ 8 * Real.pi * (m : ℝ) := by nlinarith [Real.pi_pos, hn1_le]
    · dsimp only [H]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      have hstep : ∀ c : Fin L × Fin L,
          |χ₁ c * χ₂ c * (if isSin then Real.sin (θ_x n (p.1, p.2 + 1) - θ_c n c + α)
            else Real.cos (θ_x n (p.1, p.2 + 1) - θ_c n c + α)) -
           χ₁ c * χ₂ c * (if isSin then Real.sin (θ_x n p - θ_c n c + α)
            else Real.cos (θ_x n p - θ_c n c + α))| ≤ 2 * Real.pi * |(n.2 : ℝ)| / (S : ℝ) := fun c => by
        rw [← mul_sub, abs_mul]
        have h1 := hχ_01 ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)
        have h2 := hχ_01 ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂')
        have hχ1 : |χ₁ c * χ₂ c| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
          exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
        have hlip : |(if isSin then Real.sin (θ_x n (p.1, p.2 + 1) - θ_c n c + α)
              else Real.cos (θ_x n (p.1, p.2 + 1) - θ_c n c + α)) -
            (if isSin then Real.sin (θ_x n p - θ_c n c + α)
              else Real.cos (θ_x n p - θ_c n c + α))| ≤
            |(θ_x n (p.1, p.2 + 1) - θ_c n c + α) - (θ_x n p - θ_c n c + α)| := by
          cases isSin
          · simpa only [Bool.false_eq_true, ↓reduceIte, Real.dist_eq, NNReal.coe_one, one_mul] using
              Real.lipschitzWith_cos.dist_le_mul (θ_x n (p.1, p.2 + 1) - θ_c n c + α) (θ_x n p - θ_c n c + α)
          · simpa only [↓reduceIte, Real.dist_eq, NNReal.coe_one, one_mul] using
              Real.lipschitzWith_sin.dist_le_mul (θ_x n (p.1, p.2 + 1) - θ_c n c + α) (θ_x n p - θ_c n c + α)
        have harg : (θ_x n (p.1, p.2 + 1) - θ_c n c + α) - (θ_x n p - θ_c n c + α) =
            2 * Real.pi * (n.2 : ℝ) / (S : ℝ) := by dsimp only [θ_x]; push_cast; ring
        rw [harg, abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlip
        exact (mul_le_mul hχ1 hlip (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc (S : ℝ) * (((L : ℝ) ^ 2)⁻¹ * |∑ c : Fin L × Fin L, _|)
          ≤ (S : ℝ) * (((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (2 * Real.pi * |(n.2 : ℝ)| / (S : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun c _ => hstep c)) (by positivity)) hS_pos.le
        _ = 2 * Real.pi * |(n.2 : ℝ)| := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [hL_rpos.ne', hS_pos.ne']
        _ ≤ 8 * Real.pi * (m : ℝ) := by nlinarith [Real.pi_pos, hn2_le]
  · have hH0 : ∀ p : LatticeSite, H p = 0 := by
      intro p
      dsimp only [H]
      have hz := grid_sum_shifted_chi_prod_trig_eq_zero hL_pos δ₁ δ₂ δ₁' δ₂' (-(θ_x n p + α)) n hn_in hn1 hn2
      cases isSin
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hrew : ∀ c : Fin L × Fin L, Real.cos (θ_x n p - θ_c n c + α) =
            Real.cos (θ_c n c + (-(θ_x n p + α))) := fun c => by
          rw [← Real.cos_neg]; congr 1; ring
        simp_rw [hrew]; dsimp only [χ₁, χ₂, θ_c]; rw [hz.1, mul_zero]
      · simp only [↓reduceIte]
        have hrew : ∀ c : Fin L × Fin L, Real.sin (θ_x n p - θ_c n c + α) =
            -Real.sin (θ_c n c + (-(θ_x n p + α))) := fun c => by
          rw [← Real.sin_neg]; congr 1; ring
        simp_rw [hrew, mul_neg, Finset.sum_neg_distrib]; dsimp only [χ₁, χ₂, θ_c]; rw [hz.2, neg_zero, mul_zero]
    refine ⟨fun p => by rw [hH0 p, abs_zero]; exact zero_le_one,
      fun p => ⟨by rw [hH0, hH0, sub_self, abs_zero, mul_zero]; positivity,
                by rw [hH0, hH0, sub_self, abs_zero, mul_zero]; positivity⟩⟩

/-- **Key Paired-Band Scalar Filter Estimate (`v1.tex:686–700`):**
for ANY shifted cutoff pair `(χ₁, χ₂)` on `Fin L × Fin L` and ANY frequencies `k, l ∈ halfAnnulusInt M_cut K_cut`
with `K_cut / π + 4m < L`, and ANY real phase choices `b1, b2, c1, c2 : Bool` and fixed half-step
phase shifts `γ₁, γ₂ : ℝ` and edge-cutoff weights `w_edge : LatticeSite → ℝ` with `|w_edge| ≤ W₀`,
`S * |Δ w_edge| ≤ W₁`:
the paired-phase grid average
`G(p) := ∑ σ₁ σ₂ : Bool, (L⁻² ∑ c, χ₁(c) χ₂(c) φ_{b1}(σ₁, θ_k(c)) φ_{b2}(σ₂, θ_l(c))) * w_edge(p) * φ_{c1}(σ₁, θ_k(p) + γ₁) * φ_{c2}(σ₂, θ_l(p) + γ₂)`
has **ALL** off-band carriers `n ∈ {k - l, k + l} \ cutoffBox4 m` ANNIHILATED identically, and satisfies:
- `|G(p)| ≤ 2 * W₀`,
- `S * |G(p + e_μ) - G(p)| ≤ 2 * W₁ + 16 * Real.pi * (m : ℝ) * W₀` (ZERO `p` or `q` frequency loss!)! -/
public theorem paired_band_scalar_filter_C1_le {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hK : 0 ≤ K_cut) (halias : K_cut / Real.pi + 4 * (m : ℝ) < (L : ℝ))
    (k l : {k // k ∈ halfAnnulusInt M_cut K_cut})
    (δ₁ δ₂ δ₁' δ₂' γ₁ γ₂ : ℝ) (b1 b2 c1 c2 : Bool)
    (w_edge : LatticeSite → ℝ) {W₀ W₁ : ℝ} (hW₀ : 0 ≤ W₀) (hW₁ : 0 ≤ W₁)
    (hw0 : ∀ p, |w_edge p| ≤ W₀)
    (hw1 : ∀ p, ((R * L : ℕ) : ℝ) * |w_edge (p.1 + 1, p.2) - w_edge p| ≤ W₁ ∧
                ((R * L : ℕ) : ℝ) * |w_edge (p.1, p.2 + 1) - w_edge p| ≤ W₁) :
    let S : ℕ := R * L
    let χ₁ : Fin L × Fin L → ℝ := fun c => cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)
    let χ₂ : Fin L × Fin L → ℝ := fun c => cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ₁') ((c.2.1 : ℝ) / (L : ℝ) + δ₂')
    let θ_c : ℤ × ℤ → Fin L × Fin L → ℝ := fun q c =>
      2 * Real.pi * ((q.1 : ℝ) * ((c.1.1 : ℝ) / (L : ℝ)) + (q.2 : ℝ) * ((c.2.1 : ℝ) / (L : ℝ)))
    let θ_x : ℤ × ℤ → LatticeSite → ℝ := fun q p =>
      2 * Real.pi * ((q.1 : ℝ) * ((p.1 : ℝ) / (S : ℝ)) + (q.2 : ℝ) * ((p.2 : ℝ) / (S : ℝ)))
    let G : LatticeSite → ℝ := fun p =>
      ∑ σ₁ : Bool, ∑ σ₂ : Bool,
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, χ₁ c * χ₂ c *
          (if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
          (if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c))) *
        (w_edge p *
          (if c1 then modePhaseF σ₁ (θ_x k.1 p + γ₁) else modePhaseG σ₁ (θ_x k.1 p + γ₁)) *
          (if c2 then modePhaseF σ₂ (θ_x l.1 p + γ₂) else modePhaseG σ₂ (θ_x l.1 p + γ₂)))
    (∀ p, |G p| ≤ W₀) ∧
    (∀ p, (S : ℝ) * |G (p.1 + 1, p.2) - G p| ≤ W₁ + 8 * Real.pi * (m : ℝ) * W₀ ∧
          (S : ℝ) * |G (p.1, p.2 + 1) - G p| ≤ W₁ + 8 * Real.pi * (m : ℝ) * W₀) := by
  intro S χ₁ χ₂ θ_c θ_x G
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hcb := halfAnnulus_coord_add_le hK k.2 l.2
  have hlt_int : ∀ z : ℤ, ((|z| : ℤ) : ℝ) ≤ K_cut / Real.pi → |z| + 4 * (m : ℤ) < (L : ℤ) := fun z hz => by
    have hreal : ((|z| : ℤ) : ℝ) + 4 * (m : ℝ) < (L : ℝ) := by linarith
    have hcast : ((|z| + 4 * (m : ℤ) : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by
      rw [Int.cast_add, Int.cast_mul, show ((4 : ℤ) : ℝ) = 4 by norm_num, Int.cast_natCast, Int.cast_natCast]
      exact hreal
    exact_mod_cast hcast
  -- Step 1: Exchange `∑ σ₁ σ₂` with `∑ c` and apply `sum_bool_modePhase_diff`!
  let Φ : Fin L × Fin L → LatticeSite → ℝ := fun c p =>
    (if b1 = c1 then Real.cos (θ_x k.1 p + γ₁ - θ_c k.1 c)
     else if b1 = false then -Real.sin (θ_x k.1 p + γ₁ - θ_c k.1 c)
     else Real.sin (θ_x k.1 p + γ₁ - θ_c k.1 c)) *
    (if b2 = c2 then Real.cos (θ_x l.1 p + γ₂ - θ_c l.1 c)
     else if b2 = false then -Real.sin (θ_x l.1 p + γ₂ - θ_c l.1 c)
     else Real.sin (θ_x l.1 p + γ₂ - θ_c l.1 c))
  have hG_eq : ∀ p : LatticeSite, G p = w_edge p * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, χ₁ c * χ₂ c * Φ c p) := by
    intro p
    dsimp only [G]
    have h1 : ∀ σ₁ σ₂ : Bool,
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, χ₁ c * χ₂ c *
          (if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
          (if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c))) *
        (w_edge p *
          (if c1 then modePhaseF σ₁ (θ_x k.1 p + γ₁) else modePhaseG σ₁ (θ_x k.1 p + γ₁)) *
          (if c2 then modePhaseF σ₂ (θ_x l.1 p + γ₂) else modePhaseG σ₂ (θ_x l.1 p + γ₂))) =
        w_edge p * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, χ₁ c * χ₂ c *
          (((if b1 then modePhaseF σ₁ (θ_c k.1 c) else modePhaseG σ₁ (θ_c k.1 c)) *
            (if c1 then modePhaseF σ₁ (θ_x k.1 p + γ₁) else modePhaseG σ₁ (θ_x k.1 p + γ₁))) *
           ((if b2 then modePhaseF σ₂ (θ_c l.1 c) else modePhaseG σ₂ (θ_c l.1 c)) *
            (if c2 then modePhaseF σ₂ (θ_x l.1 p + γ₂) else modePhaseG σ₂ (θ_x l.1 p + γ₂))))) := fun σ₁ σ₂ => by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1; congr 1
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext σ₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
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
  -- Step 2: Use `paired_band_piece_bd_29` for frequencies `k + l` and `k - l`!
  have hpiece_bd := fun n α isSin hn1 hn2 =>
    paired_band_piece_bd_29 (m := m) hR hL δ₁ δ₂ δ₁' δ₂' n α isSin hn1 hn2
  -- Step 3: Express `F p := L⁻² ∑ c, χ₁ c * χ₂ c * Φ c p` as `(±1/2) H_add p + (±1/2) H_sub p`!
  let F : LatticeSite → ℝ := fun p => ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, χ₁ c * χ₂ c * Φ c p
  have hF_bd : (∀ p, |F p| ≤ 1) ∧
      (∀ p, (S : ℝ) * |F (p.1 + 1, p.2) - F p| ≤ 8 * Real.pi * (m : ℝ) ∧
            (S : ℝ) * |F (p.1, p.2 + 1) - F p| ≤ 8 * Real.pi * (m : ℝ)) := by
    have ha1 := hlt_int (k.1.1 + l.1.1) hcb.1; have ha2 := hlt_int (k.1.2 + l.1.2) hcb.2.1
    have hs1 := hlt_int (k.1.1 - l.1.1) hcb.2.2.1; have hs2 := hlt_int (k.1.2 - l.1.2) hcb.2.2.2
    have hθ_add : ∀ c p, (θ_x k.1 p + γ₁ - θ_c k.1 c) + (θ_x l.1 p + γ₂ - θ_c l.1 c) =
        θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂) := fun c p => by
      dsimp only [θ_x, θ_c]; push_cast; ring
    have hθ_sub : ∀ c p, (θ_x k.1 p + γ₁ - θ_c k.1 c) - (θ_x l.1 p + γ₂ - θ_c l.1 c) =
        θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂) := fun c p => by
      dsimp only [θ_x, θ_c]; push_cast; ring
    -- Universal half-sum combiner from two `hpiece_bd` functions
    have hcomb : ∀ (H₁ H₂ : LatticeSite → ℝ) (s₁ s₂ : ℝ),
        |s₁| = 1 / 2 → |s₂| = 1 / 2 →
        (∀ p, F p = s₁ * H₁ p + s₂ * H₂ p) →
        ((∀ p, |H₁ p| ≤ 1) ∧ (∀ p, (S : ℝ) * |H₁ (p.1 + 1, p.2) - H₁ p| ≤ 8 * Real.pi * (m : ℝ) ∧
          (S : ℝ) * |H₁ (p.1, p.2 + 1) - H₁ p| ≤ 8 * Real.pi * (m : ℝ))) →
        ((∀ p, |H₂ p| ≤ 1) ∧ (∀ p, (S : ℝ) * |H₂ (p.1 + 1, p.2) - H₂ p| ≤ 8 * Real.pi * (m : ℝ) ∧
          (S : ℝ) * |H₂ (p.1, p.2 + 1) - H₂ p| ≤ 8 * Real.pi * (m : ℝ))) →
        (∀ p, |F p| ≤ 1) ∧ (∀ p, (S : ℝ) * |F (p.1 + 1, p.2) - F p| ≤ 8 * Real.pi * (m : ℝ) ∧
          (S : ℝ) * |F (p.1, p.2 + 1) - F p| ≤ 8 * Real.pi * (m : ℝ)) := by
      intro H₁ H₂ s₁ s₂ hs1 hs2 hFeq hH1 hH2
      refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
      · rw [hFeq p]
        calc |s₁ * H₁ p + s₂ * H₂ p| ≤ |s₁| * |H₁ p| + |s₂| * |H₂ p| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (1 / 2) * 1 + (1 / 2) * 1 := by rw [hs1, hs2]; linarith [hH1.1 p, hH2.1 p]
          _ = 1 := by norm_num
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
        Φ c p =
          (if b1 = c1 then Real.cos (θ_x k.1 p + γ₁ - θ_c k.1 c)
           else s1 * Real.sin (θ_x k.1 p + γ₁ - θ_c k.1 c)) *
          (if b2 = c2 then Real.cos (θ_x l.1 p + γ₂ - θ_c l.1 c)
           else s2 * Real.sin (θ_x l.1 p + γ₂ - θ_c l.1 c)) := fun c p => by
      dsimp only [Φ, s1, s2]; split_ifs <;> ring
    have hpiece_add_c := paired_band_piece_bd_29 (m := m) hR hL δ₁ δ₂ δ₁' δ₂' (k.1.1 + l.1.1, k.1.2 + l.1.2) (γ₁ + γ₂) false ha1 ha2
    have hpiece_sub_c := paired_band_piece_bd_29 (m := m) hR hL δ₁ δ₂ δ₁' δ₂' (k.1.1 - l.1.1, k.1.2 - l.1.2) (γ₁ - γ₂) false hs1 hs2
    have hpiece_add_s := paired_band_piece_bd_29 (m := m) hR hL δ₁ δ₂ δ₁' δ₂' (k.1.1 + l.1.1, k.1.2 + l.1.2) (γ₁ + γ₂) true ha1 ha2
    have hpiece_sub_s := paired_band_piece_bd_29 (m := m) hR hL δ₁ δ₂ δ₁' δ₂' (k.1.1 - l.1.1, k.1.2 - l.1.2) (γ₁ - γ₂) true hs1 hs2
    simp only [Bool.false_eq_true, ↓reduceIte] at hpiece_add_c hpiece_sub_c hpiece_add_s hpiece_sub_s
    by_cases he1 : b1 = c1 <;> by_cases he2 : b2 = c2
    · refine hcomb _ _ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (fun p => ?_) hpiece_add_c hpiece_sub_c
      have hrew : ∀ c : Fin L × Fin L,
          χ₁ c * χ₂ c * Φ c p =
          (1 / 2) * (χ₁ c * χ₂ c * Real.cos (θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂))) +
          (1 / 2) * (χ₁ c * χ₂ c * Real.cos (θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂))) := fun c => by
        rw [hΦ_sig c p]; simp only [he1, he2, ↓reduceIte]
        have hc1 := Real.cos_add (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        have hc2 := Real.cos_sub (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        rw [← hθ_add c p, ← hθ_sub c p, hc1, hc2]; ring
      dsimp only [F]; rw [Finset.sum_congr rfl fun c _ => hrew c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    · refine hcomb _ _ (s2 / 2) (-(s2 / 2))
        (by rw [abs_div, hs2_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (by rw [abs_neg, abs_div, hs2_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (fun p => ?_) hpiece_add_s hpiece_sub_s
      have hrew : ∀ c : Fin L × Fin L,
          χ₁ c * χ₂ c * Φ c p =
          (s2 / 2) * (χ₁ c * χ₂ c * Real.sin (θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂))) +
          (-(s2 / 2)) * (χ₁ c * χ₂ c * Real.sin (θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂))) := fun c => by
        rw [hΦ_sig c p]; simp only [he1, he2, ↓reduceIte]
        have hs1' := Real.sin_add (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        have hs2' := Real.sin_sub (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        rw [← hθ_add c p, ← hθ_sub c p, hs1', hs2']; ring
      dsimp only [F]; rw [Finset.sum_congr rfl fun c _ => hrew c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    · refine hcomb _ _ (s1 / 2) (s1 / 2)
        (by rw [abs_div, hs1_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (by rw [abs_div, hs1_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (fun p => ?_) hpiece_add_s hpiece_sub_s
      have hrew : ∀ c : Fin L × Fin L,
          χ₁ c * χ₂ c * Φ c p =
          (s1 / 2) * (χ₁ c * χ₂ c * Real.sin (θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂))) +
          (s1 / 2) * (χ₁ c * χ₂ c * Real.sin (θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂))) := fun c => by
        rw [hΦ_sig c p]; simp only [he1, he2, ↓reduceIte]
        have hs1' := Real.sin_add (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        have hs2' := Real.sin_sub (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        rw [← hθ_add c p, ← hθ_sub c p, hs1', hs2']; ring
      dsimp only [F]; rw [Finset.sum_congr rfl fun c _ => hrew c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    · refine hcomb _ _ (-(s1 * s2 / 2)) (s1 * s2 / 2)
        (by rw [abs_neg, abs_div, abs_mul, hs1_abs, hs2_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (by rw [abs_div, abs_mul, hs1_abs, hs2_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
        (fun p => ?_) hpiece_add_c hpiece_sub_c
      have hrew : ∀ c : Fin L × Fin L,
          χ₁ c * χ₂ c * Φ c p =
          (-(s1 * s2 / 2)) * (χ₁ c * χ₂ c * Real.cos (θ_x (k.1.1 + l.1.1, k.1.2 + l.1.2) p - θ_c (k.1.1 + l.1.1, k.1.2 + l.1.2) c + (γ₁ + γ₂))) +
          (s1 * s2 / 2) * (χ₁ c * χ₂ c * Real.cos (θ_x (k.1.1 - l.1.1, k.1.2 - l.1.2) p - θ_c (k.1.1 - l.1.1, k.1.2 - l.1.2) c + (γ₁ - γ₂))) := fun c => by
        rw [hΦ_sig c p]; simp only [he1, he2, ↓reduceIte]
        have hc1 := Real.cos_add (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        have hc2 := Real.cos_sub (θ_x k.1 p + γ₁ - θ_c k.1 c) (θ_x l.1 p + γ₂ - θ_c l.1 c)
        rw [← hθ_add c p, ← hθ_sub c p, hc1, hc2]; ring
      dsimp only [F]; rw [Finset.sum_congr rfl fun c _ => hrew c, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  -- Step 4: Multiply by `w_edge p` using the product rule!
  refine ⟨fun p => ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [hG_eq p, abs_mul]
    exact (mul_le_mul (hw0 p) (hF_bd.1 p) (abs_nonneg _) hW₀).trans_eq (mul_one _)
  · rw [hG_eq (p.1 + 1, p.2), hG_eq p]
    have hrew : w_edge (p.1 + 1, p.2) * F (p.1 + 1, p.2) - w_edge p * F p =
        (w_edge (p.1 + 1, p.2) - w_edge p) * F (p.1 + 1, p.2) + w_edge p * (F (p.1 + 1, p.2) - F p) := by ring
    rw [hrew]
    have htri : |(w_edge (p.1 + 1, p.2) - w_edge p) * F (p.1 + 1, p.2) + w_edge p * (F (p.1 + 1, p.2) - F p)| ≤
        |w_edge (p.1 + 1, p.2) - w_edge p| * |F (p.1 + 1, p.2)| + |w_edge p| * |F (p.1 + 1, p.2) - F p| :=
      (abs_add_le _ _).trans_eq (congrArg₂ (· + ·) (abs_mul _ _) (abs_mul _ _))
    have ht1 : (S : ℝ) * (|w_edge (p.1 + 1, p.2) - w_edge p| * |F (p.1 + 1, p.2)|) ≤ W₁ := by
      rw [← mul_assoc]
      exact (mul_le_mul (hw1 p).1 (hF_bd.1 _) (abs_nonneg _) hW₁).trans_eq (mul_one _)
    have ht2 : (S : ℝ) * (|w_edge p| * |F (p.1 + 1, p.2) - F p|) ≤ 8 * Real.pi * (m : ℝ) * W₀ := by
      have hcomm : (S : ℝ) * (|w_edge p| * |F (p.1 + 1, p.2) - F p|) =
          ((S : ℝ) * |F (p.1 + 1, p.2) - F p|) * |w_edge p| := by ring
      rw [hcomm]; exact mul_le_mul (hF_bd.2 p).1 (hw0 p) (abs_nonneg _) (by positivity)
    have hm := mul_le_mul_of_nonneg_left htri hS_pos.le
    linarith
  · rw [hG_eq (p.1, p.2 + 1), hG_eq p]
    have hrew : w_edge (p.1, p.2 + 1) * F (p.1, p.2 + 1) - w_edge p * F p =
        (w_edge (p.1, p.2 + 1) - w_edge p) * F (p.1, p.2 + 1) + w_edge p * (F (p.1, p.2 + 1) - F p) := by ring
    rw [hrew]
    have htri : |(w_edge (p.1, p.2 + 1) - w_edge p) * F (p.1, p.2 + 1) + w_edge p * (F (p.1, p.2 + 1) - F p)| ≤
        |w_edge (p.1, p.2 + 1) - w_edge p| * |F (p.1, p.2 + 1)| + |w_edge p| * |F (p.1, p.2 + 1) - F p| :=
      (abs_add_le _ _).trans_eq (congrArg₂ (· + ·) (abs_mul _ _) (abs_mul _ _))
    have ht1 : (S : ℝ) * (|w_edge (p.1, p.2 + 1) - w_edge p| * |F (p.1, p.2 + 1)|) ≤ W₁ := by
      rw [← mul_assoc]
      exact (mul_le_mul (hw1 p).2 (hF_bd.1 _) (abs_nonneg _) hW₁).trans_eq (mul_one _)
    have ht2 : (S : ℝ) * (|w_edge p| * |F (p.1, p.2 + 1) - F p|) ≤ 8 * Real.pi * (m : ℝ) * W₀ := by
      have hcomm : (S : ℝ) * (|w_edge p| * |F (p.1, p.2 + 1) - F p|) =
          ((S : ℝ) * |F (p.1, p.2 + 1) - F p|) * |w_edge p| := by ring
      rw [hcomm]; exact mul_le_mul (hF_bd.2 p).2 (hw0 p) (abs_nonneg _) (by positivity)
    have hm := mul_le_mul_of_nonneg_left htri hS_pos.le
    linarith

end PCMMassGap
