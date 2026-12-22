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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1–2.3 Physical `eq:res2` Subcell-Oscillation `L²`, Single-Mode `C¹`, & Column Bounds

Completes `eq:res2` (`v1.tex:515–537, 740–745`) on `jointCellMeasure M C`:
1. **`frobNormSq_rect_sup_sq_le`:** Exact 2D discrete telescoping inequality directly in Frobenius
   norm `Real.sqrt (frobNormSq ·)` on any subset of `[0, R]²`.
2. **`physMode_subcell_osc_L2_le`:** Exact `L²(Fin L × Fin L)` bound on `staggeredCellC1Norm R`
   of `(d_S u_d - dSu_d)_c` (`≤ C_osc * M.dim * C_col² * ((K + 4π m) / L)² * ∑ d²`, ZERO `R` loss!)
   simultaneously for `f_i` (`isG = false, C_col = 1`) and `p g_i` (`isG = true, C_col = 2`).
3. **`single_physMode_C1_and_osc_le`:** Uniform single-mode `staggeredCellC1Norm R` and subcell
   oscillation bounds for `d_S f_j` and `q d_S g_j`.
4. **`eq_res2_RDet_column_le` & `eq_res2_RNoise_column_le`:** End-to-end `eq:res2` column bounds
   for all four `(ff, gg, fg, gf)` normalized residuals!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Matrix Frobenius Triangle & 2D Discrete Telescoping `sup²` Inequality -/

public lemma sqrt_frobNormSq_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (frobNormSq (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, Real.sqrt (frobNormSq (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNormSq, frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_frobNormSq_add_le _ _).trans (add_le_add le_rfl ih)

/-- Exact 2D discrete telescoping `sup²` bound directly in Frobenius norm on any subset `E` of
`[0, R] × [0, R]`! -/
public theorem frobNormSq_rect_sup_sq_le {n : ℕ} (R : ℕ)
    (H : LatticeSite → Matrix (Fin n) (Fin n) ℂ)
    (E : Finset LatticeSite)
    (hE : ∀ q ∈ E, (0 : ℤ) ≤ q.1 ∧ q.1 ≤ (R : ℤ) ∧ (0 : ℤ) ≤ q.2 ∧ q.2 ≤ (R : ℤ)) :
    (finsetSupNonneg E (fun q => Real.sqrt (frobNormSq (H q)))) ^ 2 ≤
      4 * (frobNormSq (H (0, 0)) +
           (R : ℝ) * ∑ r ∈ Finset.range R, frobNormSq (H ((r + 1 : ℕ), 0) - H (r, 0)) +
           (R : ℝ) * ∑ s ∈ Finset.range R, frobNormSq (H (0, (s + 1 : ℕ)) - H (0, s)) +
           (R : ℝ) ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
             frobNormSq ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) -
               (H (r, (s + 1 : ℕ)) - H (r, s)))) := by
  let B0 : ℝ := Real.sqrt (frobNormSq (H (0, 0)))
  let B1 : ℝ := ∑ r ∈ Finset.range R, Real.sqrt (frobNormSq (H ((r + 1 : ℕ), 0) - H (r, 0)))
  let B2 : ℝ := ∑ s ∈ Finset.range R, Real.sqrt (frobNormSq (H (0, (s + 1 : ℕ)) - H (0, s)))
  let B12 : ℝ := ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
    Real.sqrt (frobNormSq ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) -
      (H (r, (s + 1 : ℕ)) - H (r, s))))
  have hB_nn : 0 ≤ B0 + B1 + B2 + B12 := by
    have h0 : 0 ≤ B0 := Real.sqrt_nonneg _
    have h1 : 0 ≤ B1 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have h2 : 0 ≤ B2 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have h12 : 0 ≤ B12 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    linarith
  have hpt : ∀ q ∈ E, Real.sqrt (frobNormSq (H q)) ≤ B0 + B1 + B2 + B12 := by
    intro q hq
    rcases hE q hq with ⟨hq10, hq1R, hq20, hq2R⟩
    set p : ℕ := q.1.toNat; set s₀ : ℕ := q.2.toNat
    have hpR : p ≤ R := by omega
    have hsR : s₀ ≤ R := by omega
    have hq_eq : q = ((p : ℤ), (s₀ : ℤ)) := Prod.ext (by omega) (by omega)
    rw [hq_eq]
    have htel : H ((p : ℤ), (s₀ : ℤ)) =
        H (0, 0) +
        (∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0))) +
        (∑ s ∈ Finset.range s₀, (H (0, (s + 1 : ℕ)) - H (0, s))) +
        ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range s₀,
          ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) - (H (r, (s + 1 : ℕ)) - H (r, s))) := by
      have h1 : (∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0))) = H (p, 0) - H (0, 0) := by
        simpa using Finset.sum_range_sub (fun r : ℕ => H ((r : ℤ), 0)) p
      have h2 : (∑ s ∈ Finset.range s₀, (H (0, (s + 1 : ℕ)) - H (0, s))) = H (0, s₀) - H (0, 0) := by
        simpa using Finset.sum_range_sub (fun s : ℕ => H (0, (s : ℤ))) s₀
      have h3 : (∑ r ∈ Finset.range p, ∑ s ∈ Finset.range s₀,
          ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) - (H (r, (s + 1 : ℕ)) - H (r, s)))) =
          (H (p, s₀) - H (p, 0)) - (H (0, s₀) - H (0, 0)) := by
        have hinner : ∀ r : ℕ,
            (∑ s ∈ Finset.range s₀,
              ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) - (H (r, (s + 1 : ℕ)) - H (r, s)))) =
              (H ((r + 1 : ℕ), s₀) - H ((r + 1 : ℕ), 0)) - (H (r, s₀) - H (r, 0)) := fun r => by
          rw [Finset.sum_sub_distrib]
          have ha : (∑ s ∈ Finset.range s₀, (H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s))) =
              H ((r + 1 : ℕ), s₀) - H ((r + 1 : ℕ), 0) := by
            simpa using Finset.sum_range_sub (fun s : ℕ => H ((r + 1 : ℕ), (s : ℤ))) s₀
          have hb : (∑ s ∈ Finset.range s₀, (H (r, (s + 1 : ℕ)) - H (r, s))) =
              H (r, s₀) - H (r, 0) := by
            simpa using Finset.sum_range_sub (fun s : ℕ => H (r, (s : ℤ))) s₀
          rw [ha, hb]
        simp_rw [hinner]
        simpa using Finset.sum_range_sub (fun r : ℕ => H ((r : ℤ), s₀) - H ((r : ℤ), 0)) p
      rw [h1, h2, h3]; abel
    rw [htel]
    have t1 := sqrt_frobNormSq_add_le
      (H (0, 0) + (∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0))) +
        ∑ s ∈ Finset.range s₀, (H (0, (s + 1 : ℕ)) - H (0, s)))
      (∑ r ∈ Finset.range p, ∑ s ∈ Finset.range s₀,
        ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) - (H (r, (s + 1 : ℕ)) - H (r, s))))
    have t2 := sqrt_frobNormSq_add_le
      (H (0, 0) + ∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0)))
      (∑ s ∈ Finset.range s₀, (H (0, (s + 1 : ℕ)) - H (0, s)))
    have t3 := sqrt_frobNormSq_add_le (H (0, 0)) (∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0)))
    have s1 : Real.sqrt (frobNormSq (∑ r ∈ Finset.range p, (H ((r + 1 : ℕ), 0) - H (r, 0)))) ≤ B1 :=
      (sqrt_frobNormSq_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hpR) fun _ _ _ => Real.sqrt_nonneg _)
    have s2 : Real.sqrt (frobNormSq (∑ s ∈ Finset.range s₀, (H (0, (s + 1 : ℕ)) - H (0, s)))) ≤ B2 :=
      (sqrt_frobNormSq_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsR) fun _ _ _ => Real.sqrt_nonneg _)
    have s12 : Real.sqrt (frobNormSq (∑ r ∈ Finset.range p, ∑ s ∈ Finset.range s₀,
        ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) - (H (r, (s + 1 : ℕ)) - H (r, s))))) ≤ B12 := by
      calc _ ≤ ∑ r ∈ Finset.range p, Real.sqrt (frobNormSq (∑ s ∈ Finset.range s₀, _)) := sqrt_frobNormSq_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range s₀, Real.sqrt (frobNormSq _) :=
            Finset.sum_le_sum fun _ _ => sqrt_frobNormSq_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range R, Real.sqrt (frobNormSq _) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsR) fun _ _ _ => Real.sqrt_nonneg _
        _ ≤ B12 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hpR) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    linarith
  have hsup : finsetSupNonneg E (fun q => Real.sqrt (frobNormSq (H q))) ≤ B0 + B1 + B2 + B12 := by
    unfold finsetSupNonneg; split_ifs with hne
    · exact max_le hB_nn (Finset.sup'_le hne _ hpt)
    · exact hB_nn
  have hsq4 : (B0 + B1 + B2 + B12) ^ 2 ≤ 4 * (B0 ^ 2 + B1 ^ 2 + B2 ^ 2 + B12 ^ 2) := by
    nlinarith [sq_nonneg (B0 - B1), sq_nonneg (B0 - B2), sq_nonneg (B0 - B12),
      sq_nonneg (B1 - B2), sq_nonneg (B1 - B12), sq_nonneg (B2 - B12)]
  have hB0 : B0 ^ 2 = frobNormSq (H (0, 0)) := Real.sq_sqrt (frobNormSq_nonneg _)
  have hB1 : B1 ^ 2 ≤ (R : ℝ) * ∑ r ∈ Finset.range R, frobNormSq (H ((r + 1 : ℕ), 0) - H (r, 0)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R) (fun _ => (1 : ℝ))
      (fun r => Real.sqrt (frobNormSq (H ((r + 1 : ℕ), 0) - H (r, 0))))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    exact hcs.trans_eq (by congr 1; refine Finset.sum_congr rfl fun r _ => Real.sq_sqrt (frobNormSq_nonneg _))
  have hB2 : B2 ^ 2 ≤ (R : ℝ) * ∑ s ∈ Finset.range R, frobNormSq (H (0, (s + 1 : ℕ)) - H (0, s)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R) (fun _ => (1 : ℝ))
      (fun s => Real.sqrt (frobNormSq (H (0, (s + 1 : ℕ)) - H (0, s))))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    exact hcs.trans_eq (by congr 1; refine Finset.sum_congr rfl fun s _ => Real.sq_sqrt (frobNormSq_nonneg _))
  have hB12 : B12 ^ 2 ≤ (R : ℝ) ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
      frobNormSq ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) - (H (r, (s + 1 : ℕ)) - H (r, s))) := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R) (fun _ => (1 : ℝ))
      (fun r => ∑ s ∈ Finset.range R, Real.sqrt (frobNormSq ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) -
        (H (r, (s + 1 : ℕ)) - H (r, s)))))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs1
    have hcs2 : ∀ r ∈ Finset.range R,
        (∑ s ∈ Finset.range R, Real.sqrt (frobNormSq ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) -
          (H (r, (s + 1 : ℕ)) - H (r, s))))) ^ 2 ≤
        (R : ℝ) * ∑ s ∈ Finset.range R, frobNormSq ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) -
          (H (r, (s + 1 : ℕ)) - H (r, s))) := fun r _ => by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range R) (fun _ => (1 : ℝ))
        (fun s => Real.sqrt (frobNormSq ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) -
          (H (r, (s + 1 : ℕ)) - H (r, s)))))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
      exact h.trans_eq (by congr 1; refine Finset.sum_congr rfl fun s _ => Real.sq_sqrt (frobNormSq_nonneg _))
    calc B12 ^ 2 ≤ (R : ℝ) * ∑ r ∈ Finset.range R, _ := hcs1
      _ ≤ (R : ℝ) * ∑ r ∈ Finset.range R, ((R : ℝ) * ∑ s ∈ Finset.range R, _) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcs2) (Nat.cast_nonneg R)
      _ = (R : ℝ) ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, _ := by
          rw [← Finset.mul_sum]; ring
  calc (finsetSupNonneg E (fun q => Real.sqrt (frobNormSq (H q)))) ^ 2
      ≤ (B0 + B1 + B2 + B12) ^ 2 := pow_le_pow_left₀ (finsetSupNonneg_nonneg _ _) hsup 2
    _ ≤ 4 * (B0 ^ 2 + B1 ^ 2 + B2 ^ 2 + B12 ^ 2) := hsq4
    _ ≤ _ := by linarith

/-! ### 2. Exact `L²` Subcell-Oscillation Bound for `d_S u_d - dSu_d` (`f_i` & `p g_i`) -/

/-- Helper: `L²` average of the 4 `R * Δ_ν` `sup²` terms (`μ, ν ∈ Fin 2`) inside `physMode_subcell_osc_L2_le`. -/
private lemma physMode_subcell_dif_L2_29
    (M : PCMGroupRep) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut C_col : ℝ} (_hCcol : 0 ≤ C_col) (_hM_pos : 0 < M_cut) (_hK : 0 ≤ K_cut)
    (isG : Bool) (col : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (d : OrderedModeIdx M M_cut K_cut → ℝ)
    (_hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (u_d : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hdS_eq : ∀ (μ : Fin 2) (c : Fin L × Fin L) (q : LatticeSite),
      (if μ = 0 then (discreteGradField (R * L) u_d).1 (subcellShiftSite R c q)
       else (discreteGradField (R * L) u_d).2 (subcellShiftSite R c q)) =
      ∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * (((R * L : ℕ) : ℝ) * iterDiff (((R * L : ℕ) : ℝ))⁻¹ [μ] (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / ((R * L : ℕ) : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / ((R * L : ℕ) : ℝ))) : ℝ) : ℂ) • col i)
    (hdiff_step : ∀ (steps : List (Fin 2)) (ν : Fin 2) (c : Fin L × Fin L) (r s : ℕ),
      (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * (((R * L : ℕ) : ℝ) * iterDiff (((R * L : ℕ) : ℝ))⁻¹ steps (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + ((if ν = 0 then (r + 1 : ℕ) else r : ℕ) : ℝ) / ((R * L : ℕ) : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + ((if ν = 1 then (s + 1 : ℕ) else s : ℕ) : ℝ) / ((R * L : ℕ) : ℝ))) : ℝ) : ℂ) • col i) -
      (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * (((R * L : ℕ) : ℝ) * iterDiff (((R * L : ℕ) : ℝ))⁻¹ steps (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / ((R * L : ℕ) : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / ((R * L : ℕ) : ℝ))) : ℝ) : ℂ) • col i) =
      ∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * (((R * L : ℕ) : ℝ) * iterDiff (((R * L : ℕ) : ℝ))⁻¹ (ν :: steps) (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / ((R * L : ℕ) : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / ((R * L : ℕ) : ℝ))) : ℝ) : ℂ) • col i)
    (hS_iter_L2 : ∀ (steps : List (Fin 2)), 2 ≤ steps.length → ∀ (δ δ₁ δ₂ : ℝ),
      |δ| ≤ (((R * L : ℕ) : ℝ))⁻¹ →
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * (((R * L : ℕ) : ℝ) * iterDiff δ steps (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)) : ℝ) : ℂ) • col i) ≤
      ((2 : ℝ) ^ steps.length * 16 * C_col) ^ 2 * (M.dim : ℝ) *
        ((K_cut + 4 * Real.pi * (m : ℝ)) / ((R * L : ℕ) : ℝ)) ^ (2 * (steps.length - 1)) *
        ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2)
    (hpow_α : ∀ (a b : ℕ), a ≤ b → 1 ≤ b →
      ((R : ℝ) ^ a) ^ 2 * ((K_cut + 4 * Real.pi * (m : ℝ)) / ((R * L : ℕ) : ℝ)) ^ (2 * b) ≤
        ((K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)) ^ 2)
    (μ ν : Fin 2) (E : Finset LatticeSite)
    (hE : ∀ q ∈ E, (0 : ℤ) ≤ q.1 ∧ q.1 ≤ (R : ℤ) ∧ (0 : ℤ) ≤ q.2 ∧ q.2 ≤ (R : ℤ)) :
    let S : ℕ := R * L
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let Z2 : ℝ := ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      (R : ℝ) ^ 2 * (finsetSupNonneg E (fun q => Real.sqrt (frobNormSq
        ((if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
            (discreteGradField S u_d).1 (subcellShiftSite R c q)
          else (discreteGradField S u_d).2 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
            (discreteGradField S u_d).2 (subcellShiftSite R c q)))))) ^ 2 ≤
    4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 +
          ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 := by
  intro S α Z2
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hZ2_nn : 0 ≤ Z2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set K4m := K_cut + 4 * Real.pi * (m : ℝ)
  let D0 : Fin L × Fin L → ℝ := fun c =>
    frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
      ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ [ν, μ] (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + 0) ((c.2.1 : ℝ) / (L : ℝ) + 0)) : ℝ) : ℂ) • col i)
  let D1 : Fin L × Fin L → ℕ → ℝ := fun c r =>
    frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
      ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ [0, ν, μ] (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / (S : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + 0)) : ℝ) : ℂ) • col i)
  let D2 : Fin L × Fin L → ℕ → ℝ := fun c s =>
    frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
      ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ [1, ν, μ] (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + 0) ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / (S : ℝ))) : ℝ) : ℂ) • col i)
  let D12 : Fin L × Fin L → ℕ → ℕ → ℝ := fun c r s =>
    frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
      ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ [0, 1, ν, μ] (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / (S : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / (S : ℝ))) : ℝ) : ℂ) • col i)
  have hc_le : ∀ c : Fin L × Fin L,
      (R : ℝ) ^ 2 * (finsetSupNonneg E (fun q => Real.sqrt (frobNormSq
        ((if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
            (discreteGradField S u_d).1 (subcellShiftSite R c q)
          else (discreteGradField S u_d).2 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
            (discreteGradField S u_d).2 (subcellShiftSite R c q)))))) ^ 2 ≤
      4 * ((R : ℝ) ^ 2 * D0 c + (R : ℝ) ^ 3 * ∑ r ∈ Finset.range R, D1 c r +
        (R : ℝ) ^ 3 * ∑ s ∈ Finset.range R, D2 c s +
        (R : ℝ) ^ 4 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, D12 c r s) := by
    intro c
    let H : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q =>
      if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
          (discreteGradField S u_d).1 (subcellShiftSite R c q)
      else (discreteGradField S u_d).2 (subcellShiftSite R c (q.1 + (if ν = 0 then 1 else 0), q.2 + (if ν = 1 then 1 else 0))) -
          (discreteGradField S u_d).2 (subcellShiftSite R c q)
    have hH_nat : ∀ r s : ℕ, H (r, s) =
        ∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ [ν, μ] (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / (S : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / (S : ℝ))) : ℝ) : ℂ) • col i := fun r s => by
      have heq1 : H (r, s) =
          (if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c ((if ν = 0 then (r + 1 : ℕ) else r : ℕ), (if ν = 1 then (s + 1 : ℕ) else s : ℕ)))
           else (discreteGradField S u_d).2 (subcellShiftSite R c ((if ν = 0 then (r + 1 : ℕ) else r : ℕ), (if ν = 1 then (s + 1 : ℕ) else s : ℕ)))) -
          (if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c (r, s))
           else (discreteGradField S u_d).2 (subcellShiftSite R c (r, s))) := by
        dsimp only [H]; by_cases hμ : μ = 0 <;> by_cases hν : ν = 0
        · subst hμ; subst hν; simp [Nat.cast_add]
        · have hν1 : ν = 1 := by omega
          subst hμ; subst hν1; simp [Nat.cast_add]
        · subst hν; simp [hμ, Nat.cast_add]
        · have hν1 : ν = 1 := by omega
          subst hν1; simp [hμ, Nat.cast_add]
      rw [heq1, hdS_eq μ c _, hdS_eq μ c (r, s)]
      simpa only [Int.cast_natCast] using hdiff_step [μ] ν c r s
    have h0_eq : frobNormSq (H (0, 0)) = D0 c := by
      have hz := hH_nat 0 0; simp only [Nat.cast_zero, zero_div] at hz; exact congrArg frobNormSq hz
    have h1_eq : ∀ r : ℕ, frobNormSq (H ((r + 1 : ℕ), 0) - H (r, 0)) = D1 c r := fun r => by
      have ha := hH_nat (r + 1) 0; have hb := hH_nat r 0
      simp only [Nat.cast_zero] at ha hb
      rw [ha, hb]
      have hs := hdiff_step [ν, μ] 0 c r 0
      simpa only [↓reduceIte, Fin.zero_eq_one_iff, Nat.reduceEqDiff, Nat.cast_zero, zero_div] using congrArg frobNormSq hs
    have h2_eq : ∀ s : ℕ, frobNormSq (H (0, (s + 1 : ℕ)) - H (0, s)) = D2 c s := fun s => by
      have ha := hH_nat 0 (s + 1); have hb := hH_nat 0 s
      simp only [Nat.cast_zero] at ha hb
      rw [ha, hb]
      have hs := hdiff_step [ν, μ] 1 c 0 s
      simpa only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Nat.cast_zero, zero_div] using congrArg frobNormSq hs
    have h12_eq : ∀ r s : ℕ,
        frobNormSq ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) -
          (H (r, (s + 1 : ℕ)) - H (r, s))) = D12 c r s := fun r s => by
      rw [hH_nat (r + 1) (s + 1), hH_nat (r + 1) s, hH_nat r (s + 1), hH_nat r s]
      have hs1 := hdiff_step [ν, μ] 1 c (r + 1) s
      have hs2 := hdiff_step [ν, μ] 1 c r s
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hs1 hs2
      have hs3 := hdiff_step [1, ν, μ] 0 c r s
      simp only [↓reduceIte, Fin.zero_eq_one_iff, Nat.reduceEqDiff] at hs3
      rw [hs1, hs2, hs3]
    have ht := mul_le_mul_of_nonneg_left (frobNormSq_rect_sup_sq_le R H E hE) (sq_nonneg (R : ℝ))
    simp_rw [h0_eq, h1_eq, h2_eq, h12_eq] at ht
    linarith
  have hSinv : |(S : ℝ)⁻¹| ≤ (S : ℝ)⁻¹ := by rw [abs_of_pos (inv_pos.mpr hS_pos)]
  have havg0 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ((R : ℝ) ^ 2 * D0 c) ≤
      ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
    rw [← Finset.mul_sum, mul_left_comm]
    have h1 := mul_le_mul_of_nonneg_left (hS_iter_L2 [ν, μ] (by simp) (S : ℝ)⁻¹ 0 0 hSinv) (sq_nonneg (R : ℝ))
    have hp := hpow_α 1 1 le_rfl le_rfl
    calc (R : ℝ) ^ 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, D0 c)
        ≤ (R : ℝ) ^ 2 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (K4m / (S : ℝ)) ^ 2 * Z2) := h1
      _ = ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (((R : ℝ) ^ 1) ^ 2 * (K4m / (S : ℝ)) ^ (2 * 1)) * Z2 := by ring
      _ ≤ _ := by gcongr
  have havg1 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ((R : ℝ) ^ 3 * ∑ r ∈ Finset.range R, D1 c r) ≤
      ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    calc (R : ℝ) ^ 3 * ∑ r ∈ Finset.range R, (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, D1 c r)
        ≤ (R : ℝ) ^ 3 * ∑ _r ∈ Finset.range R,
            (((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (K4m / (S : ℝ)) ^ 4 * Z2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
            hS_iter_L2 [0, ν, μ] (by simp) (S : ℝ)⁻¹ ((r : ℝ) / (S : ℝ)) 0 hSinv) (by positivity)
      _ = ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (((R : ℝ) ^ 2) ^ 2 * (K4m / (S : ℝ)) ^ (2 * 2)) * Z2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by have hp := hpow_α 2 2 le_rfl (by omega); gcongr
  have havg2 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ((R : ℝ) ^ 3 * ∑ s ∈ Finset.range R, D2 c s) ≤
      ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    calc (R : ℝ) ^ 3 * ∑ s ∈ Finset.range R, (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, D2 c s)
        ≤ (R : ℝ) ^ 3 * ∑ _s ∈ Finset.range R,
            (((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (K4m / (S : ℝ)) ^ 4 * Z2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
            hS_iter_L2 [1, ν, μ] (by simp) (S : ℝ)⁻¹ 0 ((s : ℝ) / (S : ℝ)) hSinv) (by positivity)
      _ = ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (((R : ℝ) ^ 2) ^ 2 * (K4m / (S : ℝ)) ^ (2 * 2)) * Z2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by have hp := hpow_α 2 2 le_rfl (by omega); gcongr
  have havg12 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ((R : ℝ) ^ 4 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, D12 c r s) ≤
      ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
    rw [← Finset.mul_sum, mul_left_comm]
    have hswap : (∑ c : Fin L × Fin L, ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, D12 c r s) =
        ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, ∑ c : Fin L × Fin L, D12 c r s := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc (R : ℝ) ^ 4 * ∑ r ∈ Finset.range R, (((L : ℝ) ^ 2)⁻¹ * ∑ s ∈ Finset.range R, ∑ c : Fin L × Fin L, D12 c r s)
        = (R : ℝ) ^ 4 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, D12 c r s) := by
          congr 1; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ ≤ (R : ℝ) ^ 4 * ∑ _r ∈ Finset.range R, ∑ _s ∈ Finset.range R,
            (((2 : ℝ) ^ 4 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (K4m / (S : ℝ)) ^ 6 * Z2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
            hS_iter_L2 [0, 1, ν, μ] (by simp) (S : ℝ)⁻¹ ((r : ℝ) / (S : ℝ)) ((s : ℝ) / (S : ℝ)) hSinv) (by positivity)
      _ = ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (((R : ℝ) ^ 3) ^ 2 * (K4m / (S : ℝ)) ^ (2 * 3)) * Z2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by have hp := hpow_α 3 3 le_rfl (by omega); gcongr
  have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hc_le c) (by positivity : 0 ≤ ((L : ℝ) ^ 2)⁻¹)
  calc ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, _
      ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (4 * ((R : ℝ) ^ 2 * D0 c + (R : ℝ) ^ 3 * ∑ r ∈ Finset.range R, D1 c r +
            (R : ℝ) ^ 3 * ∑ s ∈ Finset.range R, D2 c s +
            (R : ℝ) ^ 4 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, D12 c r s)) := hsum_le
    _ = 4 * ((((L : ℝ) ^ 2)⁻¹ * ∑ c, ((R : ℝ) ^ 2 * D0 c)) +
             (((L : ℝ) ^ 2)⁻¹ * ∑ c, ((R : ℝ) ^ 3 * ∑ r ∈ Finset.range R, D1 c r)) +
             (((L : ℝ) ^ 2)⁻¹ * ∑ c, ((R : ℝ) ^ 3 * ∑ s ∈ Finset.range R, D2 c s)) +
             (((L : ℝ) ^ 2)⁻¹ * ∑ c, ((R : ℝ) ^ 4 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, D12 c r s))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    _ ≤ 4 * ((((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2) +
             (((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2) +
             (((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2) +
             (((2 : ℝ) ^ 4 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add havg0 havg1) havg2) havg12) (by norm_num)
    _ = _ := by ring

/-- Helper: `L²` average of the 2 value-oscillation `sup²` terms (`μ = 0, 1`) inside `physMode_subcell_osc_L2_le`. -/
private lemma physMode_subcell_val_L2_29
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut C_col : ℝ} (_hCcol : 0 ≤ C_col)
    (isG : Bool) (col : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (d : OrderedModeIdx M M_cut K_cut → ℝ)
    (u_d : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (dSu_d : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (hanc_eq : ∀ c : Fin L × Fin L,
      (linCombPair T (dSu_d c)).1 =
        ∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * (((R * L : ℕ) : ℝ) * (normPhysModeScalar m isG i ((c.1.1 : ℝ) / (L : ℝ) + (2 * ((R * L : ℕ) : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)) -
              normPhysModeScalar m isG i ((c.1.1 : ℝ) / (L : ℝ) - (2 * ((R * L : ℕ) : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)))) : ℝ) : ℂ) • col i ∧
      (linCombPair T (dSu_d c)).2 =
        ∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * (((R * L : ℕ) : ℝ) * (normPhysModeScalar m isG i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (2 * ((R * L : ℕ) : ℝ))⁻¹) -
              normPhysModeScalar m isG i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - (2 * ((R * L : ℕ) : ℝ))⁻¹))) : ℝ) : ℂ) • col i)
    (hdS_eq : ∀ (μ : Fin 2) (c : Fin L × Fin L) (q : LatticeSite),
      (if μ = 0 then (discreteGradField (R * L) u_d).1 (subcellShiftSite R c q)
       else (discreteGradField (R * L) u_d).2 (subcellShiftSite R c q)) =
      ∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * (((R * L : ℕ) : ℝ) * iterDiff (((R * L : ℕ) : ℝ))⁻¹ [μ] (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / ((R * L : ℕ) : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / ((R * L : ℕ) : ℝ))) : ℝ) : ℂ) • col i)
    (hdiff_step : ∀ (steps : List (Fin 2)) (ν : Fin 2) (c : Fin L × Fin L) (r s : ℕ),
      (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * (((R * L : ℕ) : ℝ) * iterDiff (((R * L : ℕ) : ℝ))⁻¹ steps (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + ((if ν = 0 then (r + 1 : ℕ) else r : ℕ) : ℝ) / ((R * L : ℕ) : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + ((if ν = 1 then (s + 1 : ℕ) else s : ℕ) : ℝ) / ((R * L : ℕ) : ℝ))) : ℝ) : ℂ) • col i) -
      (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * (((R * L : ℕ) : ℝ) * iterDiff (((R * L : ℕ) : ℝ))⁻¹ steps (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / ((R * L : ℕ) : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / ((R * L : ℕ) : ℝ))) : ℝ) : ℂ) • col i) =
      ∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * (((R * L : ℕ) : ℝ) * iterDiff (((R * L : ℕ) : ℝ))⁻¹ (ν :: steps) (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / ((R * L : ℕ) : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / ((R * L : ℕ) : ℝ))) : ℝ) : ℂ) • col i)
    (hS_iter_L2 : ∀ (steps : List (Fin 2)), 2 ≤ steps.length → ∀ (δ δ₁ δ₂ : ℝ),
      |δ| ≤ (((R * L : ℕ) : ℝ))⁻¹ →
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * (((R * L : ℕ) : ℝ) * iterDiff δ steps (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)) : ℝ) : ℂ) • col i) ≤
      ((2 : ℝ) ^ steps.length * 16 * C_col) ^ 2 * (M.dim : ℝ) *
        ((K_cut + 4 * Real.pi * (m : ℝ)) / ((R * L : ℕ) : ℝ)) ^ (2 * (steps.length - 1)) *
        ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2)
    (hpow_α : ∀ (a b : ℕ), a ≤ b → 1 ≤ b →
      ((R : ℝ) ^ a) ^ 2 * ((K_cut + 4 * Real.pi * (m : ℝ)) / ((R * L : ℕ) : ℝ)) ^ (2 * b) ≤
        ((K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)) ^ 2)
    (μ : Fin 2) (E : Finset LatticeSite)
    (hE : ∀ q ∈ E, (0 : ℤ) ≤ q.1 ∧ q.1 ≤ (R : ℤ) ∧ (0 : ℤ) ≤ q.2 ∧ q.2 ≤ (R : ℤ)) :
    let S : ℕ := R * L
    let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
    let Z2 : ℝ := ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      (finsetSupNonneg E (fun q => Real.sqrt (frobNormSq
        ((if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1
          else (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2))))) ^ 2 ≤
    4 * (6 * ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2) *
      (M.dim : ℝ) * α ^ 2 * Z2 := by
  intro S α Z2
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hZ2_nn : 0 ≤ Z2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set K4m := K_cut + 4 * Real.pi * (m : ℝ)
  have h2sq : ∀ (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      frobNormSq (X + Y) ≤ 2 * frobNormSq X + 2 * frobNormSq Y := fun X Y => by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_frobNormSq_add_le X Y) 2
    rw [Real.sq_sqrt (frobNormSq_nonneg _)] at h1
    have h2 : (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 2 ≤
        2 * Real.sqrt (frobNormSq X) ^ 2 + 2 * Real.sqrt (frobNormSq Y) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (frobNormSq X) - Real.sqrt (frobNormSq Y))]
    rw [Real.sq_sqrt (frobNormSq_nonneg X), Real.sq_sqrt (frobNormSq_nonneg Y)] at h2
    linarith
  have hhalf_δ : |(2 * (S : ℝ))⁻¹| ≤ (S : ℝ)⁻¹ := by
    rw [abs_of_pos (by positivity)]
    exact inv_anti₀ hS_pos (by linarith)
  let T0a : Fin L × Fin L → ℝ := fun c =>
    frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
      ((d i * ((S : ℝ) * iterDiff (2 * (S : ℝ))⁻¹ [μ, μ] (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + 0) ((c.2.1 : ℝ) / (L : ℝ) + 0)) : ℝ) : ℂ) • col i)
  let T0b : Fin L × Fin L → ℝ := fun c =>
    frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
      ((d i * ((S : ℝ) * iterDiff (2 * (S : ℝ))⁻¹ [μ, μ] (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + (if μ = 0 then -(2 * (S : ℝ))⁻¹ else 0))
        ((c.2.1 : ℝ) / (L : ℝ) + (if μ = 0 then 0 else -(2 * (S : ℝ))⁻¹))) : ℝ) : ℂ) • col i)
  let T1 : Fin L × Fin L → ℕ → ℝ := fun c r =>
    frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
      ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ [0, μ] (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / (S : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + 0)) : ℝ) : ℂ) • col i)
  let T2 : Fin L × Fin L → ℕ → ℝ := fun c s =>
    frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
      ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ [1, μ] (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + 0) ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / (S : ℝ))) : ℝ) : ℂ) • col i)
  let T12 : Fin L × Fin L → ℕ → ℕ → ℝ := fun c r s =>
    frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
      ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ [0, 1, μ] (normPhysModeScalar m isG i)
        ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / (S : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / (S : ℝ))) : ℝ) : ℂ) • col i)
  have hc_le : ∀ c : Fin L × Fin L,
      (finsetSupNonneg E (fun q => Real.sqrt (frobNormSq
        ((if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1
          else (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2))))) ^ 2 ≤
      4 * (2 * T0a c + 2 * T0b c + (R : ℝ) * ∑ r ∈ Finset.range R, T1 c r +
        (R : ℝ) * ∑ s ∈ Finset.range R, T2 c s +
        (R : ℝ) ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, T12 c r s) := by
    intro c
    let H : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q =>
      if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1
      else (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2
    have h00_le : frobNormSq (H (0, 0)) ≤ 2 * T0a c + 2 * T0b c := by
      have hsum_eq : H (0, 0) =
          (∑ i : OrderedModeIdx M M_cut K_cut,
            ((d i * ((S : ℝ) * iterDiff (2 * (S : ℝ))⁻¹ [μ, μ] (normPhysModeScalar m isG i)
              ((c.1.1 : ℝ) / (L : ℝ) + 0) ((c.2.1 : ℝ) / (L : ℝ) + 0)) : ℝ) : ℂ) • col i) +
          (∑ i : OrderedModeIdx M M_cut K_cut,
            ((d i * ((S : ℝ) * iterDiff (2 * (S : ℝ))⁻¹ [μ, μ] (normPhysModeScalar m isG i)
              ((c.1.1 : ℝ) / (L : ℝ) + (if μ = 0 then -(2 * (S : ℝ))⁻¹ else 0))
              ((c.2.1 : ℝ) / (L : ℝ) + (if μ = 0 then 0 else -(2 * (S : ℝ))⁻¹))) : ℝ) : ℂ) • col i) := by
        have hhd := hdS_eq μ c (0, 0)
        dsimp only [H]; rw [← Finset.sum_add_distrib]
        by_cases hμ : μ = 0
        · subst hμ
          simp only [↓reduceIte, Int.cast_zero, zero_div, add_zero] at hhd ⊢
          rw [hhd, (hanc_eq c).1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_smul, ← add_smul, ← Complex.ofReal_sub, ← Complex.ofReal_add]; congr 2
          dsimp only [iterDiff, axisShift2]; simp only [↓reduceIte]
          have h1 : (c.1.1 : ℝ) / (L : ℝ) + (S : ℝ)⁻¹ = (c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹ + (2 * (S : ℝ))⁻¹ := by
            field_simp [hS_pos.ne']; ring
          have h2 : (c.1.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ + (2 * (S : ℝ))⁻¹ = (c.1.1 : ℝ) / (L : ℝ) := by ring
          have h3 : (c.1.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ = (c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹ := by ring
          rw [h1, h2, h3]; ring
        · have hμ1 : μ = 1 := by omega
          subst hμ1
          simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Int.cast_zero, zero_div, add_zero] at hhd ⊢
          rw [hhd, (hanc_eq c).2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_smul, ← add_smul, ← Complex.ofReal_sub, ← Complex.ofReal_add]; congr 2
          dsimp only [iterDiff, axisShift2]; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
          have h1 : (c.2.1 : ℝ) / (L : ℝ) + (S : ℝ)⁻¹ = (c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹ + (2 * (S : ℝ))⁻¹ := by
            field_simp [hS_pos.ne']; ring
          have h2 : (c.2.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ + (2 * (S : ℝ))⁻¹ = (c.2.1 : ℝ) / (L : ℝ) := by ring
          have h3 : (c.2.1 : ℝ) / (L : ℝ) + -(2 * (S : ℝ))⁻¹ = (c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹ := by ring
          rw [h1, h2, h3]; ring
      rw [hsum_eq]; exact h2sq _ _
    have hH_sub : ∀ q₁ q₂ : LatticeSite,
        H q₁ - H q₂ =
          (if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c q₁)
           else (discreteGradField S u_d).2 (subcellShiftSite R c q₁)) -
          (if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c q₂)
           else (discreteGradField S u_d).2 (subcellShiftSite R c q₂)) := fun q₁ q₂ => by
      dsimp only [H]; split_ifs <;> abel
    have h1_eq : ∀ r : ℕ, frobNormSq (H ((r + 1 : ℕ), 0) - H (r, 0)) = T1 c r := fun r => by
      rw [hH_sub, hdS_eq μ c ((r + 1 : ℕ), 0), hdS_eq μ c (r, 0)]
      have hs := hdiff_step [μ] 0 c r 0
      simp only [↓reduceIte, Fin.zero_eq_one_iff, Nat.reduceEqDiff, Nat.cast_zero, zero_div] at hs
      simpa only [Int.cast_natCast, Int.cast_zero, zero_div] using congrArg frobNormSq hs
    have h2_eq : ∀ s : ℕ, frobNormSq (H (0, (s + 1 : ℕ)) - H (0, s)) = T2 c s := fun s => by
      rw [hH_sub, hdS_eq μ c (0, (s + 1 : ℕ)), hdS_eq μ c (0, s)]
      have hs := hdiff_step [μ] 1 c 0 s
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Nat.cast_zero, zero_div] at hs
      simpa only [Int.cast_natCast, Int.cast_zero, zero_div] using congrArg frobNormSq hs
    have h12_eq : ∀ r s : ℕ,
        frobNormSq ((H ((r + 1 : ℕ), (s + 1 : ℕ)) - H ((r + 1 : ℕ), s)) -
          (H (r, (s + 1 : ℕ)) - H (r, s))) = T12 c r s := fun r s => by
      rw [hH_sub, hH_sub, hdS_eq μ c ((r + 1 : ℕ), (s + 1 : ℕ)), hdS_eq μ c ((r + 1 : ℕ), s),
        hdS_eq μ c (r, (s + 1 : ℕ)), hdS_eq μ c (r, s)]
      have hs1 := hdiff_step [μ] 1 c (r + 1) s
      have hs2 := hdiff_step [μ] 1 c r s
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hs1 hs2
      have hs3 := hdiff_step [1, μ] 0 c r s
      simp only [↓reduceIte, Fin.zero_eq_one_iff, Nat.reduceEqDiff] at hs3
      simp only [Int.cast_natCast]
      rw [hs1, hs2, hs3]
    have ht := frobNormSq_rect_sup_sq_le R H E hE
    simp_rw [h1_eq, h2_eq, h12_eq] at ht
    linarith only [ht, h00_le]
  have havg0a : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, T0a c ≤
      ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
    have h1 := hS_iter_L2 [μ, μ] (by simp) (2 * (S : ℝ))⁻¹ 0 0 hhalf_δ
    have hp := hpow_α 0 1 (by omega) (by omega)
    simp only [pow_zero, one_pow, one_mul, mul_one] at hp
    simp only [List.length_cons, List.length_nil] at h1
    exact h1.trans (by gcongr)
  have havg0b : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, T0b c ≤
      ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
    have h1 := hS_iter_L2 [μ, μ] (by simp) (2 * (S : ℝ))⁻¹
      (if μ = 0 then -(2 * (S : ℝ))⁻¹ else 0) (if μ = 0 then 0 else -(2 * (S : ℝ))⁻¹) hhalf_δ
    have hp := hpow_α 0 1 (by omega) (by omega)
    simp only [pow_zero, one_pow, one_mul, mul_one] at hp
    simp only [List.length_cons, List.length_nil] at h1
    exact h1.trans (by gcongr)
  have hSinv : |(S : ℝ)⁻¹| ≤ (S : ℝ)⁻¹ := by rw [abs_of_pos (inv_pos.mpr hS_pos)]
  have havg1 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ((R : ℝ) * ∑ r ∈ Finset.range R, T1 c r) ≤
      ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    calc (R : ℝ) * ∑ r ∈ Finset.range R, (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, T1 c r)
        ≤ (R : ℝ) * ∑ _r ∈ Finset.range R,
            (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (K4m / (S : ℝ)) ^ 2 * Z2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
            hS_iter_L2 [0, μ] (by simp) (S : ℝ)⁻¹ ((r : ℝ) / (S : ℝ)) 0 hSinv) (Nat.cast_nonneg R)
      _ = ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (((R : ℝ) ^ 1) ^ 2 * (K4m / (S : ℝ)) ^ (2 * 1)) * Z2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
          have hp := hpow_α 1 1 le_rfl le_rfl; gcongr
  have havg2 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ((R : ℝ) * ∑ s ∈ Finset.range R, T2 c s) ≤
      ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    calc (R : ℝ) * ∑ s ∈ Finset.range R, (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, T2 c s)
        ≤ (R : ℝ) * ∑ _s ∈ Finset.range R,
            (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (K4m / (S : ℝ)) ^ 2 * Z2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
            hS_iter_L2 [1, μ] (by simp) (S : ℝ)⁻¹ 0 ((s : ℝ) / (S : ℝ)) hSinv) (Nat.cast_nonneg R)
      _ = ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (((R : ℝ) ^ 1) ^ 2 * (K4m / (S : ℝ)) ^ (2 * 1)) * Z2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
          have hp := hpow_α 1 1 le_rfl le_rfl; gcongr
  have havg12 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ((R : ℝ) ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, T12 c r s) ≤
      ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
    rw [← Finset.mul_sum, mul_left_comm]
    have hswap : (∑ c : Fin L × Fin L, ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, T12 c r s) =
        ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, ∑ c : Fin L × Fin L, T12 c r s := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc (R : ℝ) ^ 2 * ∑ r ∈ Finset.range R, (((L : ℝ) ^ 2)⁻¹ * ∑ s ∈ Finset.range R, ∑ c : Fin L × Fin L, T12 c r s)
        = (R : ℝ) ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, T12 c r s) := by
          congr 1; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      _ ≤ (R : ℝ) ^ 2 * ∑ _r ∈ Finset.range R, ∑ _s ∈ Finset.range R,
            (((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (K4m / (S : ℝ)) ^ 4 * Z2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
            hS_iter_L2 [0, 1, μ] (by simp) (S : ℝ)⁻¹ ((r : ℝ) / (S : ℝ)) ((s : ℝ) / (S : ℝ)) hSinv) (sq_nonneg _)
      _ = ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * (((R : ℝ) ^ 2) ^ 2 * (K4m / (S : ℝ)) ^ (2 * 2)) * Z2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2 := by
          have hp := hpow_α 2 2 le_rfl (by omega); gcongr
  have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hc_le c) (by positivity : 0 ≤ ((L : ℝ) ^ 2)⁻¹)
  calc ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, _
      ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (4 * (2 * T0a c + 2 * T0b c + (R : ℝ) * ∑ r ∈ Finset.range R, T1 c r +
            (R : ℝ) * ∑ s ∈ Finset.range R, T2 c s +
            (R : ℝ) ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, T12 c r s)) := hsum_le
    _ = 4 * (2 * (((L : ℝ) ^ 2)⁻¹ * ∑ c, T0a c) +
             2 * (((L : ℝ) ^ 2)⁻¹ * ∑ c, T0b c) +
             (((L : ℝ) ^ 2)⁻¹ * ∑ c, ((R : ℝ) * ∑ r ∈ Finset.range R, T1 c r)) +
             (((L : ℝ) ^ 2)⁻¹ * ∑ c, ((R : ℝ) * ∑ s ∈ Finset.range R, T2 c s)) +
             (((L : ℝ) ^ 2)⁻¹ * ∑ c, ((R : ℝ) ^ 2 * ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, T12 c r s))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 4 * (2 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2) +
             2 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2) +
             (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2) +
             (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2) +
             (((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 * (M.dim : ℝ) * α ^ 2 * Z2)) := by
        have h1 := mul_le_mul_of_nonneg_left havg0a (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := mul_le_mul_of_nonneg_left havg0b (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) havg1) havg2) havg12) (by norm_num)
    _ = _ := by ring

private lemma physMode_S_iter_L2_29
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (halias : K_cut < Real.pi * (L : ℝ))
    (isG : Bool) (col : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hcol_span : ∀ i, col i ∈ Submodule.span ℝ (Set.range T))
    (hcol_indep_σ : ∀ a k σ, col (a, (σ, k)) = col (a, (false, k)))
    {C_col : ℝ} (hCcol : 0 ≤ C_col) (hcol_bd : ∀ i, frobNormSq (col i) ≤ C_col ^ 2)
    (d : OrderedModeIdx M M_cut K_cut → ℝ)
    (steps : List (Fin 2)) (h2 : 2 ≤ steps.length) (δ δ₁ δ₂ : ℝ)
    (hδ : |δ| ≤ (((R * L : ℕ) : ℝ))⁻¹) :
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * (((R * L : ℕ) : ℝ) * iterDiff δ steps (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)) : ℝ) : ℂ) • col i) ≤
    ((2 : ℝ) ^ steps.length * 16 * C_col) ^ 2 * (M.dim : ℝ) *
      ((K_cut + 4 * Real.pi * (m : ℝ)) / ((R * L : ℕ) : ℝ)) ^ (2 * (steps.length - 1)) *
      ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
  set S : ℕ := R * L
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  set K4m := K_cut + 4 * Real.pi * (m : ℝ)
  set Z2 := ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2
  have hZ2_nn : 0 ≤ Z2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpull_S : ∀ c : Fin L × Fin L,
      frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * ((S : ℝ) * iterDiff δ steps (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)) : ℝ) : ℂ) • col i) =
      (S : ℝ) ^ 2 * frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * iterDiff δ steps (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) : ℝ) : ℂ) • col i) := fun c => by
    have hsc : (∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * ((S : ℝ) * iterDiff δ steps (normPhysModeScalar m isG i)
              ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂)) : ℝ) : ℂ) • col i) =
        ((S : ℝ) : ℂ) • ∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * iterDiff δ steps (normPhysModeScalar m isG i)
              ((c.1.1 : ℝ) / (L : ℝ) + δ₁) ((c.2.1 : ℝ) / (L : ℝ) + δ₂) : ℝ) : ℂ) • col i := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul]; congr 2; ring
    rw [hsc]; unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  simp_rw [hpull_S, ← Finset.mul_sum]
  have hL2 := physMode_iterDiff_grid_L2_le M T hskew horth hL hM_pos hK hMm halias
    isG col hcol_span hcol_indep_σ hCcol hcol_bd δ δ₁ δ₂ steps (by omega) d
  rw [← mul_assoc, mul_comm (((L : ℝ) ^ 2)⁻¹), mul_assoc]
  have hSδ : (S : ℝ) * (|δ| * (K4m * |δ|) ^ (steps.length - 1)) ≤ (K4m / (S : ℝ)) ^ (steps.length - 1) := by
    have h1 : (S : ℝ) * |δ| ≤ 1 := by
      calc (S : ℝ) * |δ| ≤ (S : ℝ) * (S : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hδ hS_pos.le
        _ = 1 := mul_inv_cancel₀ hS_pos.ne'
    have h2 : (K4m * |δ|) ^ (steps.length - 1) ≤ (K4m / (S : ℝ)) ^ (steps.length - 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    calc (S : ℝ) * (|δ| * (K4m * |δ|) ^ (steps.length - 1))
        = ((S : ℝ) * |δ|) * (K4m * |δ|) ^ (steps.length - 1) := by ring
      _ ≤ 1 * (K4m / (S : ℝ)) ^ (steps.length - 1) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = (K4m / (S : ℝ)) ^ (steps.length - 1) := one_mul _
  have hSδ2 : (S : ℝ) ^ 2 * (|δ| * (K4m * |δ|) ^ (steps.length - 1)) ^ 2 ≤
      (K4m / (S : ℝ)) ^ (2 * (steps.length - 1)) := by
    rw [← mul_pow, pow_mul']
    exact pow_le_pow_left₀ (by positivity) hSδ 2
  calc (S : ℝ) ^ 2 * (((L : ℝ) ^ 2)⁻¹ * ∑ c, _)
      ≤ (S : ℝ) ^ 2 * (((2 : ℝ) ^ steps.length * 16 * C_col) ^ 2 * (M.dim : ℝ) *
          (|δ| * (K4m * |δ|) ^ (steps.length - 1)) ^ 2 * Z2) :=
        mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
    _ = ((2 : ℝ) ^ steps.length * 16 * C_col) ^ 2 * (M.dim : ℝ) *
          ((S : ℝ) ^ 2 * (|δ| * (K4m * |δ|) ^ (steps.length - 1)) ^ 2) * Z2 := by ring
    _ ≤ ((2 : ℝ) ^ steps.length * 16 * C_col) ^ 2 * (M.dim : ℝ) *
          (K4m / (S : ℝ)) ^ (2 * (steps.length - 1)) * Z2 := by gcongr

private lemma six_sq_bound_29 (R : ℕ) (x1 x2 x3 x4 x5 x6 : ℝ) :
    (x1 + x2 + (R : ℝ) * (x3 + x4 + x5 + x6)) ^ 2 ≤
    6 * (x1 ^ 2 + x2 ^ 2 + (R : ℝ) ^ 2 * x3 ^ 2 + (R : ℝ) ^ 2 * x4 ^ 2 +
      (R : ℝ) ^ 2 * x5 ^ 2 + (R : ℝ) ^ 2 * x6 ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6)) (fun _ => (1 : ℝ))
    ![x1, x2, (R : ℝ) * x3, (R : ℝ) * x4, (R : ℝ) * x5, (R : ℝ) * x6]
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    one_mul, one_pow] at h
  norm_num at h
  have heq : x1 + x2 + (R : ℝ) * x3 + (R : ℝ) * x4 + (R : ℝ) * x5 + (R : ℝ) * x6 =
      x1 + x2 + (R : ℝ) * (x3 + x4 + x5 + x6) := by ring
  rw [heq] at h
  linarith [show ((R : ℝ) * x3) ^ 2 = (R : ℝ) ^ 2 * x3 ^ 2 by ring,
    show ((R : ℝ) * x4) ^ 2 = (R : ℝ) ^ 2 * x4 ^ 2 by ring,
    show ((R : ℝ) * x5) ^ 2 = (R : ℝ) ^ 2 * x5 ^ 2 by ring,
    show ((R : ℝ) * x6) ^ 2 = (R : ℝ) ^ 2 * x6 ^ 2 by ring]

/-- Exact `L²(Fin L × Fin L)` subcell-oscillation bound for ANY linear combination
`u_d(x) = ∑_i d_i * normPhysModeScalar m isG i (x/S) • col i` with centered half-step corner
anchor `dSu_d`:
`L⁻² ∑_c (staggeredCellC1Norm R (d_S u_d - dSu_d)_c)² ≤ C_osc * M.dim * C_col² * ((K + 4π m) / L)² * ∑ d²`! -/
public theorem physMode_subcell_osc_L2_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut)
    (hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut) (halias : K_cut < Real.pi * (L : ℝ))
    (hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
    (isG : Bool) (col : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hcol_span : ∀ i, col i ∈ Submodule.span ℝ (Set.range T))
    (hcol_indep_σ : ∀ a k σ, col (a, (σ, k)) = col (a, (false, k)))
    {C_col : ℝ} (hCcol : 0 ≤ C_col) (hcol_bd : ∀ i, frobNormSq (col i) ≤ C_col ^ 2)
    (d : OrderedModeIdx M M_cut K_cut → ℝ) :
    let S : ℕ := R * L
    let uCont : OrderedModeIdx M M_cut K_cut → ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i x y => ((normPhysModeScalar m isG i x y : ℝ) : ℂ) • col i
    let u_d : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun x => ∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i : ℝ) : ℂ) • uCont i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))
    let dSu_d : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun c j => ∑ i : OrderedModeIdx M M_cut K_cut, d i * centeredHalfStepCornerCoords M S L T (uCont i) c j
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      (staggeredCellC1Norm R
        (fun q => (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)
        (fun q => (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2)) ^ 2 ≤
      100000000 * C_col ^ 2 * (M.dim : ℝ) *
        ((K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)) ^ 2 * ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2 := by
  intro S uCont u_d dSu_d
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hS_eq : (S : ℝ) = (R : ℝ) * (L : ℝ) := by dsimp only [S]; push_cast; rfl
  set α := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
  have hα_nn : 0 ≤ α := by positivity
  set Z2 := ∑ i : OrderedModeIdx M M_cut K_cut, (d i) ^ 2
  have hZ2_nn : 0 ≤ Z2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set K4m := K_cut + 4 * Real.pi * (m : ℝ)
  -- Helper: evaluate `linCombPair T (dSu_d c)` directly as centered half-step of `uCont`!
  have hanc_eq : ∀ (c : Fin L × Fin L),
      (linCombPair T (dSu_d c)).1 =
        ∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * ((S : ℝ) * (normPhysModeScalar m isG i ((c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)) -
            normPhysModeScalar m isG i ((c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)))) : ℝ) : ℂ) • col i ∧
      (linCombPair T (dSu_d c)).2 =
        ∑ i : OrderedModeIdx M M_cut K_cut,
          ((d i * ((S : ℝ) * (normPhysModeScalar m isG i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) -
            normPhysModeScalar m isG i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹))) : ℝ) : ℂ) • col i := by
    intro c
    have hlin_pair : ∀ (μ : Fin 2),
        (if μ = 0 then (linCombPair T (dSu_d c)).1 else (linCombPair T (dSu_d c)).2) =
        ∑ i : OrderedModeIdx M M_cut K_cut, ((d i : ℝ) : ℂ) •
          ((S : ℝ) : ℂ) • (if μ = 0 then
            uCont i ((c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)) -
            uCont i ((c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ))
          else
            uCont i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) -
            uCont i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹)) := by
      intro μ
      let X : OrderedModeIdx M M_cut K_cut → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i =>
        ((S : ℝ) : ℂ) • (if μ = 0 then
          uCont i ((c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ)) -
          uCont i ((c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) ((c.2.1 : ℝ) / (L : ℝ))
        else
          uCont i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) -
          uCont i ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹))
      have hX_mem : ∀ i : OrderedModeIdx M M_cut K_cut, X i ∈ Submodule.span ℝ (Set.range T) := fun i => by
        dsimp only [X]; refine Submodule.smul_mem _ (S : ℝ) ?_
        split_ifs <;> exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hcol_span i)) (Submodule.smul_mem _ _ (hcol_span i))
      have hcoord_sum : ∀ (b : Fin M.dim),
          (((∑ i : OrderedModeIdx M M_cut K_cut, d i * frobInner (T b) (X i)) : ℝ) : ℂ) • T b =
          ∑ i : OrderedModeIdx M M_cut K_cut, ((d i : ℝ) : ℂ) • ((frobInner (T b) (X i) : ℝ) : ℂ) • T b := fun b => by
        rw [Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul, smul_smul]
      have hLHS_eq : (if μ = 0 then (linCombPair T (dSu_d c)).1 else (linCombPair T (dSu_d c)).2) =
          ∑ b : Fin M.dim, (((∑ i : OrderedModeIdx M M_cut K_cut, d i * frobInner (T b) (X i)) : ℝ) : ℂ) • T b := by
        unfold linCombPair dSu_d centeredHalfStepCornerCoords
        by_cases hμ : μ = 0
        · subst hμ; simp only [↓reduceIte, X]
        · have hμ1 : μ = 1 := by omega
          subst hμ1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, X]
      rw [hLHS_eq]; simp_rw [hcoord_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.smul_sum, ← eq_sum_frobInner_of_mem_span M T horth (hX_mem i)]
    constructor
    · have h0 := hlin_pair 0; simp only [↓reduceIte] at h0; rw [h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [uCont]; rw [← sub_smul, smul_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc]
    · have h1 := hlin_pair 1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at h1; rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [uCont]; rw [← sub_smul, smul_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc]
  -- Helper: evaluate `(discreteGradField S u_d).μ (subcellShiftSite R c q)` via `iterDiff (S⁻¹) [μ]`!
  have hshift_coord : ∀ (c : Fin L × Fin L) (q : LatticeSite),
      ((subcellShiftSite R c q).1 : ℝ) / (S : ℝ) = (c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ) ∧
      ((subcellShiftSite R c q).2 : ℝ) / (S : ℝ) = (c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ) := fun c q => by
    unfold subcellShiftSite; dsimp only [S]
    constructor <;> (push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring)
  -- Helper: bound `L⁻² ∑ c, frobNormSq (S * iterDiff δ steps u_d (z_c + (δ₁, δ₂)))` cleanly!
  have hS_iter_L2 := physMode_S_iter_L2_29 M T hskew horth hR hL hM_pos hK hMm halias
    isG col hcol_span hcol_indep_σ hCcol hcol_bd d
  -- Helper: power comparison `(R^a * (K4m / S)^b)² ≤ α²` whenever `a ≤ b`, `1 ≤ b`!
  have hpow_α : ∀ (a b : ℕ), a ≤ b → 1 ≤ b →
      ((R : ℝ) ^ a) ^ 2 * (K4m / (S : ℝ)) ^ (2 * b) ≤ α ^ 2 := by
    intro a b hab hb1
    have hKS : K4m / (S : ℝ) = α / (R : ℝ) := by
      dsimp only [α, K4m]; rw [hS_eq]; field_simp [hR_pos.ne', hL_pos.ne']
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hRa : (R : ℝ) ^ a ≤ (R : ℝ) ^ b := pow_le_pow_right₀ hR1 hab
    have h1 : (R : ℝ) ^ a * (K4m / (S : ℝ)) ^ b ≤ α ^ b := by
      rw [hKS, div_pow]
      calc (R : ℝ) ^ a * (α ^ b / (R : ℝ) ^ b)
          ≤ (R : ℝ) ^ b * (α ^ b / (R : ℝ) ^ b) := mul_le_mul_of_nonneg_right hRa (by positivity)
        _ = α ^ b := by field_simp [(pow_pos hR_pos b).ne']
    have h2 : α ^ b ≤ α := by
      calc α ^ b = α * α ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb1]
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hα_nn hKL1) hα_nn
        _ = α := mul_one _
    have hsq := pow_le_pow_left₀ (by positivity) (h1.trans h2) 2
    have hpow_r : ((K4m / (S : ℝ)) ^ b) ^ 2 = (K4m / (S : ℝ)) ^ (2 * b) := by
      rw [← pow_mul, mul_comm]
    rwa [mul_pow, hpow_r] at hsq
  -- Now bound each of the 6 `staggeredCellC1Norm R` components on `c` via `frobNormSq_rect_sup_sq_le`!
  have h6sq := six_sq_bound_29 R
  -- Bounds for `cellHorizEdges R`, `cellVertEdges R`, and `validGridNeighbors` lying inside `[0, R]²`
  have hE_H : ∀ q ∈ cellHorizEdges R, (0 : ℤ) ≤ q.1 ∧ q.1 ≤ (R : ℤ) ∧ (0 : ℤ) ≤ q.2 ∧ q.2 ≤ (R : ℤ) := fun q hq => by
    unfold cellHorizEdges at hq; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hq; omega
  have hE_V : ∀ q ∈ cellVertEdges R, (0 : ℤ) ≤ q.1 ∧ q.1 ≤ (R : ℤ) ∧ (0 : ℤ) ≤ q.2 ∧ q.2 ≤ (R : ℤ) := fun q hq => by
    unfold cellVertEdges at hq; simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hq; omega
  have hE_sub : ∀ (E : Finset LatticeSite) (δ : LatticeSite),
      (∀ q ∈ E, (0 : ℤ) ≤ q.1 ∧ q.1 ≤ (R : ℤ) ∧ (0 : ℤ) ≤ q.2 ∧ q.2 ≤ (R : ℤ)) →
      ∀ q ∈ validGridNeighbors E δ, (0 : ℤ) ≤ q.1 ∧ q.1 ≤ (R : ℤ) ∧ (0 : ℤ) ≤ q.2 ∧ q.2 ≤ (R : ℤ) :=
    fun E δ hE q hq => hE q (Finset.mem_filter.mp hq).1
  -- Exact `iterDiff` identifications for all 6 matrix fields on subcell `c`!
  have hdS_eq : ∀ (μ : Fin 2) (c : Fin L × Fin L) (q : LatticeSite),
      (if μ = 0 then (discreteGradField S u_d).1 (subcellShiftSite R c q)
       else (discreteGradField S u_d).2 (subcellShiftSite R c q)) =
      ∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ [μ] (normPhysModeScalar m isG i)
            ((c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ))
            ((c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ))) : ℝ) : ℂ) • col i := by
    intro μ c q
    unfold discreteGradField u_d
    dsimp only [uCont, iterDiff, axisShift2]
    have hq0 := hshift_coord c q
    have hq1 := hshift_coord c (q.1 + 1, q.2)
    have hq2 := hshift_coord c (q.1, q.2 + 1)
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsh1 : (subcellShiftSite R c q).1 + 1 = (subcellShiftSite R c (q.1 + 1, q.2)).1 := by
        unfold subcellShiftSite; omega
      rw [hsh1, hq0.1, hq0.2, hq1.1]
      have hx : (c.1.1 : ℝ) / (L : ℝ) + (((q.1 + 1 : ℤ) : ℝ) / (S : ℝ)) =
          (c.1.1 : ℝ) / (L : ℝ) + (q.1 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by push_cast; field_simp [hS_pos.ne']; ring
      rw [hx, smul_smul, smul_smul, ← sub_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul]; congr 2; ring
    · have hμ1 : μ = 1 := by omega
      subst hμ1
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsh2 : (subcellShiftSite R c q).2 + 1 = (subcellShiftSite R c (q.1, q.2 + 1)).2 := by
        unfold subcellShiftSite; omega
      rw [hsh2, hq0.1, hq0.2, hq2.2]
      have hy : (c.2.1 : ℝ) / (L : ℝ) + (((q.2 + 1 : ℤ) : ℝ) / (S : ℝ)) =
          (c.2.1 : ℝ) / (L : ℝ) + (q.2 : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by push_cast; field_simp [hS_pos.ne']; ring
      rw [hy, smul_smul, smul_smul, ← sub_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul]; congr 2; ring
  -- Exact finite-difference helper for `(discreteGradField S u_d)_μ` on subcell `c`!
  have hdiff_step : ∀ (steps : List (Fin 2)) (α_dir : Fin 2) (c : Fin L × Fin L) (r s : ℕ),
      (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ steps (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + ((if α_dir = 0 then (r + 1 : ℕ) else r : ℕ) : ℝ) / (S : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + ((if α_dir = 1 then (s + 1 : ℕ) else s : ℕ) : ℝ) / (S : ℝ))) : ℝ) : ℂ) • col i) -
      (∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ steps (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / (S : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / (S : ℝ))) : ℝ) : ℂ) • col i) =
      ∑ i : OrderedModeIdx M M_cut K_cut,
        ((d i * ((S : ℝ) * iterDiff (S : ℝ)⁻¹ (α_dir :: steps) (normPhysModeScalar m isG i)
          ((c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / (S : ℝ))
          ((c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / (S : ℝ))) : ℝ) : ℂ) • col i := by
    intro steps α_dir c r s
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, ← Complex.ofReal_sub]; congr 2
    dsimp only [iterDiff, axisShift2]
    by_cases hα : α_dir = 0
    · subst hα; simp only [↓reduceIte, Fin.zero_eq_one_iff, Nat.reduceEqDiff]
      have hx : (c.1.1 : ℝ) / (L : ℝ) + (((r + 1 : ℕ) : ℝ) / (S : ℝ)) =
          (c.1.1 : ℝ) / (L : ℝ) + (r : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by push_cast; field_simp [hS_pos.ne']; ring
      rw [hx]; ring
    · have hα1 : α_dir = 1 := by omega
      subst hα1; simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      have hy : (c.2.1 : ℝ) / (L : ℝ) + (((s + 1 : ℕ) : ℝ) / (S : ℝ)) =
          (c.2.1 : ℝ) / (L : ℝ) + (s : ℝ) / (S : ℝ) + (S : ℝ)⁻¹ := by push_cast; field_simp [hS_pos.ne']; ring
      rw [hy]; ring
  -- Part A: `L²` average of the 2 value-oscillation `sup²` terms (`μ = 0, 1`)
  have hval_L2 := physMode_subcell_val_L2_29 M T hR hL hCcol isG col d u_d dSu_d hanc_eq
    hdS_eq hdiff_step hS_iter_L2 hpow_α
  -- Part B: `L²` average of the 4 `R * Δ_ν` `sup²` terms (`μ, ν ∈ Fin 2`)!
  have hdif_L2 := physMode_subcell_dif_L2_29 M hR hL hCcol hM_pos hK isG col d hKL1 u_d
    hdS_eq hdiff_step hS_iter_L2 hpow_α
  -- Combine all 6 pieces using `h6sq` with explicit named cell functions (zero metavariables)!
  let f1 : Fin L × Fin L → ℝ := fun c =>
    (finsetSupNonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq
      ((discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)))) ^ 2
  let f2 : Fin L × Fin L → ℝ := fun c =>
    (finsetSupNonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq
      ((discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2)))) ^ 2
  let f3 : Fin L × Fin L → ℝ := fun c =>
    (R : ℝ) ^ 2 * (finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (1, 0)) (fun q => Real.sqrt (frobNormSq
      ((discreteGradField S u_d).1 (subcellShiftSite R c (q.1 + 1, q.2)) - (discreteGradField S u_d).1 (subcellShiftSite R c q))))) ^ 2
  let f4 : Fin L × Fin L → ℝ := fun c =>
    (R : ℝ) ^ 2 * (finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (0, 1)) (fun q => Real.sqrt (frobNormSq
      ((discreteGradField S u_d).1 (subcellShiftSite R c (q.1, q.2 + 1)) - (discreteGradField S u_d).1 (subcellShiftSite R c q))))) ^ 2
  let f5 : Fin L × Fin L → ℝ := fun c =>
    (R : ℝ) ^ 2 * (finsetSupNonneg (validGridNeighbors (cellVertEdges R) (1, 0)) (fun q => Real.sqrt (frobNormSq
      ((discreteGradField S u_d).2 (subcellShiftSite R c (q.1 + 1, q.2)) - (discreteGradField S u_d).2 (subcellShiftSite R c q))))) ^ 2
  let f6 : Fin L × Fin L → ℝ := fun c =>
    (R : ℝ) ^ 2 * (finsetSupNonneg (validGridNeighbors (cellVertEdges R) (0, 1)) (fun q => Real.sqrt (frobNormSq
      ((discreteGradField S u_d).2 (subcellShiftSite R c (q.1, q.2 + 1)) - (discreteGradField S u_d).2 (subcellShiftSite R c q))))) ^ 2
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hv0 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f1 c ≤
      4 * (6 * ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 := by
    simpa only [↓reduceIte] using hval_L2 0 (cellHorizEdges R) hE_H
  have hv1 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f2 c ≤
      4 * (6 * ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 := by
    simpa only [h10, ↓reduceIte] using hval_L2 1 (cellVertEdges R) hE_V
  have hd00 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f3 c ≤
      4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 +
            ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 := by
    simpa only [↓reduceIte, h01, add_zero] using hdif_L2 0 0 (validGridNeighbors (cellHorizEdges R) (1, 0)) (hE_sub _ _ hE_H)
  have hd01 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f4 c ≤
      4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 +
            ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 := by
    simpa only [↓reduceIte, h10, add_zero] using hdif_L2 0 1 (validGridNeighbors (cellHorizEdges R) (0, 1)) (hE_sub _ _ hE_H)
  have hd10 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f5 c ≤
      4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 +
            ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 := by
    simpa only [↓reduceIte, h01, h10, add_zero] using hdif_L2 1 0 (validGridNeighbors (cellVertEdges R) (1, 0)) (hE_sub _ _ hE_V)
  have hd11 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, f6 c ≤
      4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 +
            ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 := by
    simpa only [↓reduceIte, h10, add_zero] using hdif_L2 1 1 (validGridNeighbors (cellVertEdges R) (0, 1)) (hE_sub _ _ hE_V)
  have hcell_6 : ∀ c : Fin L × Fin L,
      (staggeredCellC1Norm R
        (fun q => (discreteGradField S u_d).1 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).1)
        (fun q => (discreteGradField S u_d).2 (subcellShiftSite R c q) - (linCombPair T (dSu_d c)).2)) ^ 2 ≤
      6 * (f1 c + f2 c + f3 c + f4 c + f5 c + f6 c) := fun c => by
    unfold staggeredCellC1Norm
    have hsub_c : ∀ (A B C : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), (A - C) - (B - C) = A - B := fun _ _ _ => by abel
    simp_rw [hsub_c]; exact h6sq _ _ _ _ _ _
  have hsum_all := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcell_6 c) (by positivity : 0 ≤ ((L : ℝ) ^ 2)⁻¹)
  have hconst_le :
      6 * (2 * (4 * (6 * ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2)) +
           4 * (4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 +
                 ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2))) ≤ 100000000 * C_col ^ 2 := by
    have heq : 6 * (2 * (4 * (6 * ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2)) +
           4 * (4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 +
                 ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2))) = 11796480 * C_col ^ 2 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C_col)
  have hfac_nn : 0 ≤ (M.dim : ℝ) * α ^ 2 * Z2 := by positivity
  have hadd6 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hv0 hv1) hd00) hd01) hd10) hd11
  have h6_split : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, 6 * (f1 c + f2 c + f3 c + f4 c + f5 c + f6 c) =
      6 * ((((L : ℝ) ^ 2)⁻¹ * ∑ c, f1 c) + (((L : ℝ) ^ 2)⁻¹ * ∑ c, f2 c) +
           (((L : ℝ) ^ 2)⁻¹ * ∑ c, f3 c) + (((L : ℝ) ^ 2)⁻¹ * ∑ c, f4 c) +
           (((L : ℝ) ^ 2)⁻¹ * ∑ c, f5 c) + (((L : ℝ) ^ 2)⁻¹ * ∑ c, f6 c)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  have h6_rhs :
      6 * (4 * (6 * ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 +
           4 * (6 * ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 +
           4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 +
           4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 +
           4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2 +
           4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2) * (M.dim : ℝ) * α ^ 2 * Z2) =
      6 * (2 * (4 * (6 * ((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2)) +
           4 * (4 * (((2 : ℝ) ^ 2 * 16 * C_col) ^ 2 + 2 * ((2 : ℝ) ^ 3 * 16 * C_col) ^ 2 +
                 ((2 : ℝ) ^ 4 * 16 * C_col) ^ 2))) * ((M.dim : ℝ) * α ^ 2 * Z2) := by ring
  have h1 := hsum_all.trans_eq h6_split
  have h2 := (mul_le_mul_of_nonneg_left hadd6 (by norm_num : (0 : ℝ) ≤ 6)).trans_eq h6_rhs
  have h3 := mul_le_mul_of_nonneg_right hconst_le hfac_nn
  exact ((h1.trans h2).trans h3).trans_eq (by ring)

end PCMMassGap
