-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.OrderedScoreDerivations
public import PCMMassGap.Proofs.AnnulusShellBounds
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.OrderedScoreMomentBridge

/-!
# Section 2.2 Five-Term Ordered Pair Bound & Exact Score-Integral Vanishing (`v1.tex:586–765`)

Proves directly in Lean the concrete five-term decomposition of `eq:five` on the canonical
paired half-annulus `OrderedModeIdx M M_cut K_cut`:
1. **`score_const_mul_mean_zero`**: `E[Z(u) · c] = 0` for every deterministic constant `c`
   (direct consequence of `eq:score` `alg.ibp` + `alg.D_const`, discharging the deterministic
   integral cancellation in Terms 3 & 4 of `eq:five`, `v1.tex:612`).
2. **`ordered_five_terms_to_contact_plus_rem`**: Conditional algebraic reduction splitting the
   ordered (`p_i ≥ p_j`) five-term sum (`eq:five`) into the exact unrestricted direct + transposed
   two-contact-product sum (`v² (D_sq + D_tr)`) plus the supplied Terms 1–2 non-contact bound
   `h12` and Terms 3–5 bound `h345` (to be discharged downstream).
3. **`finset_L2_cauchy_schwarz`**: Finite-sum + `L²(P)` Cauchy–Schwarz lemma
   bounding `∑_{i,j} E[|A_{ij} B_{ij}|] ≤ √(∑_{i,j} E[A_{ij}²]) * √(∑_{i,j} E[B_{ij}²])`,
   used for every error/bracket cross product in Terms 1 & 2 (`v1.tex:730–735`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory

/-! ### 1. Exact Vanishing of Deterministic Constant × Score (`v1.tex:612`) -/

/-- Every deterministic constant times a score `Z(u)` has exact expectation zero (`v1.tex:612`),
directly from `eq:score` (`alg.ibp`) and `alg.D_const`. -/
public theorem score_const_mul_mean_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Dir : Type*} (alg : ScoreDerivAlgebra Ω P Dir) (u : Dir) (c : ℝ) :
    ∫ ω, alg.Z u ω * c ∂P = 0 := by
  have h := alg.ibp u (alg.smooth_const c)
  have hD : (fun ω => alg.D u (fun _ => c) ω) = fun _ => 0 := by
    ext ω; exact alg.D_const u c ω
  rw [hD, integral_zero] at h
  exact h.symm

/-! ### 2. Half-Annulus Ordered Shell Sums (exact paired multiplicity) -/

/-- Paired half-annulus ordered `(p_i³ p_j)⁻¹` sum bound (`v1.tex:672`):
`∑_{i, j : OrderedModeIdx} (if p_j ≤ p_i then p_i⁻³ p_j⁻¹ else 0) ≤ (2 d)² (36 / (2π)²) T`. -/
public theorem orderedMode_inv_cube_one_sum
    (M : PCMGroupRep) {M_cut K_cut : ℝ} (hM_cut : 2 * Real.pi ≤ M_cut) :
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      if orderedModeFreq j ≤ orderedModeFreq i then
        (orderedModeFreq i)⁻¹ ^ 3 * (orderedModeFreq j)⁻¹
      else 0) ≤
    ((2 * (M.dim : ℝ)) ^ 2 * (36 / (2 * Real.pi) ^ 2)) * annulus2PiT M_cut K_cut := by
  have hfreq_iff : ∀ k l : ℤ × ℤ,
      freq2PiNorm l ≤ freq2PiNorm k ↔ freqNormSq l ≤ freqNormSq k := by
    intro k l
    unfold freq2PiNorm freq2PiNormSq
    have hnn1 : 0 ≤ (2 * Real.pi) ^ 2 * freqNormSq l := by unfold freqNormSq; positivity
    have hnn2 : 0 ≤ (2 * Real.pi) ^ 2 * freqNormSq k := by unfold freqNormSq; positivity
    constructor
    · intro hle
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rw [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2] at hsq
      have hpi2 : 0 < (2 * Real.pi) ^ 2 := by positivity
      exact le_of_mul_le_mul_left hsq hpi2
    · intro hle
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle (by positivity))
  have hsub : halfAnnulusInt M_cut K_cut ⊆ annulusInt M_cut K_cut := Finset.filter_subset _ _
  have hcollapse :
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
        if orderedModeFreq j ≤ orderedModeFreq i then
          (orderedModeFreq i)⁻¹ ^ 3 * (orderedModeFreq j)⁻¹
        else 0) =
      (2 * (M.dim : ℝ)) ^ 2 *
        (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
          if freqNormSq l ≤ freqNormSq k then
            (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
          else 0) := by
    let g : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun k l =>
      if freqNormSq l ≤ freqNormSq k then (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ else 0
    have hpt : ∀ (i j : OrderedModeIdx M M_cut K_cut),
        (if orderedModeFreq j ≤ orderedModeFreq i then
          (orderedModeFreq i)⁻¹ ^ 3 * (orderedModeFreq j)⁻¹
        else 0) = g i.2.2.1 j.2.2.1 := fun i j => by
      simp only [g, orderedModeFreq, hfreq_iff]
    simp_rw [hpt]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    have hinner : ∀ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        (∑ x : Fin M.dim, ∑ _y : Bool,
          ∑ l : {l : ℤ × ℤ // l ∈ halfAnnulusInt M_cut K_cut}, g k.1 l.1) =
        (2 * (M.dim : ℝ)) *
          ∑ l ∈ halfAnnulusInt M_cut K_cut, g k.1 l := by
      intro k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul]
      rw [Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun l => g k.1 l)]
      ring
    -- Wait: let's expand cleanly step by step
    have hstep1 :
        (∑ _a : Fin M.dim, ∑ _σ : Bool,
          ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
            ∑ _b : Fin M.dim, ∑ _τ : Bool,
              ∑ l : {l : ℤ × ℤ // l ∈ halfAnnulusInt M_cut K_cut}, g k.1 l.1) =
        (2 * (M.dim : ℝ)) ^ 2 *
          ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut, g k l := by
      have hconst1 : ∀ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          (∑ _b : Fin M.dim, ∑ _τ : Bool,
            ∑ l : {l : ℤ × ℤ // l ∈ halfAnnulusInt M_cut K_cut}, g k.1 l.1) =
          (2 * (M.dim : ℝ)) * ∑ l ∈ halfAnnulusInt M_cut K_cut, g k.1 l := by
        intro k
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul]
        rw [Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun l => g k.1 l)]
        ring
      simp_rw [hconst1, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul]
      rw [Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k => ∑ l ∈ halfAnnulusInt M_cut K_cut, g k l)]
      ring
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul] using hstep1
  rw [hcollapse]
  have hnn : ∀ k l : ℤ × ℤ, 0 ≤ (if freqNormSq l ≤ freqNormSq k then
      (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ else 0) := fun k l => by
    split_ifs
    · have h1 : 0 ≤ freq2PiNorm k := Real.sqrt_nonneg _
      have h2 : 0 ≤ freq2PiNorm l := Real.sqrt_nonneg _
      positivity
    · exact le_rfl
  have hsub_le :
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
        if freqNormSq l ≤ freqNormSq k then
          (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
        else 0) ≤
      ∑ k ∈ annulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut,
        if freqNormSq l ≤ freqNormSq k then
          (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
        else 0 := by
    calc (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
          if freqNormSq l ≤ freqNormSq k then
            (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
          else 0)
        ≤ ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut,
            if freqNormSq l ≤ freqNormSq k then
              (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
            else 0 :=
          Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hnn k l)
      _ ≤ ∑ k ∈ annulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut,
            if freqNormSq l ≤ freqNormSq k then
              (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
            else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => Finset.sum_nonneg fun l _ => hnn k l)
  have hmain := annulus_ordered_inv_cube_one_sum (K := K_cut) hM_cut
  have hmul := mul_le_mul_of_nonneg_left (le_trans hsub_le hmain) (sq_nonneg (2 * (M.dim : ℝ)))
  linarith

/-- Paired half-annulus ordered `(p_i² p_j²)⁻¹` sum bound (`v1.tex:663`):
`∑_{i, j : OrderedModeIdx} (if p_j ≤ p_i then p_i⁻² p_j⁻² else 0) ≤ (2 d)² T²`. -/
public theorem orderedMode_inv_sq_sq_sum
    (M : PCMGroupRep) (M_cut K_cut : ℝ) :
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      if orderedModeFreq j ≤ orderedModeFreq i then
        (freq2PiNormSq i.2.2.1)⁻¹ * (freq2PiNormSq j.2.2.1)⁻¹
      else 0) ≤
    (2 * (M.dim : ℝ)) ^ 2 * (annulus2PiT M_cut K_cut) ^ 2 := by
  have hsub : halfAnnulusInt M_cut K_cut ⊆ annulusInt M_cut K_cut := Finset.filter_subset _ _
  have hnn : ∀ k : ℤ × ℤ, 0 ≤ (freq2PiNormSq k)⁻¹ := fun k => by
    unfold freq2PiNormSq freqNormSq; positivity
  have hle :
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
        if orderedModeFreq j ≤ orderedModeFreq i then
          (freq2PiNormSq i.2.2.1)⁻¹ * (freq2PiNormSq j.2.2.1)⁻¹
        else 0) ≤
      (∑ i : OrderedModeIdx M M_cut K_cut, (freq2PiNormSq i.2.2.1)⁻¹) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hnn _) (hnn _)
  have hsingle :
      (∑ i : OrderedModeIdx M M_cut K_cut, (freq2PiNormSq i.2.2.1)⁻¹) ≤
      (2 * (M.dim : ℝ)) * annulus2PiT M_cut K_cut := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    rw [Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k => (freq2PiNormSq k)⁻¹)]
    have hsub_sum : (∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNormSq k)⁻¹) ≤
        annulus2PiT M_cut K_cut :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnn k)
    have hrew : (M.dim : ℝ) * (2 * ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNormSq k)⁻¹) =
        (2 * (M.dim : ℝ)) * ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNormSq k)⁻¹ := by ring
    push_cast
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hsub_sum (by positivity)
  have hsq : (∑ i : OrderedModeIdx M M_cut K_cut, (freq2PiNormSq i.2.2.1)⁻¹) ^ 2 ≤
      ((2 * (M.dim : ℝ)) * annulus2PiT M_cut K_cut) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hnn i.2.2.1) hsingle 2
  calc (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
        if orderedModeFreq j ≤ orderedModeFreq i then
          (freq2PiNormSq i.2.2.1)⁻¹ * (freq2PiNormSq j.2.2.1)⁻¹
        else 0)
      ≤ ((2 * (M.dim : ℝ)) * annulus2PiT M_cut K_cut) ^ 2 := le_trans hle hsq
    _ = (2 * (M.dim : ℝ)) ^ 2 * (annulus2PiT M_cut K_cut) ^ 2 := by ring

/-! ### 3. Finite-Sum + `L²(P)` Bilinear Cauchy–Schwarz (`v1.tex:730–735`) -/

/-- Exact finite-sum `L²(P)` Cauchy–Schwarz for double sums of random variables:
for any finite family `A, B : ι → Ω → ℝ` in `L²(P)`,
`∑_{i ∈ s} |∫ ω, A i ω * B i ω ∂P| ≤ √(∑_{i ∈ s} ∫ ω, A i ω ^ 2 ∂P) * √(∑_{i ∈ s} ∫ ω, B i ω ^ 2 ∂P)`. -/
public theorem finset_L2_cauchy_schwarz
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Finset ι)
    (A B : ι → Ω → ℝ)
    (hA : ∀ i ∈ s, MemLp (A i) 2 P) (hB : ∀ i ∈ s, MemLp (B i) 2 P) :
    (∑ i ∈ s, |∫ ω, A i ω * B i ω ∂P|) ≤
      Real.sqrt (∑ i ∈ s, ∫ ω, A i ω ^ 2 ∂P) *
        Real.sqrt (∑ i ∈ s, ∫ ω, B i ω ^ 2 ∂P) := by
  have hpt : ∀ i ∈ s,
      |∫ ω, A i ω * B i ω ∂P| ≤
        Real.sqrt (∫ ω, A i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B i ω ^ 2 ∂P) := by
    intro i hi
    have hAB_int : Integrable (fun ω => A i ω * B i ω) P := (hA i hi).integrable_mul (hB i hi)
    have hA2_int : Integrable (fun ω => A i ω ^ 2) P := (hA i hi).integrable_sq
    have hB2_int : Integrable (fun ω => B i ω ^ 2) P := (hB i hi).integrable_sq
    have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ω, A i ω ^ 2 ∂P) +
        2 * t * (∫ ω, A i ω * B i ω ∂P) + (∫ ω, B i ω ^ 2 ∂P) := by
      intro t
      have hnn : 0 ≤ ∫ ω, (t * A i ω + B i ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      have hexp : (fun ω => (t * A i ω + B i ω) ^ 2) =
          fun ω => t ^ 2 * A i ω ^ 2 + 2 * t * (A i ω * B i ω) + B i ω ^ 2 := by
        ext ω; ring
      have h12 : Integrable (fun ω => t ^ 2 * A i ω ^ 2 + 2 * t * (A i ω * B i ω)) P :=
        (hA2_int.const_mul _).add (hAB_int.const_mul _)
      rw [hexp, integral_add h12 hB2_int,
        integral_add (hA2_int.const_mul _) (hAB_int.const_mul _),
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    set a := ∫ ω, A i ω ^ 2 ∂P
    set b := ∫ ω, A i ω * B i ω ∂P
    set c := ∫ ω, B i ω ^ 2 ∂P
    have ha_nn : 0 ≤ a := integral_nonneg fun ω => sq_nonneg _
    have hc_nn : 0 ≤ c := integral_nonneg fun ω => sq_nonneg _
    have hsq : b ^ 2 ≤ a * c := by
      by_cases ha0 : a = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * b + c := fun t => by
          have := hdisc t; rw [ha0] at this; linarith
        have hb0 : b = 0 := by
          by_contra hne
          have h1 := hlin (-(c + 1) / (2 * b))
          have h2 : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by field_simp [hne]
          linarith
        rw [hb0, ha0]; norm_num
      · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        have hmin := hdisc (-b / a)
        have hrew : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a := by
          field_simp [ha_pos.ne']; ring
        rw [hrew] at hmin
        have hnum := mul_nonneg hmin ha_pos.le
        rw [div_mul_cancel₀ _ ha_pos.ne'] at hnum
        linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul ha_nn] at h1
  have hsum_le :
      (∑ i ∈ s, |∫ ω, A i ω * B i ω ∂P|) ≤
      ∑ i ∈ s, Real.sqrt (∫ ω, A i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B i ω ^ 2 ∂P) :=
    Finset.sum_le_sum hpt
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (∫ ω, A i ω ^ 2 ∂P))
    (fun i => Real.sqrt (∫ ω, B i ω ^ 2 ∂P))
  have hsqA : (∑ i ∈ s, Real.sqrt (∫ ω, A i ω ^ 2 ∂P) ^ 2) = ∑ i ∈ s, ∫ ω, A i ω ^ 2 ∂P :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)
  have hsqB : (∑ i ∈ s, Real.sqrt (∫ ω, B i ω ^ 2 ∂P) ^ 2) = ∑ i ∈ s, ∫ ω, B i ω ^ 2 ∂P :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)
  rw [hsqA, hsqB] at hcs
  have hsumA_nn : 0 ≤ ∑ i ∈ s, ∫ ω, A i ω ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hsum_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (∫ ω, A i ω ^ 2 ∂P) * Real.sqrt (∫ ω, B i ω ^ 2 ∂P) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul hsumA_nn] at hsqrt
  exact le_trans hsum_le hsqrt

/-! ### 4. Complete Five-Term Decomposition into Contact + Remainder (`v1.tex:593–765`) -/

/-- Exact Section 2.2 reduction of the ordered five-term sum (`eq:five`) to the unrestricted
direct + transposed contact products (`v² (D_sq + D_tr)`) plus the non-contact Terms 1–2
remainder and ordered Terms 3–5 bounds (`v1.tex:593–765`). -/
public theorem ordered_five_terms_to_contact_plus_rem
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : PCMGroupRep} {M_cut K_cut : ℝ}
    (alg : ScoreDerivAlgebra Ω P (Bool × OrderedModeIdx M M_cut K_cut))
    {d_cont : ℕ} (v : ℝ)
    (U V : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ)
    (rem12 rem345 : ℝ)
    (h12 :
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
        let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
                 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
        w * (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
            alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) ∂P -
          v ^ 2 * ((∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n) +
            (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n)))) ≤ rem12)
    (h345 :
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
        let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
                 else if orderedModeFreq i = orderedModeFreq j then 1 else 0
        w * ∫ ω, (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
            alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
            alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P) ≤ rem345) :
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      (let term := ∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
          alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω +
          alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
          alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
          alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P
       if orderedModeFreq j < orderedModeFreq i then 2 * term
       else if orderedModeFreq i = orderedModeFreq j then term else 0)) ≤
    v ^ 2 * (
      (∑ i, ∑ j, (∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n)) +
      (∑ i, ∑ j, (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n))) +
    (rem12 + rem345) := by
  let Cmat : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
    v ^ 2 * ((∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n) +
      (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n))
  have hCmat_symm : ∀ i j, Cmat i j = Cmat j i := by
    intro i j
    dsimp only [Cmat]
    have h1 : (∑ m : Fin d_cont, U i m * U j m) = ∑ m : Fin d_cont, U j m * U i m :=
      Finset.sum_congr rfl fun m _ => mul_comm _ _
    have h2 : (∑ n : Fin d_cont, V i n * V j n) = ∑ n : Fin d_cont, V j n * V i n :=
      Finset.sum_congr rfl fun n _ => mul_comm _ _
    have h3 : (∑ m : Fin d_cont, V i m * U j m) = ∑ m : Fin d_cont, U j m * V i m :=
      Finset.sum_congr rfl fun m _ => mul_comm _ _
    have h4 : (∑ n : Fin d_cont, U i n * V j n) = ∑ n : Fin d_cont, V j n * U i n :=
      Finset.sum_congr rfl fun n _ => mul_comm _ _
    rw [h1, h2, h3, h4]; ring
  have hCmat_ord := ordered_pair_symmetry_sum Finset.univ orderedModeFreq Cmat hCmat_symm
  have hCmat_unrest :
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut, Cmat i j) =
      v ^ 2 * (
        (∑ i, ∑ j, (∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n)) +
        (∑ i, ∑ j, (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n))) := by
    dsimp only [Cmat]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsplit_term : ∀ i j : OrderedModeIdx M M_cut K_cut,
      (let term := ∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
          alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω +
          alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
          alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
          alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P
       if orderedModeFreq j < orderedModeFreq i then 2 * term
       else if orderedModeFreq i = orderedModeFreq j then term else 0) =
      (if orderedModeFreq j < orderedModeFreq i then 2 * Cmat i j
       else if orderedModeFreq i = orderedModeFreq j then Cmat i j else 0) +
      (let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
                else if orderedModeFreq i = orderedModeFreq j then 1 else 0
       w * (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
           alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) ∂P - Cmat i j) +
       w * ∫ ω, (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
           alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
           alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P) := by
    intro i j
    have hint12 : Integrable (fun ω =>
        alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
        alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) P :=
      alg.smooth_integrable (alg.smooth_add
        (alg.smooth_mul (alg.smooth_D _ (alg.smooth_Z _)) (alg.smooth_D _ (alg.smooth_Z _)))
        (alg.smooth_mul (alg.smooth_D _ (alg.smooth_Z _)) (alg.smooth_D _ (alg.smooth_Z _))))
    have hint345 : Integrable (fun ω =>
        alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
        alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
        alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) P :=
      alg.smooth_integrable (alg.smooth_sub
        (alg.smooth_add
          (alg.smooth_mul (alg.smooth_Z _) (alg.smooth_D _ (alg.smooth_D _ (alg.smooth_Z _))))
          (alg.smooth_mul (alg.smooth_Z _) (alg.smooth_D _ (alg.smooth_D _ (alg.smooth_Z _)))))
        (alg.smooth_D _ (alg.smooth_D _ (alg.smooth_D _ (alg.smooth_Z _)))))
    have hadd : (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
          alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω +
          alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
          alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
          alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P) =
        (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
          alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) ∂P) +
        (∫ ω, (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
          alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
          alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P) := by
      have hfn : (fun ω =>
          alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
          alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω +
          alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
          alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
          alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) =
          fun ω =>
            (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
              alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω) +
            (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
              alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
              alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) := by
        ext ω; ring
      rw [hfn, integral_add hint12 hint345]
    dsimp only
    rw [hadd]
    split_ifs <;> ring
  simp_rw [hsplit_term, Finset.sum_add_distrib]
  linarith [hCmat_ord, hCmat_unrest, h12, h345]

end PCMMassGap
