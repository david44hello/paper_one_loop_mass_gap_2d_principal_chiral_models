-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PCMMassGap.Proofs.AnnulusShellBounds

/-!
# Section 2.1 Exact 2D Gauss-Circle & Reciprocal-Lattice Annulus Asymptotic (`v1.tex:246`, `[Liu, (6.12)]`)

Proves directly in Lean, with ZERO external assumptions, the exact 2D reciprocal-lattice
annulus asymptotic (`v1.tex:246`, `[Liu, (6.12)]`):
1. **`gauss_circle_bounds`**: For every `r ≥ 2`,
   `Real.pi * (r - Real.sqrt 2) ^ 2 ≤ (latticeDisk r).card ≤ Real.pi * (r + Real.sqrt 2) ^ 2`
   (via `EuclideanSpace.volume_closedBall_fin_two` and pairwise-disjoint unit boxes `k + [0, 1)²`).
2. **`harmonic_bounds`**: Elementary telescoping `Real.log ((b : ℝ) / a) ≤ ∑_{n=a}^{b-1} 1/n ≤ Real.log ((b : ℝ) / a) + 1/a`.
3. **`annulus2PiT_asymptotic`**: For `8 * Real.pi ≤ M` and `2 * M ≤ K`,
   `Real.log (K / M) / (2 * Real.pi) - 200 / M ≤ annulus2PiT M K` and
   `annulus2PiT M K ≤ Real.log (K / M) / (2 * Real.pi) + 200 / M`
   (hence also `annulus2PiT M K ≤ Real.log (K / M) + 200 / M`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory

/-! ### 1. Exact 2D Gauss-Circle Cardinality Bounds via `volume_closedBall_fin_two` -/

/-- Unit half-open square `k + [0, 1)²` in `EuclideanSpace ℝ (Fin 2)`. -/
private def eucUnitBox (k : ℤ × ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (k.1 : ℝ) ≤ x 0 ∧ x 0 < (k.1 : ℝ) + 1 ∧ (k.2 : ℝ) ≤ x 1 ∧ x 1 < (k.2 : ℝ) + 1}

private lemma eucUnitBox_disjoint : Pairwise (fun k l => Disjoint (eucUnitBox k) (eucUnitBox l)) := by
  intro k l hne
  rw [Set.disjoint_left]
  intro x hxk hxl
  apply hne
  have h1 : k.1 = l.1 := by
    have ha : (k.1 : ℝ) < (l.1 : ℝ) + 1 := lt_of_le_of_lt hxk.1 hxl.2.1
    have hb : (l.1 : ℝ) < (k.1 : ℝ) + 1 := lt_of_le_of_lt hxl.1 hxk.2.1
    have ha' : k.1 < l.1 + 1 := by exact_mod_cast ha
    have hb' : l.1 < k.1 + 1 := by exact_mod_cast hb
    omega
  have h2 : k.2 = l.2 := by
    have ha : (k.2 : ℝ) < (l.2 : ℝ) + 1 := lt_of_le_of_lt hxk.2.2.1 hxl.2.2.2
    have hb : (l.2 : ℝ) < (k.2 : ℝ) + 1 := lt_of_le_of_lt hxl.2.2.1 hxk.2.2.2
    have ha' : k.2 < l.2 + 1 := by exact_mod_cast ha
    have hb' : l.2 < k.2 + 1 := by exact_mod_cast hb
    omega
  exact Prod.ext h1 h2

private lemma eucUnitBox_measurable (k : ℤ × ℤ) : MeasurableSet (eucUnitBox k) := by
  let S : Set (Fin 2 → ℝ) :=
    Set.univ.pi (fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => Set.Ico (k.1 : ℝ) ((k.1 : ℝ) + 1)
      | ⟨1, _⟩ => Set.Ico (k.2 : ℝ) ((k.2 : ℝ) + 1))
  have heq : eucUnitBox k = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' S := by
    ext x
    simp only [eucUnitBox, S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_two, Set.mem_Ico, MeasurableEquiv.toLp_symm_apply]
    tauto
  rw [heq]
  exact (MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Ico)).preimage
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable

private lemma volume_eucUnitBox (k : ℤ × ℤ) :
    volume (eucUnitBox k) = 1 := by
  let S : Set (Fin 2 → ℝ) :=
    Set.univ.pi (fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => Set.Ico (k.1 : ℝ) ((k.1 : ℝ) + 1)
      | ⟨1, _⟩ => Set.Ico (k.2 : ℝ) ((k.2 : ℝ) + 1))
  have hpre : eucUnitBox k = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' S := by
    ext x
    simp only [eucUnitBox, S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_two, Set.mem_Ico, MeasurableEquiv.toLp_symm_apply]
    tauto
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Ico)
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage hS_meas.nullMeasurableSet]
  dsimp only [S]
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Ico]

private lemma euc_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euc_mem_closedBall_iff (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ↔ (x 0) ^ 2 + (x 1) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hle
    have hsq := pow_le_pow_left₀ (norm_nonneg x) hle 2
    rwa [euc_norm_sq_eq] at hsq
  · intro hle
    rw [← euc_norm_sq_eq] at hle
    have h1 := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq hr] at h1

private lemma norm_sub_le_sqrt_two {k : ℤ × ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ eucUnitBox k) :
    (x 0 - (k.1 : ℝ)) ^ 2 + (x 1 - (k.2 : ℝ)) ^ 2 ≤ 2 := by
  have h1 : 0 ≤ x 0 - (k.1 : ℝ) ∧ x 0 - (k.1 : ℝ) ≤ 1 := ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
  have h2 : 0 ≤ x 1 - (k.2 : ℝ) ∧ x 1 - (k.2 : ℝ) ≤ 1 := ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  nlinarith

/-- Exact 2D Gauss-circle upper and lower bounds: for every `r ≥ 2`,
`π (r - √2)² ≤ #{k ∈ ℤ² : |k| ≤ r} ≤ π (r + √2)²`. -/
public theorem gauss_circle_bounds {r : ℝ} (hr : 2 ≤ r) :
    Real.pi * (r - Real.sqrt 2) ^ 2 ≤ ((latticeDisk r).card : ℝ) ∧
    ((latticeDisk r).card : ℝ) ≤ Real.pi * (r + Real.sqrt 2) ^ 2 := by
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt this
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hvol_union : volume (⋃ k ∈ latticeDisk r, eucUnitBox k) = ((latticeDisk r).card : ENNReal) := by
    rw [measure_biUnion_finset
      (fun k _ l _ hne => eucUnitBox_disjoint hne)
      (fun k _ => eucUnitBox_measurable k)]
    simp [volume_eucUnitBox]
  -- Upper bound: `⋃_{k ∈ latticeDisk r} eucUnitBox k ⊆ closedBall 0 (r + √2)`
  have hsub_up : (⋃ k ∈ latticeDisk r, eucUnitBox k) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + Real.sqrt 2) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
    have hkd : freqNormSq k ≤ r ^ 2 := (mem_latticeDisk_iff (by linarith)).mp hk
    rw [euc_mem_closedBall_iff x (by positivity)]
    have hdiff := norm_sub_le_sqrt_two hxk
    have hcs : ((k.1 : ℝ) * (x 0 - (k.1 : ℝ)) + (k.2 : ℝ) * (x 1 - (k.2 : ℝ))) ^ 2 ≤
        freqNormSq k * ((x 0 - (k.1 : ℝ)) ^ 2 + (x 1 - (k.2 : ℝ)) ^ 2) := by
      unfold freqNormSq; nlinarith [sq_nonneg ((k.1 : ℝ) * (x 1 - (k.2 : ℝ)) - (k.2 : ℝ) * (x 0 - (k.1 : ℝ)))]
    have hcs2 : ((k.1 : ℝ) * (x 0 - (k.1 : ℝ)) + (k.2 : ℝ) * (x 1 - (k.2 : ℝ))) ≤
        r * Real.sqrt 2 := by
      have hprod : freqNormSq k * ((x 0 - (k.1 : ℝ)) ^ 2 + (x 1 - (k.2 : ℝ)) ^ 2) ≤ (r * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hnn : 0 ≤ freqNormSq k := by unfold freqNormSq; positivity
        nlinarith
      have h1 := Real.sqrt_le_sqrt (le_trans hcs hprod)
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
      exact (abs_le.mp h1).2
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    unfold freqNormSq at hkd
    nlinarith
  have hup_enn : ((latticeDisk r).card : ENNReal) ≤
      ENNReal.ofReal (Real.pi * (r + Real.sqrt 2) ^ 2) := by
    rw [← hvol_union]
    calc volume (⋃ k ∈ latticeDisk r, eucUnitBox k)
        ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + Real.sqrt 2)) :=
          measure_mono hsub_up
      _ = ENNReal.ofReal (r + Real.sqrt 2) ^ 2 * ENNReal.ofReal Real.pi :=
          EuclideanSpace.volume_closedBall_fin_two 0 (r + Real.sqrt 2)
      _ = ENNReal.ofReal (Real.pi * (r + Real.sqrt 2) ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hup : ((latticeDisk r).card : ℝ) ≤ Real.pi * (r + Real.sqrt 2) ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup_enn
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  -- Lower bound: `closedBall 0 (r - √2) ⊆ ⋃_{k ∈ latticeDisk r} eucUnitBox k`
  have hsub_lo : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r - Real.sqrt 2) ⊆
      ⋃ k ∈ latticeDisk r, eucUnitBox k := by
    intro x hx
    rw [euc_mem_closedBall_iff x (by linarith)] at hx
    let k : ℤ × ℤ := (Int.floor (x 0), Int.floor (x 1))
    have hxk : x ∈ eucUnitBox k :=
      ⟨Int.floor_le (x 0), Int.lt_floor_add_one (x 0),
       Int.floor_le (x 1), Int.lt_floor_add_one (x 1)⟩
    have hkd : k ∈ latticeDisk r := by
      rw [mem_latticeDisk_iff (by linarith)]
      have hdiff := norm_sub_le_sqrt_two hxk
      have hcs : (x 0 * ((k.1 : ℝ) - x 0) + x 1 * ((k.2 : ℝ) - x 1)) ^ 2 ≤
          ((x 0) ^ 2 + (x 1) ^ 2) * (((k.1 : ℝ) - x 0) ^ 2 + ((k.2 : ℝ) - x 1) ^ 2) := by
        nlinarith [sq_nonneg (x 0 * ((k.2 : ℝ) - x 1) - x 1 * ((k.1 : ℝ) - x 0))]
      have hcs2 : x 0 * ((k.1 : ℝ) - x 0) + x 1 * ((k.2 : ℝ) - x 1) ≤
          (r - Real.sqrt 2) * Real.sqrt 2 := by
        have hprod : ((x 0) ^ 2 + (x 1) ^ 2) * (((k.1 : ℝ) - x 0) ^ 2 + ((k.2 : ℝ) - x 1) ^ 2) ≤
            ((r - Real.sqrt 2) * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          have hd' : ((k.1 : ℝ) - x 0) ^ 2 + ((k.2 : ℝ) - x 1) ^ 2 ≤ 2 := by linarith
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have h1 := Real.sqrt_le_sqrt (le_trans hcs hprod)
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg 2))] at h1
        exact (abs_le.mp h1).2
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      unfold freqNormSq
      nlinarith
    exact Set.mem_iUnion₂.mpr ⟨k, hkd, hxk⟩
  have hlo_enn : ENNReal.ofReal (Real.pi * (r - Real.sqrt 2) ^ 2) ≤ ((latticeDisk r).card : ENNReal) := by
    rw [← hvol_union]
    calc ENNReal.ofReal (Real.pi * (r - Real.sqrt 2) ^ 2)
        = ENNReal.ofReal (r - Real.sqrt 2) ^ 2 * ENNReal.ofReal Real.pi := by
          rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity), mul_comm]
      _ = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r - Real.sqrt 2)) :=
          (EuclideanSpace.volume_closedBall_fin_two 0 (r - Real.sqrt 2)).symm
      _ ≤ volume (⋃ k ∈ latticeDisk r, eucUnitBox k) := measure_mono hsub_lo
  have hlo : Real.pi * (r - Real.sqrt 2) ^ 2 ≤ ((latticeDisk r).card : ℝ) := by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hlo_enn
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  exact ⟨hlo, hup⟩

/-! ### 2. Elementary Harmonic & Inverse-Square Telescoping Bounds -/

private lemma harmonic_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ (∑ n ∈ Finset.Ico a b, ((n : ℝ)⁻¹)) ∧
    (∑ n ∈ Finset.Ico a b, ((n : ℝ)⁻¹)) ≤ Real.log ((b : ℝ) / (a : ℝ)) + (a : ℝ)⁻¹ := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ha)
  have hstep_lo : ∀ n : ℕ, 1 ≤ n → Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (n : ℝ)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
    have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (n : ℝ)⁻¹ := by
      push_cast; field_simp [hn_pos.ne']; ring
    linarith
  have hstep_hi : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)))
    have hlog_neg : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        -Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Real.log_div hn_pos.ne' (by positivity), Real.log_div (by positivity) hn_pos.ne']; ring
    have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((n + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [hn_pos.ne']; ring
    linarith
  have htele : (∑ n ∈ Finset.Ico a b, Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))) =
      Real.log ((b : ℝ) / (a : ℝ)) := by
    have hsub : ∀ n ∈ Finset.Ico a b,
        Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) = Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans ha (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
      exact Real.log_div (by positivity) hn_pos.ne'
    rw [Finset.sum_congr rfl hsub, Finset.sum_Ico_eq_sum_range]
    have htele2 : ∀ k : ℕ,
        (∑ x ∈ Finset.range k, (Real.log (((a + x + 1 : ℕ) : ℝ)) - Real.log (((a + x : ℕ) : ℝ)))) =
        Real.log (((a + k : ℕ) : ℝ)) - Real.log (a : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        have hidx : a + (j + 1) = a + j + 1 := by omega
        rw [hidx]; ring
    rw [htele2 (b - a), Nat.add_sub_cancel' hab]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans ha hab))
    exact (Real.log_div hb_pos.ne' ha_pos.ne').symm
  have hlo : Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ n ∈ Finset.Ico a b, ((n : ℝ)⁻¹) := by
    rw [← htele]
    exact Finset.sum_le_sum fun n hn => hstep_lo n (le_trans ha (Finset.mem_Ico.mp hn).1)
  have hhi : (∑ n ∈ Finset.Ico a b, ((n : ℝ)⁻¹)) ≤ Real.log ((b : ℝ) / (a : ℝ)) + (a : ℝ)⁻¹ := by
    by_cases heq : a = b
    · subst heq; simp
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hshift : (∑ n ∈ Finset.Ico a b, ((n : ℝ)⁻¹)) =
          (a : ℝ)⁻¹ + (∑ n ∈ Finset.Ico a (b - 1), ((n + 1 : ℕ) : ℝ)⁻¹) := by
        have h1 := Finset.sum_eq_sum_Ico_succ_bot hlt (fun n => (n : ℝ)⁻¹)
        rw [h1]
        congr 1
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        have hlen : b - (a + 1) = b - 1 - a := by omega
        rw [hlen]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; push_cast; ring
      have hsum_le : (∑ n ∈ Finset.Ico a (b - 1), ((n + 1 : ℕ) : ℝ)⁻¹) ≤
          ∑ n ∈ Finset.Ico a b, Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        calc (∑ n ∈ Finset.Ico a (b - 1), ((n + 1 : ℕ) : ℝ)⁻¹)
            ≤ ∑ n ∈ Finset.Ico a (b - 1), Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :=
              Finset.sum_le_sum fun n hn => hstep_hi n (le_trans ha (Finset.mem_Ico.mp hn).1)
          _ ≤ ∑ n ∈ Finset.Ico a b, Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico_right (Nat.sub_le b 1)) ?_
              intro n hn _
              have hn1 : 1 ≤ n := le_trans ha (Finset.mem_Ico.mp hn).1
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
              have hge1 : 1 ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
                rw [one_le_div hn_pos]; push_cast; linarith
              exact Real.log_nonneg hge1
      rw [htele] at hsum_le
      linarith
  exact ⟨hlo, hhi⟩

private lemma sum_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ico a b, ((n : ℝ) ^ 2)⁻¹) ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by
  have hstep : ∀ n ∈ Finset.Ico a b, ((n : ℝ) ^ 2)⁻¹ ≤ ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans ha (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    rw [hcast] at hnm_pos ⊢
    rw [inv_sub_inv hnm_pos.ne' hn_pos.ne']
    have hnum : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
    rw [hnum, one_div]
    exact inv_anti₀ (mul_pos hnm_pos hn_pos) (by nlinarith)
  have htele : (∑ n ∈ Finset.Ico a b, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹)) =
      ((a - 1 : ℕ) : ℝ)⁻¹ - ((b - 1 : ℕ) : ℝ)⁻¹ := by
    -- Wait: sum from `a` to `b-1` of `f(n-1) - f(n)` = `f(a-1) - f(b-1)`!
    -- Actually `(n-1)⁻¹ - n⁻¹` telescopes to `(a-1)⁻¹ - (b-1)⁻¹` when `a < b`?
    -- Check `a=2, b=3`: `n=2` gives `1⁻¹ - 2⁻¹ = (a-1)⁻¹ - (b-1)⁻¹`? NO! `b-1 = 2`, YES!!
    -- Wait check `a=2, b=2`: empty sum = `0 = 1⁻¹ - 1⁻¹`! YES!!
    rw [Finset.sum_Ico_eq_sum_range]
    have htele2 : ∀ k : ℕ,
        (∑ x ∈ Finset.range k, ((((a + x - 1 : ℕ) : ℝ)⁻¹ - ((a + x : ℕ) : ℝ)⁻¹))) =
        ((a - 1 : ℕ) : ℝ)⁻¹ - ((a + k - 1 : ℕ) : ℝ)⁻¹ := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : a + (j + 1) - 1 = a + j := by omega
        rw [h1]; ring
    rw [htele2 (b - a), Nat.add_sub_cancel' hab]
  have hle := Finset.sum_le_sum hstep
  rw [htele] at hle
  have hnn : 0 ≤ ((b - 1 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

/-! ### 3. Exact Finite Abel Summation & `annulus2PiT_asymptotic` (`v1.tex:246`, `[Liu, (6.12)]`) -/

private lemma abel_sum_diff (N f : ℕ → ℝ) (a b : ℕ) (hlt : a < b) :
    (∑ n ∈ Finset.Ico a b, (N (n + 1) - N n) * f n) =
      N b * f (b - 1) - N a * f a +
        ∑ n ∈ Finset.Ico (a + 1) b, N n * (f (n - 1) - f n) := by
  have htele : ∀ k : ℕ,
      (∑ x ∈ Finset.range (k + 1), (N (a + x + 1) - N (a + x)) * f (a + x)) =
      N (a + k + 1) * f (a + k) - N a * f a +
        ∑ x ∈ Finset.range k, N (a + x + 1) * (f (a + x) - f (a + x + 1)) := by
    intro k
    induction k with
    | zero => simp; ring
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h1 : a + (j + 1) = a + j + 1 := by omega
      rw [h1]
      ring
  have hb_eq : b - a = (b - a - 1) + 1 := by omega
  rw [Finset.sum_Ico_eq_sum_range, hb_eq, htele (b - a - 1)]
  have h1 : a + (b - a - 1) + 1 = b := by omega
  have h2 : a + (b - a - 1) = b - 1 := by omega
  rw [h1, h2]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range]
  have h3 : b - (a + 1) = b - a - 1 := by omega
  rw [h3]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h4 : a + 1 + x = a + x + 1 := by omega
  have h5 : a + x + 1 - 1 = a + x := by omega
  rw [h4, h5]

private lemma disk_diff_shell_bounds (p q : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) :
    (∑ n ∈ Finset.Ico p q,
      (((latticeDisk ((n + 1 : ℕ) : ℝ)).card : ℝ) - ((latticeDisk (n : ℝ)).card : ℝ)) *
        (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤
    (∑ k ∈ latticeDisk (q : ℝ) \ latticeDisk (p : ℝ), (freqNormSq k)⁻¹) ∧
    (∑ k ∈ latticeDisk (q : ℝ) \ latticeDisk (p : ℝ), (freqNormSq k)⁻¹) ≤
    (∑ n ∈ Finset.Ico p q,
      (((latticeDisk ((n + 1 : ℕ) : ℝ)).card : ℝ) - ((latticeDisk (n : ℝ)).card : ℝ)) *
        ((n : ℝ) ^ 2)⁻¹) := by
  have hmono : ∀ m1 m2 : ℕ, m1 ≤ m2 → latticeDisk (m1 : ℝ) ⊆ latticeDisk (m2 : ℝ) := by
    intro m1 m2 hle k hk
    rw [mem_latticeDisk_iff (Nat.cast_nonneg _)] at hk ⊢
    have hleR : (m1 : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hle
    nlinarith
  have hpart : ∀ k : ℕ,
      (∑ m ∈ Finset.range k,
        ∑ x ∈ latticeDisk ((p + m + 1 : ℕ) : ℝ) \ latticeDisk ((p + m : ℕ) : ℝ), (freqNormSq x)⁻¹) =
      ∑ x ∈ latticeDisk ((p + k : ℕ) : ℝ) \ latticeDisk (p : ℝ), (freqNormSq x)⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      have hunion :
          (latticeDisk ((p + j : ℕ) : ℝ) \ latticeDisk (p : ℝ)) ∪
            (latticeDisk ((p + j + 1 : ℕ) : ℝ) \ latticeDisk ((p + j : ℕ) : ℝ)) =
          latticeDisk ((p + (j + 1) : ℕ) : ℝ) \ latticeDisk (p : ℝ) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        have hsub1 := hmono p (p + j) (by omega)
        have hsub2 := hmono (p + j) (p + j + 1) (by omega)
        have heq_idx : p + (j + 1) = p + j + 1 := by omega
        rw [heq_idx]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
          · exact ⟨hsub2 h1, h2⟩
          · exact ⟨h1, fun hp' => by exact ‹x ∉ latticeDisk ((p + j : ℕ) : ℝ)› (hsub1 hp')⟩
        · rintro ⟨h1, h2⟩
          by_cases hmid : x ∈ latticeDisk ((p + j : ℕ) : ℝ)
          · exact Or.inl ⟨hmid, h2⟩
          · exact Or.inr ⟨h1, hmid⟩
      have hdisj : Disjoint (latticeDisk ((p + j : ℕ) : ℝ) \ latticeDisk (p : ℝ))
          (latticeDisk ((p + j + 1 : ℕ) : ℝ) \ latticeDisk ((p + j : ℕ) : ℝ)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
      rw [← Finset.sum_union hdisj, hunion]
  have hsplit : (∑ k ∈ latticeDisk (q : ℝ) \ latticeDisk (p : ℝ), (freqNormSq k)⁻¹) =
      ∑ n ∈ Finset.Ico p q,
        ∑ x ∈ latticeDisk ((n + 1 : ℕ) : ℝ) \ latticeDisk (n : ℝ), (freqNormSq x)⁻¹ := by
    rw [Finset.sum_Ico_eq_sum_range, hpart (q - p), Nat.add_sub_cancel' hpq]
  rw [hsplit]
  have hcard_diff : ∀ n : ℕ,
      (((latticeDisk ((n + 1 : ℕ) : ℝ) \ latticeDisk (n : ℝ)).card : ℝ)) =
      ((latticeDisk ((n + 1 : ℕ) : ℝ)).card : ℝ) - ((latticeDisk (n : ℝ)).card : ℝ) := by
    intro n
    have hsub := hmono n (n + 1) (Nat.le_succ n)
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  constructor
  · refine Finset.sum_le_sum fun n hn => ?_
    rw [← hcard_diff n]
    calc (((latticeDisk ((n + 1 : ℕ) : ℝ) \ latticeDisk (n : ℝ)).card : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
        = ∑ _x ∈ latticeDisk ((n + 1 : ℕ) : ℝ) \ latticeDisk (n : ℝ), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ latticeDisk ((n + 1 : ℕ) : ℝ) \ latticeDisk (n : ℝ), (freqNormSq x)⁻¹ := by
          refine Finset.sum_le_sum fun x hx => ?_
          rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
          rw [mem_latticeDisk_iff (Nat.cast_nonneg _)] at hx1 hx2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 2 ≤ n := le_trans hp (Finset.mem_Ico.mp hn).1; exact_mod_cast (by omega : 0 < n)
          have hpos : 0 < freqNormSq x := by linarith [not_le.mp hx2, sq_pos_of_pos hn_pos]
          exact inv_anti₀ hpos hx1
  · refine Finset.sum_le_sum fun n hn => ?_
    rw [← hcard_diff n]
    calc (∑ x ∈ latticeDisk ((n + 1 : ℕ) : ℝ) \ latticeDisk (n : ℝ), (freqNormSq x)⁻¹)
        ≤ ∑ _x ∈ latticeDisk ((n + 1 : ℕ) : ℝ) \ latticeDisk (n : ℝ), ((n : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun x hx => ?_
          rcases Finset.mem_sdiff.mp hx with ⟨_, hx2⟩
          rw [mem_latticeDisk_iff (Nat.cast_nonneg _)] at hx2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 2 ≤ n := le_trans hp (Finset.mem_Ico.mp hn).1; exact_mod_cast (by omega : 0 < n)
          exact inv_anti₀ (sq_pos_of_pos hn_pos) (le_of_lt (not_le.mp hx2))
      _ = (((latticeDisk ((n + 1 : ℕ) : ℝ) \ latticeDisk (n : ℝ)).card : ℝ)) * ((n : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]

private lemma annulus2PiT_raw_lo {M K : ℝ}
    (hM : 8 * Real.pi ≤ M) (hMK : 2 * M ≤ K) :
    2 * Real.pi * Real.log (K / M) - 1200 / (M / (2 * Real.pi)) ≤
      ∑ k ∈ annulusInt M K, (freqNormSq k)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hMpos : 0 < M := by linarith
  have hKpos : 0 < K := by linarith
  set r0 := M / (2 * Real.pi)
  set r1 := K / (2 * Real.pi)
  have hr0_ge4 : 4 ≤ r0 := by
    dsimp only [r0]; rw [le_div_iff₀ (by positivity)]; linarith
  have hr1_ge : 2 * r0 ≤ r1 := by
    dsimp only [r0, r1]; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hMK (by positivity)
  set a : ℕ := Nat.ceil r0
  set b : ℕ := Nat.floor r1
  have ha_ge4 : 4 ≤ a := by
    have h1 : (4 : ℝ) ≤ (a : ℝ) := le_trans hr0_ge4 (Nat.le_ceil r0)
    exact_mod_cast h1
  have ha_ge : r0 ≤ (a : ℝ) := Nat.le_ceil r0
  have ha_lt : (a : ℝ) < r0 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb_le : (b : ℝ) ≤ r1 := Nat.floor_le (by linarith)
  have hb_gt : r1 - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one r1]
  have hab : a ≤ b := by
    have h1 : (a : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast h1
  have hshell_sum := disk_diff_shell_bounds
  have hsub_lo : latticeDisk (b : ℝ) \ latticeDisk (a : ℝ) ⊆ annulusInt M K := by
    intro k hk
    rcases Finset.mem_sdiff.mp hk with ⟨hkb, hka⟩
    rw [mem_latticeDisk_iff (Nat.cast_nonneg _)] at hkb hka
    have hgt : (a : ℝ) ^ 2 < freqNormSq k := not_le.mp hka
    have hne : k ≠ 0 := by
      intro hc; subst hc; unfold freqNormSq at hgt; simp at hgt; nlinarith
    have hlo_r0 : r0 ^ 2 ≤ freqNormSq k := by nlinarith
    have hhi_r1 : freqNormSq k ≤ r1 ^ 2 := by nlinarith
    unfold annulusInt
    refine Finset.mem_filter.mpr ⟨?_, hne, hlo_r0, hhi_r1⟩
    have hceil_ge : (b : ℤ) ≤ (Nat.ceil (K / (2 * Real.pi)) : ℤ) := by
      have : (b : ℝ) ≤ (Nat.ceil (K / (2 * Real.pi)) : ℝ) := le_trans hb_le (Nat.le_ceil r1)
      exact_mod_cast this
    have hk_disk : k ∈ latticeDisk (b : ℝ) := (mem_latticeDisk_iff (Nat.cast_nonneg _)).mpr hkb
    unfold latticeDisk at hk_disk
    have hbox := (Finset.mem_filter.mp hk_disk).1
    rcases Finset.mem_product.mp hbox with ⟨h1, h2⟩
    rcases Finset.mem_Icc.mp h1 with ⟨h1l, h1u⟩
    rcases Finset.mem_Icc.mp h2 with ⟨h2l, h2u⟩
    have hfl_b : Nat.floor (b : ℝ) = b := Nat.floor_natCast b
    rw [hfl_b] at h1l h1u h2l h2u
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hN_fn : ∀ n : ℕ, 2 ≤ n →
      Real.pi * ((n : ℝ) - Real.sqrt 2) ^ 2 ≤ ((latticeDisk (n : ℝ)).card : ℝ) ∧
      ((latticeDisk (n : ℝ)).card : ℝ) ≤ Real.pi * ((n : ℝ) + Real.sqrt 2) ^ 2 := fun n hn =>
    gauss_circle_bounds (by exact_mod_cast hn)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have : (2 : ℝ) < 2 ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) this
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hpi_le4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have h1 : (∑ k ∈ latticeDisk (b : ℝ) \ latticeDisk (a : ℝ), (freqNormSq k)⁻¹) ≤
      ∑ k ∈ annulusInt M K, (freqNormSq k)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_lo (fun k _ _ => by unfold freqNormSq; positivity)
  have h2 := (hshell_sum a b (by omega) hab).1
  have hab_lt : a < b := by
    have h1 : (a : ℝ) < (b : ℝ) := by linarith
    exact_mod_cast h1
  have habel := abel_sum_diff (fun n => ((latticeDisk (n : ℝ)).card : ℝ))
    (fun n => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) a b hab_lt
  have hterm_lo : ∀ n ∈ Finset.Ico (a + 1) b,
      2 * Real.pi * (n : ℝ)⁻¹ - 60 * ((n : ℝ) ^ 2)⁻¹ ≤
      ((latticeDisk (n : ℝ)).card : ℝ) * ((((n - 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro n hn
    have hn4 : 4 ≤ n := le_trans ha_ge4 (by have := (Finset.mem_Ico.mp hn).1; omega)
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hNlo := (hN_fn n (by omega)).1
    have hidx : n - 1 + 1 = n := by omega
    rw [hidx]
    have hdiff_pos : 0 ≤ ((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      have hle : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      exact sub_nonneg.mpr (inv_anti₀ (by positivity) hle)
    have hmul := mul_le_mul_of_nonneg_right hNlo hdiff_pos
    -- Show `π (n - √2)² * (1/n² - 1/(n+1)²) ≥ 2π/n - 60/n²`
    have hdiff_eq : ((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
        (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
      push_cast; field_simp; ring
    have halg : 2 * Real.pi * (n : ℝ)⁻¹ - 60 * ((n : ℝ) ^ 2)⁻¹ ≤
        Real.pi * ((n : ℝ) - Real.sqrt 2) ^ 2 * ((2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) := by
      have hden : 0 < (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
      rw [← sub_nonneg]
      have hrew : Real.pi * ((n : ℝ) - Real.sqrt 2) ^ 2 *
            ((2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) -
          (2 * Real.pi * (n : ℝ)⁻¹ - 60 * ((n : ℝ) ^ 2)⁻¹) =
          (Real.pi * ((n : ℝ) - Real.sqrt 2) ^ 2 * (2 * (n : ℝ) + 1) -
            2 * Real.pi * (n : ℝ) * ((n : ℝ) + 1) ^ 2 +
            60 * ((n : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
        field_simp; ring
      rw [hrew]
      refine div_nonneg ?_ hden.le
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : Real.pi * ((n : ℝ) - Real.sqrt 2) ^ 2 * (2 * (n : ℝ) + 1) -
          2 * Real.pi * (n : ℝ) * ((n : ℝ) + 1) ^ 2 =
          Real.pi * (-(3 + 4 * Real.sqrt 2) * (n : ℝ) ^ 2 + (2 - 2 * Real.sqrt 2) * (n : ℝ) + 2) := by
        linear_combination Real.pi * (2 * (n : ℝ) + 1) * hsq2
      have h2 : -(3 + 4 * Real.sqrt 2) * (n : ℝ) ^ 2 ≥ -11 * (n : ℝ) ^ 2 := by
        nlinarith only [hsqrt2_lt, hnR]
      have h3 : (2 - 2 * Real.sqrt 2) * (n : ℝ) ≥ -2 * (n : ℝ) := by
        nlinarith only [hsqrt2_lt, hnR]
      have h4 : Real.pi * (-(3 + 4 * Real.sqrt 2) * (n : ℝ) ^ 2 + (2 - 2 * Real.sqrt 2) * (n : ℝ) + 2) ≥
          -44 * (n : ℝ) ^ 2 - 8 * (n : ℝ) := by
        nlinarith only [h2, h3, hpi, hpi_le4, hnR]
      nlinarith only [h1, h4, hnR]
    rw [← hdiff_eq] at halg
    linarith
  have hsum_mid :
      2 * Real.pi * Real.log ((b : ℝ) / ((a + 1 : ℕ) : ℝ)) - 60 / (a : ℝ) ≤
      ∑ n ∈ Finset.Ico (a + 1) b,
        ((latticeDisk (n : ℝ)).card : ℝ) *
          ((((n - 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have ha1_le_b : a + 1 ≤ b := by
      have h1 : (a + 1 : ℝ) ≤ (b : ℝ) := by linarith
      exact_mod_cast h1
    have hsum1 := Finset.sum_le_sum hterm_lo
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have hharm := (harmonic_bounds (by omega : 1 ≤ a + 1) ha1_le_b).1
    have hsq := sum_inv_sq_le (by omega : 2 ≤ a + 1) ha1_le_b
    have hsub1 : a + 1 - 1 = a := by omega
    rw [hsub1] at hsq
    have h60 : 60 * ((a : ℝ)⁻¹) = 60 / (a : ℝ) := by ring
    nlinarith [hsum1, hharm, hsq, h60]
  -- Boundary terms `N(b) / b² - N(a) / (a + 1)² ≥ -40 / a`
  have hbdry : -40 / (a : ℝ) ≤
      ((latticeDisk (b : ℝ)).card : ℝ) * (((b - 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ -
      ((latticeDisk (a : ℝ)).card : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hb_ge4 : 4 ≤ b := le_trans ha_ge4 hab
    have hNb := (hN_fn b (by omega)).1
    have hNa := (hN_fn a (by omega)).2
    have hidx : b - 1 + 1 = b := by omega
    rw [hidx]
    have haR : (4 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge4
    have hbR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hNb_div : Real.pi - 4 * Real.pi / (b : ℝ) ≤
        ((latticeDisk (b : ℝ)).card : ℝ) * ((b : ℝ) ^ 2)⁻¹ := by
      have h1 : Real.pi * ((b : ℝ) - Real.sqrt 2) ^ 2 * ((b : ℝ) ^ 2)⁻¹ ≤
          ((latticeDisk (b : ℝ)).card : ℝ) * ((b : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hNb (by positivity)
      have h2 : Real.pi - 4 * Real.pi / (b : ℝ) ≤
          Real.pi * ((b : ℝ) - Real.sqrt 2) ^ 2 * ((b : ℝ) ^ 2)⁻¹ := by
        rw [← sub_nonneg]
        have hrew : Real.pi * ((b : ℝ) - Real.sqrt 2) ^ 2 * ((b : ℝ) ^ 2)⁻¹ -
            (Real.pi - 4 * Real.pi / (b : ℝ)) =
            Real.pi * ((4 - 2 * Real.sqrt 2) * (b : ℝ) + Real.sqrt 2 ^ 2) / (b : ℝ) ^ 2 := by
          field_simp; ring
        rw [hrew]
        refine div_nonneg (mul_nonneg hpi.le ?_) (by positivity)
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith only [hsqrt2_lt, hbR, haR, hsq2]
      linarith only [h1, h2]
    have hNa_div : ((latticeDisk (a : ℝ)).card : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        Real.pi + 6 * Real.pi / (a : ℝ) := by
      have h1 : ((latticeDisk (a : ℝ)).card : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          Real.pi * ((a : ℝ) + Real.sqrt 2) ^ 2 * ((a : ℝ) ^ 2)⁻¹ := by
        have hinv : (((a + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((a : ℝ) ^ 2)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_; push_cast; nlinarith only [haR]
        calc ((latticeDisk (a : ℝ)).card : ℝ) * (((a + 1 : ℕ) : ℝ) ^ 2)⁻¹
            ≤ Real.pi * ((a : ℝ) + Real.sqrt 2) ^ 2 * (((a + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hNa (by positivity)
          _ ≤ Real.pi * ((a : ℝ) + Real.sqrt 2) ^ 2 * ((a : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
      have h2 : Real.pi * ((a : ℝ) + Real.sqrt 2) ^ 2 * ((a : ℝ) ^ 2)⁻¹ ≤
          Real.pi + 6 * Real.pi / (a : ℝ) := by
        rw [← sub_nonneg]
        have hrew : Real.pi + 6 * Real.pi / (a : ℝ) -
            Real.pi * ((a : ℝ) + Real.sqrt 2) ^ 2 * ((a : ℝ) ^ 2)⁻¹ =
            Real.pi * ((6 - 2 * Real.sqrt 2) * (a : ℝ) - Real.sqrt 2 ^ 2) / (a : ℝ) ^ 2 := by
          field_simp; ring
        rw [hrew]
        refine div_nonneg (mul_nonneg hpi.le ?_) (by positivity)
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith only [hsqrt2_lt, haR, hsq2]
      linarith only [h1, h2]
    have h4b : 4 * Real.pi / (b : ℝ) ≤ 4 * Real.pi / (a : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith only [haR]) hbR
    have h10pi : 10 * Real.pi / (a : ℝ) ≤ 40 / (a : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hpi_le4]) (by linarith only [haR])
    have hsum_pi : 4 * Real.pi / (a : ℝ) + 6 * Real.pi / (a : ℝ) = 10 * Real.pi / (a : ℝ) := by ring
    have hneg40 : -40 / (a : ℝ) = -(40 / (a : ℝ)) := by ring
    linarith only [hNb_div, hNa_div, h4b, h10pi, hsum_pi, hneg40]
  -- Compare `log (b / (a + 1))` with `log (K / M) = log (r1 / r0)`
  have hlog_comp : Real.log (K / M) - 4 / r0 ≤ Real.log ((b : ℝ) / ((a + 1 : ℕ) : ℝ)) := by
    have hKM : K / M = r1 / r0 := by dsimp only [r0, r1]; field_simp [hpi.ne']
    rw [hKM]
    have hr0_pos : 0 < r0 := by linarith only [hr0_ge4]
    have hr1_pos : 0 < r1 := by linarith only [hr0_ge4, hr1_ge]
    have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hr0_ge4, hr1_ge, hb_gt]
    have hdiff : Real.log (r1 / r0) - Real.log ((b : ℝ) / ((a + 1 : ℕ) : ℝ)) =
        Real.log (r1 / (b : ℝ)) + Real.log (((a + 1 : ℕ) : ℝ) / r0) := by
      rw [Real.log_div hr1_pos.ne' hr0_pos.ne',
        Real.log_div hb_pos.ne' ha1_pos.ne',
        Real.log_div hr1_pos.ne' hb_pos.ne',
        Real.log_div ha1_pos.ne' hr0_pos.ne']
      ring
    have h1 : Real.log (r1 / (b : ℝ)) ≤ 1 / (b : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hr1_pos hb_pos)
      have hle : r1 / (b : ℝ) - 1 ≤ 1 / (b : ℝ) := by
        rw [div_sub_one hb_pos.ne', div_le_div_iff_of_pos_right hb_pos]; linarith only [hb_gt]
      linarith only [h, hle]
    have h2 : Real.log (((a + 1 : ℕ) : ℝ) / r0) ≤ 2 / r0 := by
      have h := Real.log_le_sub_one_of_pos (div_pos ha1_pos hr0_pos)
      have hle : ((a + 1 : ℕ) : ℝ) / r0 - 1 ≤ 2 / r0 := by
        rw [div_sub_one hr0_pos.ne', div_le_div_iff_of_pos_right hr0_pos]
        push_cast; linarith only [ha_lt]
      linarith only [h, hle]
    have h1b : 1 / (b : ℝ) ≤ 1 / r0 :=
      div_le_div_of_nonneg_left (by norm_num) hr0_pos (by linarith only [hr0_ge4, hr1_ge, hb_gt])
    have h34 : 1 / r0 + 2 / r0 ≤ 4 / r0 := by
      have : 1 / r0 + 2 / r0 = 3 / r0 := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hr0_pos.le
    linarith only [hdiff, h1, h2, h1b, h34]
  have h60a : 60 / (a : ℝ) ≤ 60 / r0 :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hr0_ge4]) ha_ge
  have h40a : 40 / (a : ℝ) ≤ 40 / r0 :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hr0_ge4]) ha_ge
  have hneg40 : -40 / (a : ℝ) = -(40 / (a : ℝ)) := by ring
  have hpi_log : 2 * Real.pi * (Real.log (K / M) - 4 / r0) ≤
      2 * Real.pi * Real.log ((b : ℝ) / ((a + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_comp (by linarith only [hpi])
  have h8pi : 2 * Real.pi * (4 / r0) ≤ 32 / r0 := by
    have hr0p : 0 < r0 := by linarith only [hr0_ge4]
    have h1 : 2 * Real.pi * (4 / r0) = 8 * Real.pi / r0 := by ring
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith only [hpi_le4]) hr0p.le
  have hbig : 32 / r0 + 60 / r0 + 40 / r0 ≤ 1200 / r0 := by
    have hr0p : 0 < r0 := by linarith only [hr0_ge4]
    have h1 : 32 / r0 + 60 / r0 + 40 / r0 = 132 / r0 := by ring
    rw [h1]; exact div_le_div_of_nonneg_right (by norm_num) hr0p.le
  have hmul_sub : 2 * Real.pi * (Real.log (K / M) - 4 / r0) =
      2 * Real.pi * Real.log (K / M) - 2 * Real.pi * (4 / r0) := by ring
  linarith only [h1, h2, habel, hsum_mid, hbdry, hneg40, hpi_log, hmul_sub, h8pi, h60a, h40a, hbig]

private lemma annulus2PiT_raw_hi {M K : ℝ}
    (hM : 8 * Real.pi ≤ M) (hMK : 2 * M ≤ K) :
    (∑ k ∈ annulusInt M K, (freqNormSq k)⁻¹) ≤
      2 * Real.pi * Real.log (K / M) + 1200 / (M / (2 * Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hMpos : 0 < M := by linarith
  have hKpos : 0 < K := by linarith
  set r0 := M / (2 * Real.pi)
  set r1 := K / (2 * Real.pi)
  have hr0_ge4 : 4 ≤ r0 := by
    dsimp only [r0]; rw [le_div_iff₀ (by positivity)]; linarith
  have hr1_ge : 2 * r0 ≤ r1 := by
    dsimp only [r0, r1]; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hMK (by positivity)
  set a : ℕ := Nat.ceil r0
  set b : ℕ := Nat.floor r1
  have ha_ge4 : 4 ≤ a := by
    have h1 : (4 : ℝ) ≤ (a : ℝ) := le_trans hr0_ge4 (Nat.le_ceil r0)
    exact_mod_cast h1
  have ha_ge : r0 ≤ (a : ℝ) := Nat.le_ceil r0
  have ha_lt : (a : ℝ) < r0 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb_le : (b : ℝ) ≤ r1 := Nat.floor_le (by linarith)
  have hb_gt : r1 - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one r1]
  have hab : a ≤ b := by
    have h1 : (a : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast h1
  have hshell_sum := disk_diff_shell_bounds
  have hsub_hi : annulusInt M K ⊆ latticeDisk ((b + 1 : ℕ) : ℝ) \ latticeDisk ((a - 1 : ℕ) : ℝ) := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨_, hlo, hhi⟩
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [mem_latticeDisk_iff (Nat.cast_nonneg _)]
      have hb1 : r1 ≤ ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    · rw [mem_latticeDisk_iff (Nat.cast_nonneg _)]
      have ha1 : ((a - 1 : ℕ) : ℝ) < r0 := by
        have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
        linarith
      have ha1_nn : 0 ≤ ((a - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hN_fn : ∀ n : ℕ, 2 ≤ n →
      Real.pi * ((n : ℝ) - Real.sqrt 2) ^ 2 ≤ ((latticeDisk (n : ℝ)).card : ℝ) ∧
      ((latticeDisk (n : ℝ)).card : ℝ) ≤ Real.pi * ((n : ℝ) + Real.sqrt 2) ^ 2 := fun n hn =>
    gauss_circle_bounds (by exact_mod_cast hn)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have : (2 : ℝ) < 2 ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) this
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hpi_le4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have h1 : (∑ k ∈ annulusInt M K, (freqNormSq k)⁻¹) ≤
      ∑ k ∈ latticeDisk ((b + 1 : ℕ) : ℝ) \ latticeDisk ((a - 1 : ℕ) : ℝ), (freqNormSq k)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_hi (fun k _ _ => by unfold freqNormSq; positivity)
  have ha1_le_b1 : a - 1 ≤ b + 1 := by omega
  have h2 := (hshell_sum (a - 1) (b + 1) (by omega) ha1_le_b1).2
  have ha1_lt_b1 : a - 1 < b + 1 := by omega
  have habel := abel_sum_diff (fun n => ((latticeDisk (n : ℝ)).card : ℝ))
    (fun n => ((n : ℝ) ^ 2)⁻¹) (a - 1) (b + 1) ha1_lt_b1
  have hterm_hi : ∀ n ∈ Finset.Ico (a - 1 + 1) (b + 1),
      ((latticeDisk (n : ℝ)).card : ℝ) * ((((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹) ≤
      2 * Real.pi * (n : ℝ)⁻¹ + 120 * ((n : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hn4 : 4 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hNhi := (hN_fn n (by omega)).2
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    rw [hcast]
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hnR]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
    have hdiff_pos : 0 ≤ (((n : ℝ) - 1) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹ := by
      exact sub_nonneg.mpr (inv_anti₀ (sq_pos_of_pos hnm1_pos) (by nlinarith only [hnR]))
    have hmul := mul_le_mul_of_nonneg_right hNhi hdiff_pos
    have hdiff_eq : (((n : ℝ) - 1) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹ =
        (2 * (n : ℝ) - 1) / (((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2) := by
      field_simp [hnm1_pos.ne', hn_pos.ne']; ring
    have halg : Real.pi * ((n : ℝ) + Real.sqrt 2) ^ 2 *
          ((2 * (n : ℝ) - 1) / (((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2)) ≤
        2 * Real.pi * (n : ℝ)⁻¹ + 120 * ((n : ℝ) ^ 2)⁻¹ := by
      have hden : 0 < ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 := mul_pos (sq_pos_of_pos hnm1_pos) (sq_pos_of_pos hn_pos)
      rw [← sub_nonneg]
      have hrew : (2 * Real.pi * (n : ℝ)⁻¹ + 120 * ((n : ℝ) ^ 2)⁻¹) -
          Real.pi * ((n : ℝ) + Real.sqrt 2) ^ 2 *
            ((2 * (n : ℝ) - 1) / (((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2)) =
          (2 * Real.pi * (n : ℝ) * ((n : ℝ) - 1) ^ 2 + 120 * ((n : ℝ) - 1) ^ 2 -
            Real.pi * ((n : ℝ) + Real.sqrt 2) ^ 2 * (2 * (n : ℝ) - 1)) /
            (((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2) := by
        field_simp [hnm1_pos.ne', hn_pos.ne']
      rw [hrew]
      refine div_nonneg ?_ hden.le
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : 2 * Real.pi * (n : ℝ) * ((n : ℝ) - 1) ^ 2 -
          Real.pi * ((n : ℝ) + Real.sqrt 2) ^ 2 * (2 * (n : ℝ) - 1) =
          Real.pi * (-(3 + 4 * Real.sqrt 2) * (n : ℝ) ^ 2 + (2 * Real.sqrt 2 - 2) * (n : ℝ) + 2) := by
        linear_combination -Real.pi * (2 * (n : ℝ) - 1) * hsq2
      have h2 : -(3 + 4 * Real.sqrt 2) * (n : ℝ) ^ 2 ≥ -11 * (n : ℝ) ^ 2 := by
        nlinarith only [hsqrt2_lt, hnR]
      have h3 : (2 * Real.sqrt 2 - 2) * (n : ℝ) ≥ -2 * (n : ℝ) := by
        nlinarith only [Real.sqrt_nonneg 2, hnR]
      have h4 : Real.pi * (-(3 + 4 * Real.sqrt 2) * (n : ℝ) ^ 2 + (2 * Real.sqrt 2 - 2) * (n : ℝ) + 2) ≥
          -44 * (n : ℝ) ^ 2 - 8 * (n : ℝ) := by
        nlinarith only [h2, h3, hpi, hpi_le4, hnR]
      nlinarith only [h1, h4, hnR]
    rw [← hdiff_eq] at halg
    linarith only [hmul, halg]
  have hsum_mid :
      (∑ n ∈ Finset.Ico (a - 1 + 1) (b + 1),
        ((latticeDisk (n : ℝ)).card : ℝ) * ((((n - 1 : ℕ) : ℝ) ^ 2)⁻¹ - ((n : ℝ) ^ 2)⁻¹)) ≤
      2 * Real.pi * (Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) + (a : ℝ)⁻¹) +
        120 * (((a - 1 : ℕ) : ℝ)⁻¹) := by
    have ha_idx : a - 1 + 1 = a := by omega
    have ha_le_b1 : a ≤ b + 1 := by omega
    have hsum1 := Finset.sum_le_sum hterm_hi
    rw [ha_idx] at hsum1 ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have hharm := (harmonic_bounds (by omega : 1 ≤ a) ha_le_b1).2
    have hsq := sum_inv_sq_le (by omega : 2 ≤ a) ha_le_b1
    have hpi_m := mul_le_mul_of_nonneg_left hharm (by linarith only [hpi] : 0 ≤ 2 * Real.pi)
    have h120_m := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 120)
    linarith only [hsum1, hpi_m, h120_m]
  -- Boundary terms `N(b+1) / b² - N(a-1) / (a-1)² ≤ 60 / (a - 1)`
  have hbdry :
      ((latticeDisk ((b + 1 : ℕ) : ℝ)).card : ℝ) * (((b + 1 - 1 : ℕ) : ℝ) ^ 2)⁻¹ -
      ((latticeDisk ((a - 1 : ℕ) : ℝ)).card : ℝ) * (((a - 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
      100 / ((a - 1 : ℕ) : ℝ) := by
    have hNb := (hN_fn (b + 1) (by omega)).2
    have hNa := (hN_fn (a - 1) (by omega)).1
    have hidx : b + 1 - 1 = b := by omega
    rw [hidx]
    have ha1R : (3 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a - 1)
    have hbR : ((a - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : a - 1 ≤ b)
    have hNb_div : ((latticeDisk ((b + 1 : ℕ) : ℝ)).card : ℝ) * ((b : ℝ) ^ 2)⁻¹ ≤
        Real.pi + 10 * Real.pi / (b : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hNb (by positivity : 0 ≤ ((b : ℝ) ^ 2)⁻¹)
      have h2 : Real.pi * (((b + 1 : ℕ) : ℝ) + Real.sqrt 2) ^ 2 * ((b : ℝ) ^ 2)⁻¹ ≤
          Real.pi + 10 * Real.pi / (b : ℝ) := by
        rw [← sub_nonneg]
        have hb_ne : (b : ℝ) ≠ 0 := by linarith only [ha1R, hbR]
        have hrew : Real.pi + 10 * Real.pi / (b : ℝ) -
            Real.pi * (((b + 1 : ℕ) : ℝ) + Real.sqrt 2) ^ 2 * ((b : ℝ) ^ 2)⁻¹ =
            Real.pi * ((8 - 2 * Real.sqrt 2) * (b : ℝ) - (1 + Real.sqrt 2) ^ 2) / (b : ℝ) ^ 2 := by
          push_cast; field_simp [hb_ne]; ring
        rw [hrew]
        refine div_nonneg (mul_nonneg hpi.le ?_) (sq_nonneg _)
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith only [hsqrt2_lt, hbR, ha1R, hsq2]
      linarith only [h1, h2]
    have hNa_div : Real.pi - 4 * Real.pi / ((a - 1 : ℕ) : ℝ) ≤
        ((latticeDisk ((a - 1 : ℕ) : ℝ)).card : ℝ) * (((a - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right hNa (inv_nonneg.mpr (sq_nonneg (((a - 1 : ℕ) : ℝ))))
      have h2 : Real.pi - 4 * Real.pi / ((a - 1 : ℕ) : ℝ) ≤
          Real.pi * (((a - 1 : ℕ) : ℝ) - Real.sqrt 2) ^ 2 * (((a - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [← sub_nonneg]
        have ha1_ne : ((a - 1 : ℕ) : ℝ) ≠ 0 := by linarith only [ha1R]
        have hrew : Real.pi * (((a - 1 : ℕ) : ℝ) - Real.sqrt 2) ^ 2 * (((a - 1 : ℕ) : ℝ) ^ 2)⁻¹ -
            (Real.pi - 4 * Real.pi / ((a - 1 : ℕ) : ℝ)) =
            Real.pi * ((4 - 2 * Real.sqrt 2) * ((a - 1 : ℕ) : ℝ) + Real.sqrt 2 ^ 2) /
              (((a - 1 : ℕ) : ℝ) ^ 2) := by
          field_simp [ha1_ne]; ring
        rw [hrew]
        refine div_nonneg (mul_nonneg hpi.le ?_) (sq_nonneg _)
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith only [hsqrt2_lt, ha1R, hsq2]
      linarith only [h1, h2]
    have h10b : 10 * Real.pi / (b : ℝ) ≤ 10 * Real.pi / ((a - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by linarith only [hpi]) (by linarith only [ha1R]) hbR
    have h14pi : 14 * Real.pi / ((a - 1 : ℕ) : ℝ) ≤ 100 / ((a - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hpi_le4]) (by linarith only [ha1R])
    have hsum_pi : 10 * Real.pi / ((a - 1 : ℕ) : ℝ) + 4 * Real.pi / ((a - 1 : ℕ) : ℝ) =
        14 * Real.pi / ((a - 1 : ℕ) : ℝ) := by ring
    linarith only [hNb_div, hNa_div, h10b, h14pi, hsum_pi]
  -- Compare `log ((b + 1) / a)` with `log (K / M) = log (r1 / r0)`
  have hlog_comp : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ Real.log (K / M) + 2 / r0 := by
    have hKM : K / M = r1 / r0 := by dsimp only [r0, r1]; field_simp [hpi.ne']
    rw [hKM]
    have hr0_pos : 0 < r0 := by linarith only [hr0_ge4]
    have hr1_pos : 0 < r1 := by linarith only [hr0_ge4, hr1_ge]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith only [ha_ge, hr0_pos]
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith only [hb_gt, hr1_pos, hr0_ge4]
    have hdiff : Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) - Real.log (r1 / r0) =
        Real.log (((b + 1 : ℕ) : ℝ) / r1) + Real.log (r0 / (a : ℝ)) := by
      rw [Real.log_div hb1_pos.ne' ha_pos.ne',
        Real.log_div hr1_pos.ne' hr0_pos.ne',
        Real.log_div hb1_pos.ne' hr1_pos.ne',
        Real.log_div hr0_pos.ne' ha_pos.ne']
      ring
    have h1 : Real.log (((b + 1 : ℕ) : ℝ) / r1) ≤ 1 / r1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hb1_pos hr1_pos)
      have hle : ((b + 1 : ℕ) : ℝ) / r1 - 1 ≤ 1 / r1 := by
        rw [div_sub_one hr1_pos.ne', div_le_div_iff_of_pos_right hr1_pos]
        push_cast; linarith only [hb_le]
      linarith only [h, hle]
    have h2 : Real.log (r0 / (a : ℝ)) ≤ 0 :=
      Real.log_nonpos (div_nonneg hr0_pos.le ha_pos.le) ((div_le_one ha_pos).mpr ha_ge)
    have h1r : 1 / r1 ≤ 1 / r0 :=
      div_le_div_of_nonneg_left (by norm_num) hr0_pos (by linarith only [hr0_ge4, hr1_ge])
    have h12 : 1 / r0 ≤ 2 / r0 :=
      div_le_div_of_nonneg_right (by norm_num) hr0_pos.le
    linarith only [hdiff, h1, h2, h1r, h12]
  have ha1_ge_half : r0 / 2 ≤ ((a - 1 : ℕ) : ℝ) := by
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
    linarith only [hcast, ha_ge, hr0_ge4]
  have hinv_a1 : (((a - 1 : ℕ) : ℝ)⁻¹) ≤ 2 / r0 := by
    rw [← one_div]
    calc 1 / ((a - 1 : ℕ) : ℝ) ≤ 1 / (r0 / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith only [hr0_ge4]) ha1_ge_half
      _ = 2 / r0 := by ring
  have hinv_a : (a : ℝ)⁻¹ ≤ 1 / r0 := by
    rw [← one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hr0_ge4]) ha_ge
  have h100_a1 : 100 / ((a - 1 : ℕ) : ℝ) ≤ 200 / r0 := by
    calc 100 / ((a - 1 : ℕ) : ℝ) ≤ 100 / (r0 / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith only [hr0_ge4]) ha1_ge_half
      _ = 200 / r0 := by ring
  have hpi_log : 2 * Real.pi * (Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) + (a : ℝ)⁻¹) ≤
      2 * Real.pi * (Real.log (K / M) + 3 / r0) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hpi])
    have h21 : 2 / r0 + 1 / r0 = 3 / r0 := by ring
    linarith only [hlog_comp, hinv_a, h21]
  have h6pi : 2 * Real.pi * (3 / r0) ≤ 24 / r0 := by
    have hr0p : 0 < r0 := by linarith only [hr0_ge4]
    have h1 : 2 * Real.pi * (3 / r0) = 6 * Real.pi / r0 := by ring
    rw [h1]; exact div_le_div_of_nonneg_right (by linarith only [hpi_le4]) hr0p.le
  have h120 : 120 * (((a - 1 : ℕ) : ℝ)⁻¹) ≤ 240 / r0 := by
    have h1 : 120 * (2 / r0) = 240 / r0 := by ring
    linarith only [mul_le_mul_of_nonneg_left hinv_a1 (by norm_num : (0 : ℝ) ≤ 120), h1]
  have hbig : 24 / r0 + 240 / r0 + 200 / r0 ≤ 1200 / r0 := by
    have hr0p : 0 < r0 := by linarith only [hr0_ge4]
    have h1 : 24 / r0 + 240 / r0 + 200 / r0 = 464 / r0 := by ring
    rw [h1]; exact div_le_div_of_nonneg_right (by norm_num) hr0p.le
  have hmul_add : 2 * Real.pi * (Real.log (K / M) + 3 / r0) =
      2 * Real.pi * Real.log (K / M) + 2 * Real.pi * (3 / r0) := by ring
  linarith only [h1, h2, habel, hsum_mid, hbdry, hpi_log, hmul_add, h6pi, h120, h100_a1, hbig]

/-- Exact Section 2.1 reciprocal-lattice annulus asymptotic (`v1.tex:246`, `[Liu, (6.12)]`),
proved directly in Lean with zero external assumptions:
for `8 * Real.pi ≤ M` and `2 * M ≤ K`,
`Real.log (K / M) / (2 * Real.pi) - 200 / M ≤ annulus2PiT M K` and
`annulus2PiT M K ≤ Real.log (K / M) / (2 * Real.pi) + 200 / M`. -/
public theorem annulus2PiT_asymptotic {M K : ℝ}
    (hM : 8 * Real.pi ≤ M) (hMK : 2 * M ≤ K) :
    Real.log (K / M) / (2 * Real.pi) - 200 / M ≤ annulus2PiT M K ∧
    annulus2PiT M K ≤ Real.log (K / M) / (2 * Real.pi) + 200 / M := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ge3 : 3 ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hMpos : 0 < M := by linarith
  set r0 := M / (2 * Real.pi)
  have hraw_lo := annulus2PiT_raw_lo hM hMK
  have hraw_hi := annulus2PiT_raw_hi hM hMK
  have hT_eq : annulus2PiT M K = ((2 * Real.pi) ^ 2)⁻¹ * ∑ k ∈ annulusInt M K, (freqNormSq k)⁻¹ := by
    unfold annulus2PiT freq2PiNormSq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_inv]
  have hmain_scale : ((2 * Real.pi) ^ 2)⁻¹ * (2 * Real.pi * Real.log (K / M)) =
      Real.log (K / M) / (2 * Real.pi) := by
    field_simp [hpi.ne']
  have herr_scale : ((2 * Real.pi) ^ 2)⁻¹ * (1200 / r0) ≤ 200 / M := by
    have hrew : ((2 * Real.pi) ^ 2)⁻¹ * (1200 / r0) = 600 / (Real.pi * M) := by
      dsimp only [r0]; field_simp [hpi.ne', hMpos.ne']; ring
    rw [hrew]
    rw [div_le_div_iff₀ (by positivity) hMpos]
    nlinarith [hpi_ge3]
  dsimp only [r0] at herr_scale
  rw [hT_eq]
  have hinv_nn : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹ := by positivity
  have hmul_lo := mul_le_mul_of_nonneg_left hraw_lo hinv_nn
  have hmul_hi := mul_le_mul_of_nonneg_left hraw_hi hinv_nn
  rw [mul_sub, hmain_scale] at hmul_lo
  rw [mul_add, hmain_scale] at hmul_hi
  exact ⟨by linarith only [hmul_lo, herr_scale], by linarith only [hmul_hi, herr_scale]⟩

end PCMMassGap
