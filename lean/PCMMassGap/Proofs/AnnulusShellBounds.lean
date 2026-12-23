-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PCMMassGap.Proofs.OrderedScoreDerivations

/-!
# Section 2.2 Concrete 2D Reciprocal-Lattice Annulus & Ordered Shell Sum Bounds (`v1.tex:666–673`)

Proves directly in Lean, with zero external axioms or heavy measure theory, the exact dyadic
shell-summation inequalities on the concrete `2π`-scaled annulus `annulusInt M K`:
1. `lattice_disk_card_le`: `#{k ∈ ℤ² : |k| ≤ r} ≤ 9 r²` for all `r ≥ 1`.
2. `annulus_inv_cube_sum`: `∑_{k ∈ 𝒜} |2π k|⁻³ ≤ (72 / (2π)²) / M` (`v1.tex:670`).
3. `annulus_ordered_inv_sq_sq_sum`: `∑_{p ≥ q} |2π k|⁻² |2π l|⁻² ≤ (annulus2PiT M K)²` (`v1.tex:663`).
4. `annulus_ordered_inv_cube_one_sum`: `∑_{p ≥ q} |2π k|⁻³ |2π l|⁻¹ ≤ (36 / (2π)²) * annulus2PiT M K`
   (`v1.tex:672`, where the `p ≥ q` ordering is essential!).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- Reciprocal-lattice Euclidean norm `|2π k| = 2π √(k₁² + k₂²)`. -/
noncomputable def freq2PiNorm (k : ℤ × ℤ) : ℝ :=
  Real.sqrt (freq2PiNormSq k)

lemma freqNormSq_pos_of_ne_zero {k : ℤ × ℤ} (hk : k ≠ 0) : 0 < freqNormSq k := by
  unfold freqNormSq
  by_cases h1 : k.1 = 0
  · have h2 : k.2 ≠ 0 := fun hc => hk (Prod.ext h1 hc)
    have h2r : (k.2 : ℝ) ≠ 0 := by exact_mod_cast h2
    positivity
  · have h1r : (k.1 : ℝ) ≠ 0 := by exact_mod_cast h1
    positivity

lemma freq2PiNormSq_pos_of_ne_zero {k : ℤ × ℤ} (hk : k ≠ 0) : 0 < freq2PiNormSq k := by
  unfold freq2PiNormSq
  have h1 := freqNormSq_pos_of_ne_zero hk
  have hpi := Real.pi_pos
  positivity

lemma freq2PiNorm_pos_of_ne_zero {k : ℤ × ℤ} (hk : k ≠ 0) : 0 < freq2PiNorm k :=
  Real.sqrt_pos.mpr (freq2PiNormSq_pos_of_ne_zero hk)

lemma freq2PiNorm_eq {k : ℤ × ℤ} :
    freq2PiNorm k = 2 * Real.pi * Real.sqrt (freqNormSq k) := by
  unfold freq2PiNorm freq2PiNormSq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Finite integer disk `B_ℤ(r) = {k ∈ ℤ² : k₁² + k₂² ≤ r²}`. -/
noncomputable def latticeDisk (r : ℝ) : Finset (ℤ × ℤ) :=
  let N : ℤ := Nat.floor r
  (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).filter fun k => freqNormSq k ≤ r ^ 2

lemma mem_latticeDisk_iff {r : ℝ} (hr : 0 ≤ r) {k : ℤ × ℤ} :
    k ∈ latticeDisk r ↔ freqNormSq k ≤ r ^ 2 := by
  unfold latticeDisk
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hle => ⟨?_, hle⟩⟩
  have hk1sq : (k.1 : ℝ) ^ 2 ≤ r ^ 2 := by
    unfold freqNormSq at hle; linarith [sq_nonneg (k.2 : ℝ)]
  have hk2sq : (k.2 : ℝ) ^ 2 ≤ r ^ 2 := by
    unfold freqNormSq at hle; linarith [sq_nonneg (k.1 : ℝ)]
  have hk1abs : |(k.1 : ℝ)| ≤ r := by
    have := Real.sqrt_le_sqrt hk1sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr] at this
  have hk2abs : |(k.2 : ℝ)| ≤ r := by
    have := Real.sqrt_le_sqrt hk2sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr] at this
  have hbound : ∀ z : ℤ, |(z : ℝ)| ≤ r → -(Nat.floor r : ℤ) ≤ z ∧ z ≤ (Nat.floor r : ℤ) := by
    intro z hz
    have h1 : (z : ℝ) ≤ r := (abs_le.mp hz).2
    have h2 : (-z : ℤ) ≤ (Nat.floor r : ℤ) := by
      have hneg : ((-z : ℤ) : ℝ) ≤ r := by push_cast; linarith [(abs_le.mp hz).1]
      exact Int.le_of_lt_add_one (by
        have hlt : ((-z : ℤ) : ℝ) < (Nat.floor r : ℝ) + 1 :=
          lt_of_le_of_lt hneg (Nat.lt_floor_add_one r)
        exact_mod_cast hlt)
    have h3 : z ≤ (Nat.floor r : ℤ) :=
      Int.le_of_lt_add_one (by
        have hlt : (z : ℝ) < (Nat.floor r : ℝ) + 1 :=
          lt_of_le_of_lt h1 (Nat.lt_floor_add_one r)
        exact_mod_cast hlt)
    omega
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hbound k.1 hk1abs),
    Finset.mem_Icc.mpr (hbound k.2 hk2abs)⟩

/-- Elementary lattice-disk cardinality bound: `#{k ∈ ℤ² : |k| ≤ r} ≤ 9 r²` for all `r ≥ 1`. -/
public lemma lattice_disk_card_le {r : ℝ} (hr : 1 ≤ r) :
    ((latticeDisk r).card : ℝ) ≤ 9 * r ^ 2 := by
  have hsub : (latticeDisk r).card ≤
      (Finset.Icc (-(Nat.floor r : ℤ)) (Nat.floor r : ℤ) ×ˢ
        Finset.Icc (-(Nat.floor r : ℤ)) (Nat.floor r : ℤ)).card :=
    Finset.card_filter_le _ _
  have hcard_icc : (Finset.Icc (-(Nat.floor r : ℤ)) (Nat.floor r : ℤ)).card =
      2 * Nat.floor r + 1 := by
    rw [Int.card_Icc]; omega
  rw [Finset.card_product, hcard_icc] at hsub
  have hfl : (Nat.floor r : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hsubR : ((latticeDisk r).card : ℝ) ≤ (2 * (Nat.floor r : ℝ) + 1) ^ 2 := by
    have : ((latticeDisk r).card : ℝ) ≤ ((2 * Nat.floor r + 1) * (2 * Nat.floor r + 1) : ℕ) := by
      exact_mod_cast hsub
    push_cast at this
    linarith
  nlinarith

/-- Elementary finite geometric-series bound `∑_{m=0}^{N-1} (1/2)^m ≤ 2`. -/
private lemma sum_half_pow_le_two (N : ℕ) :
    (∑ m ∈ Finset.range N, ((1 / 2 : ℝ) ^ m)) ≤ 2 := by
  have hsum : (∑ m ∈ Finset.range N, ((1 / 2 : ℝ) ^ m)) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hsum]
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma exists_two_pow_gt (x : ℝ) : ∃ N : ℕ, x < (2 : ℝ) ^ N := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ⟨n, lt_of_lt_of_le hn ?_⟩
  have hnat : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  exact_mod_cast hnat

private lemma sum_biUnion_le_local {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤
        (∑ b ∈ t a, f b) + (∑ b ∈ s.biUnion t, f b) := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma one_le_freqNormSq_of_ne_zero {l : ℤ × ℤ} (hne : l ≠ 0) :
    (1 : ℝ) ≤ freqNormSq l := by
  unfold freqNormSq
  by_cases h1z : l.1 = 0
  · have h2z : l.2 ≠ 0 := fun hc => hne (Prod.ext h1z hc)
    have h2sq : (1 : ℤ) ≤ l.2 * l.2 := by
      rcases lt_or_gt_of_ne h2z with hlt | hgt <;> nlinarith
    have h2sqR : (1 : ℝ) ≤ (l.2 : ℝ) ^ 2 := by
      have : ((1 : ℤ) : ℝ) ≤ ((l.2 * l.2 : ℤ) : ℝ) := by exact_mod_cast h2sq
      push_cast at this; linarith [sq (l.2 : ℝ)]
    linarith [sq_nonneg (l.1 : ℝ)]
  · have h1sq : (1 : ℤ) ≤ l.1 * l.1 := by
      rcases lt_or_gt_of_ne h1z with hlt | hgt <;> nlinarith
    have h1sqR : (1 : ℝ) ≤ (l.1 : ℝ) ^ 2 := by
      have : ((1 : ℤ) : ℝ) ≤ ((l.1 * l.1 : ℤ) : ℝ) := by exact_mod_cast h1sq
      push_cast at this; linarith [sq (l.1 : ℝ)]
    linarith [sq_nonneg (l.2 : ℝ)]

/-- Dyadic downward sum on integer points `0 < |l| ≤ r`:
`∑_{l ∈ B_ℤ(r) \ {0}} |l|⁻¹ ≤ 36 r` for every `r ≥ 1` (`v1.tex:668`). -/
public lemma disk_inv_norm_sum_le {r : ℝ} (hr : 1 ≤ r) :
    (∑ l ∈ (latticeDisk r).erase 0, (Real.sqrt (freqNormSq l))⁻¹) ≤ 36 * r := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, r < (2 : ℝ) ^ N := exists_two_pow_gt r
  let shell : ℕ → Finset (ℤ × ℤ) := fun m =>
    ((latticeDisk r).erase 0).filter fun l =>
      r / (2 : ℝ) ^ (m + 1) < Real.sqrt (freqNormSq l) ∧
      Real.sqrt (freqNormSq l) ≤ r / (2 : ℝ) ^ m
  have hcover : (latticeDisk r).erase 0 ⊆ (Finset.range N).biUnion shell := by
    intro l hl
    have hne : l ≠ 0 := (Finset.mem_erase.mp hl).1
    have hdisk := (mem_latticeDisk_iff (by linarith)).mp (Finset.mem_erase.mp hl).2
    have hl_ge1 : 1 ≤ Real.sqrt (freqNormSq l) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (freqNormSq l) := Real.sqrt_le_sqrt (one_le_freqNormSq_of_ne_zero hne)
    have hl_le : Real.sqrt (freqNormSq l) ≤ r := by
      calc Real.sqrt (freqNormSq l) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hdisk
        _ = r := Real.sqrt_sq (by linarith)
    have hNlt : r / (2 : ℝ) ^ N < Real.sqrt (freqNormSq l) := by
      have h1 : r / (2 : ℝ) ^ N < 1 := (div_lt_one (by positivity)).mpr hN
      linarith
    have hex_k : ∀ (K : ℕ), r / (2 : ℝ) ^ K < Real.sqrt (freqNormSq l) →
        ∃ m ∈ Finset.range K,
          r / (2 : ℝ) ^ (m + 1) < Real.sqrt (freqNormSq l) ∧
          Real.sqrt (freqNormSq l) ≤ r / (2 : ℝ) ^ m := by
      intro K
      induction K with
      | zero => intro hc; simp at hc; linarith
      | succ j ihj =>
        intro hltj
        by_cases hj : Real.sqrt (freqNormSq l) ≤ r / (2 : ℝ) ^ j
        · exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hltj, hj⟩
        · push Not at hj
          rcases ihj hj with ⟨m, hm, h1, h2⟩
          exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)), h1, h2⟩
    rcases hex_k N hNlt with ⟨m, hm, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hl, h1, h2⟩⟩
  have hstep1 :
      (∑ l ∈ (latticeDisk r).erase 0, (Real.sqrt (freqNormSq l))⁻¹) ≤
      ∑ m ∈ Finset.range N, ∑ l ∈ shell m, (Real.sqrt (freqNormSq l))⁻¹ := by
    calc (∑ l ∈ (latticeDisk r).erase 0, (Real.sqrt (freqNormSq l))⁻¹)
        ≤ ∑ l ∈ (Finset.range N).biUnion shell, (Real.sqrt (freqNormSq l))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ ≤ ∑ m ∈ Finset.range N, ∑ l ∈ shell m, (Real.sqrt (freqNormSq l))⁻¹ :=
          sum_biUnion_le_local (Finset.range N) shell _ (fun _ => by positivity)
  have hshell_bound : ∀ m : ℕ,
      (∑ l ∈ shell m, (Real.sqrt (freqNormSq l))⁻¹) ≤ 18 * r * ((1 / 2 : ℝ) ^ m) := by
    intro m
    by_cases hempty : shell m = ∅
    · rw [hempty, Finset.sum_empty]; positivity
    · have hrm_ge1 : 1 ≤ r / (2 : ℝ) ^ m := by
        obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hfl := Finset.mem_filter.mp hl
        have hne : l ≠ 0 := (Finset.mem_erase.mp hfl.1).1
        have hl1 : 1 ≤ Real.sqrt (freqNormSq l) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (freqNormSq l) := Real.sqrt_le_sqrt (one_le_freqNormSq_of_ne_zero hne)
        linarith [hfl.2.2]
      have hsub_disk : shell m ⊆ latticeDisk (r / (2 : ℝ) ^ m) := by
        intro l hl
        rw [mem_latticeDisk_iff (by linarith)]
        have hle := (Finset.mem_filter.mp hl).2.2
        have hnn : 0 ≤ freqNormSq l := by unfold freqNormSq; positivity
        calc freqNormSq l = (Real.sqrt (freqNormSq l)) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ (r / (2 : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      have hcard_le : ((shell m).card : ℝ) ≤ 9 * (r / (2 : ℝ) ^ m) ^ 2 :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub_disk) (lattice_disk_card_le hrm_ge1)
      have hterm_le : ∀ l ∈ shell m,
          (Real.sqrt (freqNormSq l))⁻¹ ≤ (2 : ℝ) ^ (m + 1) / r := by
        intro l hl
        have hgt := (Finset.mem_filter.mp hl).2.1
        have hpos : 0 < r / (2 : ℝ) ^ (m + 1) := by positivity
        have hinv := inv_anti₀ hpos hgt.le
        rwa [inv_div] at hinv
      calc (∑ l ∈ shell m, (Real.sqrt (freqNormSq l))⁻¹)
          ≤ ∑ _l ∈ shell m, ((2 : ℝ) ^ (m + 1) / r) := Finset.sum_le_sum hterm_le
        _ = ((shell m).card : ℝ) * ((2 : ℝ) ^ (m + 1) / r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 * (r / (2 : ℝ) ^ m) ^ 2) * ((2 : ℝ) ^ (m + 1) / r) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 18 * r * ((1 / 2 : ℝ) ^ m) := by
            have hrne : r ≠ 0 := by linarith
            have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
            rw [pow_succ, one_div, inv_pow]
            field_simp [hrne, h2ne]
            ring
  calc (∑ l ∈ (latticeDisk r).erase 0, (Real.sqrt (freqNormSq l))⁻¹)
      ≤ ∑ m ∈ Finset.range N, (18 * r * ((1 / 2 : ℝ) ^ m)) :=
        le_trans hstep1 (Finset.sum_le_sum fun m _ => hshell_bound m)
    _ = 18 * r * ∑ m ∈ Finset.range N, ((1 / 2 : ℝ) ^ m) := by rw [← Finset.mul_sum]
    _ ≤ 18 * r * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two N) (by positivity)
    _ = 36 * r := by ring

/-- Exact Section 2.2 ordered shell sum `∑_{p ≥ q} |2π k|⁻³ |2π l|⁻¹ ≤ (36 / (2π)²) * T`
(`v1.tex:672`, where the `p ≥ q` ordering is essential). -/
public theorem annulus_ordered_inv_cube_one_sum {M K : ℝ} (hM : 2 * Real.pi ≤ M) :
    (∑ k ∈ annulusInt M K, ∑ l ∈ annulusInt M K,
      (if freqNormSq l ≤ freqNormSq k then
        (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
      else 0)) ≤
    (36 / (2 * Real.pi) ^ 2) * annulus2PiT M K := by
  have hinner : ∀ k ∈ annulusInt M K,
      (∑ l ∈ annulusInt M K,
        (if freqNormSq l ≤ freqNormSq k then
          (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
        else 0)) ≤
      (36 / (2 * Real.pi) ^ 2) * (freq2PiNormSq k)⁻¹ := by
    intro k hk
    have hkne : k ≠ 0 := annulusInt_nonzero hk
    have hk_lo : (M / (2 * Real.pi)) ^ 2 ≤ freqNormSq k :=
      (Finset.mem_filter.mp hk).2.2.1
    set r := Real.sqrt (freqNormSq k)
    have hr_ge1 : 1 ≤ r := by
      have h1 : 1 ≤ M / (2 * Real.pi) := (one_le_div (by positivity)).mpr hM
      have h2 : (1 : ℝ) ^ 2 ≤ freqNormSq k := by nlinarith
      calc (1 : ℝ) = Real.sqrt (1 ^ 2) := by simp
        _ ≤ Real.sqrt (freqNormSq k) := Real.sqrt_le_sqrt h2
    have hr_pos : 0 < r := by linarith
    have hsub : (annulusInt M K).filter (fun l => freqNormSq l ≤ freqNormSq k) ⊆
        (latticeDisk r).erase 0 := by
      intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlA, hle⟩
      refine Finset.mem_erase.mpr ⟨annulusInt_nonzero hlA, ?_⟩
      rw [mem_latticeDisk_iff hr_pos.le]
      have hr2 : r ^ 2 = freqNormSq k := Real.sq_sqrt (freqNormSq_pos_of_ne_zero hkne).le
      linarith
    have hsum_eq :
        (∑ l ∈ annulusInt M K,
          (if freqNormSq l ≤ freqNormSq k then
            (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
          else 0)) =
        (freq2PiNorm k)⁻¹ ^ 3 *
          ∑ l ∈ (annulusInt M K).filter (fun l => freqNormSq l ≤ freqNormSq k),
            (freq2PiNorm l)⁻¹ := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
    rw [hsum_eq]
    have hl_sum :
        (∑ l ∈ (annulusInt M K).filter (fun l => freqNormSq l ≤ freqNormSq k),
          (freq2PiNorm l)⁻¹) ≤
        (2 * Real.pi)⁻¹ * (36 * r) := by
      have hrew : ∀ l, (freq2PiNorm l)⁻¹ = (2 * Real.pi)⁻¹ * (Real.sqrt (freqNormSq l))⁻¹ := by
        intro l; rw [freq2PiNorm_eq, mul_inv]
      simp_rw [hrew, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (disk_inv_norm_sum_le hr_ge1)
    calc (freq2PiNorm k)⁻¹ ^ 3 *
          ∑ l ∈ (annulusInt M K).filter (fun l => freqNormSq l ≤ freqNormSq k),
            (freq2PiNorm l)⁻¹
        ≤ (freq2PiNorm k)⁻¹ ^ 3 * ((2 * Real.pi)⁻¹ * (36 * r)) :=
          mul_le_mul_of_nonneg_left hl_sum (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) 3)
      _ = (36 / (2 * Real.pi) ^ 2) * (freq2PiNormSq k)⁻¹ := by
          rw [freq2PiNorm_eq]
          unfold freq2PiNormSq
          have hpi : 2 * Real.pi ≠ 0 := by positivity
          have hr2 : r ^ 2 = freqNormSq k := Real.sq_sqrt (freqNormSq_pos_of_ne_zero hkne).le
          have hsr : Real.sqrt (freqNormSq k) = r := rfl
          rw [hsr, ← hr2]
          field_simp [hpi, hr_pos.ne']
  calc (∑ k ∈ annulusInt M K, ∑ l ∈ annulusInt M K,
        (if freqNormSq l ≤ freqNormSq k then
          (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
        else 0))
      ≤ ∑ k ∈ annulusInt M K, (36 / (2 * Real.pi) ^ 2) * (freq2PiNormSq k)⁻¹ :=
        Finset.sum_le_sum hinner
    _ = (36 / (2 * Real.pi) ^ 2) * annulus2PiT M K := by
        unfold annulus2PiT; rw [← Finset.mul_sum]

/-- Exact Section 2.2 ordered double-square sum `∑_{p ≥ q} |2π k|⁻² |2π l|⁻² ≤ T²` (`v1.tex:663`). -/
public theorem annulus_ordered_inv_sq_sq_sum (M K : ℝ) :
    (∑ k ∈ annulusInt M K, ∑ l ∈ annulusInt M K,
      (if freqNormSq l ≤ freqNormSq k then
        (freq2PiNormSq k)⁻¹ * (freq2PiNormSq l)⁻¹
      else 0)) ≤
    (annulus2PiT M K) ^ 2 := by
  have hle :
      (∑ k ∈ annulusInt M K, ∑ l ∈ annulusInt M K,
        (if freqNormSq l ≤ freqNormSq k then
          (freq2PiNormSq k)⁻¹ * (freq2PiNormSq l)⁻¹
        else 0)) ≤
      ∑ k ∈ annulusInt M K, ∑ l ∈ annulusInt M K,
        (freq2PiNormSq k)⁻¹ * (freq2PiNormSq l)⁻¹ := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    split_ifs
    · exact le_rfl
    · have h1 : 0 ≤ freq2PiNormSq k := by unfold freq2PiNormSq freqNormSq; positivity
      have h2 : 0 ≤ freq2PiNormSq l := by unfold freq2PiNormSq freqNormSq; positivity
      positivity
  have hprod : (∑ k ∈ annulusInt M K, ∑ l ∈ annulusInt M K,
        (freq2PiNormSq k)⁻¹ * (freq2PiNormSq l)⁻¹) = (annulus2PiT M K) ^ 2 := by
    unfold annulus2PiT
    rw [sq, Finset.sum_mul_sum]
  linarith

/-- Exact Section 2.2 inverse-cube annulus sum `∑_{k ∈ 𝒜} |2π k|⁻³ ≤ (72 / (2π)²) / M`
(`v1.tex:670`). -/
public theorem annulus_inv_cube_sum {M K : ℝ} (hM : 2 * Real.pi ≤ M) :
    (∑ k ∈ annulusInt M K, (freq2PiNorm k)⁻¹ ^ 3) ≤ (72 / (2 * Real.pi) ^ 2) / M := by
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  by_cases hMK : K < M
  · have hempty : annulusInt M K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨_, hlo, hhi⟩
      have hM0 : 0 ≤ M / (2 * Real.pi) := by positivity
      have hsq : (K / (2 * Real.pi)) ^ 2 < (M / (2 * Real.pi)) ^ 2 := by
        by_cases hK0 : 0 ≤ K
        · have hKdiv0 : 0 ≤ K / (2 * Real.pi) := by positivity
          have hlt : K / (2 * Real.pi) < M / (2 * Real.pi) :=
            div_lt_div_of_pos_right hMK (by positivity)
          nlinarith
        · exfalso
          have hN0 : Nat.ceil (K / (2 * Real.pi)) = 0 :=
            Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hK0)) (by positivity))
          unfold annulusInt at hk
          rw [hN0] at hk
          rcases Finset.mem_filter.mp hk with ⟨hbox, hne, _, _⟩
          rcases Finset.mem_product.mp hbox with ⟨h1, h2⟩
          rcases Finset.mem_Icc.mp h1 with ⟨h1l, h1u⟩
          rcases Finset.mem_Icc.mp h2 with ⟨h2l, h2u⟩
          apply hne; ext <;> change _ = (0 : ℤ) <;> omega
      linarith
    rw [hempty, Finset.sum_empty]
    positivity
  push Not at hMK
  set r0 := M / (2 * Real.pi)
  have hr0_ge1 : 1 ≤ r0 := (one_le_div (by positivity)).mpr hM
  have hr0_pos : 0 < r0 := by linarith
  set r1 := K / (2 * Real.pi)
  have hr1_ge : r0 ≤ r1 := div_le_div_of_nonneg_right hMK (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, r1 / r0 < (2 : ℝ) ^ N := exists_two_pow_gt (r1 / r0)
  let shell : ℕ → Finset (ℤ × ℤ) := fun m =>
    (annulusInt M K).filter fun k =>
      (2 : ℝ) ^ m * r0 ≤ Real.sqrt (freqNormSq k) ∧
      Real.sqrt (freqNormSq k) ≤ (2 : ℝ) ^ (m + 1) * r0
  have hcover : annulusInt M K ⊆ (Finset.range N).biUnion shell := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨_, hlo, hhi⟩
    have hge : r0 ≤ Real.sqrt (freqNormSq k) := by
      calc r0 = Real.sqrt (r0 ^ 2) := (Real.sqrt_sq hr0_pos.le).symm
        _ ≤ Real.sqrt (freqNormSq k) := Real.sqrt_le_sqrt hlo
    have hle : Real.sqrt (freqNormSq k) ≤ r1 := by
      calc Real.sqrt (freqNormSq k) ≤ Real.sqrt (r1 ^ 2) := Real.sqrt_le_sqrt hhi
        _ = r1 := Real.sqrt_sq (by linarith)
    have hlt_N : Real.sqrt (freqNormSq k) < (2 : ℝ) ^ N * r0 := by
      have : r1 < (2 : ℝ) ^ N * r0 := (div_lt_iff₀ hr0_pos).mp hN
      linarith
    have hex : ∀ (K' : ℕ), Real.sqrt (freqNormSq k) < (2 : ℝ) ^ K' * r0 →
        ∃ m ∈ Finset.range K',
          (2 : ℝ) ^ m * r0 ≤ Real.sqrt (freqNormSq k) ∧
          Real.sqrt (freqNormSq k) ≤ (2 : ℝ) ^ (m + 1) * r0 := by
      intro K'
      induction K' with
      | zero => intro hc; simp at hc; linarith
      | succ j ihj =>
        intro hltj
        by_cases hj : (2 : ℝ) ^ j * r0 ≤ Real.sqrt (freqNormSq k)
        · exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), hj, hltj.le⟩
        · push Not at hj
          rcases ihj hj with ⟨m, hm, h1, h2⟩
          exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)), h1, h2⟩
    rcases hex N hlt_N with ⟨m, hm, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hk, h1, h2⟩⟩
  have hshell_bound : ∀ m : ℕ,
      (∑ k ∈ shell m, (freq2PiNorm k)⁻¹ ^ 3) ≤
        ((36 / (2 * Real.pi) ^ 2) / M) * ((1 / 2 : ℝ) ^ m) := by
    intro m
    have hrad_ge1 : 1 ≤ (2 : ℝ) ^ (m + 1) * r0 := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hsub_disk : shell m ⊆ latticeDisk ((2 : ℝ) ^ (m + 1) * r0) := by
      intro k hk
      rw [mem_latticeDisk_iff (by linarith)]
      have hle := (Finset.mem_filter.mp hk).2.2
      have hnn : 0 ≤ freqNormSq k := by unfold freqNormSq; positivity
      calc freqNormSq k = (Real.sqrt (freqNormSq k)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ ((2 : ℝ) ^ (m + 1) * r0) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    have hcard_le : ((shell m).card : ℝ) ≤ 9 * ((2 : ℝ) ^ (m + 1) * r0) ^ 2 :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub_disk) (lattice_disk_card_le hrad_ge1)
    have hterm_le : ∀ k ∈ shell m,
        (freq2PiNorm k)⁻¹ ^ 3 ≤ ((2 * Real.pi * ((2 : ℝ) ^ m * r0))⁻¹) ^ 3 := by
      intro k hk
      have hge := (Finset.mem_filter.mp hk).2.1
      rw [freq2PiNorm_eq]
      have hmul : 2 * Real.pi * ((2 : ℝ) ^ m * r0) ≤ 2 * Real.pi * Real.sqrt (freqNormSq k) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hmul) 3
    calc (∑ k ∈ shell m, (freq2PiNorm k)⁻¹ ^ 3)
        ≤ ∑ _k ∈ shell m, ((2 * Real.pi * ((2 : ℝ) ^ m * r0))⁻¹) ^ 3 := Finset.sum_le_sum hterm_le
      _ = ((shell m).card : ℝ) * ((2 * Real.pi * ((2 : ℝ) ^ m * r0))⁻¹) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * ((2 : ℝ) ^ (m + 1) * r0) ^ 2) * ((2 * Real.pi * ((2 : ℝ) ^ m * r0))⁻¹) ^ 3 :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((36 / (2 * Real.pi) ^ 2) / M) * ((1 / 2 : ℝ) ^ m) := by
          have hpi : 2 * Real.pi ≠ 0 := by positivity
          have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          have hMne : M ≠ 0 := hMpos.ne'
          have hpow2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ 2 m
          have hhalf : (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
          dsimp only [r0]
          rw [hpow2, hhalf]
          field_simp [hpi, h2ne, hMne]
          ring
  have hfreq_nn : ∀ k : ℤ × ℤ, 0 ≤ (freq2PiNorm k)⁻¹ ^ 3 := fun k => by
    have : 0 ≤ freq2PiNorm k := Real.sqrt_nonneg _
    positivity
  calc (∑ k ∈ annulusInt M K, (freq2PiNorm k)⁻¹ ^ 3)
      ≤ ∑ k ∈ (Finset.range N).biUnion shell, (freq2PiNorm k)⁻¹ ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun k _ _ => hfreq_nn k)
    _ ≤ ∑ m ∈ Finset.range N, ∑ k ∈ shell m, (freq2PiNorm k)⁻¹ ^ 3 :=
        sum_biUnion_le_local (Finset.range N) shell _ hfreq_nn
    _ ≤ ∑ m ∈ Finset.range N, (((36 / (2 * Real.pi) ^ 2) / M) * ((1 / 2 : ℝ) ^ m)) :=
        Finset.sum_le_sum fun m _ => hshell_bound m
    _ = ((36 / (2 * Real.pi) ^ 2) / M) * ∑ m ∈ Finset.range N, ((1 / 2 : ℝ) ^ m) := by
        rw [← Finset.mul_sum]
    _ ≤ ((36 / (2 * Real.pi) ^ 2) / M) * 2 :=
        mul_le_mul_of_nonneg_left (sum_half_pow_le_two N) (by positivity)
    _ = (72 / (2 * Real.pi) ^ 2) / M := by ring

end PCMMassGap
