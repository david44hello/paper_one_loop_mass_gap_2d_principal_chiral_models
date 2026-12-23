-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29

/-!
# Section 2.2 2D Lattice-Shell Frequency Sums & Crude Remainder `L²` Bound

Self-contained 2D integer-lattice frequency bounds (`v1.tex:670–736`) proved via `L^∞` shells
(`max(|k₁|, |k₂|) = r`, cardinality `≤ 12 r`) and telescoping `1 / r³ ≤ 2 (1 / r² - 1 / (r + 1)²)`
(ZERO calculus/integrals needed!):
1. **`disk_inv_norm_sum_le`:** `∑ l ∈ (intFreqDisk2Pi R).erase (0, 0), (norm2Pi l)⁻¹ ≤ 3 * R`.
2. **`annulus_inv_fourth_sum_le`:** `∑ k ∈ (intFreqDisk2Pi K).filter (R₀ ≤ norm2Pi ·), (norm2Pi k)⁻¹ ^ 4 ≤ 100 / R₀²`.
3. **`carrier_weight_sum_le` (`v1.tex:705`):**
   `∑_{k, l ∈ halfAnnulusInt : q ≤ p, ±k ± l = n₀} (p³ q)⁻¹ ≤ 20000 / (M_cut + norm2Pi n₀)²`.
4. **`halfAnnulus_inv_sum_le` & `halfAnnulus_ordered_pair_sums_le`:**
   - `∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ ≤ 3 * K_cut`,
   - `∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut, (if freq2PiNorm l ≤ freq2PiNorm k then (freq2PiNorm k ^ 3)⁻¹ else 0) ≤ 30 * K_cut`,
   - `∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut, (if freq2PiNorm l ≤ freq2PiNorm k then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) ≤ 20 * annulus2PiT M_cut K_cut`.
5. **`crude_jointCurrent_L2_le` (`v1.tex:734`):**
   For any staggered edge field `(F₁, F₂)` and cell-anchor `F_anc` bounded by `A`,
   `∫ p, (jointCurrentOfField M C h T F₁ F₂ F_anc p)² ≤ 2 * ((8 * β * (R * L) * √d * A)² + (h + 1 + 2 d H_sc) * A²)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact `L^∞` Integer-Shell Bounds on `ℤ × ℤ` -/

/-- The `L^∞` shell `{q ∈ ℤ × ℤ | max |q.1| |q.2| = r}` for `r : ℕ`. -/
def intShell (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter
    (fun q => max |q.1| |q.2| = (r : ℤ))

/-- Cardinality of `intShell r` is at most `12 * r` for every `r ≥ 1`! -/
public lemma intShell_card_le {r : ℕ} (hr : 1 ≤ r) : (intShell r).card ≤ 12 * r := by
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  let S := ({(-(r : ℤ)), (r : ℤ)} : Finset ℤ)
  have hsub : intShell r ⊆ (S ×ˢ I) ∪ (I ×ˢ S) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hprod, hmax⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    rcases max_choice |q.1| |q.2| with hm | hm
    · have ha : |q.1| = (r : ℤ) := by linarith
      have hq1 : q.1 ∈ S := by
        rcases eq_or_eq_neg_of_abs_eq ha with h | h <;> simp [S, h]
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hq1, h2⟩)
    · have ha : |q.2| = (r : ℤ) := by linarith
      have hq2 : q.2 ∈ S := by
        rcases eq_or_eq_neg_of_abs_eq ha with h | h <;> simp [S, h]
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1, hq2⟩)
  have hI : I.card = 2 * r + 1 := by
    dsimp only [I]; rw [Int.card_Icc]; omega
  have hS : S.card ≤ 2 := Finset.card_le_two
  calc (intShell r).card ≤ ((S ×ˢ I) ∪ (I ×ˢ S)).card := Finset.card_le_card hsub
    _ ≤ (S ×ˢ I).card + (I ×ˢ S).card := Finset.card_union_le _ _
    _ = S.card * I.card + I.card * S.card := by rw [Finset.card_product, Finset.card_product]
    _ ≤ 2 * (2 * r + 1) + (2 * r + 1) * 2 := by rw [hI]; exact add_le_add (Nat.mul_le_mul_right _ hS) (Nat.mul_le_mul_left _ hS)
    _ ≤ 12 * r := by omega

/-- Lower and upper `norm2Pi` bounds on `intShell r`: `2π r ≤ norm2Pi q ≤ 4π r`! -/
public lemma norm2Pi_bounds_on_intShell {r : ℕ} {q : ℤ × ℤ} (hq : q ∈ intShell r) :
    2 * Real.pi * (r : ℝ) ≤ norm2Pi q ∧ norm2Pi q ≤ 4 * Real.pi * (r : ℝ) := by
  have hmax : max |q.1| |q.2| = (r : ℤ) := (Finset.mem_filter.mp hq).2
  have hmax_r : max |(q.1 : ℝ)| |(q.2 : ℝ)| = (r : ℝ) := by exact_mod_cast hmax
  have h1 : |(q.1 : ℝ)| ≤ (r : ℝ) := le_trans (le_max_left _ _) hmax_r.le
  have h2 : |(q.2 : ℝ)| ≤ (r : ℝ) := le_trans (le_max_right _ _) hmax_r.le
  have hsq1 : (q.1 : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs] at this
  have hsq2 : (q.2 : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2; rwa [sq_abs] at this
  unfold norm2Pi
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) r)]
    refine Real.sqrt_le_sqrt ?_
    rcases max_choice |(q.1 : ℝ)| |(q.2 : ℝ)| with hm | hm
    · have ha : |(q.1 : ℝ)| = (r : ℝ) := by linarith
      have hsq : (q.1 : ℝ) ^ 2 = (r : ℝ) ^ 2 := by rw [← sq_abs, ha]
      linarith [sq_nonneg (q.2 : ℝ)]
    · have ha : |(q.2 : ℝ)| = (r : ℝ) := by linarith
      have hsq : (q.2 : ℝ) ^ 2 = (r : ℝ) ^ 2 := by rw [← sq_abs, ha]
      linarith [sq_nonneg (q.1 : ℝ)]
  · have hrt : Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ 2 * (r : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (r : ℝ)])
    have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith

/-- Any nonzero `q ∈ ℤ × ℤ` belongs to `intShell (max |q.1| |q.2|).toNat`, with shell radius `≥ 1`
and `2π * radius ≤ norm2Pi q`! -/
public lemma mem_intShell_of_ne_zero {q : ℤ × ℤ} (hq : q ≠ (0, 0)) :
    let r : ℕ := (max |q.1| |q.2|).toNat
    1 ≤ r ∧ q ∈ intShell r ∧ 2 * Real.pi * (r : ℝ) ≤ norm2Pi q := by
  intro r
  have hpos : 0 < max |q.1| |q.2| := by
    by_contra hle; push Not at hle
    have h1 : |q.1| ≤ 0 := le_trans (le_max_left _ _) hle
    have h2 : |q.2| ≤ 0 := le_trans (le_max_right _ _) hle
    exact hq (Prod.ext (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
      (abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))))
  have hr_eq : (r : ℤ) = max |q.1| |q.2| := Int.toNat_of_nonneg hpos.le
  have hr1 : 1 ≤ r := by omega
  have hmem : q ∈ intShell r := by
    unfold intShell
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, hr_eq.symm⟩
    · have h1 : |q.1| ≤ (r : ℤ) := hr_eq ▸ le_max_left _ _
      exact abs_le.mp h1
    · have h2 : |q.2| ≤ (r : ℤ) := hr_eq ▸ le_max_right _ _
      exact abs_le.mp h2
  exact ⟨hr1, hmem, (norm2Pi_bounds_on_intShell hmem).1⟩

/-- Helper: any `q ∈ ℤ × ℤ` with `norm2Pi q ≤ R` (`0 ≤ R`) belongs to `intFreqDisk2Pi R`. -/
public lemma mem_intFreqDisk2Pi_of_norm2Pi_le {R : ℝ} (hR : 0 ≤ R) {q : ℤ × ℤ}
    (hq : norm2Pi q ≤ R) : q ∈ intFreqDisk2Pi R := by
  unfold intFreqDisk2Pi
  refine Finset.mem_filter.mpr ⟨?_, hq⟩
  set N : ℤ := Int.ceil (max 0 R / (2 * Real.pi)) + 1
  have hrt : Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ R / (2 * Real.pi) := by
    unfold norm2Pi at hq; exact (le_div_iff₀' (by positivity)).mpr hq
  have h1 : |(q.1 : ℝ)| ≤ R / (2 * Real.pi) :=
    (show |(q.1 : ℝ)| ≤ Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q.2 : ℝ)])).trans hrt
  have h2 : |(q.2 : ℝ)| ≤ R / (2 * Real.pi) :=
    (show |(q.2 : ℝ)| ≤ Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q.1 : ℝ)])).trans hrt
  have hN : R / (2 * Real.pi) ≤ (N : ℝ) := by
    dsimp only [N]; rw [max_eq_right hR]; push_cast; linarith [Int.le_ceil (R / (2 * Real.pi))]
  have hi1 : |q.1| ≤ N := by exact_mod_cast (show ((|q.1| : ℤ) : ℝ) ≤ (N : ℝ) by push_cast; linarith)
  have hi2 : |q.2| ≤ N := by exact_mod_cast (show ((|q.2| : ℤ) : ℝ) ≤ (N : ℝ) by push_cast; linarith)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hi1), Finset.mem_Icc.mpr (abs_le.mp hi2)⟩

/-- Exact 2D disk sum `∑ l ∈ (intFreqDisk2Pi R).erase (0, 0), (norm2Pi l)⁻¹ ≤ 3 * R` (`0 ≤ R`)! -/
public theorem disk_inv_norm_sum_le_29 {R : ℝ} (hR : 0 ≤ R) :
    ∑ l ∈ (intFreqDisk2Pi R).erase (0, 0), (norm2Pi l)⁻¹ ≤ 3 * R := by
  let N : ℕ := Nat.floor (R / (2 * Real.pi))
  have hsub : (intFreqDisk2Pi R).erase (0, 0) ⊆ (Finset.Icc 1 N).biUnion intShell := by
    intro q hq
    have hne : q ≠ (0, 0) := (Finset.mem_erase.mp hq).1
    have hle : norm2Pi q ≤ R := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
    obtain ⟨hr1, hmem, hlow⟩ := mem_intShell_of_ne_zero hne
    refine Finset.mem_biUnion.mpr ⟨(max |q.1| |q.2|).toNat, Finset.mem_Icc.mpr ⟨hr1, ?_⟩, hmem⟩
    exact Nat.le_floor ((le_div_iff₀' (by positivity : 0 < 2 * Real.pi)).mpr (hlow.trans hle))
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) intShell := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun q h1 h2 => hne ?_
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact_mod_cast e1.symm.trans e2
  have hle1 : (∑ l ∈ (intFreqDisk2Pi R).erase (0, 0), (norm2Pi l)⁻¹) ≤
      ∑ l ∈ (Finset.Icc 1 N).biUnion intShell, (norm2Pi l)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by unfold norm2Pi; positivity
  rw [Finset.sum_biUnion hdisj] at hle1
  have hshell : ∀ r ∈ Finset.Icc 1 N, ∑ q ∈ intShell r, (norm2Pi q)⁻¹ ≤ 12 / (2 * Real.pi) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    calc ∑ q ∈ intShell r, (norm2Pi q)⁻¹
        ≤ ∑ _q ∈ intShell r, (2 * Real.pi * (r : ℝ))⁻¹ :=
          Finset.sum_le_sum fun q hq => inv_anti₀ (by positivity) (norm2Pi_bounds_on_intShell hq).1
      _ = ((intShell r).card : ℝ) * (2 * Real.pi * (r : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (r : ℝ)) * (2 * Real.pi * (r : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast intShell_card_le hr1) (by positivity)
      _ = 12 / (2 * Real.pi) := by field_simp [hr_pos.ne', Real.pi_pos.ne']
  have hN_le : (N : ℝ) ≤ R / (2 * Real.pi) := Nat.floor_le (div_nonneg hR (by positivity))
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  calc ∑ l ∈ (intFreqDisk2Pi R).erase (0, 0), (norm2Pi l)⁻¹
      ≤ ∑ _r ∈ Finset.Icc 1 N, (12 / (2 * Real.pi)) := hle1.trans (Finset.sum_le_sum hshell)
    _ = (N : ℝ) * (12 / (2 * Real.pi)) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (R / (2 * Real.pi)) * (12 / (2 * Real.pi)) := mul_le_mul_of_nonneg_right hN_le (by positivity)
    _ = (3 / Real.pi ^ 2) * R := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ 3 * R := by
        have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
        have hdiv : 3 / Real.pi ^ 2 ≤ 3 := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_right hdiv hR

/-- Exact 2D inverse-4th-power tail sum (`R₀ ≥ 2π`, `K ≥ 0`) via telescoping `1/r³ ≤ 2(1/r² - 1/(r+1)²)`! -/
public theorem annulus_inv_fourth_sum_le {R₀ K : ℝ} (hR₀ : 2 * Real.pi ≤ R₀) (_hK : 0 ≤ K) :
    ∑ k ∈ (intFreqDisk2Pi K).filter (fun q => R₀ ≤ norm2Pi q), (norm2Pi k)⁻¹ ^ 4 ≤ 100 / R₀ ^ 2 := by
  have hR₀_pos : 0 < R₀ := by linarith [Real.pi_pos]
  let r₀ : ℕ := max 1 (Nat.floor (R₀ / (4 * Real.pi)))
  let N : ℕ := max r₀ (Nat.floor (K / (2 * Real.pi)))
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀_ge1
  have hsub : (intFreqDisk2Pi K).filter (fun q => R₀ ≤ norm2Pi q) ⊆
      (Finset.Icc r₀ N).biUnion intShell := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hdisk, hge⟩
    have hle : norm2Pi q ≤ K := (Finset.mem_filter.mp hdisk).2
    have hne : q ≠ (0, 0) := by
      intro h0; subst h0; simp [norm2Pi] at hge; linarith
    obtain ⟨hr1, hmem, hlow⟩ := mem_intShell_of_ne_zero hne
    have hhi := (norm2Pi_bounds_on_intShell hmem).2
    set r := (max |q.1| |q.2|).toNat
    have hr_lo : r₀ ≤ r := by
      dsimp only [r₀]; refine max_le hr1 ?_
      have hdiv : R₀ / (4 * Real.pi) ≤ (r : ℝ) := (div_le_iff₀' (by positivity)).mpr (hge.trans hhi)
      exact Nat.floor_le_of_le hdiv
    have hr_hi : r ≤ N := le_trans (Nat.le_floor ((le_div_iff₀' (by positivity)).mpr (hlow.trans hle))) (le_max_right _ _)
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr_lo, hr_hi⟩, hmem⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc r₀ N : Set ℕ) intShell := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun q h1 h2 => hne ?_
    exact_mod_cast (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  have hle1 : (∑ k ∈ (intFreqDisk2Pi K).filter (fun q => R₀ ≤ norm2Pi q), (norm2Pi k)⁻¹ ^ 4) ≤
      ∑ r ∈ Finset.Icc r₀ N, ∑ q ∈ intShell r, (norm2Pi q)⁻¹ ^ 4 := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by unfold norm2Pi; positivity
  have hshell : ∀ r ∈ Finset.Icc r₀ N,
      ∑ q ∈ intShell r, (norm2Pi q)⁻¹ ^ 4 ≤
        (24 / (2 * Real.pi) ^ 4) * (((r : ℝ) ^ 2)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro r hr
    have hr1 : 1 ≤ r := le_trans hr₀_ge1 (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have htele : ((r : ℝ) ^ 3)⁻¹ ≤ 2 * (((r : ℝ) ^ 2)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have hr1_r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
      have hpos1 : 0 < (r : ℝ) ^ 3 := by positivity
      have hpos2 : 0 < ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hrew : 2 * (((r : ℝ) ^ 2)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
          (2 * (2 * (r : ℝ) + 1)) / ((r : ℝ) ^ 2 * ((r : ℝ) + 1) ^ 2) := by
        push_cast; field_simp [hr_pos.ne', (by linarith : (r : ℝ) + 1 ≠ 0)]; ring
      rw [hrew, inv_eq_one_div, div_le_div_iff₀ hpos1 (by positivity)]
      nlinarith [sq_nonneg (r : ℝ), hr1_r]
    calc ∑ q ∈ intShell r, (norm2Pi q)⁻¹ ^ 4
        ≤ ∑ _q ∈ intShell r, (2 * Real.pi * (r : ℝ))⁻¹ ^ 4 :=
          Finset.sum_le_sum fun q hq =>
            pow_le_pow_left₀ (by unfold norm2Pi; positivity)
              (inv_anti₀ (by positivity) (norm2Pi_bounds_on_intShell hq).1) 4
      _ = ((intShell r).card : ℝ) * (2 * Real.pi * (r : ℝ))⁻¹ ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (r : ℝ)) * (2 * Real.pi * (r : ℝ))⁻¹ ^ 4 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast intShell_card_le hr1) (by positivity)
      _ = (12 / (2 * Real.pi) ^ 4) * ((r : ℝ) ^ 3)⁻¹ := by
          rw [mul_inv, mul_pow, inv_pow, inv_pow]; field_simp [hr_pos.ne', Real.pi_pos.ne']
      _ ≤ (12 / (2 * Real.pi) ^ 4) * (2 * (((r : ℝ) ^ 2)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
      _ = (24 / (2 * Real.pi) ^ 4) * (((r : ℝ) ^ 2)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by ring
  have hsum_tele : ∑ r ∈ Finset.Icc r₀ N, (((r : ℝ) ^ 2)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ ((r₀ : ℝ) ^ 2)⁻¹ := by
    have hshift : ∑ r ∈ Finset.Icc r₀ N, (((r : ℝ) ^ 2)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
        ∑ j ∈ Finset.range (N + 1 - r₀), ((((r₀ + j : ℕ) : ℝ) ^ 2)⁻¹ - ((((r₀ + j + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
      refine Finset.sum_bij (fun r _ => r - r₀) ?_ ?_ ?_ ?_
      · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨_, _⟩; exact Finset.mem_range.mpr (by omega)
      · intro r₁ hr₁ r₂ hr₂ h; rcases Finset.mem_Icc.mp hr₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hr₂ with ⟨_, _⟩; omega
      · intro j hj; have := Finset.mem_range.mp hj
        exact ⟨r₀ + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, _⟩
        have e1 : r₀ + (r - r₀) = r := by omega
        rw [e1]
    rw [hshift]
    have ht := Finset.sum_range_sub' (fun j : ℕ => (((r₀ + j : ℕ) : ℝ) ^ 2)⁻¹) (N + 1 - r₀)
    have heq : (∑ j ∈ Finset.range (N + 1 - r₀), ((((r₀ + j : ℕ) : ℝ) ^ 2)⁻¹ - (((r₀ + j + 1 : ℕ) : ℝ) ^ 2)⁻¹)) =
        (((r₀ + 0 : ℕ) : ℝ) ^ 2)⁻¹ - (((r₀ + (N + 1 - r₀) : ℕ) : ℝ) ^ 2)⁻¹ := by
      simpa only [Nat.add_assoc] using ht
    rw [heq, Nat.add_zero]
    linarith [inv_nonneg.mpr (sq_nonneg ((r₀ + (N + 1 - r₀) : ℕ) : ℝ))]
  have hr₀_ge_R : R₀ / (8 * Real.pi) ≤ (r₀ : ℝ) := by
    by_cases hlt : R₀ < 8 * Real.pi
    · have h1 : R₀ / (8 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr hlt.le
      have h2 : (1 : ℝ) ≤ (r₀ : ℝ) := Nat.one_le_cast.mpr hr₀_ge1
      linarith
    · push Not at hlt
      have hfl : R₀ / (4 * Real.pi) - 1 < (Nat.floor (R₀ / (4 * Real.pi)) : ℝ) := Nat.sub_one_lt_floor _
      have hle_max : (Nat.floor (R₀ / (4 * Real.pi)) : ℝ) ≤ (r₀ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      have hge1 : 1 ≤ R₀ / (8 * Real.pi) := (one_le_div (by positivity)).mpr hlt
      have hhalf : R₀ / (4 * Real.pi) = 2 * (R₀ / (8 * Real.pi)) := by ring
      linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  calc ∑ k ∈ (intFreqDisk2Pi K).filter (fun q => R₀ ≤ norm2Pi q), (norm2Pi k)⁻¹ ^ 4
      ≤ ∑ r ∈ Finset.Icc r₀ N, (24 / (2 * Real.pi) ^ 4) * (((r : ℝ) ^ 2)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        hle1.trans (Finset.sum_le_sum hshell)
    _ = (24 / (2 * Real.pi) ^ 4) * ∑ r ∈ Finset.Icc r₀ N, (((r : ℝ) ^ 2)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (24 / (2 * Real.pi) ^ 4) * ((r₀ : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsum_tele (by positivity)
    _ ≤ (24 / (2 * Real.pi) ^ 4) * ((R₀ / (8 * Real.pi)) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr₀_ge_R 2)) (by positivity)
    _ = (96 / Real.pi ^ 2) / R₀ ^ 2 := by
        rw [div_pow, inv_div]; field_simp [Real.pi_pos.ne', hR₀_pos.ne']; ring
    _ ≤ 100 / R₀ ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg R₀)
        have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
        exact (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by nlinarith)

/-! ### 2. Exact Carrier Weight Sum (`v1.tex:705`) & Ordered Frequency Sums -/

/-- Subadditivity of `norm2Pi` (`|2π (a + b)| ≤ |2π a| + |2π b|`). -/
public lemma norm2Pi_add_le_29 (a b : ℤ × ℤ) : norm2Pi (a.1 + b.1, a.2 + b.2) ≤ norm2Pi a + norm2Pi b := by
  unfold norm2Pi
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcs : (a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ) ≤
      Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    rcases le_total ((a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ)) 0 with hneg | hpos
    · exact hneg.trans (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((a.1 : ℝ) * (b.2 : ℝ) - (a.2 : ℝ) * (b.1 : ℝ))])
  have hsq : ((a.1 + b.1 : ℤ) : ℝ) ^ 2 + ((a.2 + b.2 : ℤ) : ℝ) ^ 2 ≤
      (Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) + Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2)) ^ 2 := by
    push_cast
    have h1 : Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) ^ 2 = (a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) ^ 2 = (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hexp : (Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) + Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2)) ^ 2 =
        Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) ^ 2 + Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) ^ 2 +
        2 * (Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2)) := by ring
    rw [hexp, h1, h2]; linarith
  calc Real.sqrt (((a.1 + b.1 : ℤ) : ℝ) ^ 2 + ((a.2 + b.2 : ℤ) : ℝ) ^ 2)
      ≤ Real.sqrt ((Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) + Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (by positivity)

public lemma norm2Pi_neg (a : ℤ × ℤ) : norm2Pi (-a.1, -a.2) = norm2Pi a := by
  unfold norm2Pi; push_cast; rw [neg_sq, neg_sq]

/-- **Exact 2D Carrier Weight Sum (`v1.tex:705`):**
for ANY carrier `n₀ : ℤ × ℤ`, `M_cut ≥ 8π`, `K_cut ≥ 0`,
`∑_{k, l ∈ halfAnnulusInt : q ≤ p, ±k ± l = n₀} (p³ q)⁻¹ ≤ 20000 / (M_cut + norm2Pi n₀)²`! -/
public theorem carrier_weight_sum_le {M_cut K_cut : ℝ} (hM : 8 * Real.pi ≤ M_cut) (hK : 0 ≤ K_cut)
    (n₀ : ℤ × ℤ) :
    ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
      (if freq2PiNorm l ≤ freq2PiNorm k ∧
          ((k.1 + l.1, k.2 + l.2) = n₀ ∨ (k.1 - l.1, k.2 - l.2) = n₀ ∨
           (-k.1 + l.1, -k.2 + l.2) = n₀ ∨ (-k.1 - l.1, -k.2 - l.2) = n₀) then
        (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) ≤
      20000 / (M_cut + norm2Pi n₀) ^ 2 := by
  have hM_pos : 0 < M_cut := by linarith [Real.pi_pos]
  have hMn_pos : 0 < M_cut + norm2Pi n₀ := by unfold norm2Pi; positivity
  have hR₀_ge : 2 * Real.pi ≤ (M_cut + norm2Pi n₀) / 4 := by
    have : 0 ≤ norm2Pi n₀ := by unfold norm2Pi; positivity
    linarith
  -- Helper: whenever `±k ± l = n₀` and `q ≤ p` and `k ∈ halfAnnulusInt`, we have
  -- `p ≥ (M_cut + norm2Pi n₀) / 4`, AND if `q ≤ p / 2` then `q ≤ norm2Pi n₀`!
  have htri_rel : ∀ {k l : ℤ × ℤ},
      k ∈ halfAnnulusInt M_cut K_cut → l ∈ halfAnnulusInt M_cut K_cut →
      norm2Pi l ≤ norm2Pi k →
      ((k.1 + l.1, k.2 + l.2) = n₀ ∨ (k.1 - l.1, k.2 - l.2) = n₀ ∨
       (-k.1 + l.1, -k.2 + l.2) = n₀ ∨ (-k.1 - l.1, -k.2 - l.2) = n₀) →
      (M_cut + norm2Pi n₀) / 4 ≤ norm2Pi k ∧
      (norm2Pi l ≤ norm2Pi k / 2 → norm2Pi l ≤ norm2Pi n₀) := by
    intro k l hk _ hql hrel
    have hkM : M_cut ≤ norm2Pi k := by rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le hk).1
    have hn_le : norm2Pi n₀ ≤ norm2Pi k + norm2Pi l := by
      rcases hrel with rfl | rfl | rfl | rfl
      · exact norm2Pi_add_le_29 k l
      · have h := norm2Pi_add_le_29 k (-l.1, -l.2); rw [norm2Pi_neg] at h; simpa [sub_eq_add_neg] using h
      · have h := norm2Pi_add_le_29 (-k.1, -k.2) l; rw [norm2Pi_neg] at h; exact h
      · have h := norm2Pi_add_le_29 (-k.1, -k.2) (-l.1, -l.2); rw [norm2Pi_neg, norm2Pi_neg] at h
        simpa [sub_eq_add_neg] using h
    have hk_le_nl : norm2Pi k ≤ norm2Pi n₀ + norm2Pi l := by
      rcases hrel with h | h | h | h
      · have heq : k = (n₀.1 + (-l.1), n₀.2 + (-l.2)) := by
          have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
          exact Prod.ext (by omega) (by omega)
        conv_lhs => rw [heq]
        have := norm2Pi_add_le_29 n₀ (-l.1, -l.2); rwa [norm2Pi_neg] at this
      · have heq : k = (n₀.1 + l.1, n₀.2 + l.2) := by
          have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
          exact Prod.ext (by omega) (by omega)
        rw [heq]; exact norm2Pi_add_le_29 n₀ l
      · have heq : (-k.1, -k.2) = (n₀.1 + (-l.1), n₀.2 + (-l.2)) := by
          have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
          exact Prod.ext (by omega) (by omega)
        rw [← norm2Pi_neg k, heq]
        have := norm2Pi_add_le_29 n₀ (-l.1, -l.2); rwa [norm2Pi_neg] at this
      · have heq : (-k.1, -k.2) = (n₀.1 + l.1, n₀.2 + l.2) := by
          have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
          exact Prod.ext (by omega) (by omega)
        calc norm2Pi k = norm2Pi (-k.1, -k.2) := (norm2Pi_neg k).symm
          _ = norm2Pi (n₀.1 + l.1, n₀.2 + l.2) := by rw [heq]
          _ ≤ norm2Pi n₀ + norm2Pi l := norm2Pi_add_le_29 n₀ l
    exact ⟨by linarith, fun hhalf => by linarith⟩
  -- Split into Case 1 (`q ≤ p / 2`) + Case 2 (`p / 2 < q ≤ p`)!
  let rel : ℤ × ℤ → ℤ × ℤ → Prop := fun k l =>
    (k.1 + l.1, k.2 + l.2) = n₀ ∨ (k.1 - l.1, k.2 - l.2) = n₀ ∨
    (-k.1 + l.1, -k.2 + l.2) = n₀ ∨ (-k.1 - l.1, -k.2 - l.2) = n₀
  have hsplit : ∀ k l : ℤ × ℤ,
      (if freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) =
      (if freq2PiNorm l ≤ freq2PiNorm k / 2 ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) +
      (if freq2PiNorm k / 2 < freq2PiNorm l ∧ freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) := by
    intro k l
    have hnn : 0 ≤ freq2PiNorm k := by rw [freq2PiNorm_eq_norm2Pi]; unfold norm2Pi; positivity
    by_cases h1 : freq2PiNorm l ≤ freq2PiNorm k / 2
    · have hle : freq2PiNorm l ≤ freq2PiNorm k := by linarith
      have hnot : ¬ freq2PiNorm k / 2 < freq2PiNorm l := not_lt.mpr h1
      by_cases hr : rel k l <;> simp [h1, hle, hnot, hr]
    · have hgt : freq2PiNorm k / 2 < freq2PiNorm l := lt_of_not_ge h1
      by_cases hle : freq2PiNorm l ≤ freq2PiNorm k
      · by_cases hr : rel k l
        · simp only [h1, hgt, hle, hr, and_self, false_and, ↓reduceIte, zero_add]
        · simp [h1, hle, hr]
      · simp [h1, hle]
  have hgoal_rew :
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
        if freq2PiNorm l ≤ freq2PiNorm k ∧
          ((k.1 + l.1, k.2 + l.2) = n₀ ∨ (k.1 - l.1, k.2 - l.2) = n₀ ∨
           (-k.1 + l.1, -k.2 + l.2) = n₀ ∨ (-k.1 - l.1, -k.2 - l.2) = n₀)
        then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) =
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
        if freq2PiNorm l ≤ freq2PiNorm k / 2 ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) +
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
        if freq2PiNorm k / 2 < freq2PiNorm l ∧ freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) := by
    have h1 : ∀ k l,
        (if freq2PiNorm l ≤ freq2PiNorm k ∧
          ((k.1 + l.1, k.2 + l.2) = n₀ ∨ (k.1 - l.1, k.2 - l.2) = n₀ ∨
           (-k.1 + l.1, -k.2 + l.2) = n₀ ∨ (-k.1 - l.1, -k.2 - l.2) = n₀)
        then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) =
        (if freq2PiNorm l ≤ freq2PiNorm k / 2 ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) +
        (if freq2PiNorm k / 2 < freq2PiNorm l ∧ freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) :=
      fun k l => hsplit k l
    simp_rw [h1, Finset.sum_add_distrib]
  rw [hgoal_rew]
  -- Case 1: sum `k` FIRST for each fixed `l` (at most 4 matching `k` values!), then `l` via `disk_inv_norm_sum_le`!
  have hcase1 :
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
        if freq2PiNorm l ≤ freq2PiNorm k / 2 ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) ≤
      768 / (M_cut + norm2Pi n₀) ^ 2 := by
    rw [Finset.sum_comm]
    have hl_bd : ∀ l ∈ halfAnnulusInt M_cut K_cut,
        (∑ k ∈ halfAnnulusInt M_cut K_cut,
          if freq2PiNorm l ≤ freq2PiNorm k / 2 ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) ≤
        if l ∈ (intFreqDisk2Pi (norm2Pi n₀)).erase (0, 0) then
          4 * (((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * (norm2Pi l)⁻¹ else 0 := by
      intro l hl
      have hl_ne : l ≠ (0, 0) := (mem_halfAnnulusInt_ge_M hM_pos.le hl).2
      have hl_pos : 0 < norm2Pi l := by
        rw [← freq2PiNorm_eq_norm2Pi]; exact lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le hl).1
      by_cases hld : norm2Pi l ≤ norm2Pi n₀
      · have hmem_disk : l ∈ (intFreqDisk2Pi (norm2Pi n₀)).erase (0, 0) :=
          Finset.mem_erase.mpr ⟨hl_ne, mem_intFreqDisk2Pi_of_norm2Pi_le (by unfold norm2Pi; positivity) hld⟩
        simp only [hmem_disk, ↓reduceIte]
        let cands : Finset (ℤ × ℤ) :=
          {(n₀.1 - l.1, n₀.2 - l.2), (n₀.1 + l.1, n₀.2 + l.2), (l.1 - n₀.1, l.2 - n₀.2), (-n₀.1 - l.1, -n₀.2 - l.2)}
        have hcard4 : cands.card ≤ 4 := by
          dsimp only [cands]
          calc _ ≤ ({(n₀.1 + l.1, n₀.2 + l.2), (l.1 - n₀.1, l.2 - n₀.2), (-n₀.1 - l.1, -n₀.2 - l.2)} : Finset (ℤ × ℤ)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({(l.1 - n₀.1, l.2 - n₀.2), (-n₀.1 - l.1, -n₀.2 - l.2)} : Finset (ℤ × ℤ)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ 2 + 1 + 1 := by gcongr; exact Finset.card_le_two
            _ = 4 := by norm_num
        have hsub_c : (halfAnnulusInt M_cut K_cut).filter (fun k => freq2PiNorm l ≤ freq2PiNorm k / 2 ∧ rel k l) ⊆ cands := by
          intro k hk
          rcases (Finset.mem_filter.mp hk).2.2 with h | h | h | h
          · have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
            have : k = (n₀.1 - l.1, n₀.2 - l.2) := Prod.ext (by omega) (by omega)
            simp [cands, this]
          · have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
            have : k = (n₀.1 + l.1, n₀.2 + l.2) := Prod.ext (by omega) (by omega)
            simp [cands, this]
          · have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
            have : k = (l.1 - n₀.1, l.2 - n₀.2) := Prod.ext (by omega) (by omega)
            simp [cands, this]
          · have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
            have : k = (-n₀.1 - l.1, -n₀.2 - l.2) := Prod.ext (by omega) (by omega)
            simp [cands, this]
        rw [← Finset.sum_filter]
        calc ∑ k ∈ (halfAnnulusInt M_cut K_cut).filter (fun k => freq2PiNorm l ≤ freq2PiNorm k / 2 ∧ rel k l),
              (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹
            ≤ ∑ _k ∈ (halfAnnulusInt M_cut K_cut).filter (fun k => freq2PiNorm l ≤ freq2PiNorm k / 2 ∧ rel k l),
                (((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * (norm2Pi l)⁻¹ := by
              refine Finset.sum_le_sum fun k hk => ?_
              rcases Finset.mem_filter.mp hk with ⟨hkA, hql2, hrel⟩
              rw [freq2PiNorm_eq_norm2Pi, freq2PiNorm_eq_norm2Pi] at hql2 ⊢
              have hk_ge := (htri_rel hkA hl (by linarith) hrel).1
              rw [mul_inv]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hk_ge 3)) (by positivity)
          _ = (((halfAnnulusInt M_cut K_cut).filter _).card : ℝ) * ((((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * (norm2Pi l)⁻¹) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 4 * ((((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * (norm2Pi l)⁻¹) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub_c).trans hcard4) (by positivity)
          _ = 4 * (((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * (norm2Pi l)⁻¹ := by ring
      · have hzero : ∀ k ∈ halfAnnulusInt M_cut K_cut,
            (if freq2PiNorm l ≤ freq2PiNorm k / 2 ∧ rel k l then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) = 0 := fun k hk => by
          refine ite_eq_right_iff.mpr fun h => ?_
          rcases h with ⟨hql2, hrel⟩
          rw [freq2PiNorm_eq_norm2Pi, freq2PiNorm_eq_norm2Pi] at hql2
          exact absurd ((htri_rel hk hl (by linarith) hrel).2 hql2) hld
        rw [Finset.sum_eq_zero hzero]
        split_ifs <;> positivity
    refine (Finset.sum_le_sum hl_bd).trans ?_
    rw [← Finset.sum_filter]
    have hsub : (halfAnnulusInt M_cut K_cut).filter (fun l => l ∈ (intFreqDisk2Pi (norm2Pi n₀)).erase (0, 0)) ⊆
        (intFreqDisk2Pi (norm2Pi n₀)).erase (0, 0) := fun l hl => (Finset.mem_filter.mp hl).2
    calc ∑ l ∈ (halfAnnulusInt M_cut K_cut).filter (fun l => l ∈ (intFreqDisk2Pi (norm2Pi n₀)).erase (0, 0)),
          4 * (((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * (norm2Pi l)⁻¹
        ≤ ∑ l ∈ (intFreqDisk2Pi (norm2Pi n₀)).erase (0, 0),
            4 * (((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * (norm2Pi l)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => by unfold norm2Pi; positivity
      _ = 4 * (((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * ∑ l ∈ (intFreqDisk2Pi (norm2Pi n₀)).erase (0, 0), (norm2Pi l)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * (3 * norm2Pi n₀) :=
          mul_le_mul_of_nonneg_left (disk_inv_norm_sum_le_29 (by unfold norm2Pi; positivity)) (by positivity)
      _ ≤ 4 * (((M_cut + norm2Pi n₀) / 4) ^ 3)⁻¹ * (3 * (M_cut + norm2Pi n₀)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 768 / (M_cut + norm2Pi n₀) ^ 2 := by field_simp [hMn_pos.ne']; ring
  -- Case 2: sum `l` FIRST for each fixed `k` (at most 4 matching `l` values!), then `k` via `annulus_inv_fourth_sum_le`!
  have hcase2 :
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
        if freq2PiNorm k / 2 < freq2PiNorm l ∧ freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l then
          (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) ≤
      12800 / (M_cut + norm2Pi n₀) ^ 2 := by
    have hk_bd : ∀ k ∈ halfAnnulusInt M_cut K_cut,
        (∑ l ∈ halfAnnulusInt M_cut K_cut,
          if freq2PiNorm k / 2 < freq2PiNorm l ∧ freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l then
            (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) ≤
        if k ∈ (intFreqDisk2Pi K_cut).filter (fun q => (M_cut + norm2Pi n₀) / 4 ≤ norm2Pi q) then
          8 * (norm2Pi k)⁻¹ ^ 4 else 0 := by
      intro k hk
      have hk_leK : norm2Pi k ≤ K_cut := by rw [← freq2PiNorm_eq_norm2Pi]; exact mem_halfAnnulusInt_le_K hK hk
      have hk_pos : 0 < norm2Pi k := by
        rw [← freq2PiNorm_eq_norm2Pi]; exact lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le hk).1
      by_cases hkR : (M_cut + norm2Pi n₀) / 4 ≤ norm2Pi k
      · have hmem_ann : k ∈ (intFreqDisk2Pi K_cut).filter (fun q => (M_cut + norm2Pi n₀) / 4 ≤ norm2Pi q) :=
          Finset.mem_filter.mpr ⟨mem_intFreqDisk2Pi_of_norm2Pi_le hK hk_leK, hkR⟩
        simp only [hmem_ann, ↓reduceIte]
        let cands : Finset (ℤ × ℤ) :=
          {(n₀.1 - k.1, n₀.2 - k.2), (k.1 - n₀.1, k.2 - n₀.2), (n₀.1 + k.1, n₀.2 + k.2), (-n₀.1 - k.1, -n₀.2 - k.2)}
        have hcard4 : cands.card ≤ 4 := by
          dsimp only [cands]
          calc _ ≤ ({(k.1 - n₀.1, k.2 - n₀.2), (n₀.1 + k.1, n₀.2 + k.2), (-n₀.1 - k.1, -n₀.2 - k.2)} : Finset (ℤ × ℤ)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({(n₀.1 + k.1, n₀.2 + k.2), (-n₀.1 - k.1, -n₀.2 - k.2)} : Finset (ℤ × ℤ)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ 2 + 1 + 1 := by gcongr; exact Finset.card_le_two
            _ = 4 := by norm_num
        have hsub_c : (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm k / 2 < freq2PiNorm l ∧ freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l) ⊆ cands := by
          intro l hl
          rcases (Finset.mem_filter.mp hl).2.2.2 with h | h | h | h
          · have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
            have : l = (n₀.1 - k.1, n₀.2 - k.2) := Prod.ext (by omega) (by omega); simp [cands, this]
          · have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
            have : l = (k.1 - n₀.1, k.2 - n₀.2) := Prod.ext (by omega) (by omega); simp [cands, this]
          · have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
            have : l = (n₀.1 + k.1, n₀.2 + k.2) := Prod.ext (by omega) (by omega); simp [cands, this]
          · have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; dsimp only at e1 e2
            have : l = (-n₀.1 - k.1, -n₀.2 - k.2) := Prod.ext (by omega) (by omega); simp [cands, this]
        rw [← Finset.sum_filter]
        calc ∑ l ∈ (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm k / 2 < freq2PiNorm l ∧ freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l),
              (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹
            ≤ ∑ _l ∈ (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm k / 2 < freq2PiNorm l ∧ freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l),
                2 * (norm2Pi k)⁻¹ ^ 4 := by
              refine Finset.sum_le_sum fun l hl => ?_
              rcases (Finset.mem_filter.mp hl).2 with ⟨hgt, _, _⟩
              rw [freq2PiNorm_eq_norm2Pi, freq2PiNorm_eq_norm2Pi] at hgt ⊢
              have hinv : (norm2Pi k ^ 3 * norm2Pi l)⁻¹ ≤ (norm2Pi k ^ 3 * (norm2Pi k / 2))⁻¹ :=
                inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hgt.le (by positivity))
              refine hinv.trans_eq ?_; field_simp [hk_pos.ne']
          _ = (((halfAnnulusInt M_cut K_cut).filter _).card : ℝ) * (2 * (norm2Pi k)⁻¹ ^ 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 4 * (2 * (norm2Pi k)⁻¹ ^ 4) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub_c).trans hcard4) (by positivity)
          _ = 8 * (norm2Pi k)⁻¹ ^ 4 := by ring
      · have hzero : ∀ l ∈ halfAnnulusInt M_cut K_cut,
            (if freq2PiNorm k / 2 < freq2PiNorm l ∧ freq2PiNorm l ≤ freq2PiNorm k ∧ rel k l then
              (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) = 0 := fun l hl => by
          refine ite_eq_right_iff.mpr fun h => ?_
          rcases h with ⟨_, hql, hrel⟩
          rw [freq2PiNorm_eq_norm2Pi, freq2PiNorm_eq_norm2Pi] at hql
          exact absurd (htri_rel hk hl hql hrel).1 hkR
        rw [Finset.sum_eq_zero hzero]; split_ifs <;> positivity
    refine (Finset.sum_le_sum hk_bd).trans ?_
    rw [← Finset.sum_filter]
    have hsub : (halfAnnulusInt M_cut K_cut).filter (fun k => k ∈ (intFreqDisk2Pi K_cut).filter (fun q => (M_cut + norm2Pi n₀) / 4 ≤ norm2Pi q)) ⊆
        (intFreqDisk2Pi K_cut).filter (fun q => (M_cut + norm2Pi n₀) / 4 ≤ norm2Pi q) := fun k hk => (Finset.mem_filter.mp hk).2
    calc ∑ k ∈ (halfAnnulusInt M_cut K_cut).filter _, 8 * (norm2Pi k)⁻¹ ^ 4
        ≤ ∑ k ∈ (intFreqDisk2Pi K_cut).filter (fun q => (M_cut + norm2Pi n₀) / 4 ≤ norm2Pi q), 8 * (norm2Pi k)⁻¹ ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by unfold norm2Pi; positivity
      _ = 8 * ∑ k ∈ (intFreqDisk2Pi K_cut).filter (fun q => (M_cut + norm2Pi n₀) / 4 ≤ norm2Pi q), (norm2Pi k)⁻¹ ^ 4 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * (100 / ((M_cut + norm2Pi n₀) / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left (annulus_inv_fourth_sum_le hR₀_ge hK) (by norm_num)
      _ = 12800 / (M_cut + norm2Pi n₀) ^ 2 := by field_simp [hMn_pos.ne']; ring
  linarith [hcase1, hcase2, show (768 : ℝ) / (M_cut + norm2Pi n₀) ^ 2 + 12800 / (M_cut + norm2Pi n₀) ^ 2 ≤
    20000 / (M_cut + norm2Pi n₀) ^ 2 by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)]

/-- Direct `∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ ≤ 3 * K_cut`! -/
public lemma halfAnnulus_inv_sum_le {M_cut K_cut : ℝ} (hM : 0 < M_cut) (hK : 0 ≤ K_cut) :
    ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ ≤ 3 * K_cut := by
  have hsub : halfAnnulusInt M_cut K_cut ⊆ (intFreqDisk2Pi K_cut).erase (0, 0) := by
    intro k hk
    have hne := (mem_halfAnnulusInt_ge_M hM.le hk).2
    have hle : norm2Pi k ≤ K_cut := by rw [← freq2PiNorm_eq_norm2Pi]; exact mem_halfAnnulusInt_le_K hK hk
    exact Finset.mem_erase.mpr ⟨hne, mem_intFreqDisk2Pi_of_norm2Pi_le hK hle⟩
  simp_rw [freq2PiNorm_eq_norm2Pi]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by unfold norm2Pi; positivity).trans
    (disk_inv_norm_sum_le_29 hK)

/-- Ordered double-sum bounds (`v1.tex:673`):
1. `∑_{k, l : q ≤ p} (p³)⁻¹ ≤ 30 * K_cut`,
2. `∑_{k, l : q ≤ p} (p³ q)⁻¹ ≤ 3 * annulus2PiT M_cut K_cut`! -/
public lemma halfAnnulus_ordered_pair_sums_le {M_cut K_cut : ℝ} (hM : 2 * Real.pi ≤ M_cut) (hK : 0 ≤ K_cut) :
    (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
      (if freq2PiNorm l ≤ freq2PiNorm k then (freq2PiNorm k ^ 3)⁻¹ else 0)) ≤ 30 * K_cut ∧
    (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ l ∈ halfAnnulusInt M_cut K_cut,
      (if freq2PiNorm l ≤ freq2PiNorm k then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0)) ≤
      2 * annulus2PiT M_cut K_cut := by
  have hM_pos : 0 < M_cut := by linarith [Real.pi_pos]
  have hT_half : (∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ ^ 2) = annulus2PiT M_cut K_cut / 2 := by
    have hsq : ∀ k : ℤ × ℤ, (freq2PiNorm k)⁻¹ ^ 2 = (freq2PiNormSq k)⁻¹ := fun k => by
      unfold freq2PiNorm; rw [inv_pow, Real.sq_sqrt (by unfold freq2PiNormSq freqNormSq; positivity)]
    have heven : ∀ k : ℤ × ℤ, (freq2PiNormSq (-k.1, -k.2))⁻¹ = (freq2PiNormSq k)⁻¹ := fun k => by
      unfold freq2PiNormSq freqNormSq; push_cast; rw [neg_sq, neg_sq]
    have hsum := sum_annulusInt_eq_two_mul_half (M := M_cut) (K := K_cut) (fun k => (freq2PiNormSq k)⁻¹) heven
    simp_rw [hsq]; unfold annulus2PiT; linarith
  constructor
  · have hk_bd : ∀ k ∈ halfAnnulusInt M_cut K_cut,
        (∑ l ∈ halfAnnulusInt M_cut K_cut, if freq2PiNorm l ≤ freq2PiNorm k then (freq2PiNorm k ^ 3)⁻¹ else 0) ≤
        10 * (freq2PiNorm k)⁻¹ := by
      intro k hk
      have hp_ge : 2 * Real.pi ≤ freq2PiNorm k := le_trans hM (mem_halfAnnulusInt_ge_M hM_pos.le hk).1
      have hp_pos : 0 < freq2PiNorm k := by linarith [Real.pi_pos]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm l ≤ freq2PiNorm k) ⊆
          halfAnnulusInt M_cut (freq2PiNorm k) := by
        intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlA, hle⟩
        have hne := (mem_halfAnnulusInt_ge_M hM_pos.le hlA).2
        have hhalf := (Finset.mem_filter.mp hlA).2
        have hbox : l ∈ Finset.Icc (-(Nat.ceil (freq2PiNorm k / (2 * Real.pi)) : ℤ))
            (Nat.ceil (freq2PiNorm k / (2 * Real.pi)) : ℤ) ×ˢ
          Finset.Icc (-(Nat.ceil (freq2PiNorm k / (2 * Real.pi)) : ℤ))
            (Nat.ceil (freq2PiNorm k / (2 * Real.pi)) : ℤ) := by
          rw [freq2PiNorm_eq_norm2Pi] at hle; unfold norm2Pi at hle
          have hrt : Real.sqrt ((l.1 : ℝ) ^ 2 + (l.2 : ℝ) ^ 2) ≤ freq2PiNorm k / (2 * Real.pi) :=
            (le_div_iff₀' (by positivity)).mpr hle
          have h1 : |(l.1 : ℝ)| ≤ freq2PiNorm k / (2 * Real.pi) :=
            le_trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (l.2 : ℝ)])) hrt
          have h2 : |(l.2 : ℝ)| ≤ freq2PiNorm k / (2 * Real.pi) :=
            le_trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (l.1 : ℝ)])) hrt
          have hc1 : |(l.1 : ℝ)| ≤ (Nat.ceil (freq2PiNorm k / (2 * Real.pi)) : ℝ) := h1.trans (Nat.le_ceil _)
          have hc2 : |(l.2 : ℝ)| ≤ (Nat.ceil (freq2PiNorm k / (2 * Real.pi)) : ℝ) := h2.trans (Nat.le_ceil _)
          rw [abs_le] at hc1 hc2
          refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
          · exact_mod_cast hc1.1
          · exact_mod_cast hc1.2
          · exact_mod_cast hc2.1
          · exact_mod_cast hc2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbox, hne,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hlA).1).2.2.1, ?_⟩, hhalf⟩
        · rw [freq2PiNorm_eq_norm2Pi] at hle; unfold norm2Pi at hle
          have hrt : Real.sqrt ((l.1 : ℝ) ^ 2 + (l.2 : ℝ) ^ 2) ≤ freq2PiNorm k / (2 * Real.pi) :=
            (le_div_iff₀' (by positivity)).mpr hle
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
          rw [Real.sq_sqrt (by positivity)] at hsq; exact hsq
      have hcard : (((halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm l ≤ freq2PiNorm k)).card : ℝ) ≤
          (freq2PiNorm k / Real.pi + 3) ^ 2 := by
        have h1 : (((halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm l ≤ freq2PiNorm k)).card : ℝ) ≤
            ((halfAnnulusInt M_cut (freq2PiNorm k)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        have h2 : ((halfAnnulusInt M_cut (freq2PiNorm k)).card : ℝ) ≤
            ((2 * Nat.ceil (freq2PiNorm k / (2 * Real.pi)) + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast halfAnnulusInt_card_le M_cut (freq2PiNorm k)
        have hceil : (Nat.ceil (freq2PiNorm k / (2 * Real.pi)) : ℝ) ≤ freq2PiNorm k / (2 * Real.pi) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have h3 : ((2 * Nat.ceil (freq2PiNorm k / (2 * Real.pi)) + 1 : ℕ) : ℝ) ≤ freq2PiNorm k / Real.pi + 3 := by
          push_cast; have : 2 * (freq2PiNorm k / (2 * Real.pi)) = freq2PiNorm k / Real.pi := by ring
          linarith
        exact (h1.trans h2).trans (pow_le_pow_left₀ (by positivity) h3 2)
      have hsq_le : (freq2PiNorm k / Real.pi + 3) ^ 2 ≤ 10 * freq2PiNorm k ^ 2 := by
        have h1 : freq2PiNorm k / Real.pi + 3 ≤ 3 * freq2PiNorm k := by
          have hpi : 3 < Real.pi := Real.pi_gt_three
          have hdiv : freq2PiNorm k / Real.pi ≤ freq2PiNorm k := (div_le_iff₀ Real.pi_pos).mpr (by nlinarith)
          have hp2 : 2 * Real.pi ≤ freq2PiNorm k := by
            have := (mem_halfAnnulusInt_ge_M (by positivity : (0 : ℝ) ≤ M_cut) hk).1
            linarith
          linarith
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        nlinarith [sq_nonneg (freq2PiNorm k)]
      calc (((halfAnnulusInt M_cut K_cut).filter _).card : ℝ) * (freq2PiNorm k ^ 3)⁻¹
          ≤ (10 * freq2PiNorm k ^ 2) * (freq2PiNorm k ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_right (hcard.trans hsq_le) (by positivity)
        _ = 10 * (freq2PiNorm k)⁻¹ := by field_simp [hp_pos.ne']
    calc _ ≤ ∑ k ∈ halfAnnulusInt M_cut K_cut, 10 * (freq2PiNorm k)⁻¹ := Finset.sum_le_sum hk_bd
      _ = 10 * ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNorm k)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 10 * (3 * K_cut) := mul_le_mul_of_nonneg_left (halfAnnulus_inv_sum_le hM_pos hK) (by norm_num)
      _ = 30 * K_cut := by ring
  · have hk_bd : ∀ k ∈ halfAnnulusInt M_cut K_cut,
        (∑ l ∈ halfAnnulusInt M_cut K_cut, if freq2PiNorm l ≤ freq2PiNorm k then (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹ else 0) ≤
        3 * (freq2PiNorm k)⁻¹ ^ 2 := by
      intro k hk
      have hp_pos : 0 < freq2PiNorm k := lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le hk).1
      rw [← Finset.sum_filter]
      have hpull : (∑ l ∈ (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm l ≤ freq2PiNorm k),
          (freq2PiNorm k ^ 3 * freq2PiNorm l)⁻¹) =
          (freq2PiNorm k ^ 3)⁻¹ * ∑ l ∈ (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm l ≤ freq2PiNorm k),
            (freq2PiNorm l)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => mul_inv _ _
      rw [hpull]
      have hsub : (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm l ≤ freq2PiNorm k) ⊆
          (intFreqDisk2Pi (freq2PiNorm k)).erase (0, 0) := by
        intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlA, hle⟩
        have hne := (mem_halfAnnulusInt_ge_M hM_pos.le hlA).2
        rw [freq2PiNorm_eq_norm2Pi] at hle
        exact Finset.mem_erase.mpr ⟨hne, mem_intFreqDisk2Pi_of_norm2Pi_le hp_pos.le hle⟩
      have hl_sum : (∑ l ∈ (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm l ≤ freq2PiNorm k), (freq2PiNorm l)⁻¹) ≤
          3 * freq2PiNorm k := by
        have hrew : (∑ l ∈ (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm l ≤ freq2PiNorm k), (freq2PiNorm l)⁻¹) =
            ∑ l ∈ (halfAnnulusInt M_cut K_cut).filter (fun l => freq2PiNorm l ≤ freq2PiNorm k), (norm2Pi l)⁻¹ :=
          Finset.sum_congr rfl fun l _ => by rw [freq2PiNorm_eq_norm2Pi]
        rw [hrew]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => by unfold norm2Pi; positivity).trans
          (disk_inv_norm_sum_le_29 hp_pos.le)
      calc (freq2PiNorm k ^ 3)⁻¹ * _ ≤ (freq2PiNorm k ^ 3)⁻¹ * (3 * freq2PiNorm k) :=
            mul_le_mul_of_nonneg_left hl_sum (by positivity)
        _ = 3 * (freq2PiNorm k)⁻¹ ^ 2 := by field_simp [hp_pos.ne']
    calc _ ≤ ∑ k ∈ halfAnnulusInt M_cut K_cut, 3 * (freq2PiNorm k)⁻¹ ^ 2 := Finset.sum_le_sum hk_bd
      _ = 3 * (annulus2PiT M_cut K_cut / 2) := by rw [← Finset.mul_sum, hT_half]
      _ ≤ 2 * annulus2PiT M_cut K_cut := by
          have hT_nn : 0 ≤ annulus2PiT M_cut K_cut :=
            Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
          linarith

/-! ### 3. Crude `L²` Bound for `O(m⁴/S²)` Remainder Currents (`v1.tex:734`) -/

/-- Uniform crude `L²(jointCellMeasure M C)` bound on ANY `jointCurrentOfField` whose staggered
edge field `(F₁, F₂)` and cell-anchor `F_anc` have Frobenius / Euclidean norm `≤ A`:
`∫ p, (jointCurrentOfField M C h T F₁ F₂ F_anc p)² ≤
  ((8 * β * ((R * L : ℕ) : ℝ) * √(M.repDim : ℝ))² + (h + 1 + β + 8 * R² * β² * M.repDim)) * A²`!
(Uses ONLY `pinnedCellHessian_lower_bound` — ZERO external inputs!) -/
public theorem crude_jointCurrent_L2_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (hF₁ : ∀ p, Real.sqrt (frobNormSq (F₁ p)) ≤ A)
    (hF₂ : ∀ p, Real.sqrt (frobNormSq (F₂ p)) ≤ A)
    (hF_anc : ∀ c, ∑ j : Fin 2 × Fin M.dim, (F_anc c j) ^ 2 ≤ A ^ 2) :
    ∫ p, (jointCurrentOfField M C h T F₁ F₂ F_anc p) ^ 2 ∂(jointCellMeasure M C) ≤
      ((8 * β * ((R * L : ℕ) : ℝ) * Real.sqrt (M.repDim : ℝ)) ^ 2 +
        (h + 1 + β + 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ))) * A ^ 2 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [integral_jointCurrentOfField_sq_eq M hM hβ hh hR hL C T hskew horth hexp hsup F₁ F₂ F_anc]
  -- Pointwise bound on `|ringFieldCurrent M C F₁ F₂ ω_ring| ≤ 8 * β * (R * L) * √d * A`
  have htr_bd : ∀ (g₁ g₂ : M.G) (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      |((M.ρ g₁)ᴴ * X * M.ρ g₂).trace.re| ≤ Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq X) := by
    intro g₁ g₂ X
    have hre : ((M.ρ g₁)ᴴ * X * M.ρ g₂).trace.re = frobInner (M.ρ g₁) (X * M.ρ g₂) := by
      unfold frobInner; rw [Matrix.mul_assoc]
    rw [hre]
    have hcs : |frobInner (M.ρ g₁) (X * M.ρ g₂)| ≤
        Real.sqrt (frobNormSq (M.ρ g₁)) * Real.sqrt (frobNormSq (X * M.ρ g₂)) := by
      have hre' : ∀ P Q : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          frobInner P Q = ∑ i, ∑ j, ((P i j).re * (Q i j).re + (P i j).im * (Q i j).im) := fun P Q => by
        unfold frobInner; rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [Complex.mul_re]
      have hsq' : ∀ P : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          frobNormSq P = ∑ i, ∑ j, ((P i j).re ^ 2 + (P i j).im ^ 2) := fun P => by
        unfold frobNormSq; rw [hre']; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hre', hsq', hsq']
      let f : (Fin M.repDim × Fin M.repDim) × Bool → ℝ := fun p => if p.2 then (M.ρ g₁ p.1.1 p.1.2).im else (M.ρ g₁ p.1.1 p.1.2).re
      let g : (Fin M.repDim × Fin M.repDim) × Bool → ℝ := fun p => if p.2 then ((X * M.ρ g₂) p.1.1 p.1.2).im else ((X * M.ρ g₂) p.1.1 p.1.2).re
      have h1 : (∑ i, ∑ j, ((M.ρ g₁ i j).re * ((X * M.ρ g₂) i j).re + (M.ρ g₁ i j).im * ((X * M.ρ g₂) i j).im)) = ∑ p, f p * g p := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]; simp [f, g]; ring
      have h2 : (∑ i, ∑ j, ((M.ρ g₁ i j).re ^ 2 + (M.ρ g₁ i j).im ^ 2)) = ∑ p, f p ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]; simp [f]; ring
      have h3 : (∑ i, ∑ j, (((X * M.ρ g₂) i j).re ^ 2 + ((X * M.ρ g₂) i j).im ^ 2)) = ∑ p, g p ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]; simp [g]; ring
      rw [h1, h2, h3, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
    have hU1 : frobNormSq (M.ρ g₁) = (M.repDim : ℝ) := by
      unfold frobNormSq frobInner; rw [M.ρ_unitary g₁, Matrix.trace_one, Fintype.card_fin]; simp
    have hU2 : frobNormSq (X * M.ρ g₂) = frobNormSq X := by
      have hU2_r : M.ρ g₂ * (M.ρ g₂)ᴴ = 1 := by
        have hmem : M.ρ g₂ ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ := Matrix.mem_unitaryGroup_iff'.mpr (M.ρ_unitary g₂)
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_mul]
      have hcyc : ((M.ρ g₂)ᴴ * Xᴴ * (X * M.ρ g₂)).trace = (Xᴴ * X).trace := by
        calc ((M.ρ g₂)ᴴ * Xᴴ * (X * M.ρ g₂)).trace
            = ((X * M.ρ g₂) * ((M.ρ g₂)ᴴ * Xᴴ)).trace := Matrix.trace_mul_comm _ _
          _ = (X * (M.ρ g₂ * (M.ρ g₂)ᴴ) * Xᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (X * Xᴴ).trace := by rw [hU2_r, Matrix.mul_one]
          _ = (Xᴴ * X).trace := Matrix.trace_mul_comm _ _
      rw [hcyc]
    rw [hU1, hU2] at hcs; exact hcs
  have hcur_pt : ∀ (ω_ring : {x // x ∈ ringSites R L} → M.G),
      |ringFieldCurrent M C F₁ F₂ ω_ring| ≤ 8 * β * ((R * L : ℕ) : ℝ) * Real.sqrt (M.repDim : ℝ) * A := by
    intro ω_ring
    have hsub_pt : ∀ c (η : {q // q ∈ cellInterior R} → M.G),
        |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω_ring c).extendConfig η)| ≤
        8 * β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A := by
      intro c η
      unfold pinnedCellCurrentOfField
      rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hR_pos]
      have hH_card : ((cellHorizEdges R).card : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by
        unfold cellHorizEdges; rw [Finset.card_product, Int.card_Ico, Int.card_Icc]
        have h1 : ((R : ℤ) - 0).toNat = R := by omega
        have h2 : ((R : ℤ) + 1 - 0).toNat = R + 1 := by omega
        rw [h1, h2]; push_cast; nlinarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
      have hV_card : ((cellVertEdges R).card : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by
        unfold cellVertEdges; rw [Finset.card_product, Int.card_Icc, Int.card_Ico]
        have h1 : ((R : ℤ) + 1 - 0).toNat = R + 1 := by omega
        have h2 : ((R : ℤ) - 0).toNat = R := by omega
        rw [h1, h2]; push_cast; nlinarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
      have hH_le : |∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
            ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * F₁ (subcellShiftSite R c p) *
              M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1 + 1, p.2))).trace.re| ≤
          2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * A) := by
        calc _ ≤ ∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p * _| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ cellHorizEdges R, (β * Real.sqrt (M.repDim : ℝ) * A) := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [abs_mul, abs_mul]
              have hw : |horizEdgeWeight R p| ≤ 1 := by unfold horizEdgeWeight; split_ifs <;> norm_num
              have hc : |(restrictSubcell C ω_ring c).horizCoupling p| ≤ β := (restrictSubcell C ω_ring c).horiz_bound p
              have ht := (htr_bd ((restrictSubcell C ω_ring c).extendConfig η p)
                ((restrictSubcell C ω_ring c).extendConfig η (p.1 + 1, p.2)) (F₁ (subcellShiftSite R c p))).trans
                (mul_le_mul_of_nonneg_left (hF₁ _) (Real.sqrt_nonneg _))
              calc |horizEdgeWeight R p| * |(restrictSubcell C ω_ring c).horizCoupling p| * |_|
                  ≤ 1 * β * (Real.sqrt (M.repDim : ℝ) * A) :=
                    mul_le_mul (mul_le_mul hw hc (abs_nonneg _) zero_le_one) ht (abs_nonneg _) (by positivity)
                _ = β * Real.sqrt (M.repDim : ℝ) * A := by ring
          _ = ((cellHorizEdges R).card : ℝ) * (β * Real.sqrt (M.repDim : ℝ) * A) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * A) := mul_le_mul_of_nonneg_right hH_card (by positivity)
      have hV_le : |∑ p ∈ cellVertEdges R, vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
            ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * F₂ (subcellShiftSite R c p) *
              M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1, p.2 + 1))).trace.re| ≤
          2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * A) := by
        calc _ ≤ ∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p * _| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ cellVertEdges R, (β * Real.sqrt (M.repDim : ℝ) * A) := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [abs_mul, abs_mul]
              have hw : |vertEdgeWeight R p| ≤ 1 := by unfold vertEdgeWeight; split_ifs <;> norm_num
              have hc : |(restrictSubcell C ω_ring c).vertCoupling p| ≤ β := (restrictSubcell C ω_ring c).vert_bound p
              have ht := (htr_bd ((restrictSubcell C ω_ring c).extendConfig η p)
                ((restrictSubcell C ω_ring c).extendConfig η (p.1, p.2 + 1)) (F₂ (subcellShiftSite R c p))).trans
                (mul_le_mul_of_nonneg_left (hF₂ _) (Real.sqrt_nonneg _))
              calc |vertEdgeWeight R p| * |(restrictSubcell C ω_ring c).vertCoupling p| * |_|
                  ≤ 1 * β * (Real.sqrt (M.repDim : ℝ) * A) :=
                    mul_le_mul (mul_le_mul hw hc (abs_nonneg _) zero_le_one) ht (abs_nonneg _) (by positivity)
                _ = β * Real.sqrt (M.repDim : ℝ) * A := by ring
          _ = ((cellVertEdges R).card : ℝ) * (β * Real.sqrt (M.repDim : ℝ) * A) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * A) := mul_le_mul_of_nonneg_right hV_card (by positivity)
      calc (1 / (R : ℝ)) * |_ + _|
          ≤ (1 / (R : ℝ)) * (2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * A) +
              2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * A)) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hH_le hV_le)) (by positivity)
        _ = 4 * β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A := by field_simp [hR_pos.ne']; ring
        _ ≤ 8 * β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A := by
            have : 0 ≤ β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A := by positivity
            linarith
    unfold ringFieldCurrent
    rw [abs_mul, abs_inv, abs_of_pos hL_pos]
    have hE_le : ∀ c : Fin L × Fin L,
        |pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)))| ≤
        8 * β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A := fun c => by
      unfold pinnedCellExpect
      have hZpos : 0 < pinnedCellZ M (restrictSubcell C ω_ring c) := pinnedCellZ_pos M _
      rw [abs_mul, abs_inv, abs_of_pos hZpos]
      have hB_cont : Continuous (pinnedCellBoltzmann M (restrictSubcell C ω_ring c)) := by
        refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => restrictSubcell C ω_ring c) id
          (fun _ => continuous_const) (fun _ => continuous_const) ?_
        intro p; unfold PinnedCellData.extendConfig; by_cases hp : p ∈ cellInterior R
        · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {q // q ∈ cellInterior R})
        · simp only [hp, ↓reduceDIte]; exact continuous_const
      have hB_int : Integrable (pinnedCellBoltzmann M (restrictSubcell C ω_ring c))
          (M.productHaar {q // q ∈ cellInterior R}) :=
        hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hX_cont : Continuous (fun η => |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω_ring c).extendConfig η)|) := by
        have htr_c : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
          have ht : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
            unfold Matrix.trace Matrix.diag
            exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
          exact Complex.continuous_re.comp ht
        have hct_c : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
          continuous_pi fun i => continuous_pi fun j =>
            continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
        have hext : ∀ p, Continuous (fun η : {q // q ∈ cellInterior R} → M.G =>
            (restrictSubcell C ω_ring c).extendConfig η p) := fun p => by
          unfold PinnedCellData.extendConfig; by_cases hp : p ∈ cellInterior R
          · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {q // q ∈ cellInterior R})
          · simp only [hp, ↓reduceDIte]; exact continuous_const
        unfold pinnedCellCurrentOfField
        refine (Continuous.mul continuous_const (Continuous.add ?_ ?_)).abs
        · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
          exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (hext p))).matrix_mul continuous_const).matrix_mul
            (M.ρ_continuous.comp (hext (p.1 + 1, p.2))))
        · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
          exact htr_c.comp (((hct_c.comp (M.ρ_continuous.comp (hext p))).matrix_mul continuous_const).matrix_mul
            (M.ρ_continuous.comp (hext (p.1, p.2 + 1))))
      have hI : Integrable (fun η => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
          |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
            ((restrictSubcell C ω_ring c).extendConfig η)|) (M.productHaar {q // q ∈ cellInterior R}) :=
        (hB_cont.mul hX_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmono : |∫ η, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
            pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
              ((restrictSubcell C ω_ring c).extendConfig η) ∂(M.productHaar {q // q ∈ cellInterior R})| ≤
          (8 * β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A) * pinnedCellZ M (restrictSubcell C ω_ring c) := by
        calc _ ≤ ∫ η, |pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
                pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
                  (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
                  ((restrictSubcell C ω_ring c).extendConfig η)| ∂(M.productHaar {q // q ∈ cellInterior R}) :=
              abs_integral_le_integral_abs
          _ = ∫ η, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
                |pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
                  (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
                  ((restrictSubcell C ω_ring c).extendConfig η)| ∂(M.productHaar {q // q ∈ cellInterior R}) :=
              integral_congr_ae (Filter.Eventually.of_forall fun η => by
                dsimp only; rw [abs_mul, abs_of_pos (by unfold pinnedCellBoltzmann; exact Real.exp_pos _)])
          _ ≤ ∫ η, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η *
                (8 * β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A) ∂(M.productHaar {q // q ∈ cellInterior R}) :=
              integral_mono hI (hB_int.mul_const _) fun η =>
                mul_le_mul_of_nonneg_left (hsub_pt c η) (by unfold pinnedCellBoltzmann; exact (Real.exp_pos _).le)
          _ = _ := by rw [integral_mul_const, mul_comm]; rfl
      calc (pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ * |_|
          ≤ (pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ *
              ((8 * β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A) * pinnedCellZ M (restrictSubcell C ω_ring c)) :=
            mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hZpos.le)
        _ = 8 * β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A := by field_simp [hZpos.ne']
    calc (L : ℝ)⁻¹ * |∑ c : Fin L × Fin L, _|
        ≤ (L : ℝ)⁻¹ * ∑ _c : Fin L × Fin L, (8 * β * (R : ℝ) * Real.sqrt (M.repDim : ℝ) * A) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => hE_le c)) (by positivity)
      _ = 8 * β * ((R * L : ℕ) : ℝ) * Real.sqrt (M.repDim : ℝ) * A := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [hL_pos.ne']
  -- Pointwise bound on the integrand of `ringExpect M C`!
  have hpt : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
      (ringFieldCurrent M C F₁ F₂ ω_ring) ^ 2 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ((h + 1) * (∑ i : Fin 2 × Fin M.dim, (F_anc c i) ^ 2) -
            pinnedCellHessian M (restrictSubcell C ω_ring c)
              (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2) ≤
      ((8 * β * ((R * L : ℕ) : ℝ) * Real.sqrt (M.repDim : ℝ)) ^ 2 +
        (h + 1 + β + 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ))) * A ^ 2 := by
    intro ω_ring
    have h1 : (ringFieldCurrent M C F₁ F₂ ω_ring) ^ 2 ≤
        (8 * β * ((R * L : ℕ) : ℝ) * Real.sqrt (M.repDim : ℝ)) ^ 2 * A ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hcur_pt ω_ring) 2
      rw [sq_abs, mul_pow] at hsq; exact hsq
    have h2 : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ((h + 1) * (∑ i : Fin 2 × Fin M.dim, (F_anc c i) ^ 2) -
            pinnedCellHessian M (restrictSubcell C ω_ring c)
              (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2) ≤
        (h + 1 + β + 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ)) * A ^ 2 := by
      have hcell : ∀ c : Fin L × Fin L,
          (h + 1) * (∑ i : Fin 2 × Fin M.dim, (F_anc c i) ^ 2) -
            pinnedCellHessian M (restrictSubcell C ω_ring c)
              (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2 ≤
          (h + 1 + β + 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ)) * A ^ 2 := fun c => by
        have hlie := linCombPair_isInLieAlg M T hskew horth hexp (F_anc c)
        have hlo := pinnedCellHessian_lower_bound M hβ.le hR (restrictSubcell C ω_ring c)
          _ _ hlie.1.1 hlie.2.1
        rw [linCombPair_frobNormSq T horth] at hlo
        have hsum_le := hF_anc c
        have hc_nn : 0 ≤ h + 1 + β + 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ) := by positivity
        nlinarith
      calc ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, _
          ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L,
              ((h + 1 + β + 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ)) * A ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell c) (by positivity)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [hL_pos.ne']
    linarith
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  rw [← integral_ringProbMeasure_eq_ringExpect M C]
  have hsm : RingSmooth M R L (fun ω_ring =>
      (ringFieldCurrent M C F₁ F₂ ω_ring) ^ 2 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ((h + 1) * (∑ i : Fin 2 × Fin M.dim, (F_anc c i) ^ 2) -
            pinnedCellHessian M (restrictSubcell C ω_ring c)
              (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2)) := by
    refine ringSmooth_add M R L ?_ ?_
    · have hsq : (fun ω_ring => (ringFieldCurrent M C F₁ F₂ ω_ring) ^ 2) =
          fun ω_ring => ringFieldCurrent M C F₁ F₂ ω_ring * ringFieldCurrent M C F₁ F₂ ω_ring := funext fun _ => sq _
      rw [hsq]; exact ringSmooth_mul M R L (ringSmooth_ringFieldCurrent M C F₁ F₂) (ringSmooth_ringFieldCurrent M C F₁ F₂)
    · refine ringSmooth_mul M R L (ringSmooth_const M R L _) (ringSmooth_sum M R L Finset.univ _ fun c _ => ?_)
      exact ringSmooth_sub M R L (ringSmooth_const M R L _) (ringSmooth_subcellHessian M C c _ _)
  have hI : Integrable (fun ω_ring =>
      (ringFieldCurrent M C F₁ F₂ ω_ring) ^ 2 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ((h + 1) * (∑ i : Fin 2 × Fin M.dim, (F_anc c i) ^ 2) -
            pinnedCellHessian M (restrictSubcell C ω_ring c)
              (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2)) (ringProbMeasure M C) :=
    (ringSmooth_continuous M R L hsm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ ω_ring, _ ∂(ringProbMeasure M C)
      ≤ ∫ _ω_ring, _ ∂(ringProbMeasure M C) := integral_mono hI (integrable_const _) hpt
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

end PCMMassGap
