-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeTests30B
public import PCMMassGap.Proofs.SectionThreeCoverMask30B
import Mathlib

/-!
# Section 3, bounds of the parts: bounds and measurability of the cover factor

`v1.tex` lines 1332-1334. After dropping the constraints of the cover, the sum over the families of labels is a
product over the labels, and the site-hit norm bounds its logarithm by `n²`.
-/

@[expose] public section

namespace PCMMassGap

namespace Bd

open scoped BigOperators Matrix
open MeasureTheory Classical Filter

variable {M : PCMGroupRep}

/-! ### 1. The labels of the cover -/

section Cov

variable {L : ℕ} {Cadm H A cap : ℝ} {F : CovFamily M}

/-- The bulk labels at one anchor are dominated by one summable family. Every load is at least `1`, so the
weight `exp(A)` is left over. -/
lemma cov_bulk_maj (hF : F.Reg L Cadm H A cap) (hA : 0 ≤ A) :
    ∃ g : (Finset LatticeSite × Finset LatticeBond) × ℕ → ℝ, (∀ l, 0 ≤ g l) ∧ Summable g ∧
      ∑' l, g l ≤ Real.exp (-A) * cap ∧ ∀ l (q : LatticeSite → M.G), |F.bulk l.1.1 l.1.2 l.2 q| ≤ g l := by
  obtain ⟨N, h1, h2, h3⟩ := hF.bulk_bound
  let g : (Finset LatticeSite × Finset LatticeBond) × ℕ → ℝ := fun l =>
    Real.exp (-A) * ((l.1.1.card : ℝ) * Real.exp (A * l.2) * N l)
  have hg0 : ∀ l, 0 ≤ g l := fun l => mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (h1 l))
  have h5 : ∀ S : Finset ((Finset LatticeSite × Finset LatticeBond) × ℕ), ∑ l ∈ S, g l ≤ Real.exp (-A) * cap :=
    fun S => by
      simp only [g]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h3 S) (Real.exp_pos _).le
  have h6 : Summable g := summable_of_sum_le hg0 h5
  refine ⟨g, hg0, h6, h6.tsum_le_of_sum_le h5, fun l q => ?_⟩
  by_cases h : F.bulk l.1.1 l.1.2 l.2 q = 0
  · rw [h, abs_zero]; exact hg0 l
  · obtain ⟨hs, h0, -⟩ := hF.bulk_shape l.1.1 l.1.2 l.2 fun h' => h (by rw [h']; rfl)
    have hc : (1 : ℝ) ≤ l.1.1.card := by exact_mod_cast Finset.card_pos.mpr ⟨_, h0⟩
    have hs' : (1 : ℝ) ≤ l.2 := by exact_mod_cast hs
    have he : (1 : ℝ) ≤ Real.exp (-A) * Real.exp (A * l.2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    refine (h2 l.1.1 l.1.2 l.2 q).trans ?_
    calc N l = 1 * 1 * N l := by ring
      _ ≤ (l.1.1.card : ℝ) * (Real.exp (-A) * Real.exp (A * l.2)) * N l :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc he zero_le_one (by linarith)) (h1 l)
      _ = g l := by simp only [g]; ring

/-- The same for the winding labels, with a bound for the sum over all of them. -/
lemma cov_wind_maj (hF : F.Reg L Cadm H A cap) (hA : 0 ≤ A) (n : ℕ) [NeZero n] (hn : LevelPeriod M L Cadm H n) :
    ∃ g : (Finset (TorusSite n) × Finset (TorusBond n)) × ℕ → ℝ, (∀ l, 0 ≤ g l) ∧ Summable g ∧
      ∑' l, g l ≤ (n : ℝ) ^ 2 * (Real.exp (-A) * cap) ∧
      ∀ S D s (V : TorusConfig M n), |F.wind n S D s V| ≤ g ((S, D), s) := by
  obtain ⟨N, h1, h2, h3⟩ := hF.wind_bound n hn
  have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  let g : (Finset (TorusSite n) × Finset (TorusBond n)) × ℕ → ℝ := fun l =>
    if l.1.1.Nonempty then Real.exp (-A) * (Real.exp (A * l.2) * N l) else 0
  have hg0 : ∀ l, 0 ≤ g l := fun l => by
    simp only [g]
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (h1 l))
    · exact le_rfl
  have h5 : ∀ Λ : Finset ((Finset (TorusSite n) × Finset (TorusBond n)) × ℕ),
      ∑ l ∈ Λ, g l ≤ (n : ℝ) ^ 2 * (Real.exp (-A) * cap) := fun Λ => by
    have h6 : ∀ l ∈ Λ, g l ≤ ∑ x : TorusSite n,
        if x ∈ l.1.1 then Real.exp (-A) * (Real.exp (A * l.2) * N l) else 0 := fun l _ => by
      have hpos : 0 ≤ Real.exp (-A) * (Real.exp (A * l.2) * N l) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (h1 l))
      simp only [g]
      split_ifs with h
      · obtain ⟨x, hx⟩ := h
        refine le_trans (le_of_eq (ite_eq_left hx).symm) (Finset.single_le_sum
          (f := fun x => if x ∈ l.1.1 then Real.exp (-A) * (Real.exp (A * l.2) * N l) else 0)
          (fun y _ => ?_) (Finset.mem_univ x))
        split_ifs; exacts [hpos, le_rfl]
      · exact Finset.sum_nonneg fun y _ => by split_ifs; exacts [hpos, le_rfl]
    refine (Finset.sum_le_sum h6).trans ?_
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _x : TorusSite n, Real.exp (-A) * cap := Finset.sum_le_sum fun x _ => by
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (h3 x Λ) (Real.exp_pos _).le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h6 : Summable g := summable_of_sum_le hg0 h5
  refine ⟨g, hg0, h6, h6.tsum_le_of_sum_le h5, fun S D s V => ?_⟩
  by_cases h : F.wind n S D s V = 0
  · rw [h, abs_zero]; exact hg0 _
  · obtain ⟨hs, -, hS, -⟩ := hF.wind_shape n hn S D s fun h' => h (by rw [h']; rfl)
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have he : (1 : ℝ) ≤ Real.exp (-A) * Real.exp (A * s) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    refine (h2 S D s V).trans ?_
    simp only [g]
    rw [ite_eq_left hS, ← mul_assoc]
    exact le_mul_of_one_le_left (h1 _) he

/-- The total size of the weights of the cover, summed over all supports and inventories. -/
lemma sum_torusWeight_le (hF : F.Reg L Cadm H A cap) (hA : 0 ≤ A) (R n : ℕ) [NeZero n]
    (hn : LevelPeriod M L Cadm H n) (V : TorusConfig M n) :
    ∑ γ : Finset (TorusSite n) × Finset (TorusBond n), |F.torusWeight R n V γ.1 γ.2| ≤
      2 * (Real.exp (-A) * cap) * (n : ℝ) ^ 2 := by
  obtain ⟨g, hg0, hg, hg1, hg2⟩ := cov_bulk_maj hF hA
  obtain ⟨k, hk0, hk, hk1, hk2⟩ := cov_wind_maj hF hA n hn
  have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  -- the label `l` placed at `o`
  let pl : TorusSite n → (Finset LatticeSite × Finset LatticeBond) × ℕ → Finset (TorusSite n) × Finset (TorusBond n) :=
    fun o l => (l.1.1.image (fun x => o + projTorus n x), l.1.2.image (fun e => (o + projTorus n e.1, e.2)))
  have hbs : ∀ (γ : Finset (TorusSite n) × Finset (TorusBond n)) o, Summable fun l => if pl o l = γ then g l else 0 :=
    fun γ o => Summable.of_nonneg_of_le (fun l => by split_ifs; exacts [hg0 l, le_rfl])
      (fun l => by split_ifs; exacts [le_rfl, hg0 l]) hg
  have hb : ∀ γ : Finset (TorusSite n) × Finset (TorusBond n), |F.torusWeight R n V γ.1 γ.2| ≤
      (∑ o : TorusSite n, ∑' l, if pl o l = γ then g l else 0) + ∑' s : ℕ, k (γ, s) := fun γ => by
    unfold CovFamily.torusWeight
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun o _ => ?_)) ?_)
    · rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded (hbs γ o).hasSum fun l => ?_
      split_ifs with h1 h2 h2
      · exact hg2 l _
      · exact (h2 (Prod.ext h1.2.1 h1.2.2)).elim
      · rw [norm_zero]; exact hg0 l
      · rw [norm_zero]
    · rw [← Real.norm_eq_abs]
      exact tsum_of_norm_bounded (hk.comp_injective (i := fun s : ℕ => (γ, s))
        fun s s' h => congrArg Prod.snd h).hasSum fun s => hk2 _ _ _ _
  refine (Finset.sum_le_sum fun γ _ => hb γ).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have e1 : ∑ o : TorusSite n, ∑ γ : Finset (TorusSite n) × Finset (TorusBond n),
      ∑' l, (if pl o l = γ then g l else 0) ≤ (n : ℝ) ^ 2 * (Real.exp (-A) * cap) := by
    calc _ = ∑ _o : TorusSite n, ∑' l, g l := Finset.sum_congr rfl fun o _ => by
          rw [← Summable.tsum_finsetSum fun γ _ => hbs γ o]
          exact tsum_congr fun l => by rw [Finset.sum_ite_eq]; simp
      _ = (n : ℝ) ^ 2 * ∑' l, g l := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ ≤ _ := mul_le_mul_of_nonneg_left hg1 (sq_nonneg _)
  have e2 : ∑ γ : Finset (TorusSite n) × Finset (TorusBond n), ∑' s : ℕ, k (γ, s) ≤
      (n : ℝ) ^ 2 * (Real.exp (-A) * cap) := by
    rw [← tsum_fintype (L := .unconditional _), ← hk.tsum_prod]
    exact hk1
  linarith

end Cov

/-! ### 2. The bound of the cover -/

/-- A mandatory sum is at most the exponential of the total size of its weights. -/
lemma mandatorySum_le_exp {Site Bond : Type*} [Fintype Site] [DecidableEq Site] [Fintype Bond] [DecidableEq Bond]
    (k : Finset Site → Finset Bond → ℝ) (Bad : Finset Bond) :
    |mandatorySum k Bad| ≤ Real.exp (∑ γ : Finset Site × Finset Bond, |k γ.1 γ.2|) := by
  unfold mandatorySum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ Γ : Finset (Finset Site × Finset Bond), ∏ γ ∈ Γ, |k γ.1 γ.2| := by
        refine (Finset.sum_le_sum fun Γ _ => le_of_eq (Finset.abs_prod _ _)).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
    _ = ∏ γ : Finset Site × Finset Bond, (|k γ.1 γ.2| + 1) := by
        rw [Finset.prod_add, Finset.powerset_univ]
        exact Finset.sum_congr rfl fun Γ _ => by simp
    _ ≤ _ := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun γ _ => Real.add_one_le_exp _

/-- The cover factor is at most `exp(n²)`. TeX: 1332-1334. -/
theorem coverPart_bound_aux (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (L : ℕ) (Cadm P : ℝ) {H : ℝ}
    (hH : 1 ≤ H) (S : ClassState M) (hS : InClass T L Cadm P H S)
    (n : ℕ) [NeZero n] (hn : LevelPeriod M L Cadm H n) (V : TorusConfig M n) :
    |S.coverPart P H n V| ≤ Real.exp ((n : ℝ) ^ 2) := by
  unfold ClassState.coverPart
  refine (mandatorySum_le_exp _ _).trans (Real.exp_le_exp.mpr ?_)
  refine (sum_torusWeight_le hS.cov_reg (by norm_num [classExponent]) _ n hn V).trans ?_
  have h1 : covCap P H ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (Real.rpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hH) _) _))
  have h2 : Real.exp (-classExponent) ≤ 1 / 2 := by
    have h3 : Real.exp (-classExponent) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num [classExponent])
    have h4 := Real.add_one_le_exp (1 : ℝ)
    refine h3.trans ?_
    rw [Real.exp_neg 1, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h5 : Real.exp (-classExponent) * covCap P H ≤ 1 / 2 * 1 :=
    mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
  nlinarith [sq_nonneg (n : ℝ)]

/-! ### 3. Measurability -/

lemma measurable_tsum_cov {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (hs : ∀ ω, Summable fun i => f i ω) : Measurable fun ω => ∑' i, f i ω := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι)) (f := fun s ω => ∑ i ∈ s, f i ω)
    (fun s => Finset.measurable_sum _ fun i _ => hf i) (tendsto_pi_nhds.mpr fun ω => ?_)
  have h := (hs ω).hasSum
  unfold HasSum at h
  simpa using h

lemma torusWeight_measurable {L : ℕ} {Cadm H A cap : ℝ} {F : CovFamily M} (hF : F.Reg L Cadm H A cap)
    (hA : 0 ≤ A) (R n : ℕ) [NeZero n] (hn : LevelPeriod M L Cadm H n) (S : Finset (TorusSite n))
    (D : Finset (TorusBond n)) : Measurable fun V : TorusConfig M n => F.torusWeight R n V S D := by
  obtain ⟨g, hg0, hg, -, hg2⟩ := cov_bulk_maj hF hA
  obtain ⟨k, -, hk, -, hk2⟩ := cov_wind_maj hF hA n hn
  unfold CovFamily.torusWeight
  refine (Finset.measurable_sum _ fun o _ => measurable_tsum_cov (fun l => ?_) fun V => ?_).add
    (measurable_tsum_cov (fun s => hF.wind_meas n hn S D s) fun V => ?_)
  · exact Measurable.ite (MeasurableSet.const _) ((hF.bulk_meas _ _ _).comp
      (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)) measurable_const
  · refine Summable.of_norm_bounded hg fun l => ?_
    split_ifs
    · exact hg2 l _
    · rw [norm_zero]; exact hg0 l
  · exact Summable.of_norm_bounded (hk.comp_injective (i := fun s : ℕ => ((S, D), s))
      fun s s' h => congrArg Prod.snd h) fun s => hk2 _ _ _ _

lemma measurableSet_badBonds_eq {n : ℕ} [NeZero n] (t : ℝ) (B : Finset (TorusBond n)) :
    MeasurableSet {V : TorusConfig M n | B = badBonds M n t V} := by
  have h1 : {V : TorusConfig M n | B = badBonds M n t V} =
      ⋂ e : TorusBond n, {V | e ∈ B ↔ t < torusBondChord M n V e} := by
    ext V
    simp only [Set.mem_iInter, Finset.ext_iff, badBonds, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hc : ∀ e : TorusBond n, Measurable fun V : TorusConfig M n => torusBondChord M n V e := fun e =>
    measurable_chordDist_cov M (measurable_pi_apply _) (measurable_pi_apply _)
  rw [h1]
  refine MeasurableSet.iInter fun e => ?_
  by_cases he : e ∈ B
  · simp only [he, true_iff]; exact measurableSet_lt measurable_const (hc e)
  · simp only [he, false_iff, not_lt]; exact measurableSet_le (hc e) measurable_const

/-- The cover factor is measurable. -/
theorem coverPart_measurable_aux (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (L : ℕ) (Cadm P H : ℝ)
    (S : ClassState M) (hS : InClass T L Cadm P H S) (n : ℕ) [NeZero n] (hn : LevelPeriod M L Cadm H n) :
    Measurable (S.coverPart P H n) := by
  have hA : (0 : ℝ) ≤ classExponent := by norm_num [classExponent]
  have hw : ∀ Γ : Finset (Finset (TorusSite n) × Finset (TorusBond n)), Measurable fun V : TorusConfig M n =>
      ∏ γ ∈ Γ, S.cov.torusWeight (levelRad H) n V γ.1 γ.2 := fun Γ =>
    Finset.measurable_prod _ fun γ _ => torusWeight_measurable hS.cov_reg hA _ n hn _ _
  have h1 : S.coverPart P H n = fun V => ∑ Γ : Finset (Finset (TorusSite n) × Finset (TorusBond n)),
      if Γ.biUnion Prod.snd = badBonds M n (terminalCutoff P H) V then
        (if (∀ γ ∈ Γ, γ.1.Nonempty ∧ γ.2.Nonempty) ∧
            (↑Γ : Set (Finset (TorusSite n) × Finset (TorusBond n))).PairwiseDisjoint Prod.fst ∧
            (↑Γ : Set (Finset (TorusSite n) × Finset (TorusBond n))).PairwiseDisjoint Prod.snd then
          ∏ γ ∈ Γ, S.cov.torusWeight (levelRad H) n V γ.1 γ.2 else 0) else 0 := by
    funext V
    unfold ClassState.coverPart mandatorySum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [h1]
  refine Finset.measurable_sum _ fun Γ _ => Measurable.ite (measurableSet_badBonds_eq _ _) ?_ measurable_const
  split_ifs
  · exact hw Γ
  · exact measurable_const

end Bd

end PCMMassGap
