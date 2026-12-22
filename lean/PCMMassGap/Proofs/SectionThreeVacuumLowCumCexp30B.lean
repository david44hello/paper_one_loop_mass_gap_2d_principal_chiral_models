-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitExpect30B
public import PCMMassGap.Proofs.SectionThreeOrbitLaplace30B
public import Mathlib.Probability.Independence.Integration
import Mathlib

/-!
# Section 3, the vacuum part: connected expectations of sums over anchors

* `vacl_cexp_card`: a connected expectation with equal factors in terms of the moments.
* `vacl_ratio`: the mean of `v` with weight `exp(-s W)` through order three in `s`.
* `vacl_cexp_sum`: multilinearity for finite sums over anchors.
* `vacl_cexp_far`: at most three factors reach at most three times the range.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Classical Filter

set_option linter.unusedSectionVars false

section Cexp

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### 1. Equal factors -/

/-- Moments of `v` with powers of `W`. -/
noncomputable def vacl_num (μ : Measure Ω) (v W : Ω → ℝ) (n : ℕ) : ℝ := ∫ ω, v ω * W ω ^ n ∂μ

/-- Moments of `W`. -/
noncomputable def vacl_den (μ : Measure Ω) (W : Ω → ℝ) (n : ℕ) : ℝ := ∫ ω, W ω ^ n ∂μ

lemma vacl_den_zero (W : Ω → ℝ) : vacl_den μ W 0 = 1 := by simp [vacl_den]

lemma vacl_cexp_card (v W : Ω → ℝ) (n : ℕ) :
    cexp μ (Fin.cons v fun _ : Fin n => W) = cardUrsell (vacl_num μ v W) (vacl_den μ W) n := by
  unfold cexp
  have h := ursell_of_card (τ := Fin n) (N := fun S : Finset (Fin n) =>
      ∫ ω, (Fin.cons v fun _ : Fin n => W : Fin (n + 1) → Ω → ℝ) 0 ω *
        ∏ t ∈ S, (Fin.cons v fun _ : Fin n => W : Fin (n + 1) → Ω → ℝ) t.succ ω ∂μ)
    (D := fun S : Finset (Fin n) => ∫ ω, ∏ t ∈ S, (Fin.cons v fun _ : Fin n => W : Fin (n + 1) → Ω → ℝ) t.succ ω ∂μ)
    (a := vacl_num μ v W) (b := vacl_den μ W) (vacl_den_zero W) (fun S => ?_) (fun S => ?_) Finset.univ
  · rw [h, Finset.card_univ, Fintype.card_fin]
  · simp [vacl_num]
  · simp [vacl_den]

/-- Expansion of a mean with an exponential weight. -/
lemma vacl_exp_expand {v W : Ω → ℝ} (hv : Measurable v) (hW : Measurable W) {B : ℝ} (hB : 0 ≤ B)
    (hvB : ∀ ω, |v ω| ≤ B) (hWB : ∀ ω, |W ω| ≤ B) (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    |∫ ω, v ω * Real.exp (-s * W ω) ∂μ - ∑ k ∈ Finset.range n, (-s) ^ k / k.factorial * vacl_num μ v W k| ≤
      B * (B ^ n * Real.exp B) * |s| ^ n := by
  have hsW : ∀ ω, |-s * W ω| ≤ |s| * B := fun ω => by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hWB ω) (abs_nonneg _)
  have hsB : |s| * B ≤ B := mul_le_of_le_one_left hB hs
  have hint : ∀ k : ℕ, Integrable (fun ω => v ω * W ω ^ k) μ := fun k =>
    Integrable.of_bound (hv.mul (hW.pow_const k)).aestronglyMeasurable (B * B ^ k) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul (hvB ω) (pow_le_pow_left₀ (abs_nonneg _) (hWB ω) k) (by positivity) hB)
  have hint' : Integrable (fun ω => v ω * Real.exp (-s * W ω)) μ :=
    Integrable.of_bound (hv.mul (hW.const_mul _).exp).aestronglyMeasurable (B * Real.exp B)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hvB ω) (Real.exp_le_exp.mpr ((le_abs_self _).trans ((hsW ω).trans hsB))) (Real.exp_pos _).le hB)
  have h1 : ∑ k ∈ Finset.range n, (-s) ^ k / k.factorial * vacl_num μ v W k =
      ∫ ω, ∑ k ∈ Finset.range n, (-s) ^ k / k.factorial * (v ω * W ω ^ k) ∂μ := by
    rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  rw [h1, ← integral_sub hint' (integrable_finsetSum _ fun k _ => (hint k).const_mul _)]
  have h2 := norm_integral_le_of_norm_le_const (μ := μ) (C := B * (B ^ n * Real.exp B) * |s| ^ n)
    (f := fun ω => v ω * Real.exp (-s * W ω) - ∑ k ∈ Finset.range n, (-s) ^ k / k.factorial * (v ω * W ω ^ k))
    (Eventually.of_forall fun ω => ?_)
  · simpa using h2
  · have h3 : v ω * Real.exp (-s * W ω) - ∑ k ∈ Finset.range n, (-s) ^ k / k.factorial * (v ω * W ω ^ k) =
        v ω * (Real.exp (-s * W ω) - ∑ k ∈ Finset.range n, (-s * W ω) ^ k / k.factorial) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
    rw [h3, Real.norm_eq_abs, abs_mul]
    have h4 := abs_exp_sub_sum_le (-s * W ω) n
    have h5 : |-s * W ω| ^ n * Real.exp |-s * W ω| ≤ (|s| * B) ^ n * Real.exp B :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hsW ω) n) (Real.exp_le_exp.mpr ((hsW ω).trans hsB))
        (Real.exp_pos _).le (by positivity)
    calc _ ≤ B * ((|s| * B) ^ n * Real.exp B) := mul_le_mul (hvB ω) (h4.trans h5) (abs_nonneg _) hB
      _ = _ := by rw [mul_pow]; ring

/-- **The tilted mean through order three.** -/
theorem vacl_ratio {v W : Ω → ℝ} (hv : Measurable v) (hW : Measurable W) (hvb : ∃ B : ℝ, ∀ ω, |v ω| ≤ B)
    (hWb : ∃ B : ℝ, ∀ ω, |W ω| ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ 1 →
      |(∫ ω, v ω * Real.exp (-s * W ω) ∂μ) / (∫ ω, Real.exp (-s * W ω) ∂μ) -
        ∑ n ∈ Finset.range 4, (-s) ^ n / n.factorial * cexp μ (Fin.cons v fun _ : Fin n => W)| ≤ C * |s| ^ 4 := by
  obtain ⟨B₁, hB₁⟩ := hvb
  obtain ⟨B₂, hB₂⟩ := hWb
  set B : ℝ := max 1 (max B₁ B₂) with hBdef
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := by linarith
  have hvB : ∀ ω, |v ω| ≤ B := fun ω => (hB₁ ω).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hWB : ∀ ω, |W ω| ≤ B := fun ω => (hB₂ ω).trans ((le_max_right _ _).trans (le_max_right _ _))
  set a := vacl_num μ v W with ha
  set b := vacl_den μ W with hb
  have hb0 : b 0 = 1 := vacl_den_zero W
  -- the rest of the quotient of the polynomials
  let Q : ℝ → ℝ := fun x => a 0 * (1 / 24 * b 4) +
      (a 1 - a 0 * b 1) * (1 / 6 * b 3 + (x / 24 * b 4)) +
      1 / 2 * (a 2 - a 0 * b 2 - 2 * (a 1 - a 0 * b 1) * b 1) *
        (1 / 2 * b 2 + (x / 6 * b 3) + (x ^ 2 / 24 * b 4)) +
      1 / 6 * (a 3 - a 0 * b 3 - 3 * (a 1 - a 0 * b 1) * b 2 -
          3 * (a 2 - a 0 * b 2 - 2 * (a 1 - a 0 * b 1) * b 1) * b 1) *
        (b 1 + (x / 2 * b 2) + (x ^ 2 / 6 * b 3) + (x ^ 3 / 24 * b 4))
  have hQ : ∀ x : ℝ, (∑ n ∈ Finset.range 4, x ^ n / n.factorial * a n) -
      (∑ n ∈ Finset.range 4, x ^ n / n.factorial * cardUrsell a b n) *
        (∑ n ∈ Finset.range 5, x ^ n / n.factorial * b n) = -(x ^ 4 * Q x) := fun x => by
    have h1 := quotient_identity 1 x a b hb0
    simp only [one_pow, one_mul] at h1
    rw [h1]; ring
  obtain ⟨Cq, hCq⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
    (f := Q) (by fun_prop : Continuous Q).continuousOn
  let P : ℝ → ℝ := fun x => ∑ n ∈ Finset.range 4, x ^ n / n.factorial * cardUrsell a b n
  obtain ⟨Cp, hCp⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
    (f := P) (by fun_prop : Continuous P).continuousOn
  set E := Real.exp B with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨E * (B * (B ^ 4 * E) + |Cp| * (B * (B ^ 5 * E)) + |Cq|), by positivity, fun s hs => ?_⟩
  have hsm : -s ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_neg]; exact hs
  have h1 := vacl_exp_expand (μ := μ) hv hW hB0 hvB hWB 4 hs
  have h2 := vacl_exp_expand (μ := μ) (v := fun _ => 1) measurable_const hW hB0 (fun _ => by simpa using hB1) hWB 5 hs
  have hnum1 : ∀ k, vacl_num μ (fun _ => 1) W k = b k := fun k => by simp [vacl_num, hb, vacl_den]
  simp only [one_mul, hnum1] at h2
  set N := ∫ ω, v ω * Real.exp (-s * W ω) ∂μ with hN
  set D := ∫ ω, Real.exp (-s * W ω) ∂μ with hD
  have hDlow : E⁻¹ ≤ D := by
    have h3 : ∀ ω, E⁻¹ ≤ Real.exp (-s * W ω) := fun ω => by
      rw [hE, ← Real.exp_neg]
      refine Real.exp_le_exp.mpr (neg_le_of_abs_le ?_)
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hWB ω)
    have hint : Integrable (fun ω => Real.exp (-s * W ω)) μ :=
      Integrable.of_bound (hW.const_mul _).exp.aestronglyMeasurable E (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_neg]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hWB ω))
    have h4 := integral_mono (integrable_const E⁻¹) hint h3
    rwa [integral_const, probReal_univ, one_smul] at h4
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDlow
  have hDi : D⁻¹ ≤ E := by rw [inv_le_comm₀ hD0 hE0]; exact hDlow
  have hP : ∑ n ∈ Finset.range 4, (-s) ^ n / n.factorial * cexp μ (Fin.cons v fun _ : Fin n => W) = P (-s) :=
    Finset.sum_congr rfl fun n _ => by rw [vacl_cexp_card]
  rw [hP]
  have h5 : N / D - P (-s) = D⁻¹ * ((N - ∑ k ∈ Finset.range 4, (-s) ^ k / k.factorial * a k) -
      P (-s) * (D - ∑ k ∈ Finset.range 5, (-s) ^ k / k.factorial * b k) - (-s) ^ 4 * Q (-s)) := by
    have h6 := hQ (-s)
    have h7 : N / D - P (-s) = D⁻¹ * (N - P (-s) * D) := by field_simp
    rw [h7]
    congr 1
    change _ - P (-s) * _ = _ at h6
    linear_combination h6
  have h8 : |s| ^ 5 ≤ |s| ^ 4 := pow_le_pow_of_le_one (abs_nonneg _) hs (by norm_num)
  have h9 : |P (-s)| ≤ |Cp| := (hCp _ hsm).trans (le_abs_self _)
  have h10 : |Q (-s)| ≤ |Cq| := (hCq _ hsm).trans (le_abs_self _)
  rw [h5, abs_mul, abs_of_pos (by positivity : 0 < D⁻¹)]
  have h11 : |(-s) ^ 4 * Q (-s)| ≤ |s| ^ 4 * |Cq| := by
    rw [abs_mul, abs_pow, abs_neg]; exact mul_le_mul_of_nonneg_left h10 (by positivity)
  have h12 : |P (-s) * (D - ∑ k ∈ Finset.range 5, (-s) ^ k / k.factorial * b k)| ≤
      |Cp| * (B * (B ^ 5 * E) * |s| ^ 4) := by
    rw [abs_mul]
    refine mul_le_mul h9 (h2.trans ?_) (abs_nonneg _) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  calc _ ≤ E * (B * (B ^ 4 * E) * |s| ^ 4 + |Cp| * (B * (B ^ 5 * E) * |s| ^ 4) + |s| ^ 4 * |Cq|) := by
        refine mul_le_mul hDi ?_ (abs_nonneg _) hE0.le
        exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h12)) h11)
    _ = _ := by ring

/-! ### 2. Sums over anchors -/

variable {S : Type} [Fintype S] [DecidableEq S] {f : S → Ω → ℝ}

/-- **Multilinearity.** -/
theorem vacl_cexp_sum (hm : ∀ a, Measurable (f a)) (hb : ∀ a, ∃ B : ℝ, ∀ ω, |f a ω| ≤ B) (o : S) (n : ℕ) :
    cexp μ (Fin.cons (f o) fun _ : Fin n => fun ω => ∑ a, f a ω) =
      ∑ O : Fin n → S, cexp μ (Fin.cons (f o) fun t => f (O t)) := by
  choose B hB using hb
  set H : ℝ := 1 + ∑ a, |B a| with hH
  have hs0 : 0 ≤ ∑ a, |B a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfH : ∀ a ω, |f a ω| ≤ H := fun a ω => by
    have h1 := Finset.single_le_sum (f := fun a => |B a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := (hB a ω).trans (le_abs_self _)
    rw [hH]; linarith
  have hWH : ∀ ω, |∑ a, f a ω| ≤ H := fun ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ a, |f a ω| ≤ ∑ a, |B a| := Finset.sum_le_sum fun a _ => (hB a ω).trans (le_abs_self _)
    rw [hH]; linarith
  let F : Fin (n + 1) → Ω → ℝ := Fin.cons (f o) fun _ : Fin n => fun ω => ∑ a, f a ω
  let c : Fin (n + 1) → S → ℝ := Fin.cons (fun a => if a = o then 1 else 0) fun _ _ => 1
  have hmem : ∀ a, f a ∈ BddBy μ fun _ => H := fun a => ⟨(hm a).aestronglyMeasurable, hfH a⟩
  have h1 := hasSum_cexp (μ := μ) (H := fun _ => H) (n := n) (fun _ => by rw [hH]; linarith)
    (integrable_const _) (κ := fun _ => S) (f := F) (g := fun _ a => f a) (a := c)
    (fun t => by
      refine Fin.cases ?_ (fun t => ?_) t
      · exact hmem o
      · exact ⟨(Finset.measurable_fun_sum _ fun a _ => hm a).aestronglyMeasurable, hWH⟩)
    (fun _ a => hmem a) (fun _ => Summable.of_finite) (fun t ω => by
      rw [tsum_fintype]
      refine Fin.cases ?_ (fun t => ?_) t
      · simp [F, c]
      · simp [F, c])
  have h2 := h1.unique (hasSum_fintype _)
  change cexp μ F = _
  rw [h2, ← (Fin.consEquiv fun _ : Fin (n + 1) => S).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single o (fun a _ ha => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · refine Finset.sum_congr rfl fun O _ => ?_
    have h3 : ∏ t, c t ((Fin.consEquiv fun _ : Fin (n + 1) => S) (o, O) t) = 1 := by
      rw [Fin.prod_univ_succ]; simp [c, Fin.consEquiv]
    rw [h3, one_mul]
    congr 1
    funext t
    refine Fin.cases ?_ (fun t => ?_) t
    · simp [Fin.consEquiv]
    · simp [Fin.consEquiv]
  · refine Finset.sum_eq_zero fun O _ => ?_
    rw [Fin.prod_univ_succ]
    simp [c, Fin.consEquiv, ha]

/-- **Range of a connected expectation.** If functions at sites farther than `ρ` are independent, the connected
expectation with at most three further factors vanishes as soon as one of them is farther than `3 ρ`. -/
theorem vacl_cexp_far (hm : ∀ a, Measurable (f a)) (d : S → S → ℕ) (hself : ∀ a, d a a = 0)
    (tri : ∀ a b c, d a c ≤ d a b + d b c) {ρ : ℕ}
    (hind : ∀ U V : Finset S, (∀ a ∈ U, ∀ b ∈ V, ρ < d a b) →
      IndepFun (fun ω (a : U) => f a ω) (fun ω (b : V) => f b ω) μ)
    {o : S} {n : ℕ} (hn : n ≤ 3) {O : Fin n → S} {t₀ : Fin n} (ht₀ : 3 * ρ < d o (O t₀)) :
    cexp μ (Fin.cons (f o) fun t => f (O t)) = 0 := by
  -- one of three shells is empty
  obtain ⟨k, hk, hshell⟩ : ∃ k : ℕ, k < 3 ∧ ∀ t, k * ρ < d o (O t) → (k + 1) * ρ < d o (O t) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t1, h1, h1'⟩ := hcon 0 (by norm_num)
    obtain ⟨t2, h2, h2'⟩ := hcon 1 (by norm_num)
    obtain ⟨t3, h3, h3'⟩ := hcon 2 (by norm_num)
    have hne : ∀ {s t : Fin n}, d o (O s) ≠ d o (O t) → s ≠ t := fun h h' => h (h' ▸ rfl)
    have hcard : ({t1, t2, t3, t₀} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hne (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne (by omega), hne (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne (by omega), hne (by omega), hne (by omega)⟩
    have h4 := Finset.card_le_univ ({t1, t2, t3, t₀} : Finset (Fin n))
    rw [hcard, Fintype.card_fin] at h4
    omega
  let B : Finset (Fin n) := Finset.univ.filter fun t => k * ρ < d o (O t)
  let U : Finset S := insert o ((Finset.univ.filter fun t => ¬k * ρ < d o (O t)).image O)
  let V : Finset S := B.image O
  have hUV : ∀ a ∈ U, ∀ b ∈ V, ρ < d a b := by
    intro a ha b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have h1 := hshell t (Finset.mem_filter.mp ht).2
    have h2 : d o a ≤ k * ρ := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rw [hself]; exact Nat.zero_le _
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
        exact not_lt.mp (Finset.mem_filter.mp hs).2
    have h3 := tri o a (O t)
    have h4 : (k + 1) * ρ = k * ρ + ρ := by ring
    omega
  have hI := hind U V hUV
  have hoU : o ∈ U := Finset.mem_insert_self _ _
  have hUm : ∀ t, t ∉ B → O t ∈ U := fun t ht => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩))
  have hVm : ∀ t, t ∈ B → O t ∈ V := fun t ht => Finset.mem_image_of_mem _ ht
  -- products of the two groups
  have key : ∀ (T : Finset (Fin n)) (g : Ω → ℝ), (∃ G : (U → ℝ) → ℝ, Measurable G ∧ ∀ ω, g ω = G fun a => f a ω) →
      ∫ ω, (g ω * ∏ t ∈ T \ B, f (O t) ω) * ∏ t ∈ T ∩ B, f (O t) ω ∂μ =
        (∫ ω, g ω * ∏ t ∈ T \ B, f (O t) ω ∂μ) * ∫ ω, ∏ t ∈ T ∩ B, f (O t) ω ∂μ := by
    rintro T g ⟨G, hG, hg⟩
    let G₁ : (U → ℝ) → ℝ := fun x => G x * ∏ t ∈ T \ B, if h : O t ∈ U then x ⟨O t, h⟩ else 0
    let G₂ : (V → ℝ) → ℝ := fun x => ∏ t ∈ T ∩ B, if h : O t ∈ V then x ⟨O t, h⟩ else 0
    have hG₁ : Measurable G₁ := hG.mul (Finset.measurable_prod _ fun t _ => by
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_const)
    have hG₂ : Measurable G₂ := Finset.measurable_prod _ fun t _ => by
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_const
    have e1 : ∀ ω, g ω * ∏ t ∈ T \ B, f (O t) ω = G₁ fun a => f a ω := fun ω => by
      rw [hg ω]
      refine congrArg (fun x => _ * x) (Finset.prod_congr rfl fun t ht => ?_)
      rw [dite_eq_left (hUm t (Finset.mem_sdiff.mp ht).2)]
    have e2 : ∀ ω, ∏ t ∈ T ∩ B, f (O t) ω = G₂ fun a => f a ω := fun ω =>
      Finset.prod_congr rfl fun t ht => by rw [dite_eq_left (hVm t (Finset.mem_inter.mp ht).2)]
    simp only [e1, e2]
    have h3 := hI.comp hG₁ hG₂
    exact h3.integral_fun_mul_eq_mul_integral
      (hG₁.comp (measurable_pi_iff.mpr fun a => hm a)).aestronglyMeasurable
      (hG₂.comp (measurable_pi_iff.mpr fun a => hm a)).aestronglyMeasurable
  have hsplit : ∀ (T : Finset (Fin n)) (ω : Ω),
      ∏ t ∈ T, f (O t) ω = (∏ t ∈ T \ B, f (O t) ω) * ∏ t ∈ T ∩ B, f (O t) ω := fun T ω => by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter T B), Finset.sdiff_union_inter]
  unfold cexp
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine ursell_eq_zero_of_split (by simp) B (fun T _ => ?_) (fun T _ => ?_)
    ⟨t₀, Finset.mem_inter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
  · rw [← key T (f o) ⟨fun x => x ⟨o, hoU⟩, measurable_pi_apply _, fun ω => rfl⟩]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hsplit T ω, mul_assoc]
  · have h1 := key T (fun _ => 1) ⟨fun _ => 1, measurable_const, fun _ => rfl⟩
    simp only [one_mul] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun ω => hsplit T ω)
  · have h1 : k * ρ ≤ 3 * ρ := Nat.mul_le_mul_right _ hk.le
    omega

end Cexp

end PCMMassGap
