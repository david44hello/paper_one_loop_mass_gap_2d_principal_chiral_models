-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumParam30B
public import PCMMassGap.Proofs.SectionThreeVacuumSets30B
public import PCMMassGap.Proofs.SectionThreeVacuumData30B
import Mathlib

/-!
# Section 3, the vacuum part: marked connected sums

* `famMean_contDiff`, `famLow_contDiff`: means and connected sums are smooth in the couplings of the letters.
* `sum_markLow`: the parts of a connected sum that belong to a partition of the letters add up to the sum.
* `markLow_le`: size of one part.
* `famLow_image`: transport along an injective map of sites.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Classical Filter

section Marked

variable {ι : Type} {S Ω : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S] [MeasurableSpace Ω] {μ : Measure Ω}
  {w : ι → Ω → ℝ} {supp : ι → Finset S}

/-! ### 1. Smoothness in the couplings -/

/-- The mean of a family of bounded letters is smooth in the couplings. -/
theorem famMean_contDiff [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B)
    (A : Finset ι) : ContDiff ℝ 1 fun u : ι → ℝ => famMean μ w u A := by
  let f : (ι → ℝ) → (ι → ℝ) → ℝ := fun z u => ∏ i ∈ A, (Real.exp (-(u i * z i)) - 1)
  have hf : ContDiff ℝ 2 (Function.uncurry f) := by
    refine contDiff_prod fun i _ => ?_
    refine ContDiff.sub (ContDiff.exp (ContDiff.neg ?_)) contDiff_const
    have h1 : ContDiff ℝ 2 fun p : (ι → ℝ) × (ι → ℝ) => p.1 i := contDiff_pi.mp contDiff_fst i
    have h2 : ContDiff ℝ 2 fun p : (ι → ℝ) × (ι → ℝ) => p.2 i := contDiff_pi.mp contDiff_snd i
    exact h2.mul h1
  have hfd : Continuous fun p : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (f p.1) p.2 := by
    have h1 : ContDiff ℝ 1 fun p : (ι → ℝ) × (ι → ℝ) => fderiv ℝ (f p.1) p.2 := by
      refine ContDiff.fderiv (m := 2) (n := 1) (f := fun p : (ι → ℝ) × (ι → ℝ) => f p.1) (g := Prod.snd) ?_
        contDiff_snd (by norm_num)
      exact hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact h1.continuous
  choose B hB using hb
  set C : ℝ := ∑ i, |B i| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw : ∀ ω, (fun i => w i ω) ∈ Metric.closedBall (0 : ι → ℝ) C := fun ω => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hC0]
    intro i
    rw [Real.norm_eq_abs]
    exact (hB i ω).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  rw [contDiff_iff_contDiffAt]
  intro u₀
  have hcomp : IsCompact ((Metric.closedBall (0 : ι → ℝ) C) ×ˢ (Metric.closedBall u₀ 1)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K₀, hK₀⟩ := hcomp.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨K₁, hK₁⟩ := hcomp.exists_bound_of_continuousOn hfd.continuousOn
  have hU : IsOpen (Metric.ball u₀ 1) := Metric.isOpen_ball
  have hsm : ∀ z, ContDiff ℝ 1 (f z) := fun z =>
    (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have h1 := (integral_param (μ := μ) (κ := ι) 1 hU (g := fun u ω => f (fun i => w i ω) u) (K := max K₀ K₁)
    (fun u _ => (Finset.measurable_prod _ fun i _ =>
      (((hm i).const_mul (u i)).neg.exp.sub_const 1)).aestronglyMeasurable)
    (fun ω => by exact_mod_cast (hsm _).contDiffOn) (fun k hk u hu ω => ?_)).1
  · have h2 := h1.contDiffAt (hU.mem_nhds (Metric.mem_ball_self one_pos))
    exact_mod_cast h2
  · have hmem : ((fun i => w i ω), u) ∈ (Metric.closedBall (0 : ι → ℝ) C) ×ˢ (Metric.closedBall u₀ 1) :=
      ⟨hw ω, Metric.ball_subset_closedBall hu⟩
    rcases Nat.lt_or_ge k 1 with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      rw [norm_iteratedFDeriv_zero]
      exact (hK₀ _ hmem).trans (le_max_left _ _)
    · obtain rfl : k = 1 := by omega
      rw [norm_iteratedFDeriv_one]
      exact (hK₁ _ hmem).trans (le_max_right _ _)

lemma famAct_contDiff [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B)
    (s : ℕ) (X : Finset S) : ContDiff ℝ 1 fun u : ι → ℝ => famAct supp μ w u s X :=
  ContDiff.sum fun A _ => famMean_contDiff hm hb A

/-- Connected sums are smooth in the couplings. -/
theorem famLow_contDiff [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B)
    (Y : Finset S) : ContDiff ℝ 1 fun u : ι → ℝ => famLow supp μ w u Y :=
  ContDiff.sum fun _ _ => ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
    contDiff_const.mul (contDiff_prod fun _ _ => famAct_contDiff hm hb _ _)

/-- Without coupling there is nothing. -/
lemma famLow_zero (Y : Finset S) : famLow supp μ w (fun _ => 0) Y = 0 := by
  have h1 : ∀ s X, famAct supp μ w (fun _ => 0) s X = 0 := fun s X => by
    unfold famAct
    refine Finset.sum_eq_zero fun A hA => ?_
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hA).2.2.1
    unfold famMean
    rw [show (fun ω => ∏ i ∈ A, (Real.exp (-((0 : ℝ) * w i ω)) - 1)) = fun _ => 0 from
      funext fun ω => Finset.prod_eq_zero hi (by simp)]
    exact integral_zero _ _
  unfold famLow clusG
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun γ _ => ?_
  have hn1 := (Finset.mem_Icc.mp hn).1
  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) (h1 _ _), mul_zero]

/-! ### 2. The parts of a partition -/

/-- The derivative in one group of couplings. -/
lemma deriv_mark [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B)
    (Y : Finset S) (p : ι → Prop) (r : ℝ) :
    HasDerivAt (fun e : ℝ => famLow supp μ w (fun i => r + if p i then e else 0) Y)
      (fderiv ℝ (fun u : ι → ℝ => famLow supp μ w u Y) (fun _ => r) fun i => if p i then 1 else 0) 0 := by
  have h1 : HasDerivAt (fun e : ℝ => fun i : ι => r + if p i then e else 0) (fun i => if p i then 1 else 0) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    by_cases hp : p i
    · simp only [hp, ite_true]; exact (hasDerivAt_id (0 : ℝ)).const_add r
    · simp only [hp, ite_false]; exact hasDerivAt_const _ _
  have h2 : (fun i : ι => r + if p i then (0 : ℝ) else 0) = fun _ => r := by funext i; simp
  have h3 : HasFDerivAt (fun u : ι → ℝ => famLow supp μ w u Y)
      (fderiv ℝ (fun u : ι → ℝ => famLow supp μ w u Y) (fun _ => r)) (fun i : ι => r + if p i then (0 : ℝ) else 0) := by
    rw [h2]
    exact (((famLow_contDiff hm hb Y).differentiable one_ne_zero) _).hasFDerivAt
  exact h3.comp_hasDerivAt (0 : ℝ) h1

lemma continuous_deriv_mark [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (w i))
    (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) (Y : Finset S) (c : ι → ℝ) :
    Continuous fun r : ℝ => fderiv ℝ (fun u : ι → ℝ => famLow supp μ w u Y) (fun _ => r) c := by
  have h1 := (famLow_contDiff (μ := μ) (supp := supp) hm hb Y).continuous_fderiv one_ne_zero
  exact (h1.comp (continuous_pi fun _ => continuous_id)).clm_apply continuous_const

/-- **The parts add up to the connected sum.** -/
theorem sum_markLow [IsProbabilityMeasure μ] {α : Type*} [Fintype α] (anchor : ι → α) (hm : ∀ i, Measurable (w i))
    (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) (Y : Finset S) :
    ∑ o : α, markLow supp μ w (fun i => anchor i = o) Y = famLow supp μ w (fun _ => 1) Y := by
  set G : (ι → ℝ) → ℝ := fun u => famLow supp μ w u Y with hG
  have h1 : ∀ o : α, markLow supp μ w (fun i => anchor i = o) Y =
      ∫ r in (0 : ℝ)..1, fderiv ℝ G (fun _ => r) fun i => if anchor i = o then 1 else 0 := fun o => by
    unfold markLow
    exact intervalIntegral.integral_congr fun r _ => (deriv_mark hm hb Y (fun i => anchor i = o) r).deriv
  simp only [h1]
  rw [← intervalIntegral.integral_finsetSum fun o _ =>
    (continuous_deriv_mark (supp := supp) hm hb Y _).intervalIntegrable _ _]
  have h2 : ∀ r : ℝ, ∑ o : α, fderiv ℝ G (fun _ => r) (fun i => if anchor i = o then 1 else 0) =
      fderiv ℝ G (fun _ => r) fun _ => 1 := fun r => by
    rw [← map_sum]
    congr 1
    funext i
    rw [Finset.sum_apply, Finset.sum_ite_eq]
    simp
  rw [intervalIntegral.integral_congr (g := fun r => fderiv ℝ G (fun _ => r) fun _ => 1) fun r _ => h2 r]
  have h3 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => G fun _ => r) (fderiv ℝ G (fun _ => r) fun _ => 1) r := fun r => by
    have h4 : HasDerivAt (fun r : ℝ => fun _ : ι => r) (fun _ => 1) r :=
      hasDerivAt_pi.mpr fun _ => hasDerivAt_id r
    exact (((famLow_contDiff hm hb Y).differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt r h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h3 r)
    ((continuous_deriv_mark (supp := supp) hm hb Y _).intervalIntegrable _ _)]
  simp only [hG]
  rw [famLow_zero, sub_zero]

/-! ### 3. Size of one part -/

lemma prod_sub_prod_le {α : Type*} (A : Finset α) {x y N c : α → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i ∈ A, 0 ≤ c i) (hx : ∀ i ∈ A, |x i| ≤ N i) (hy : ∀ i ∈ A, |y i| ≤ N i)
    (hd : ∀ i ∈ A, |x i - y i| ≤ δ * (c i * N i)) :
    |∏ i ∈ A, x i - ∏ i ∈ A, y i| ≤ δ * ((∑ i ∈ A, c i) * ∏ i ∈ A, N i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have hm := Finset.mem_insert_self a A
    have hs : ∀ i ∈ A, i ∈ insert a A := fun i hi => Finset.mem_insert_of_mem hi
    have h1 := ih (fun i hi => hc i (hs i hi)) (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))
      fun i hi => hd i (hs i hi)
    have hN : ∀ i ∈ insert a A, 0 ≤ N i := fun i hi => (abs_nonneg _).trans (hx i hi)
    have hP : 0 ≤ ∏ i ∈ A, N i := Finset.prod_nonneg fun i hi => hN i (hs i hi)
    have h2 : |∏ i ∈ A, y i| ≤ ∏ i ∈ A, N i := by
      rw [Finset.abs_prod]
      exact prod_le_prod_nonneg _ (fun _ _ => abs_nonneg _) fun i hi => hy i (hs i hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    calc |x a * ∏ i ∈ A, x i - y a * ∏ i ∈ A, y i|
        = |x a * (∏ i ∈ A, x i - ∏ i ∈ A, y i) + (x a - y a) * ∏ i ∈ A, y i| := by congr 1; ring
      _ ≤ |x a| * |∏ i ∈ A, x i - ∏ i ∈ A, y i| + |x a - y a| * |∏ i ∈ A, y i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ N a * (δ * ((∑ i ∈ A, c i) * ∏ i ∈ A, N i)) + δ * (c a * N a) * ∏ i ∈ A, N i :=
          add_le_add (mul_le_mul (hx a hm) h1 (abs_nonneg _) (hN a hm))
            (mul_le_mul (hd a hm) h2 (abs_nonneg _) (mul_nonneg hδ (mul_nonneg (hc a hm) (hN a hm))))
      _ = _ := by ring

lemma exp_sub_exp_le (a b c : ℝ) (ha : a ≤ c) (hb : b ≤ c) : |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp c := by
  have key : ∀ a b : ℝ, b ≤ a → a ≤ c → |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp c := by
    intro a b hab hac
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)), abs_of_nonneg (sub_nonneg.mpr hab)]
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp a ≤ Real.exp c := Real.exp_le_exp.mpr hac
    have h4 := Real.exp_pos a
    rw [h2]
    calc Real.exp a - Real.exp a * Real.exp (b - a) = Real.exp a * (1 - Real.exp (b - a)) := by ring
      _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left (by linarith) h4.le
      _ ≤ (a - b) * Real.exp c := by nlinarith
  rcases le_total b a with h | h
  · exact key a b h ha
  · rw [abs_sub_comm, abs_sub_comm a]; exact key b a h hb

/-- One letter and its change with the coupling. -/
lemma letter_lip {κ u u' z δ : ℝ} (hκ1 : κ ≤ 1) (hz : |z| ≤ κ) (hu : |u| ≤ 2) (hu' : |u'| ≤ 2) (hδ : |u - u'| ≤ δ) :
    |Real.exp (-(u * z)) - 1| ≤ 20 * κ ∧
      |(Real.exp (-(u * z)) - 1) - (Real.exp (-(u' * z)) - 1)| ≤ δ * (1 * (20 * κ)) := by
  have hκ : 0 ≤ κ := (abs_nonneg _).trans hz
  have he : Real.exp 2 ≤ 8 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hb : ∀ v : ℝ, |v| ≤ 2 → |v * z| ≤ 2 * κ := fun v hv => by
    rw [abs_mul]; exact mul_le_mul hv hz (abs_nonneg _) (by norm_num)
  have hb' : ∀ v : ℝ, |v| ≤ 2 → -(v * z) ≤ 2 := fun v hv => by
    have := neg_le_abs (v * z)
    linarith [hb v hv]
  constructor
  · have h1 := exp_sub_exp_le (-(u * z)) 0 2 (hb' u hu) (by norm_num)
    rw [Real.exp_zero, sub_zero, abs_neg] at h1
    refine h1.trans ?_
    nlinarith [hb u hu, abs_nonneg (u * z), Real.exp_pos 2]
  · have h1 := exp_sub_exp_le (-(u * z)) (-(u' * z)) 2 (hb' u hu) (hb' u' hu')
    rw [show (Real.exp (-(u * z)) - 1) - (Real.exp (-(u' * z)) - 1) = Real.exp (-(u * z)) - Real.exp (-(u' * z)) by
      ring]
    refine h1.trans ?_
    have h2 : |-(u * z) - -(u' * z)| ≤ δ * κ := by
      rw [show -(u * z) - -(u' * z) = -((u - u') * z) by ring, abs_neg, abs_mul]
      exact mul_le_mul hδ hz (abs_nonneg _) ((abs_nonneg _).trans hδ)
    have h3 : 0 ≤ δ * κ := (abs_nonneg _).trans h2
    calc _ ≤ δ * κ * 8 := mul_le_mul h2 he (Real.exp_pos _).le h3
      _ ≤ _ := by nlinarith

lemma famMean_lip [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (w i)) {κ : ℝ} (hκ1 : κ ≤ 1) (A : Finset ι)
    (hw : ∀ i ∈ A, ∀ ω, |w i ω| ≤ κ) {u u' : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ i, |u i| ≤ 2) (hu' : ∀ i, |u' i| ≤ 2)
    (hd : ∀ i, |u i - u' i| ≤ δ) :
    |famMean μ w u A| ≤ (20 * κ) ^ A.card ∧
      |famMean μ w u A - famMean μ w u' A| ≤ δ * (A.card * (20 * κ) ^ A.card) := by
  have hmeas : ∀ v : ι → ℝ, Measurable fun ω => ∏ i ∈ A, (Real.exp (-(v i * w i ω)) - 1) := fun v =>
    Finset.measurable_prod _ fun i _ => ((hm i).const_mul (v i)).neg.exp.sub_const 1
  have hbd : ∀ v : ι → ℝ, (∀ i, |v i| ≤ 2) → ∀ ω, ‖∏ i ∈ A, (Real.exp (-(v i * w i ω)) - 1)‖ ≤ (20 * κ) ^ A.card := by
    intro v hv ω
    rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]
    exact prod_le_prod_nonneg _ (fun _ _ => abs_nonneg _) fun i hi =>
      (letter_lip (δ := 0) hκ1 (hw i hi ω) (hv i) (hv i) (by simp)).1
  have hint : ∀ v : ι → ℝ, (∀ i, |v i| ≤ 2) → Integrable (fun ω => ∏ i ∈ A, (Real.exp (-(v i * w i ω)) - 1)) μ :=
    fun v hv => Integrable.of_bound (hmeas v).aestronglyMeasurable _ (Eventually.of_forall (hbd v hv))
  constructor
  · have h1 := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall (hbd u hu))
    simpa [famMean] using h1
  · unfold famMean
    rw [← integral_sub (hint u hu) (hint u' hu')]
    have h1 := norm_integral_le_of_norm_le_const (μ := μ) (C := δ * (A.card * (20 * κ) ^ A.card))
      (f := fun ω => ∏ i ∈ A, (Real.exp (-(u i * w i ω)) - 1) - ∏ i ∈ A, (Real.exp (-(u' i * w i ω)) - 1))
      (Eventually.of_forall fun ω => ?_)
    · simpa using h1
    · have h2 := prod_sub_prod_le A (x := fun i => Real.exp (-(u i * w i ω)) - 1)
        (y := fun i => Real.exp (-(u' i * w i ω)) - 1) (N := fun _ => 20 * κ) (c := fun _ => 1) hδ
        (fun _ _ => zero_le_one) (fun i hi => (letter_lip hκ1 (hw i hi ω) (hu i) (hu' i) (hd i)).1)
        (fun i hi => (letter_lip (δ := 0) hκ1 (hw i hi ω) (hu' i) (hu' i) (by simp)).1)
        (fun i hi => (letter_lip hκ1 (hw i hi ω) (hu i) (hu' i) (hd i)).2)
      simpa [Finset.prod_const] using h2

lemma famAct_lip [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (w i)) {κ : ℝ} (hκ1 : κ ≤ 1) {Y : Finset S}
    (hw : ∀ i, supp i ⊆ Y → ∀ ω, |w i ω| ≤ κ) {u u' : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ i, |u i| ≤ 2)
    (hu' : ∀ i, |u' i| ≤ 2) (hd : ∀ i, |u i - u' i| ≤ δ) {X : Finset S} (hX : X ⊆ Y) (s : ℕ) :
    |famAct supp μ w u s X| ≤ famMaj supp (20 * κ) X s ∧
      |famAct supp μ w u s X - famAct supp μ w u' s X| ≤ δ * (s * famMaj supp (20 * κ) X s) := by
  have h1 : ∀ A ∈ famsOf supp s X, A.card = s ∧ ∀ i ∈ A, ∀ ω, |w i ω| ≤ κ := fun A hA => by
    obtain ⟨h1, -, -, h2⟩ := mem_famsOf.mp hA
    refine ⟨h1, fun i hi => hw i ?_⟩
    exact ((Finset.subset_biUnion_of_mem supp hi).trans h2.le).trans hX
  have h2 : ∀ v : ι → ℝ, famAct supp μ w v s X = ∑ A ∈ famsOf supp s X, famMean μ w v A := fun v => rfl
  constructor
  · rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold famMaj
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun A hA => ?_
    have h3 := (famMean_lip (μ := μ) hm hκ1 A (h1 A hA).2 hδ hu hu' hd).1
    rwa [(h1 A hA).1] at h3
  · rw [h2, h2, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold famMaj
    rw [show δ * ((s : ℝ) * ((famsOf supp s X).card * (20 * κ) ^ s)) =
      (famsOf supp s X).card • (δ * (s * (20 * κ) ^ s)) by rw [nsmul_eq_mul]; ring, ← Finset.sum_const]
    refine Finset.sum_le_sum fun A hA => ?_
    have h3 := (famMean_lip (μ := μ) hm hκ1 A (h1 A hA).2 hδ hu hu' hd).2
    rwa [(h1 A hA).1] at h3

lemma clusG_lip {k k' N : Finset S → ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {Y : Finset S} {s : ℕ}
    (h1 : ∀ X ⊆ Y, ∀ s' : ℕ, |k X s'| ≤ N X s') (h2 : ∀ X ⊆ Y, ∀ s' : ℕ, |k' X s'| ≤ N X s')
    (h3 : ∀ X ⊆ Y, ∀ s' : ℕ, |k X s' - k' X s'| ≤ δ * (s' * N X s')) :
    |clusG 1 logCoef k Y s - clusG 1 logCoef k' Y s| ≤ δ * (s * clusG 1 absCoef N Y s) := by
  unfold clusG
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
  rw [← mul_sub, abs_mul]
  have hs : ∑ i, ((γ i).2 : ℝ) = s := by exact_mod_cast (mem_clusIdx.mp hγ).2
  have h4 := prod_sub_prod_le Finset.univ (x := fun i => k (γ i).1 (γ i).2) (y := fun i => k' (γ i).1 (γ i).2)
    (N := fun i => N (γ i).1 (γ i).2) (c := fun i => ((γ i).2 : ℝ)) hδ (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => h1 _ (clusIdx_sub hγ i).1 _) (fun i _ => h2 _ (clusIdx_sub hγ i).1 _)
    fun i _ => h3 _ (clusIdx_sub hγ i).1 _
  rw [hs] at h4
  calc _ ≤ |logCoef n (meetRel fun i => (γ i).1)| * (δ * (s * ∏ i, N (γ i).1 (γ i).2)) :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ = _ := by unfold absCoef; ring

/-- The majorant of one part. -/
noncomputable def lowMaj (supp : ι → Finset S) (β : ℝ) (Y : Finset S) : ℝ :=
  ∑ s ∈ Finset.range 5, (s : ℝ) * clusG 1 absCoef (famMaj supp β) Y s

/-- **Size of one part.** -/
theorem markLow_le [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (w i)) {κ : ℝ} (hκ1 : κ ≤ 1) {Y : Finset S}
    (hw : ∀ i, supp i ⊆ Y → ∀ ω, |w i ω| ≤ κ) (hκ : 0 ≤ κ) (p : ι → Prop) :
    |markLow supp μ w p Y| ≤ lowMaj supp (20 * κ) Y := by
  have hmaj : 0 ≤ lowMaj supp (20 * κ) Y := Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _)
    (clusG_nonneg (fun X s => mul_nonneg (Nat.cast_nonneg _) (by positivity)) _ _)
  unfold markLow
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := lowMaj supp (20 * κ) Y)
    (f := fun r : ℝ => deriv (fun e : ℝ => famLow supp μ w (fun i => r + if p i then e else 0) Y) 0) fun r hr => ?_
  · simpa using h1
  rw [Set.uIoc_of_le zero_le_one] at hr
  refine norm_deriv_le_of_lip' hmaj ?_
  have h2 : ∀ᶠ e : ℝ in 𝓝 0, |e| < 1 := by
    have h3 : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [h3] with e he using abs_lt.mpr he
  filter_upwards [h2] with e he
  have hu : ∀ e : ℝ, |e| < 1 → ∀ i, |r + if p i then e else 0| ≤ 2 := fun e he i => by
    have h3 := abs_lt.mp he
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [hr.1, hr.2]
  have hd : ∀ i, |(r + if p i then e else 0) - (r + if p i then (0 : ℝ) else 0)| ≤ |e| := fun i => by
    split_ifs <;> simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, mul_comm]
  unfold famLow lowMaj
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have key : ∀ X ⊆ Y, ∀ s' : ℕ, _ := fun X hX s' =>
    famAct_lip (μ := μ) hm hκ1 hw (abs_nonneg e) (hu e he) (hu 0 (by norm_num)) hd hX s'
  have key' : ∀ X ⊆ Y, ∀ s' : ℕ, _ := fun X hX s' =>
    famAct_lip (μ := μ) hm hκ1 hw (abs_nonneg e) (hu 0 (by norm_num)) (hu 0 (by norm_num)) (fun i => by simp) hX s'
  exact clusG_lip (abs_nonneg e) (fun X hX s' => (key X hX s').1) (fun X hX s' => (key' X hX s').1)
    fun X hX s' => (key X hX s').2

/-! ### 4. Dependence and transport -/

lemma famLow_congr {μ' : Measure Ω} {w' : ι → Ω → ℝ} {u u' : ι → ℝ} {Y : Finset S}
    (h : ∀ A : Finset ι, (∀ i ∈ A, supp i ⊆ Y) → famMean μ w u A = famMean μ' w' u' A) :
    famLow supp μ w u Y = famLow supp μ' w' u' Y := by
  unfold famLow
  refine Finset.sum_congr rfl fun s _ => clusG_congr fun X hX s' _ => Finset.sum_congr rfl fun A hA => ?_
  refine h A fun i hi => ?_
  exact ((Finset.subset_biUnion_of_mem supp hi).trans (Finset.mem_filter.mp hA).2.2.2.2.le).trans hX

lemma famMean_congr_u {u u' : ι → ℝ} {A : Finset ι} (h : ∀ i ∈ A, u i = u' i) :
    famMean μ w u A = famMean μ w u' A := by
  unfold famMean
  refine integral_congr_ae (Eventually.of_forall fun ω => Finset.prod_congr rfl fun i hi => ?_)
  rw [h i hi]

/-- A part vanishes when no letter of the group fits into `Y`. -/
lemma markLow_eq_zero {p : ι → Prop} {Y : Finset S} (h : ∀ i, supp i ⊆ Y → ¬p i) : markLow supp μ w p Y = 0 := by
  unfold markLow
  have h1 : ∀ r : ℝ, (fun e : ℝ => famLow supp μ w (fun i => r + if p i then e else 0) Y) =
      fun _ => famLow supp μ w (fun _ => r) Y := fun r => funext fun e => by
    refine famLow_congr fun A hA => famMean_congr_u fun i hi => ?_
    rw [ite_eq_right (h i (hA i hi)), add_zero]
  simp only [h1, deriv_const]
  simp

/-- A part vanishes when all short connected sums with union `Y` vanish. -/
lemma markLow_eq_zero_of {p : ι → Prop} {Y : Finset S} (h : ∀ u, famLow supp μ w u Y = 0) :
    markLow supp μ w p Y = 0 := by
  unfold markLow
  simp only [h, deriv_const]
  simp

lemma famLow_image {S' ι' Ω' : Type*} [DecidableEq S'] [Fintype ι'] [DecidableEq ι'] [MeasurableSpace Ω']
    {μ' : Measure Ω'} {w' : ι' → Ω' → ℝ} {supp' : ι' → Finset S'} {φ : S → S'} {Y : Finset S}
    (hφ : Set.InjOn φ ↑Y) {u : ι → ℝ} {u' : ι' → ℝ}
    (h : ∀ X ⊆ Y, ∀ s, famAct supp' μ' w' u' s (X.image φ) = famAct supp μ w u s X) :
    famLow supp' μ' w' u' (Y.image φ) = famLow supp μ w u Y := by
  unfold famLow
  exact Finset.sum_congr rfl fun s _ => clusG_image hφ 1 logCoef fun X hX s' _ => h X hX s'

/-! ### 5. Measurability in a parameter -/

section Meas

variable {Θ : Type*} [MeasurableSpace Θ] {W : Θ → ι → Ω → ℝ}

lemma famMean_meas [IsProbabilityMeasure μ] (hW : ∀ i, Measurable fun p : Θ × Ω => W p.1 i p.2) {u : Θ → ι → ℝ}
    (hu : ∀ i, Measurable fun θ => u θ i) (A : Finset ι) : Measurable fun θ => famMean μ (W θ) (u θ) A := by
  have h1 : Measurable fun p : Θ × Ω => ∏ i ∈ A, (Real.exp (-(u p.1 i * W p.1 i p.2)) - 1) :=
    Finset.measurable_prod _ fun i _ => ((((hu i).comp measurable_fst).mul (hW i)).neg.exp.sub_const 1)
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma famLow_meas [IsProbabilityMeasure μ] (hW : ∀ i, Measurable fun p : Θ × Ω => W p.1 i p.2) {u : Θ → ι → ℝ}
    (hu : ∀ i, Measurable fun θ => u θ i) (Y : Finset S) : Measurable fun θ => famLow supp μ (W θ) (u θ) Y :=
  Finset.measurable_fun_sum _ fun s _ => measurable_clusG
    (fun X s => Finset.measurable_fun_sum _ fun A _ => famMean_meas hW hu A) Y s

/-- One part is measurable in the parameter. -/
theorem markLow_meas [IsProbabilityMeasure μ] (hW : ∀ i, Measurable fun p : Θ × Ω => W p.1 i p.2)
    (hb : ∀ θ i, ∃ B : ℝ, ∀ ω, |W θ i ω| ≤ B) (p : ι → Prop) (Y : Finset S) :
    Measurable fun θ => markLow supp μ (W θ) p Y := by
  have hWm : ∀ θ i, Measurable (W θ i) := fun θ i => by
    have h : Measurable (Function.uncurry fun θ ω => W θ i ω) := hW i
    exact h.of_uncurry_left
  let F : Θ × ℝ → ℝ → ℝ := fun z e => famLow supp μ (W z.1) (fun i => z.2 + if p i then e else 0) Y
  have hF : ∀ e : ℝ, Measurable fun z => F z e := fun e =>
    famLow_meas (Θ := Θ × ℝ) (W := fun z => W z.1) (u := fun z i => z.2 + if p i then e else 0)
      (fun i => (hW i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (fun i => measurable_snd.add_const _) Y
  have hD : Measurable fun z : Θ × ℝ => deriv (F z) 0 := by
    have he : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), Eventually.of_forall fun n => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) z => (((n : ℝ) + 1)⁻¹)⁻¹ * (F z (0 + ((n : ℝ) + 1)⁻¹) - F z 0)) (fun n => ?_) ?_
    · exact ((hF _).sub (hF _)).const_mul _
    · refine tendsto_pi_nhds.mpr fun z => ?_
      have h1 := deriv_mark (μ := μ) (supp := supp) (hWm z.1) (hb z.1) Y p z.2
      have h2 : HasDerivAt (F z) (deriv (F z) 0) 0 := h1.differentiableAt.hasDerivAt
      exact h2.tendsto_slope_zero.comp he
  unfold markLow
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (hD.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable

end Meas

end Marked

end PCMMassGap
