-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLowCumSmooth30B
public import PCMMassGap.Proofs.SectionThreeVacuumMarked30B
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib

/-!
# Section 3, the vacuum part: the marked connected sums as means of symbols

* `vacl_mark_repr`: the marked connected sums as a finite sum over tuples of families.
* `vacl_term`: the contribution of one tuple is the mean of a symbol over independent copies of the field and over the
  coupling.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Classical Filter

set_option linter.unusedSectionVars false

section Term

variable {ι S Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq S] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {w : ι → Ω → ℝ} {supp : ι → Finset S}

/-! ### 1. Tuples of families -/

/-- Contribution of a tuple of families, marked by the letters with property `p`. -/
noncomputable def vaclTerm (μ : Measure Ω) (w : ι → Ω → ℝ) (p : ι → Prop) {n : ℕ} (B : Fin n → Finset ι) : ℝ :=
  ∫ r in (0 : ℝ)..1, deriv (fun e : ℝ => ∏ k, famMean μ w (fun i => r + if p i then e else 0) (B k)) 0

lemma vacl_prod_contDiff (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) {n : ℕ}
    (B : Fin n → Finset ι) : ContDiff ℝ 1 fun u : ι → ℝ => ∏ k, famMean μ w u (B k) :=
  contDiff_prod fun k _ => famMean_contDiff hm hb (B k)

lemma vacl_prod_deriv (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) (p : ι → Prop) {n : ℕ}
    (B : Fin n → Finset ι) (r : ℝ) :
    HasDerivAt (fun e : ℝ => ∏ k, famMean μ w (fun i => r + if p i then e else 0) (B k))
      (fderiv ℝ (fun u : ι → ℝ => ∏ k, famMean μ w u (B k)) (fun _ => r) fun i => if p i then 1 else 0) 0 := by
  have h1 : HasDerivAt (fun e : ℝ => fun i : ι => r + if p i then e else 0) (fun i => if p i then 1 else 0) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    by_cases hp : p i
    · simp only [hp, ite_true]; exact (hasDerivAt_id (0 : ℝ)).const_add r
    · simp only [hp, ite_false]; exact hasDerivAt_const _ _
  have h2 : (fun i : ι => r + if p i then (0 : ℝ) else 0) = fun _ => r := by funext i; simp
  have h3 : HasFDerivAt (fun u : ι → ℝ => ∏ k, famMean μ w u (B k))
      (fderiv ℝ (fun u : ι → ℝ => ∏ k, famMean μ w u (B k)) (fun _ => r))
      (fun i : ι => r + if p i then (0 : ℝ) else 0) := by
    rw [h2]
    exact (((vacl_prod_contDiff hm hb B).differentiable one_ne_zero) _).hasFDerivAt
  exact h3.comp_hasDerivAt (0 : ℝ) h1

lemma vacl_prod_deriv_cont (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) (p : ι → Prop) {n : ℕ}
    (B : Fin n → Finset ι) : Continuous fun r : ℝ =>
      deriv (fun e : ℝ => ∏ k, famMean μ w (fun i => r + if p i then e else 0) (B k)) 0 := by
  have h1 : (fun r : ℝ => deriv (fun e : ℝ => ∏ k, famMean μ w (fun i => r + if p i then e else 0) (B k)) 0) =
      fun r : ℝ => fderiv ℝ (fun u : ι → ℝ => ∏ k, famMean μ w u (B k)) (fun _ => r) fun i => if p i then 1 else 0 :=
    funext fun r => (vacl_prod_deriv hm hb p B r).deriv
  rw [h1]
  have h2 := (vacl_prod_contDiff (μ := μ) hm hb B).continuous_fderiv one_ne_zero
  exact (h2.comp (continuous_pi fun _ => continuous_id)).clm_apply continuous_const

/-- Tuples of families that belong to a tuple of supports. -/
noncomputable def vaclTuples (supp : ι → Finset S) {n : ℕ} (γ : Fin n → Finset S × ℕ) : Finset (Fin n → Finset ι) :=
  Fintype.piFinset fun k => famsOf supp (γ k).2 (γ k).1

/-- **The marked connected sums as a sum over tuples.** -/
theorem vacl_mark_repr (hm : ∀ i, Measurable (w i)) (hb : ∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) (p : ι → Prop)
    (Y : Finset S) : markLow supp μ w p Y = ∑ s ∈ Finset.range 5, ∑ n ∈ Finset.Icc 1 s, ∑ γ ∈ clusIdx Y s n,
      ∑ B ∈ vaclTuples supp γ, logCoef n (meetRel fun i => (γ i).1) * vaclTerm μ w p B := by
  have h1 : ∀ u : ι → ℝ, famLow supp μ w u Y = ∑ s ∈ Finset.range 5, ∑ n ∈ Finset.Icc 1 s, ∑ γ ∈ clusIdx Y s n,
      ∑ B ∈ vaclTuples supp γ, logCoef n (meetRel fun i => (γ i).1) * ∏ k, famMean μ w u (B k) := fun u => by
    unfold famLow clusG
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold vaclTuples
    rw [← Finset.prod_univ_sum]
    rfl
  have h2 : ∀ r : ℝ, deriv (fun e : ℝ => famLow supp μ w (fun i => r + if p i then e else 0) Y) 0 =
      ∑ s ∈ Finset.range 5, ∑ n ∈ Finset.Icc 1 s, ∑ γ ∈ clusIdx Y s n, ∑ B ∈ vaclTuples supp γ,
        logCoef n (meetRel fun i => (γ i).1) *
          deriv (fun e : ℝ => ∏ k, famMean μ w (fun i => r + if p i then e else 0) (B k)) 0 := fun r => by
    simp only [h1]
    refine HasDerivAt.deriv ?_
    refine HasDerivAt.fun_sum fun s _ => HasDerivAt.fun_sum fun n _ => HasDerivAt.fun_sum fun γ _ =>
      HasDerivAt.fun_sum fun B _ => HasDerivAt.const_mul _ ?_
    exact (vacl_prod_deriv hm hb p B r).differentiableAt.hasDerivAt
  unfold markLow
  simp only [h2]
  have hc : ∀ {n : ℕ} (B : Fin n → Finset ι) (c : ℝ), Continuous fun r : ℝ =>
      c * deriv (fun e : ℝ => ∏ k, famMean μ w (fun i => r + if p i then e else 0) (B k)) 0 := fun B c =>
    continuous_const.mul (vacl_prod_deriv_cont hm hb p B)
  rw [intervalIntegral.integral_finsetSum fun s _ => (continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun γ _ =>
    continuous_finsetSum _ fun B _ => hc B _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [intervalIntegral.integral_finsetSum fun n _ => (continuous_finsetSum _ fun γ _ =>
    continuous_finsetSum _ fun B _ => hc B _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_finsetSum fun γ _ =>
    (continuous_finsetSum _ fun B _ => hc B _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [intervalIntegral.integral_finsetSum fun B _ => (hc B _).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun B _ => intervalIntegral.integral_const_mul _ _

/-! ### 2. One tuple -/

/-- The coupling, cut to the unit interval. -/
noncomputable def vaclClamp (r : ℝ) : ℝ := max 0 (min r 1)

lemma vacl_clamp_abs (r : ℝ) : |vaclClamp r| ≤ 1 := by
  unfold vaclClamp
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_right _ _)

lemma vacl_clamp_eq {r : ℝ} (h : r ∈ Set.Ioc (0 : ℝ) 1) : vaclClamp r = r := by
  unfold vaclClamp
  rw [min_eq_left h.2, max_eq_right h.1.le]

lemma vacl_clamp_meas : Measurable vaclClamp := measurable_const.max (measurable_id.min measurable_const)

/-- The law of the coupling and of `n` copies of the field. -/
noncomputable def vaclLaw (μ : Measure Ω) (n : ℕ) : Measure (ℝ × (Fin n → Ω)) :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (Measure.pi fun _ => μ)

lemma vacl_unit_prob : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩

instance (n : ℕ) : IsProbabilityMeasure (vaclLaw μ n) := by
  have := vacl_unit_prob
  unfold vaclLaw; infer_instance

/-- **The contribution of one tuple is the mean of a symbol.** -/
theorem vacl_term (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ι → Prop) {n s : ℕ} (B : Fin n → Finset ι)
    (hs : ∑ k, (B k).card = s) : ∃ (kk : Fin s → Fin n) (ii : Fin s → ι), (∀ l, ii l ∈ B (kk l)) ∧
      ∀ w : ι → Ω → ℝ, (∀ i, Measurable (w i)) → (∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) → vaclTerm μ w p B =
        ∫ q, vaclSym (fun l => p (ii l)) (vaclClamp q.1) (fun l => w (ii l) (q.2 (kk l))) ∂(vaclLaw μ n) := by
  have hcard : Fintype.card ((k : Fin n) × {i // i ∈ B k}) = s := by
    rw [Fintype.card_sigma, ← hs]
    exact Finset.sum_congr rfl fun k _ => Fintype.card_coe _
  let ε : Fin s ≃ (k : Fin n) × {i // i ∈ B k} := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun l => (ε l).1, fun l => (ε l).2.1, fun l => (ε l).2.2, fun w hm hb => ?_⟩
  choose b hb using hb
  set M : ℝ := ∑ i, |b i| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hwM : ∀ i ω, |w i ω| ≤ M := fun i ω => ((hb i ω).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  set P : Fin s → Prop := fun l => p (ε l).2.1 with hP
  set x : (Fin n → Ω) → Fin s → ℝ := fun z l => w (ε l).2.1 (z (ε l).1) with hx
  have hxM : ∀ z l, |x z l| ≤ M := fun z l => hwM _ _
  have hxm : ∀ l, Measurable fun z => x z l := fun l => (hm _).comp (measurable_pi_apply _)
  -- the product of the means as one mean
  have h1 : ∀ u : ι → ℝ, ∏ k, famMean μ w u (B k) =
      ∫ z, ∏ l, (Real.exp (-(u (ε l).2.1 * x z l)) - 1) ∂(Measure.pi fun _ : Fin n => μ) := fun u => by
    unfold famMean
    rw [← integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin n => μ)
      fun k ω => ∏ i ∈ B k, (Real.exp (-(u i * w i ω)) - 1)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have h2 := Equiv.prod_comp ε fun j : (k : Fin n) × {i // i ∈ B k} =>
      (Real.exp (-(u j.2.1 * w j.2.1 (z j.1))) - 1)
    rw [hx]
    refine Eq.trans ?_ h2.symm
    rw [Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun k _ =>
      (Finset.prod_coe_sort (B k) fun i => Real.exp (-(u i * w i (z k))) - 1).symm
  -- the derivative in the coupling
  set A : ℝ := Real.exp (2 * M) + 1 with hA
  have hA1 : 1 ≤ A := by have := Real.exp_pos (2 * M); linarith
  have hletter : ∀ (r e : ℝ), |r| ≤ 1 → |e| ≤ 1 → ∀ z l, Real.exp (-((r + e) * x z l)) ≤ Real.exp (2 * M) := by
    intro r e hr he z l
    refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans (by linarith)) (hxM z l) (abs_nonneg _) (by norm_num)
  have hfac : ∀ (r e : ℝ), |r| ≤ 1 → |e| ≤ 1 → ∀ z l,
      |Real.exp (-((r + if P l then e else 0) * x z l)) - 1| ≤ A := by
    intro r e hr he z l
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_of_pos (Real.exp_pos _), hA]
    refine add_le_add ?_ le_rfl
    split_ifs
    · exact hletter r e hr he z l
    · exact hletter r 0 hr (by simp) z l
  have hmF : ∀ (r e : ℝ), Measurable fun z => ∏ l, (Real.exp (-((r + if P l then e else 0) * x z l)) - 1) := fun r e =>
    Finset.measurable_prod _ fun l _ => ((hxm l).const_mul _).neg.exp.sub_const 1
  have hsymM : ∀ (r : ℝ), Measurable fun z => vaclSym P r (x z) := fun r => by
    have h3 : Continuous fun y : Fin s → ℝ => vaclSym P r y :=
      ((vacl_sym_contDiff P).continuous).comp (continuous_const.prodMk continuous_id)
    exact h3.measurable.comp (measurable_pi_iff.mpr hxm)
  have h2 : ∀ r ∈ Set.Ioc (0 : ℝ) 1, deriv (fun e : ℝ => ∏ k, famMean μ w (fun i => r + if p i then e else 0) (B k)) 0 =
      ∫ z, vaclSym P r (x z) ∂(Measure.pi fun _ : Fin n => μ) := by
    intro r hr
    have hr1 : |r| ≤ 1 := by rw [abs_of_pos hr.1]; exact hr.2
    simp only [h1]
    have h3 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Measure.pi fun _ : Fin n => μ) (𝕜 := ℝ)
      (x₀ := (0 : ℝ)) (s := Metric.ball 0 1)
      (F := fun e z => ∏ l, (Real.exp (-((r + if P l then e else 0) * x z l)) - 1))
      (F' := fun e z => ∑ l, (∏ j ∈ Finset.univ.erase l, (Real.exp (-((r + if P j then e else 0) * x z j)) - 1)) *
        (if P l then -(x z l * Real.exp (-((r + e) * x z l))) else 0))
      (bound := fun _ => ∑ l : Fin s, (∏ _j ∈ Finset.univ.erase l, A) * (M * Real.exp (2 * M)))
      (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall fun e => (hmF r e).aestronglyMeasurable)
      (Integrable.of_bound (hmF r 0).aestronglyMeasurable (∏ _l : Fin s, A) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact prod_le_prod_nonneg _ (fun _ _ => abs_nonneg _) fun l _ => hfac r 0 hr1 (by simp) z l))
      (by
        have h4 : ∀ z, ∑ l, (∏ j ∈ Finset.univ.erase l, (Real.exp (-((r + if P j then (0 : ℝ) else 0) * x z j)) - 1)) *
            (if P l then -(x z l * Real.exp (-((r + 0) * x z l))) else 0) = vaclSym P r (x z) := fun z => by
          unfold vaclSym; simp
        simp only [h4]
        exact (hsymM r).aestronglyMeasurable)
      (Eventually.of_forall fun z e he => by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at he
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul, Finset.abs_prod]
        refine mul_le_mul (prod_le_prod_nonneg _ (fun _ _ => abs_nonneg _) fun j _ => hfac r e hr1 he.le z j) ?_
          (abs_nonneg _) (Finset.prod_nonneg fun _ _ => by linarith)
        split_ifs
        · rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hxM z l) (hletter r e hr1 he.le z l) (Real.exp_pos _).le hM0
        · rw [abs_zero]; positivity)
      (integrable_const _) (Eventually.of_forall fun z e _ => vacl_sym_deriv P r (x z) e)
    rw [h3.2.deriv]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold vaclSym; simp
  have hprob := vacl_unit_prob
  unfold vaclTerm vaclLaw
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc h2, integral_prod]
  · refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    dsimp only
    rw [vacl_clamp_eq hr]
  · -- the symbol is bounded
    have hcont := (vacl_sym_contDiff P).continuous
    have hmap : Measurable fun q : ℝ × (Fin n → Ω) => ((vaclClamp q.1, x q.2) : ℝ × (Fin s → ℝ)) :=
      (vacl_clamp_meas.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun l => (hxm l).comp measurable_snd)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × (Fin s → ℝ)) (max 1 M)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine Integrable.of_bound (hcont.measurable.comp hmap).aestronglyMeasurable C (Eventually.of_forall fun q => ?_)
    refine hC (vaclClamp q.1, x q.2) ?_
    rw [mem_closedBall_zero_iff]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; exact (vacl_clamp_abs _).trans (le_max_left _ _)
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
      rw [Real.norm_eq_abs]; exact (hxM _ l).trans (le_max_right _ _)

end Term

end PCMMassGap
