-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitLaplace30B
import Mathlib

/-!
# Section 3, the canonical orbit: the expansion through order four at a fixed period

`laplace_expansion` is the ordinary Laplace expansion behind `StepModel.anchorLog`. The coefficients are the
numbers `expCoef μ vc wc k`, sums of connected expectations.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]

/-- The anchored factor and the other factors of one term. -/
def pickVW (vc wc : Fin 4 → Ω → ℝ) {n : ℕ} (js : Fin (n + 1) → Fin 4) : Fin (n + 1) → Ω → ℝ :=
  Fin.cons (vc (js 0)) fun t => wc (js t.succ)

/-- Total order of a term. The coefficient with index `j` has order `j + 1`. -/
def pickOrd {n : ℕ} (js : Fin (n + 1) → Fin 4) : ℕ := ∑ t, ((js t : ℕ) + 1)

/-- Coefficient of `g ^ k` in the expansion of the logarithm. -/
noncomputable def expCoef (μ : Measure Ω) (vc wc : Fin 4 → Ω → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range 4, ((-1) ^ n / (n + 1).factorial) *
    ∑ js : Fin (n + 1) → Fin 4, if pickOrd js = k then cexp μ (pickVW vc wc js) else 0

/-- Hypotheses of the expansion: `v g` and `w g` have expansions with polynomial coefficients on the region
`sm g`, the weight is integrable, and the complement of the region is reached only if `g N` is large. -/
structure LaplaceData (μ : Measure Ω) (N q : Ω → ℝ) (M : ℕ) (C g₀ R : ℝ) (sm : ℝ → Set Ω)
    (v w : ℝ → Ω → ℝ) (vc wc : Fin 4 → Ω → ℝ) : Prop where
  N_one : ∀ ω, 1 ≤ N ω
  q_nonneg : ∀ ω, 0 ≤ q ω
  int : ∀ k : ℕ, Integrable (fun ω => N ω ^ k * Real.exp (q ω)) μ
  N_meas : AEStronglyMeasurable N μ
  C_nonneg : 0 ≤ C
  g₀_pos : 0 < g₀
  g₀_le : g₀ ≤ 1
  R_nonneg : 0 ≤ R
  sm_meas : ∀ g, MeasurableSet (sm g)
  sm_far : ∀ g, 0 < g → g ≤ g₀ → ∀ ω ∉ sm g, 1 ≤ R * (g * N ω)
  v_meas : ∀ g, 0 < g → g ≤ g₀ → AEStronglyMeasurable (v g) μ
  w_meas : ∀ g, 0 < g → g ≤ g₀ → AEStronglyMeasurable (w g) μ
  vc_meas : ∀ j, AEStronglyMeasurable (vc j) μ
  wc_meas : ∀ j, AEStronglyMeasurable (wc j) μ
  vc_le : ∀ j ω, |vc j ω| ≤ C * N ω ^ M
  wc_le : ∀ j ω, |wc j ω| ≤ C * N ω ^ M
  v_exp : ∀ g, 0 < g → g ≤ g₀ → ∀ ω ∈ sm g,
    |v g ω - ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * vc j ω| ≤ C * (g ^ 5 * N ω ^ M)
  w_exp : ∀ g, 0 < g → g ≤ g₀ → ∀ ω ∈ sm g,
    |w g ω - ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * wc j ω| ≤ C * (g ^ 5 * N ω ^ M)
  w_le : ∀ g, 0 < g → g ≤ g₀ → ∀ ω ∈ sm g, |w g ω| ≤ q ω + C

/-- Comparison of an integral over a region with an integral over the whole space. -/
lemma setIntegral_compare {μ : Measure Ω} {f F X : Ω → ℝ} {s : Set Ω} (hs : MeasurableSet s)
    (hf : AEStronglyMeasurable f μ) (hF : Integrable F μ) (hX : Integrable X μ)
    (h1 : ∀ ω ∈ s, |f ω - F ω| ≤ X ω) (h2 : ∀ ω ∉ s, |F ω| ≤ X ω) :
    Integrable (s.indicator f) μ ∧ |∫ ω in s, f ω ∂μ - ∫ ω, F ω ∂μ| ≤ ∫ ω, X ω ∂μ := by
  have hdiff : ∀ ω, |s.indicator f ω - F ω| ≤ X ω := fun ω => by
    by_cases h : ω ∈ s
    · rw [Set.indicator_of_mem h]; exact h1 ω h
    · rw [Set.indicator_of_notMem h, zero_sub, abs_neg]; exact h2 ω h
  have hd : Integrable (fun ω => s.indicator f ω - F ω) μ :=
    hX.mono' ((hf.indicator hs).sub hF.1) (Filter.Eventually.of_forall hdiff)
  have hi : Integrable (s.indicator f) μ := by
    have := hd.add hF
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp
  refine ⟨hi, ?_⟩
  rw [← integral_indicator hs, ← integral_sub hi hF]
  exact norm_integral_le_of_norm_le (f := fun ω => s.indicator f ω - F ω) hX
    (Filter.Eventually.of_forall hdiff)

/-- Bound of the connected parts through order three. -/
lemma cardUrsell_bound (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ → ℝ, (∀ n < 4, |a n| ≤ K) →
    (∀ n < 4, |b n| ≤ K) → ∀ n < 4, |cardUrsell a b n| ≤ C := by
  let Q : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun p =>
    |p.1 0| + |p.1 1 - p.1 0 * p.2 1| +
      |p.1 2 - p.1 0 * p.2 2 - 2 * (p.1 1 - p.1 0 * p.2 1) * p.2 1| +
      |p.1 3 - p.1 0 * p.2 3 - 3 * (p.1 1 - p.1 0 * p.2 1) * p.2 2 -
        3 * (p.1 2 - p.1 0 * p.2 2 - 2 * (p.1 1 - p.1 0 * p.2 1) * p.2 1) * p.2 1|
  have hQ : Continuous Q := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin 4 → ℝ) × (Fin 4 → ℝ)) |K|).exists_bound_of_continuousOn
    hQ.continuousOn
  refine ⟨|C|, abs_nonneg _, fun a b ha hb n hn => ?_⟩
  have hmem : ((fun i : Fin 4 => a i, fun i : Fin 4 => b i) : (Fin 4 → ℝ) × (Fin 4 → ℝ)) ∈
      Metric.closedBall 0 |K| := by
    rw [mem_closedBall_zero_iff]
    refine max_le ?_ ?_
    · exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => (ha i i.isLt).trans (le_abs_self K)
    · exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => (hb i i.isLt).trans (le_abs_self K)
  have h := (hC _ hmem).trans (le_abs_self C)
  have h' := (le_abs_self _).trans h
  simp only [Q] at h'
  have e0 : cardUrsell a b 0 = a 0 := cardUrsell_zero a b
  have e1 := cardUrsell_one a b
  have e2 := cardUrsell_two a b
  have e3 := cardUrsell_three a b
  have p0 := abs_nonneg (cardUrsell a b 0)
  have p1 := abs_nonneg (cardUrsell a b 1)
  have p2 := abs_nonneg (cardUrsell a b 2)
  have p3 := abs_nonneg (cardUrsell a b 3)
  have hs : |cardUrsell a b 0| + |cardUrsell a b 1| + |cardUrsell a b 2| + |cardUrsell a b 3| ≤ |C| := by
    rw [e0, e1, e2, e3]; exact h'
  interval_cases n <;> linarith

namespace LaplaceData

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {N q : Ω → ℝ} {M : ℕ} {C g₀ R : ℝ}
  {sm : ℝ → Set Ω} {v w : ℝ → Ω → ℝ} {vc wc : Fin 4 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
lemma int_pow (h : LaplaceData μ N q M C g₀ R sm v w vc wc) (k : ℕ) :
    Integrable (fun ω => N ω ^ k) μ :=
  (h.int k).mono' (h.N_meas.pow k) (Filter.Eventually.of_forall fun ω => by
    have h1 : 0 ≤ N ω ^ k := pow_nonneg (zero_le_one.trans (h.N_one ω)) k
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact le_mul_of_one_le_right h1 (Real.one_le_exp (h.q_nonneg ω)))

/-- The polynomial `∑ g ^ (j + 1) c j`. -/
def poly (c : Fin 4 → Ω → ℝ) (g : ℝ) (ω : Ω) : ℝ := ∑ j : Fin 4, g ^ ((j : ℕ) + 1) * c j ω

omit [MeasurableSpace Ω] in
lemma abs_poly_le {c : Fin 4 → Ω → ℝ} (hc : ∀ j ω, |c j ω| ≤ C * N ω ^ M) {g : ℝ} (hg : 0 ≤ g)
    (hg1 : g ≤ 1) (hC : 0 ≤ C) (hN : ∀ ω, 1 ≤ N ω) (ω : Ω) :
    |poly c g ω| ≤ 4 * C * (g * N ω ^ M) := by
  unfold poly
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hNM : 0 ≤ N ω ^ M := pow_nonneg (zero_le_one.trans (hN ω)) M
  calc ∑ j : Fin 4, |g ^ ((j : ℕ) + 1) * c j ω| ≤ ∑ _j : Fin 4, C * (g * N ω ^ M) :=
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hg _)]
          calc _ ≤ g * (C * N ω ^ M) := mul_le_mul
                ((pow_le_pow_of_le_one hg hg1 (by omega : 1 ≤ (j : ℕ) + 1)).trans (by simp))
                (hc j ω) (abs_nonneg _) hg
            _ = _ := by ring
    _ = _ := by simp; ring

omit [IsProbabilityMeasure μ] in
lemma aesm_poly {c : Fin 4 → Ω → ℝ} (hc : ∀ j, AEStronglyMeasurable (c j) μ) (g : ℝ) :
    AEStronglyMeasurable (poly c g) μ :=
  Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hc j).const_mul _

/-- The connected expectation of the polynomials, expanded in the order. -/
lemma cardUrsell_eq_sum (h : LaplaceData μ N q M C g₀ R sm v w vc wc) {g : ℝ} (hg : 0 ≤ g)
    (hg1 : g ≤ 1) (n : ℕ) :
    cardUrsell (fun k => ∫ ω, poly vc g ω * poly wc g ω ^ k ∂μ) (fun k => ∫ ω, poly wc g ω ^ k ∂μ) n =
      ∑ js : Fin (n + 1) → Fin 4, g ^ pickOrd js * cexp μ (pickVW vc wc js) := by
  have hC := h.C_nonneg
  let f : Fin (n + 1) → Ω → ℝ := Fin.cons (poly vc g) fun _ => poly wc g
  have h1 : cexp μ f = cardUrsell (fun k => ∫ ω, poly vc g ω * poly wc g ω ^ k ∂μ)
      (fun k => ∫ ω, poly wc g ω ^ k ∂μ) n := by
    unfold cexp
    have := ursell_of_card (τ := Fin n)
      (N := fun S => ∫ ω, f 0 ω * ∏ t ∈ S, f t.succ ω ∂μ) (D := fun S => ∫ ω, ∏ t ∈ S, f t.succ ω ∂μ)
      (a := fun k => ∫ ω, poly vc g ω * poly wc g ω ^ k ∂μ) (b := fun k => ∫ ω, poly wc g ω ^ k ∂μ)
      (by simp) (fun S => by simp [f]) (fun S => by simp [f]) Finset.univ
    simpa using this
  rw [← h1]
  -- all factors are bounded by a multiple of a power of `N`
  set H : Ω → ℝ := fun ω => (4 * C + 1) * N ω ^ M with hH
  have hN0 : ∀ ω, 1 ≤ N ω ^ M := fun ω => one_le_pow₀ (h.N_one ω)
  have hH1 : ∀ ω, 1 ≤ H ω := fun ω => one_le_mul_of_one_le_of_one_le (by linarith) (hN0 ω)
  have hHint : Integrable (fun ω => H ω ^ (n + 1)) μ := by
    have h2 := (h.int_pow (M * (n + 1))).const_mul ((4 * C + 1) ^ (n + 1))
    refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [H, mul_pow, pow_mul]
  have hpoly : ∀ {c : Fin 4 → Ω → ℝ}, (∀ j, AEStronglyMeasurable (c j) μ) →
      (∀ j ω, |c j ω| ≤ C * N ω ^ M) → poly c g ∈ BddBy μ H := fun {c} hcm hc =>
    ⟨aesm_poly hcm g, fun ω => (abs_poly_le hc hg hg1 hC h.N_one ω).trans (by
      have e1 : g * N ω ^ M ≤ N ω ^ M := mul_le_of_le_one_left (by linarith [hN0 ω]) hg1
      have e2 := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ 4 * C)
      simp only [H]; linarith [hN0 ω])⟩
  have hcoef : ∀ {c : Fin 4 → Ω → ℝ}, (∀ j, AEStronglyMeasurable (c j) μ) →
      (∀ j ω, |c j ω| ≤ C * N ω ^ M) → ∀ j, c j ∈ BddBy μ H := fun {c} hcm hc j =>
    ⟨hcm j, fun ω => (hc j ω).trans (mul_le_mul_of_nonneg_right (by linarith)
      (by linarith [hN0 ω]))⟩
  let G : ∀ _t : Fin (n + 1), Fin 4 → Ω → ℝ := Fin.cons vc fun _ => wc
  have hs := hasSum_cexp (μ := μ) (κ := fun _ => Fin 4) (f := f) (g := G)
    (a := fun _ j => g ^ ((j : ℕ) + 1)) hH1 hHint
    (fun t => by
      refine Fin.cases ?_ (fun t => ?_) t
      · exact hpoly h.vc_meas h.vc_le
      · exact hpoly h.wc_meas h.wc_le)
    (fun t j => by
      refine Fin.cases ?_ (fun t => ?_) t
      · exact hcoef h.vc_meas h.vc_le j
      · exact hcoef h.wc_meas h.wc_le j)
    (fun t => Summable.of_finite) (fun t ω => by
      rw [tsum_fintype]
      refine Fin.cases ?_ (fun t => ?_) t
      · rfl
      · rfl)
  rw [← hs.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun js _ => ?_
  have e1 : ∏ t, g ^ ((js t : ℕ) + 1) = g ^ pickOrd js := by
    rw [Finset.prod_pow_eq_pow_sum]; rfl
  have e2 : (fun t => G t (js t)) = pickVW vc wc js := by
    funext t
    exact Fin.cases rfl (fun t => rfl) t
  rw [e1, e2]

end LaplaceData

end PCMMassGap
