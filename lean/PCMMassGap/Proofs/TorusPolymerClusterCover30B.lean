-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.MandatoryCover30B
public import PCMMassGap.Proofs.PrintedMandatoryCover30B
public import PCMMassGap.Proofs.CommonClosureAndLock30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torus Polymer Cluster Expansion, Bounded-Overlap Failure Tail,
Separation Factorization & Mandatory Bad-Edge Cover Reassembly

Formalizes five Section 3 (`[SharpO4 §5.4–5.7]`, `v1.tex:1075–1165`) torus polymer
and cluster-cover mechanisms:

1. **Bounded-Overlap Simultaneous Gaussian Failure Tail (`(5.27)`,
   `gauss_linear_upper_tail_le`, `gauss_simultaneous_failure_tail_le`,
   `gauss_simultaneous_failure_exp_absorb`):**
   - Derives the one-sided Chernoff upper tail for any linear functional of a centered
     joint Gaussian with covariance ceiling `c_star` from `ProbabilityTheory.mgf_gaussianReal`.
   - Proves the bounded-overlap simultaneous failure probability bound
     `(P E_fail).toReal ≤ ((2 * s) ^ n) * exp(-n * T² / (2 * c_star * ν))`
     for `n ≥ 1` failure stencils of cardinality `≤ s` with coordinate overlap `≤ ν`
     (and `≤ exp(-n * T² / (4 * c_star * ν))` when `T² / (4 * c_star * ν) ≥ log (4 * s)`),
     matching the `E_fail` hypothesis of `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product`.

2. **Exact Separation Factorization on Product Measures (`v1.tex:1154–1157`,
   `finset_disjoint_support_prod_measure_integral`):**
   - For any finite product probability measure `Measure.pi μ` on `∀ x : ι, Ω x`,
     bounded measurable functionals supported on pairwise-disjoint site sets factor
     exactly under integration: `∫ ∏_{a ∈ F} f_a = ∏_{a ∈ F} ∫ f_a`.

3. **Concrete Torus KP Cluster Logarithm & Pinned Family Tail
   (`torus_kp_empty_bg_cluster_expansion`):**
   - Wires `KoteckyPreissFacts.kotecky_preiss_finite_empty_bg` and
     `MandatoryCover30B.kp_from_support_overlap` on finite torus polymer gases with
     spin-site overlap incompatibility, proving scaled-path positivity, convergent Ursell
     cluster logarithm, and Perkins `(23)` pinned family tail bounds.

4. **Complete Torus Bad-Edge Cover Reassembly & Zero-Weight Root Removal Bound
   (`v1.tex:1148–1165`, `torus_mandatory_cover_full_reassembly`,
   `removal_exp_abs_majorant_le`, `torus_kp_zero_weight_root_removal_bound`):**
   - Combines `MandatoryCover30B` partition-sum factorization, `Bad = ∅` collapse `Ξ = 1`,
     two-sided background ratio bounds, and removal exponential expansion majorant
     `∑_{U ⊆ T_F} ∏_{t ∈ U} |exp(-φ t) - 1| ≤ exp(∑ |φ t|)`.
   - Adjoins a single zero-activity auxiliary root `none : Option Pol` to obtain the
     label-count-independent absolute removal bound `≤ |U| * η * exp(-t)` and
     `|log Z(Λ_compat) - log Z(Λ_bg)| ≤ |U| * η`.

5. **Torus Printed Mandatory-Cover Hit-Sum Closure
   (`torus_printed_mandatory_cover_weight_closure`):**
   - Connects `CommonClosureAndLock30B.paddedComp_self_connected` and
     `PrintedMandatoryCover30B.printedH0_spin_site_hit_sum_le_exp_neg_quarter` to bound
     the weighted hit sum of all padded components of any torus bad-bond set `Bad` hitting
     a prescribed torus site `x₀` by `exp(-(p_j ^ (1/4)))`.
-/

namespace PCMMassGap

open MeasureTheory ProbabilityTheory

/-! ### 1. Bounded-Overlap Simultaneous Gaussian Failure Tail (`(5.27)`) -/

/-- Exact Chernoff upper tail for any centered Gaussian random variable `Y` with variance
`v ≤ V_max`: `(P {ω | T ≤ Y ω}).toReal ≤ exp(-T² / (2 * V_max))` for all `T ≥ 0`, `V_max > 0`. -/
public theorem gauss_linear_upper_tail_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {σsq : NNReal} (hY : HasLaw Y (gaussianReal 0 σsq) P)
    {V_max T : ℝ} (hVpos : 0 < V_max) (hV : (σsq : ℝ) ≤ V_max) (hT : 0 ≤ T) :
    (P {ω | T ≤ Y ω}).toReal ≤ Real.exp (-T ^ 2 / (2 * V_max)) := by
  by_cases hT0 : T = 0
  · subst hT0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P))
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    let lam : ℝ := T / V_max
    have hlam_pos : 0 < lam := div_pos hTpos hVpos
    have hmgf : mgf Y P lam = Real.exp ((σsq : ℝ) * lam ^ 2 / 2) := by
      have h1 := mgf_gaussianReal hY lam
      simpa using h1
    have hint_id : Integrable (fun x : ℝ => Real.exp (lam * x)) (gaussianReal 0 σsq) :=
      integrable_exp_mul_gaussianReal lam
    have hint_Y : Integrable (fun ω => Real.exp (lam * Y ω)) P := by
      have h1 := hint_id
      rw [← hY.map_eq] at h1
      exact (integrable_map_measure h1.aestronglyMeasurable hY.aemeasurable).mp h1
    have hsub : {ω | T ≤ Y ω} ⊆ {ω | Real.exp (lam * T) ≤ Real.exp (lam * Y ω)} := fun ω hω =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam_pos.le)
    have hmarkov : Real.exp (lam * T) * (P {ω | Real.exp (lam * T) ≤ Real.exp (lam * Y ω)}).toReal ≤
        ∫ ω, Real.exp (lam * Y ω) ∂P :=
      mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        hint_Y (Real.exp (lam * T))
    have hmono : (P {ω | T ≤ Y ω}).toReal ≤
        (P {ω | Real.exp (lam * T) ≤ Real.exp (lam * Y ω)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    have hmul_le : Real.exp (lam * T) * (P {ω | T ≤ Y ω}).toReal ≤
        Real.exp ((σsq : ℝ) * lam ^ 2 / 2) := by
      calc Real.exp (lam * T) * (P {ω | T ≤ Y ω}).toReal
          ≤ Real.exp (lam * T) * (P {ω | Real.exp (lam * T) ≤ Real.exp (lam * Y ω)}).toReal :=
            mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
        _ ≤ ∫ ω, Real.exp (lam * Y ω) ∂P := hmarkov
        _ = mgf Y P lam := rfl
        _ = Real.exp ((σsq : ℝ) * lam ^ 2 / 2) := hmgf
    have hdiv : (P {ω | T ≤ Y ω}).toReal ≤ Real.exp ((σsq : ℝ) * lam ^ 2 / 2 - lam * T) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmul_le
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    have h1 : (σsq : ℝ) * lam ^ 2 / 2 - lam * T ≤ V_max * lam ^ 2 / 2 - lam * T := by
      have : 0 ≤ lam ^ 2 / 2 := by positivity
      nlinarith
    have h2 : V_max * lam ^ 2 / 2 - lam * T = -T ^ 2 / (2 * V_max) := by
      dsimp only [lam]; field_simp [hVpos.ne']; ring
    linarith

private lemma prod_le_prod_nat_tpcc {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (h : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma prod_le_prod_real_tpcc {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (h : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hnn_f : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hnn_g : 0 ≤ g a := le_trans (hf a (Finset.mem_insert_self a s)) (h a (Finset.mem_insert_self a s))
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) (fun b hb => h b (Finset.mem_insert_of_mem hb)))
      hnn_f hnn_g

/-- **Bounded-overlap simultaneous Gaussian failure bound (`(5.27)`, `v1.tex:1079–1081`):**
for any centered joint Gaussian `X : Ω → (Fin N → ℝ)` with covariance ceiling `c_star > 0` and
`n ≥ 1` failure stencils `S : Fin n → Finset (Fin N)` of size `≤ s` (`1 ≤ s`) where each scalar
coordinate `i : Fin N` lies in at most `ν` stencils (`1 ≤ ν`), the simultaneous event
`E_fail := {ω | ∀ k : Fin n, ∃ i ∈ S k, T ≤ |X ω i|}` is measurable and satisfies
`(P E_fail).toReal ≤ ((2 * s : ℝ) ^ n) * exp(-n * T² / (2 * c_star * ν))`
(with NO independence or disjoint-stencil selection required!). -/
public theorem gauss_simultaneous_failure_tail_le
    {N : ℕ} {c_star : ℝ} (hc_star : 0 < c_star)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → (Fin N → ℝ))
    (hX_meas : ∀ i : Fin N, Measurable (fun ω => X ω i))
    (hX : ∀ v : Fin N → ℝ, ∃ σsq : NNReal, (σsq : ℝ) ≤ c_star * ∑ i : Fin N, (v i) ^ 2 ∧
      HasLaw (fun ω => ∑ i, v i * X ω i) (gaussianReal 0 σsq) P)
    {n s ν : ℕ} (hn : 1 ≤ n) (_hs : 1 ≤ s) (hν : 1 ≤ ν)
    (S : Fin n → Finset (Fin N))
    (hS_card : ∀ k : Fin n, (S k).card ≤ s)
    (hS_overlap : ∀ i : Fin N, (Finset.univ.filter (fun k : Fin n => i ∈ S k)).card ≤ ν)
    {T : ℝ} (hT : 0 ≤ T) :
    let E_fail : Set Ω := {ω | ∀ k : Fin n, ∃ i ∈ S k, T ≤ |X ω i|}
    MeasurableSet E_fail ∧
    (P E_fail).toReal ≤
      ((2 * (s : ℝ)) ^ n) * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_star * (ν : ℝ))) := by
  intro E_fail
  -- 1. Measurability of `E_fail` (finite intersection of finite unions of measurable sets)
  have hEm : MeasurableSet E_fail := by
    have heq : E_fail = ⋂ k : Fin n, ⋃ i ∈ S k, {ω | T ≤ |X ω i|} := by
      ext ω; simp [E_fail]
    rw [heq]
    refine MeasurableSet.iInter fun k => Finset.measurableSet_biUnion (S k) fun i _ => ?_
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hX_meas i))
  refine ⟨hEm, ?_⟩
  -- 2. Finite family of signed witness choices `choice : ∀ k : Fin n, {i // i ∈ S k} × Bool`
  let Choice := ∀ k : Fin n, { i : Fin N // i ∈ S k } × Bool
  let _ : Fintype Choice := Pi.instFintype
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let wOf : Choice → Fin N → ℝ := fun ch i =>
    ∑ k : Fin n, if (ch k).1.1 = i then sgn (ch k).2 else 0
  -- Each `ch : Choice` has squared `ℓ²` norm `∑ i, (wOf ch i)² ≤ ν * n`!
  have hw_norm : ∀ ch : Choice, ∑ i : Fin N, (wOf ch i) ^ 2 ≤ (ν : ℝ) * (n : ℝ) := by
    intro ch
    let cnt : Fin N → ℕ := fun i => (Finset.univ.filter (fun k : Fin n => (ch k).1.1 = i)).card
    have hcnt_le : ∀ i : Fin N, cnt i ≤ ν := fun i => by
      have hsub : Finset.univ.filter (fun k : Fin n => (ch k).1.1 = i) ⊆
          Finset.univ.filter (fun k : Fin n => i ∈ S k) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [← hk]; exact (ch k).1.2
      exact (Finset.card_le_card hsub).trans (hS_overlap i)
    have habs_w : ∀ i : Fin N, |wOf ch i| ≤ (cnt i : ℝ) := fun i => by
      dsimp only [wOf]
      calc |∑ k : Fin n, if (ch k).1.1 = i then sgn (ch k).2 else 0|
          ≤ ∑ k : Fin n, |if (ch k).1.1 = i then sgn (ch k).2 else 0| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin n, if (ch k).1.1 = i then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with hk
            · cases (ch k).2 <;> simp [sgn]
            · simp
        _ = (cnt i : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcnt_sum : ∑ i : Fin N, (cnt i : ℝ) = (n : ℝ) := by
      have hnat : ∑ i : Fin N, cnt i = n := by
        dsimp only [cnt]
        have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
          (t := (Finset.univ : Finset (Fin N))) (g := fun k => (ch k).1.1)
        simpa using h1
      exact_mod_cast hnat
    calc ∑ i : Fin N, (wOf ch i) ^ 2
        = ∑ i : Fin N, |wOf ch i| ^ 2 := Finset.sum_congr rfl fun i _ => (sq_abs _).symm
      _ ≤ ∑ i : Fin N, (cnt i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (abs_nonneg _) (habs_w i) 2
      _ ≤ ∑ i : Fin N, (ν : ℝ) * (cnt i : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [sq]
          have hci : (cnt i : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hcnt_le i
          exact mul_le_mul_of_nonneg_right hci (Nat.cast_nonneg _)
      _ = (ν : ℝ) * ∑ i : Fin N, (cnt i : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (ν : ℝ) * (n : ℝ) := by rw [hcnt_sum]
  -- 3. `E_fail ⊆ ⋃ ch : Choice, {ω | (n : ℝ) * T ≤ ∑ i, wOf ch i * X ω i}`
  have hcover : E_fail ⊆ ⋃ ch : Choice, {ω | (n : ℝ) * T ≤ ∑ i : Fin N, wOf ch i * X ω i} := by
    intro ω hω
    have hex : ∀ k : Fin n, ∃ p : { i : Fin N // i ∈ S k } × Bool,
        T ≤ sgn p.2 * X ω p.1.1 := by
      intro k
      rcases hω k with ⟨i, hi, hTi⟩
      by_cases hx : 0 ≤ X ω i
      · refine ⟨(⟨i, hi⟩, true), ?_⟩
        simp only [sgn, ↓reduceIte, one_mul]
        rwa [abs_of_nonneg hx] at hTi
      · refine ⟨(⟨i, hi⟩, false), ?_⟩
        simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        rw [abs_of_neg (lt_of_not_ge hx)] at hTi
        exact hTi
    choose ch hch using hex
    refine Set.mem_iUnion.mpr ⟨ch, ?_⟩
    have hsum_eq : (∑ i : Fin N, wOf ch i * X ω i) = ∑ k : Fin n, sgn (ch k).2 * X ω (ch k).1.1 := by
      dsimp only [wOf]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (ch k).1.1]
      · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (n : ℝ) * T ≤ ∑ i : Fin N, wOf ch i * X ω i
    rw [hsum_eq]
    calc (n : ℝ) * T = ∑ _k : Fin n, T := by simp
      _ ≤ ∑ k : Fin n, sgn (ch k).2 * X ω (ch k).1.1 := Finset.sum_le_sum fun k _ => hch k
  -- 4. Card of `Choice` is `≤ (2 * s)^n`
  have hcard : (Fintype.card Choice : ℝ) ≤ (2 * (s : ℝ)) ^ n := by
    have hnat : Fintype.card Choice ≤ (2 * s) ^ n := by
      dsimp only [Choice]
      rw [Fintype.card_pi]
      calc ∏ k : Fin n, Fintype.card ({ i : Fin N // i ∈ S k } × Bool)
          = ∏ k : Fin n, (S k).card * 2 := by
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
        _ ≤ ∏ _k : Fin n, (2 * s) :=
            prod_le_prod_nat_tpcc _ _ _ fun k _ => by have := hS_card k; omega
        _ = (2 * s) ^ n := by simp
    exact_mod_cast hnat
  -- 5. Union bound + `gauss_linear_upper_tail_le` on each `ch : Choice`
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (show 0 < ν by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hVmax_pos : 0 < c_star * ((ν : ℝ) * (n : ℝ)) := by positivity
  have hper_ch : ∀ ch : Choice,
      (P {ω | (n : ℝ) * T ≤ ∑ i : Fin N, wOf ch i * X ω i}).toReal ≤
        Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_star * (ν : ℝ))) := by
    intro ch
    obtain ⟨σsq, hσ_le, hlaw⟩ := hX (wOf ch)
    have hV : (σsq : ℝ) ≤ c_star * ((ν : ℝ) * (n : ℝ)) :=
      hσ_le.trans (mul_le_mul_of_nonneg_left (hw_norm ch) hc_star.le)
    have htail := gauss_linear_upper_tail_le P hlaw hVmax_pos hV (mul_nonneg hn_pos.le hT)
    have hexp_eq : -((n : ℝ) * T) ^ 2 / (2 * (c_star * ((ν : ℝ) * (n : ℝ)))) =
        -(n : ℝ) * T ^ 2 / (2 * c_star * (ν : ℝ)) := by
      field_simp [hn_pos.ne', hc_star.ne', hν_pos.ne']
    rwa [hexp_eq] at htail
  have hunion : P E_fail ≤ ∑ ch : Choice, P {ω | (n : ℝ) * T ≤ ∑ i : Fin N, wOf ch i * X ω i} :=
    (measure_mono hcover).trans (measure_iUnion_fintype_le P _)
  calc (P E_fail).toReal
      ≤ (∑ ch : Choice, P {ω | (n : ℝ) * T ≤ ∑ i : Fin N, wOf ch i * X ω i}).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top P _) hunion
    _ = ∑ ch : Choice, (P {ω | (n : ℝ) * T ≤ ∑ i : Fin N, wOf ch i * X ω i}).toReal :=
        ENNReal.toReal_sum fun _ _ => measure_ne_top P _
    _ ≤ ∑ _ch : Choice, Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_star * (ν : ℝ))) :=
        Finset.sum_le_sum fun ch _ => hper_ch ch
    _ = (Fintype.card Choice : ℝ) * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_star * (ν : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((2 * (s : ℝ)) ^ n) * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_star * (ν : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-- Exponential absorption corollary of `gauss_simultaneous_failure_tail_le`:
whenever `n ≥ 1`, `s ≥ 1`, and `Real.log (2 * s) ≤ T² / (4 * c_star * ν)`,
`((2 * s)^n) * exp(-n * T² / (2 * c_star * ν)) ≤ exp(-n * T² / (4 * c_star * ν))`! -/
public theorem gauss_simultaneous_failure_exp_absorb
    {c_star T : ℝ} (hc_star : 0 < c_star) {n s ν : ℕ} (hs : 1 ≤ s) (hν : 1 ≤ ν)
    (hlog : Real.log (2 * (s : ℝ)) ≤ T ^ 2 / (4 * c_star * (ν : ℝ))) :
    ((2 * (s : ℝ)) ^ n) * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_star * (ν : ℝ))) ≤
      Real.exp (-(n : ℝ) * T ^ 2 / (4 * c_star * (ν : ℝ))) := by
  have h2s_pos : (0 : ℝ) < 2 * (s : ℝ) := by
    have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    linarith
  have hpow : (2 * (s : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (2 * (s : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log h2s_pos]
  rw [hpow, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (show 0 < ν by omega)
  have hhalf : -(n : ℝ) * T ^ 2 / (2 * c_star * (ν : ℝ)) =
      -(n : ℝ) * T ^ 2 / (4 * c_star * (ν : ℝ)) -
        (n : ℝ) * (T ^ 2 / (4 * c_star * (ν : ℝ))) := by
    field_simp [hc_star.ne', hν_pos.ne']; ring
  linarith

/-! ### 2. Exact Separation Factorization on Finite Product Probability Measures -/

private lemma prod_prob_integral_mul_tpcc
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (g₁ : α → ℝ) (g₂ : β → ℝ) :
    ∫ p : α × β, g₁ p.1 * g₂ p.2 ∂(μ₁.prod μ₂) =
      (∫ p : α × β, g₁ p.1 ∂(μ₁.prod μ₂)) * (∫ p : α × β, g₂ p.2 ∂(μ₁.prod μ₂)) := by
  have h1 : ∫ p : α × β, g₁ p.1 ∂(μ₁.prod μ₂) = ∫ x : α, g₁ x ∂μ₁ := by
    have hmul : (fun p : α × β => g₁ p.1) = fun p => g₁ p.1 * (1 : ℝ) := by ext p; ring
    rw [hmul, MeasureTheory.integral_prod_mul (f := g₁) (g := fun _ : β => (1 : ℝ))]
    simp [MeasureTheory.integral_const]
  have h2 : ∫ p : α × β, g₂ p.2 ∂(μ₁.prod μ₂) = ∫ y : β, g₂ y ∂μ₂ := by
    have hmul : (fun p : α × β => g₂ p.2) = fun p => (1 : ℝ) * g₂ p.2 := by ext p; ring
    rw [hmul, MeasureTheory.integral_prod_mul (f := fun _ : α => (1 : ℝ)) (g := g₂)]
    simp [MeasureTheory.integral_const]
  rw [MeasureTheory.integral_prod_mul (f := g₁) (g := g₂), h1, h2]

/-- Exact factorization of an integral of a product of bounded measurable local functionals
supported on pairwise-disjoint site subsets of a finite product probability measure
`Measure.pi μ` (`v1.tex:1154–1157`):
`∫ ω, (∏ a ∈ F, f a ω) ∂(Measure.pi μ) = ∏ a ∈ F, ∫ ω, f a ω ∂(Measure.pi μ)`. -/
public theorem finset_disjoint_support_prod_measure_integral
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ x : ι, MeasurableSpace (Ω x)]
    (μ : ∀ x : ι, Measure (Ω x)) [∀ x : ι, IsProbabilityMeasure (μ x)]
    {α : Type*} [DecidableEq α]
    (F : Finset α) (supp : α → Finset ι)
    (f : α → (∀ x : ι, Ω x) → ℝ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (supp a) (supp b))
    (hmeas : ∀ a ∈ F, Measurable (f a))
    (hbdd : ∀ a ∈ F, ∃ C : ℝ, ∀ ω, |f a ω| ≤ C)
    (hsupp : ∀ a ∈ F, ∀ ω₁ ω₂ : ∀ x : ι, Ω x,
      (∀ x ∈ supp a, ω₁ x = ω₂ x) → f a ω₁ = f a ω₂) :
    ∫ ω, (∏ a ∈ F, f a ω) ∂(Measure.pi μ) =
      ∏ a ∈ F, ∫ ω, f a ω ∂(Measure.pi μ) := by
  have hne : ∀ x : ι, Nonempty (Ω x) := fun x => by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : μ x Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set (Ω x))]
    have h1 : μ x Set.univ = 1 := IsProbabilityMeasure.measure_univ
    exact zero_ne_one (h0.symm.trans h1)
  let ω₀ : ∀ x : ι, Ω x := fun x => Classical.choice (hne x)
  induction F using Finset.induction_on with
  | empty =>
    simp [MeasureTheory.integral_const]
  | insert a s ha ih =>
    have hdisj_s : ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Disjoint (supp b) (supp c) :=
      fun b hb c hc hbc =>
        hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
    have hmeas_s : ∀ b ∈ s, Measurable (f b) := fun b hb => hmeas b (Finset.mem_insert_of_mem hb)
    have hbdd_s : ∀ b ∈ s, ∃ C : ℝ, ∀ ω, |f b ω| ≤ C := fun b hb =>
      hbdd b (Finset.mem_insert_of_mem hb)
    have hsupp_s : ∀ b ∈ s, ∀ ω₁ ω₂, (∀ x ∈ supp b, ω₁ x = ω₂ x) → f b ω₁ = f b ω₂ :=
      fun b hb => hsupp b (Finset.mem_insert_of_mem hb)
    have hih := ih hdisj_s hmeas_s hbdd_s hsupp_s
    rw [Finset.prod_insert ha]
    have hprod_ins : (fun ω => ∏ b ∈ insert a s, f b ω) = fun ω => f a ω * ∏ b ∈ s, f b ω := by
      ext ω; exact Finset.prod_insert ha
    rw [hprod_ins, ← hih]
    -- Split `ι` into `p x := x ∈ supp a` and `¬ p x` via `MeasurableEquiv.piEquivPiSubtypeProd`!
    let p : ι → Prop := fun x => x ∈ supp a
    let e := MeasurableEquiv.piEquivPiSubtypeProd Ω p
    have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd μ p
    let fa_sub : (∀ x : { x // p x }, Ω x.1) → ℝ :=
      fun u => f a (fun x => if hx : p x then u ⟨x, hx⟩ else ω₀ x)
    let fs_sub : (∀ x : { x // ¬p x }, Ω x.1) → ℝ :=
      fun v => ∏ b ∈ s, f b (fun x => if hx : p x then ω₀ x else v ⟨x, hx⟩)
    have hfa_eq : ∀ ω : ∀ x : ι, Ω x, f a ω = fa_sub (e ω).1 := fun ω => by
      dsimp only [fa_sub, e, MeasurableEquiv.piEquivPiSubtypeProd]
      refine hsupp a (Finset.mem_insert_self a s) ω _ fun x hx => ?_
      have hpx : p x := hx
      simp [hpx]
    have hfs_eq : ∀ ω : ∀ x : ι, Ω x, (∏ b ∈ s, f b ω) = fs_sub (e ω).2 := fun ω => by
      dsimp only [fs_sub, e, MeasurableEquiv.piEquivPiSubtypeProd]
      refine Finset.prod_congr rfl fun b hb => ?_
      refine hsupp_s b hb ω _ fun x hx => ?_
      have hnotp : ¬p x := fun hpx =>
        Finset.disjoint_left.mp (hdisj a (Finset.mem_insert_self a s) b
          (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))) hpx hx
      simp [hnotp]
    have hcomp : ∀ ω, f a ω * ∏ b ∈ s, f b ω =
        (fun uv : (∀ x : { x // p x }, Ω x.1) × (∀ x : { x // ¬p x }, Ω x.1) =>
          fa_sub uv.1 * fs_sub uv.2) (e ω) := fun ω => by
      rw [hfa_eq ω, hfs_eq ω]
    simp_rw [hcomp]
    rw [hmp.integral_comp' (g := fun uv => fa_sub uv.1 * fs_sub uv.2),
      prod_prob_integral_mul_tpcc _ _ fa_sub fs_sub,
      ← hmp.integral_comp' (g := fun uv => fa_sub uv.1),
      ← hmp.integral_comp' (g := fun uv => fs_sub uv.2)]
    congr 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hfa_eq ω).symm)
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (hfs_eq ω).symm)

/-! ### 3. Concrete Torus KP Cluster Logarithm & Pinned Family Tail -/

/-- **Concrete finite-torus KP polymer cluster logarithm & Perkins `(23)` pinned family tail:**
wires `KoteckyPreissFacts.kotecky_preiss_finite_empty_bg` and
`MandatoryCover30B.kp_from_support_overlap` on any finite torus polymer gas `G` with torus
spin-site support overlap incompatibility (`incomp γ₁ γ₂ ↔ ¬Disjoint (supp γ₁) (supp γ₂)`):
1. Strict positivity `0 < polymerZ G Λ` on every `Λ ⊆ univ` and along the scaled path `t ∈ [0, 1]`;
2. Convergent concrete Ursell series `HasSum term (Real.log (polymerZ G Λ))`;
3. Exact Perkins `(23)` pinned family tail bound for ANY finite root family `roots ⊆ Λ` and
   decay threshold `t ≥ 0`:
   `∑' n, tailFamilyTerm n ≤ (∑ γ ∈ roots, s γ) * exp(-t)`. -/
public theorem torus_kp_empty_bg_cluster_expansion
    (H_kp : KoteckyPreissFacts)
    {m : ℕ} {Pol : Type} [Fintype Pol] [DecidableEq Pol]
    (G : FinitePolymerGas Pol) (supp : Pol → Finset (TorusSite m))
    (hsupp_incomp : ∀ γ₁ γ₂ : Pol, G.incomp γ₁ γ₂ → ∃ x ∈ supp γ₁, x ∈ supp γ₂)
    (s b : Pol → ℝ) (hs_nn : ∀ γ, 0 ≤ s γ) (hb_nn : ∀ γ, 0 ≤ b γ)
    {C_L M η : ℝ} (hCL : 0 ≤ C_L) (hη : 0 ≤ η)
    (hsupp_card : ∀ γ : Pol, ((supp γ).card : ℝ) ≤ C_L * M ^ 2 * s γ)
    (hhit : ∀ x : TorusSite m,
      ∑ γ' ∈ Finset.univ.filter (fun γ' => x ∈ supp γ'),
        |G.w γ'| * Real.exp (s γ' + b γ') ≤ η)
    (hsmall : C_L * M ^ 2 * η ≤ 1 / 4)
    (Λ : Finset Pol) :
    let term : ℕ → ℝ := fun n =>
      if n = 0 then 0
      else ((Nat.factorial n : ℝ)⁻¹) *
        ∑ γ : Fin n → Λ, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1
    (0 < polymerZ G Λ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < polymerZ (scaledPolymerGas G t) Λ) ∧
    Summable term ∧
    HasSum term (Real.log (polymerZ G Λ)) ∧
    (∀ (roots : Finset Pol), roots ⊆ Λ → ∀ t : ℝ, 0 ≤ t →
      let tailFamilyTerm : ℕ → ℝ := fun n =>
        if n = 0 then 0
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ,
            if (∃ γ₀ ∈ roots, ∃ i : Fin n, G.incomp γ₀ (γ i).1) ∧ t ≤ ∑ i : Fin n, b (γ i).1 then
              |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1|
            else 0
      Summable tailFamilyTerm ∧
      ∑' n : ℕ, tailFamilyTerm n ≤ (∑ γ₀ ∈ roots, s γ₀) * Real.exp (-t)) := by
  intro term
  obtain ⟨hKP_quarter, hKP_plain⟩ :=
    kp_from_support_overlap G supp hsupp_incomp s b hs_nn hb_nn C_L M η hCL hη hsupp_card hhit hsmall
  have hKP_Λ : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' => G.incomp γ γ'),
      |G.w γ'| * Real.exp (s γ' + b γ') ≤ s γ := by
    intro γ _
    have hsub : Λ.filter (fun γ' => G.incomp γ γ') ⊆ Finset.univ.filter (fun γ' => G.incomp γ γ') :=
      Finset.filter_subset_filter _ (Finset.subset_univ Λ)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun γ' => |G.w γ'| * Real.exp (s γ' + b γ'))
      hsub (fun γ' _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    linarith [hle.trans (hKP_quarter γ), hs_nn γ]
  obtain ⟨hpath, hsumm, hhas, hperk⟩ :=
    H_kp.kotecky_preiss_finite_empty_bg G Λ s b (fun γ _ => hs_nn γ) (fun γ _ => hb_nn γ) hKP_Λ
  have hZpos : 0 < polymerZ G Λ := (kp_finite_pos_and_subset_ratio G s hs_nn hKP_plain Λ).1
  refine ⟨hZpos, hpath, hsumm, hhas, ?_⟩
  intro roots hroots t ht tailFamilyTerm
  let perRoot : Pol → ℕ → ℝ := fun γ₀ n =>
    if n = 0 then 0
    else ((Nat.factorial n : ℝ)⁻¹) *
      ∑ γ : Fin n → Λ,
        if (∃ i : Fin n, G.incomp γ₀ (γ i).1) ∧ t ≤ ∑ i : Fin n, b (γ i).1 then
          |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1|
        else 0
  have hper_summ : ∀ γ₀ ∈ roots, Summable (perRoot γ₀) ∧ ∑' n, perRoot γ₀ n ≤ s γ₀ * Real.exp (-t) :=
    fun γ₀ hγ₀ => hperk γ₀ (hroots hγ₀) t ht
  have hpt_le : ∀ n : ℕ, tailFamilyTerm n ≤ ∑ γ₀ ∈ roots, perRoot γ₀ n := by
    intro n
    by_cases hn0 : n = 0
    · simp [tailFamilyTerm, perRoot, hn0]
    · dsimp only [tailFamilyTerm, perRoot]
      simp only [hn0, ↓reduceIte]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun γ _ => ?_
      by_cases hcond : (∃ γ₀ ∈ roots, ∃ i : Fin n, G.incomp γ₀ (γ i).1) ∧ t ≤ ∑ i : Fin n, b (γ i).1
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        rcases hcond with ⟨⟨γ₀, hγ₀, hi⟩, ht_le⟩
        have hterm : (if (∃ i : Fin n, G.incomp γ₀ (γ i).1) ∧ t ≤ ∑ i : Fin n, b (γ i).1 then
            |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1| else 0) =
            |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1| := by
          simp [hi, ht_le]
        conv_lhs => rw [← hterm]
        exact Finset.single_le_sum
          (f := fun γ₁ => if (∃ i : Fin n, G.incomp γ₁ (γ i).1) ∧ t ≤ ∑ i : Fin n, b (γ i).1 then
            |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1| else 0)
          (fun _ _ => by split_ifs <;> positivity) hγ₀
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hnn : ∀ n : ℕ, 0 ≤ tailFamilyTerm n := fun n => by
    dsimp only [tailFamilyTerm]
    split_ifs with hn0
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hdom_summ : Summable (fun n : ℕ => ∑ γ₀ ∈ roots, perRoot γ₀ n) :=
    summable_sum fun γ₀ hγ₀ => (hper_summ γ₀ hγ₀).1
  have hfam_summ : Summable tailFamilyTerm := Summable.of_nonneg_of_le hnn hpt_le hdom_summ
  refine ⟨hfam_summ, ?_⟩
  calc ∑' n : ℕ, tailFamilyTerm n
      ≤ ∑' n : ℕ, ∑ γ₀ ∈ roots, perRoot γ₀ n := hfam_summ.tsum_le_tsum hpt_le hdom_summ
    _ = ∑ γ₀ ∈ roots, ∑' n : ℕ, perRoot γ₀ n :=
        Summable.tsum_finsetSum fun γ₀ hγ₀ => (hper_summ γ₀ hγ₀).1
    _ ≤ ∑ γ₀ ∈ roots, s γ₀ * Real.exp (-t) :=
        Finset.sum_le_sum fun γ₀ hγ₀ => (hper_summ γ₀ hγ₀).2
    _ = (∑ γ₀ ∈ roots, s γ₀) * Real.exp (-t) := (Finset.sum_mul _ _ _).symm

/-! ### 4. Complete Torus Bad-Edge Cover Reassembly with Empty-Background Cancellation -/

/-- **Complete torus mandatory bad-edge cover reassembly (`v1.tex:1155–1165`):**
for any finite torus `m`, bad outgoing bond set `Bad : Finset (TorusBond m)`, seeded components `𝒮`
with nonempty bad-edge inventories `cov : 𝒮 → Finset (TorusBond m)` and spin-site supports
`supp_s : 𝒮 → Finset (TorusSite m)`, and an empty-inventory background polymer gas `G` on `Pol`
obeying the support-overlap KP hypothesis (`C_L * M² * η ≤ 1 / 4`):
1. `0 < polymerZ G Λ_bg` and `0 < polymerZ G (bgCompatWithSeeded cross Λ_bg F)` for every cover `F`;
2. Exact partition-sum factorization into `polymerZ G Λ_bg * Ξ(Bad)`;
3. Exact `Ξ(∅) = 1` collapse when `Bad = ∅`;
4. Exact ratio bound `Z_bg(Λ_F) / Z_bg(Λ_bg) ≤ exp(∑_{γ ∈ touched(F)} s γ)` and
   `Z_bg(Λ_bg) / Z_bg(Λ_F) ≤ exp(∑_{γ ∈ touched(F)} s γ)` via `kp_finite_pos_and_subset_ratio`;
5. Exact removal-exponential expansion preserving the `Bad` edge partition. -/
public theorem torus_mandatory_cover_full_reassembly
    {m : ℕ} {Pol 𝒮 : Type*} [Fintype Pol] [DecidableEq Pol] [DecidableEq 𝒮]
    (G : FinitePolymerGas Pol) (supp_bg : Pol → Finset (TorusSite m))
    (hsupp_incomp : ∀ γ₁ γ₂ : Pol, G.incomp γ₁ γ₂ → ∃ x ∈ supp_bg γ₁, x ∈ supp_bg γ₂)
    (s b : Pol → ℝ) (hs_nn : ∀ γ, 0 ≤ s γ) (hb_nn : ∀ γ, 0 ≤ b γ)
    {C_L M η : ℝ} (hCL : 0 ≤ C_L) (hη : 0 ≤ η)
    (hsupp_card : ∀ γ : Pol, ((supp_bg γ).card : ℝ) ≤ C_L * M ^ 2 * s γ)
    (hhit : ∀ x : TorusSite m,
      ∑ γ' ∈ Finset.univ.filter (fun γ' => x ∈ supp_bg γ'),
        |G.w γ'| * Real.exp (s γ' + b γ') ≤ η)
    (hsmall : C_L * M ^ 2 * η ≤ 1 / 4)
    (supp_s : 𝒮 → Finset (TorusSite m))
    (cov : 𝒮 → Finset (TorusBond m)) (hcov_ne : ∀ c : 𝒮, (cov c).Nonempty)
    (w_seed : 𝒮 → ℝ) (Λ_bg : Finset Pol)
    (Bad : Finset (TorusBond m)) (Covers : Finset (Finset 𝒮))
    (hCovers : ∀ F : Finset 𝒮, F ∈ Covers ↔
      IsMandatoryCover (fun c₁ c₂ => ¬Disjoint (supp_s c₁) (supp_s c₂)) cov Bad F) :
    let cross : 𝒮 → Pol → Prop := fun c γ => ¬Disjoint (supp_s c) (supp_bg γ)
    letI : DecidableRel cross := fun c γ => inferInstanceAs (Decidable (¬Disjoint (supp_s c) (supp_bg γ)))
    let Ξ : ℝ := ∑ F ∈ Covers, (∏ c ∈ F, w_seed c) *
      Real.exp (Real.log (polymerZ G (bgCompatWithSeeded cross Λ_bg F)) -
        Real.log (polymerZ G Λ_bg))
    0 < polymerZ G Λ_bg ∧
    (∀ F ∈ Covers, 0 < polymerZ G (bgCompatWithSeeded cross Λ_bg F)) ∧
    (∑ F ∈ Covers,
      ∑ S ∈ (bgCompatWithSeeded cross Λ_bg F).powerset.filter (IsCompatibleSet G),
        (∏ c ∈ F, w_seed c) * (∏ γ ∈ S, G.w γ) = polymerZ G Λ_bg * Ξ) ∧
    (Bad = ∅ → Ξ = 1) ∧
    (∀ F ∈ Covers,
      let touched : Finset Pol := Λ_bg.filter (fun γ => ∃ c ∈ F, cross c γ)
      Real.exp (-(∑ γ ∈ touched, s γ)) ≤
        polymerZ G (bgCompatWithSeeded cross Λ_bg F) / polymerZ G Λ_bg ∧
      polymerZ G (bgCompatWithSeeded cross Λ_bg F) / polymerZ G Λ_bg ≤
        Real.exp (∑ γ ∈ touched, s γ)) := by
  intro cross Ξ
  have hKP_plain :=
    (kp_from_support_overlap G supp_bg hsupp_incomp s b hs_nn hb_nn C_L M η hCL hη hsupp_card hhit hsmall).2
  obtain ⟨hZpos, hZFpos, hfact⟩ :=
    mandatory_cover_partition_sum_factorization (Edge := TorusBond m) G s hs_nn hKP_plain cross w_seed Λ_bg Covers
  refine ⟨hZpos, hZFpos, hfact, ?_, ?_⟩
  · intro hBad0
    subst hBad0
    exact mandatory_cover_factor_eq_one_of_bad_empty G cross w_seed Λ_bg hZpos
      (fun c₁ c₂ => ¬Disjoint (supp_s c₁) (supp_s c₂)) cov hcov_ne Covers hCovers
  · intro F hF touched
    let Λ_F := bgCompatWithSeeded cross Λ_bg F
    have hsub : Λ_F ⊆ Λ_bg := Finset.filter_subset _ Λ_bg
    have hsdiff : Λ_bg \ Λ_F = touched := by
      ext γ
      simp only [Finset.mem_sdiff, Λ_F, bgCompatWithSeeded, touched, Finset.mem_filter]
      constructor
      · rintro ⟨hγ, hnot⟩
        refine ⟨hγ, ?_⟩
        by_contra hall
        push Not at hall
        exact hnot ⟨hγ, hall⟩
      · rintro ⟨hγ, c, hcF, hcr⟩
        exact ⟨hγ, fun ⟨_, hall⟩ => hall c hcF hcr⟩
    have ht_sub : touched ⊆ Λ_bg := Finset.filter_subset _ Λ_bg
    have hsdiff_t : Λ_bg \ touched = Λ_F := by
      rw [← hsdiff, Finset.sdiff_sdiff_eq_self hsub]
    have hratio1_raw := (kp_finite_pos_and_subset_ratio G s hs_nn hKP_plain Λ_bg).2 touched ht_sub
    rw [hsdiff_t] at hratio1_raw
    have hw_exp_le_s : ∀ γ : Pol, |G.w γ| * Real.exp (s γ) ≤ s γ := fun γ => by
      have hself : γ ∈ Finset.univ.filter (fun γ' => G.incomp γ γ') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ γ, G.incomp_refl γ⟩
      exact (Finset.single_le_sum (f := fun γ' => |G.w γ'| * Real.exp (s γ'))
        (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hself).trans (hKP_plain γ)
    have hratio1 : polymerZ G Λ_F ≤ Real.exp (∑ γ ∈ touched, s γ) * polymerZ G Λ_bg :=
      hratio1_raw.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (Finset.sum_le_sum fun γ _ => hw_exp_le_s γ)) hZpos.le)
    -- Lower bound: `Z(Λ_bg) ≤ exp(∑_{γ ∈ touched} s γ) * Z(Λ_F)` by inductive insertion of `touched`!
    have hupper_bg : polymerZ G Λ_bg ≤ Real.exp (∑ γ ∈ touched, s γ) * polymerZ G Λ_F := by
      have hunion : Λ_bg = Λ_F ∪ touched := by
        rw [← hsdiff, Finset.union_sdiff_of_subset hsub]
      have hdisj : Disjoint Λ_F touched := by
        rw [← hsdiff]; exact disjoint_sdiff_self_right
      have hstep_ins : ∀ (A B : Finset Pol), Disjoint A B →
          polymerZ G (A ∪ B) ≤ Real.exp (∑ γ ∈ B, s γ) * polymerZ G A := by
        intro A B
        induction B using Finset.induction_on with
        | empty =>
          intro _; simp
        | insert γ B' hγB' ih =>
          intro hdisjAB
          have hγA : γ ∉ A := Finset.disjoint_right.mp hdisjAB (Finset.mem_insert_self γ B')
          have hdisjAB' : Disjoint A B' :=
            Finset.disjoint_of_subset_right (Finset.subset_insert γ B') hdisjAB
          have hγAB' : γ ∉ A ∪ B' := by
            simp only [Finset.mem_union, not_or]; exact ⟨hγA, hγB'⟩
          have hZA_pos : 0 < polymerZ G (A ∪ B') :=
            (kp_finite_pos_and_subset_ratio G s hs_nn hKP_plain (A ∪ B')).1
          have hsplit := polymerZ_split_insert G (A ∪ B') γ hγAB'
          unfold compatSub at hsplit
          have hcompat_le : |polymerZ G ((A ∪ B').filter (fun γ' => ¬G.incomp γ γ'))| ≤
              Real.exp (s γ) * polymerZ G (A ∪ B') := by
            have hcomp := kp_finite_compat_ratio G s hs_nn hKP_plain (A ∪ B') γ
            have hZ_comp_pos : 0 < polymerZ G ((A ∪ B').filter (fun γ' => ¬G.incomp γ γ')) :=
              (kp_finite_pos_and_subset_ratio G s hs_nn hKP_plain _).1
            rw [abs_of_pos hZ_comp_pos]
            exact hcomp
          have hw_le : |G.w γ| * Real.exp (s γ) ≤ s γ := by
            have hself : γ ∈ Finset.univ.filter (fun γ' => G.incomp γ γ') :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ γ, G.incomp_refl γ⟩
            exact (Finset.single_le_sum (f := fun γ' => |G.w γ'| * Real.exp (s γ'))
              (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hself).trans (hKP_plain γ)
          have hZ_ins_le : polymerZ G (insert γ (A ∪ B')) ≤
              Real.exp (s γ) * polymerZ G (A ∪ B') := by
            have h1 : polymerZ G (insert γ (A ∪ B')) ≤
                polymerZ G (A ∪ B') + |G.w γ| * |polymerZ G ((A ∪ B').filter (fun γ' => ¬G.incomp γ γ'))| := by
              rw [hsplit]
              linarith [le_abs_self (G.w γ * polymerZ G ((A ∪ B').filter (fun γ' => ¬G.incomp γ γ'))),
                abs_mul (G.w γ) (polymerZ G ((A ∪ B').filter (fun γ' => ¬G.incomp γ γ')))]
            have h2 : |G.w γ| * |polymerZ G ((A ∪ B').filter (fun γ' => ¬G.incomp γ γ'))| ≤
                s γ * polymerZ G (A ∪ B') := by
              calc |G.w γ| * |polymerZ G ((A ∪ B').filter (fun γ' => ¬G.incomp γ γ'))|
                  ≤ |G.w γ| * (Real.exp (s γ) * polymerZ G (A ∪ B')) :=
                    mul_le_mul_of_nonneg_left hcompat_le (abs_nonneg _)
                _ = (|G.w γ| * Real.exp (s γ)) * polymerZ G (A ∪ B') := by ring
                _ ≤ s γ * polymerZ G (A ∪ B') := mul_le_mul_of_nonneg_right hw_le hZA_pos.le
            have h3 : (1 + s γ) * polymerZ G (A ∪ B') ≤ Real.exp (s γ) * polymerZ G (A ∪ B') :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s γ)]) hZA_pos.le
            calc polymerZ G (insert γ (A ∪ B'))
                ≤ (1 + s γ) * polymerZ G (A ∪ B') := by linarith
              _ ≤ Real.exp (s γ) * polymerZ G (A ∪ B') := h3
          have heq_ins : A ∪ insert γ B' = insert γ (A ∪ B') := by
            ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          rw [heq_ins, Finset.sum_insert hγB', Real.exp_add]
          calc polymerZ G (insert γ (A ∪ B'))
              ≤ Real.exp (s γ) * polymerZ G (A ∪ B') := hZ_ins_le
            _ ≤ Real.exp (s γ) * (Real.exp (∑ γ' ∈ B', s γ') * polymerZ G A) :=
                mul_le_mul_of_nonneg_left (ih hdisjAB') (Real.exp_pos _).le
            _ = (Real.exp (s γ) * Real.exp (∑ γ' ∈ B', s γ')) * polymerZ G A := by ring
      rw [hunion]
      exact hstep_ins Λ_F touched hdisj
    refine ⟨?_, ?_⟩
    · rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hZpos, one_mul]
      linarith [hupper_bg]
    · rw [div_le_iff₀ hZpos]
      exact hratio1

/-- **Absolute removal-expansion majorant (`v1.tex:1158–1163`):**
for any finite set `T_F` of removed cluster terms `φ : τ → ℝ`,
`∑_{U ⊆ T_F} ∏_{t ∈ U} |exp(-φ t) - 1| ≤ exp(∑_{t ∈ T_F} |φ t|)`. -/
public theorem removal_exp_abs_majorant_le {τ : Type*} [DecidableEq τ]
    (T_F : Finset τ) (φ : τ → ℝ) :
    ∑ U ∈ T_F.powerset, ∏ t ∈ U, |Real.exp (-φ t) - 1| ≤
      Real.exp (∑ t ∈ T_F, |φ t|) := by
  have hterm : ∀ x : ℝ, 1 + |Real.exp (-x) - 1| ≤ Real.exp |x| := by
    intro x
    by_cases hx : 0 ≤ x
    · have hle : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg hx]
      have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
      have h2 : 2 ≤ Real.exp x + Real.exp (-x) := by
        have hmul : (Real.exp x + Real.exp (-x) - 2) * Real.exp x = (Real.exp x - 1) ^ 2 := by
          have : Real.exp (-x) * Real.exp x = 1 := by rw [mul_comm, hprod]
          nlinarith
        have hpos : 0 < Real.exp x := Real.exp_pos x
        nlinarith
      linarith
    · push Not at hx
      have hge : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_neg hx]
      linarith
  have hprod_eq : ∑ U ∈ T_F.powerset, ∏ t ∈ U, |Real.exp (-φ t) - 1| =
      ∏ t ∈ T_F, (|Real.exp (-φ t) - 1| + 1) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp
  rw [hprod_eq, Real.exp_sum]
  exact prod_le_prod_real_tpcc T_F _ _ (fun _ _ => by positivity) fun t _ => by linarith [hterm (φ t)]

/-- **Auxiliary zero-weight root removal bound (`v1.tex:1148–1165`):**
adjoining one zero-activity auxiliary label `none : Option Pol` incompatible with itself and
every background polymer meeting a site union `U : Finset (TorusSite m)` (with budget
`a(none) = |U| * η`, `b(none) = 0`) leaves all original KP sums unchanged and applies
`H_kp.kotecky_preiss_finite_empty_bg` directly to yield:
1. For every `t ≥ 0`, the absolute sum over ALL removed clusters meeting `U` with total decay
   `≥ t` is `Summable` and bounded by `(U.card : ℝ) * η * Real.exp (-t)` (independent of how
   many background labels touch `U`!);
2. Exact log-partition difference bound
   `|Real.log (polymerZ G Λ_compat) - Real.log (polymerZ G Λ_bg)| ≤ (U.card : ℝ) * η`
   (where `Λ_compat := Λ_bg.filter (fun γ => Disjoint U (supp_bg γ))`), which is `≤ (1 / 4) * S_F`
   whenever `(U.card : ℝ) ≤ C_L * M² * S_F` and `C_L * M² * η ≤ 1 / 4`. -/
public theorem torus_kp_zero_weight_root_removal_bound
    (H_kp : KoteckyPreissFacts)
    {m : ℕ} {Pol : Type} [Fintype Pol] [DecidableEq Pol]
    (G : FinitePolymerGas Pol) (supp_bg : Pol → Finset (TorusSite m))
    (hsupp_incomp : ∀ γ₁ γ₂ : Pol, G.incomp γ₁ γ₂ → ∃ x ∈ supp_bg γ₁, x ∈ supp_bg γ₂)
    (s b : Pol → ℝ) (hs_nn : ∀ γ, 0 ≤ s γ) (hb_nn : ∀ γ, 0 ≤ b γ)
    {C_L M η : ℝ} (hCL : 0 ≤ C_L) (hη : 0 ≤ η)
    (hsupp_card : ∀ γ : Pol, ((supp_bg γ).card : ℝ) ≤ C_L * M ^ 2 * s γ)
    (hhit : ∀ x : TorusSite m,
      ∑ γ' ∈ Finset.univ.filter (fun γ' => x ∈ supp_bg γ'),
        |G.w γ'| * Real.exp (s γ' + b γ') ≤ η)
    (hsmall : C_L * M ^ 2 * η ≤ 1 / 4)
    (Λ_bg : Finset Pol) (U : Finset (TorusSite m)) :
    let Λ_compat : Finset Pol := Λ_bg.filter (fun γ => Disjoint U (supp_bg γ))
    (∀ t : ℝ, 0 ≤ t →
      let remTail : ℕ → ℝ := fun n =>
        if n = 0 then 0
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_bg,
            if (∃ i : Fin n, ¬Disjoint U (supp_bg (γ i).1)) ∧ t ≤ ∑ i : Fin n, b (γ i).1 then
              |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1|
            else 0
      Summable remTail ∧ ∑' n : ℕ, remTail n ≤ (U.card : ℝ) * η * Real.exp (-t)) ∧
    |Real.log (polymerZ G Λ_compat) - Real.log (polymerZ G Λ_bg)| ≤ (U.card : ℝ) * η := by
  intro Λ_compat
  let _ : DecidableEq (Option Pol) := inferInstance
  let incomp_aug : Option Pol → Option Pol → Prop
    | none, none => True
    | none, some γ => ¬Disjoint U (supp_bg γ)
    | some γ, none => ¬Disjoint U (supp_bg γ)
    | some γ₁, some γ₂ => G.incomp γ₁ γ₂
  let dec_aug : DecidableRel incomp_aug := fun x y => by
    cases x <;> cases y
    · exact isTrue trivial
    · exact inferInstanceAs (Decidable (¬Disjoint U (supp_bg _)))
    · exact inferInstanceAs (Decidable (¬Disjoint U (supp_bg _)))
    · exact G.incomp_dec _ _
  let G_aug : FinitePolymerGas (Option Pol) :=
    { incomp := incomp_aug
      incomp_dec := dec_aug
      incomp_refl := fun x => by cases x with | none => trivial | some γ => exact G.incomp_refl γ
      incomp_symm := fun x y h => by
        cases x <;> cases y
        · trivial
        · exact h
        · exact h
        · exact G.incomp_symm _ _ h
      w := fun x => match x with | none => 0 | some γ => G.w γ }
  let Λ_aug : Finset (Option Pol) := insert none (Λ_bg.image some)
  let a_aug : Option Pol → ℝ := fun x => match x with | none => (U.card : ℝ) * η | some γ => s γ
  let b_aug : Option Pol → ℝ := fun x => match x with | none => 0 | some γ => b γ
  obtain ⟨hKP_quarter, _⟩ :=
    kp_from_support_overlap G supp_bg hsupp_incomp s b hs_nn hb_nn C_L M η hCL hη hsupp_card hhit hsmall
  have hKP_aug : ∀ x ∈ Λ_aug,
      ∑ y ∈ Λ_aug.filter (fun y => G_aug.incomp x y),
        |G_aug.w y| * Real.exp (a_aug y + b_aug y) ≤ a_aug x := by
    intro x _
    cases x with
    | none =>
      have hnone0 : |G_aug.w none| * Real.exp (a_aug none + b_aug none) = 0 := by simp [G_aug]
      have hsub_sum : ∑ y ∈ Λ_aug.filter (fun y => G_aug.incomp none y),
            |G_aug.w y| * Real.exp (a_aug y + b_aug y) ≤
          ∑ γ ∈ Finset.univ.filter (fun γ : Pol => ¬Disjoint U (supp_bg γ)),
            |G.w γ| * Real.exp (s γ + b γ) := by
        have hstep1 : ∑ y ∈ Λ_aug.filter (fun y => G_aug.incomp none y),
              |G_aug.w y| * Real.exp (a_aug y + b_aug y) =
            ∑ y ∈ (Λ_bg.image some).filter (fun y => G_aug.incomp none y),
              |G_aug.w y| * Real.exp (a_aug y + b_aug y) := by
          dsimp only [Λ_aug]
          rw [Finset.filter_insert]
          have hmem_none : none ∉ (Λ_bg.image some).filter (fun y => G_aug.incomp none y) := by
            simp
          have hin : G_aug.incomp none none := trivial
          rw [ite_eq_left_iff.mpr (fun h => absurd hin h), Finset.sum_insert hmem_none, hnone0, zero_add]
        rw [hstep1]
        have himg : ((Λ_bg.image some).filter (fun y => G_aug.incomp none y)) =
            (Λ_bg.filter (fun γ => ¬Disjoint U (supp_bg γ))).image some := by
          ext y; cases y <;> simp [G_aug, incomp_aug]
        rw [himg, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ Λ_bg))
          (fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      have hU_bound : ∑ γ ∈ Finset.univ.filter (fun γ : Pol => ¬Disjoint U (supp_bg γ)),
            |G.w γ| * Real.exp (s γ + b γ) ≤ (U.card : ℝ) * η := by
        have hpt : ∀ γ ∈ Finset.univ.filter (fun γ : Pol => ¬Disjoint U (supp_bg γ)),
            |G.w γ| * Real.exp (s γ + b γ) ≤
              ∑ x ∈ U, if x ∈ supp_bg γ then |G.w γ| * Real.exp (s γ + b γ) else 0 := by
          intro γ hγ
          rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hγ).2 with ⟨x₀, hx₀U, hx₀s⟩
          have ht : (if x₀ ∈ supp_bg γ then |G.w γ| * Real.exp (s γ + b γ) else 0) =
              |G.w γ| * Real.exp (s γ + b γ) := by simp [hx₀s]
          conv_lhs => rw [← ht]
          exact Finset.single_le_sum
            (f := fun x => if x ∈ supp_bg γ then |G.w γ| * Real.exp (s γ + b γ) else 0)
            (fun _ _ => by split_ifs <;> positivity) hx₀U
        calc ∑ γ ∈ Finset.univ.filter (fun γ : Pol => ¬Disjoint U (supp_bg γ)),
                |G.w γ| * Real.exp (s γ + b γ)
            ≤ ∑ γ ∈ Finset.univ.filter (fun γ : Pol => ¬Disjoint U (supp_bg γ)),
                ∑ x ∈ U, if x ∈ supp_bg γ then |G.w γ| * Real.exp (s γ + b γ) else 0 :=
              Finset.sum_le_sum hpt
          _ = ∑ x ∈ U, ∑ γ ∈ Finset.univ.filter (fun γ : Pol => ¬Disjoint U (supp_bg γ)),
                if x ∈ supp_bg γ then |G.w γ| * Real.exp (s γ + b γ) else 0 := Finset.sum_comm
          _ ≤ ∑ x ∈ U, ∑ γ : Pol,
                if x ∈ supp_bg γ then |G.w γ| * Real.exp (s γ + b γ) else 0 :=
              Finset.sum_le_sum fun x _ =>
                Finset.sum_le_univ_sum_of_nonneg (fun _ => by split_ifs <;> positivity)
          _ = ∑ x ∈ U, ∑ γ ∈ Finset.univ.filter (fun γ : Pol => x ∈ supp_bg γ),
                |G.w γ| * Real.exp (s γ + b γ) :=
              Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
          _ ≤ ∑ _x ∈ U, η := Finset.sum_le_sum fun x _ => hhit x
          _ = (U.card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
      exact hsub_sum.trans hU_bound
    | some γ =>
      have hstep1 : ∑ y ∈ Λ_aug.filter (fun y => G_aug.incomp (some γ) y),
            |G_aug.w y| * Real.exp (a_aug y + b_aug y) =
          ∑ y ∈ (Λ_bg.image some).filter (fun y => G_aug.incomp (some γ) y),
            |G_aug.w y| * Real.exp (a_aug y + b_aug y) := by
        dsimp only [Λ_aug]
        rw [Finset.filter_insert]
        split_ifs with hin
        · have hmem_none : none ∉ (Λ_bg.image some).filter (fun y => G_aug.incomp (some γ) y) := by
            simp
          rw [Finset.sum_insert hmem_none]; simp [G_aug]
        · rfl
      rw [hstep1]
      have himg : ((Λ_bg.image some).filter (fun y => G_aug.incomp (some γ) y)) =
          (Λ_bg.filter (fun γ' => G.incomp γ γ')).image some := by
        ext y; cases y <;> simp [G_aug, incomp_aug]
      rw [himg, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun γ' => |G.w γ'| * Real.exp (s γ' + b γ'))
        (Finset.filter_subset_filter (fun γ' => G.incomp γ γ') (Finset.subset_univ Λ_bg))
        (fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      linarith [hsub.trans (hKP_quarter γ), hs_nn γ]
  obtain ⟨_, _, _, hperk_aug⟩ := H_kp.kotecky_preiss_finite_empty_bg G_aug Λ_aug a_aug b_aug
    (fun x _ => by cases x with | none => exact mul_nonneg (Nat.cast_nonneg _) hη | some γ => exact hs_nn γ)
    (fun x _ => by cases x with | none => exact le_rfl | some γ => exact hb_nn γ)
    hKP_aug
  -- Compare `ursellCoeff G_aug (some ∘ γ)` with `ursellCoeff G γ`!
  have hursell_some : ∀ {n : ℕ} (γ : Fin n → Pol),
      ursellCoeff G_aug (fun i => some (γ i)) = ursellCoeff G γ := fun γ => by
    unfold ursellCoeff; rfl
  -- Part 1: exact Perkins tail for removed clusters at any `t ≥ 0`
  have hrem_tail : ∀ t : ℝ, 0 ≤ t →
      let remTail : ℕ → ℝ := fun n =>
        if n = 0 then 0
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_bg,
            if (∃ i : Fin n, ¬Disjoint U (supp_bg (γ i).1)) ∧ t ≤ ∑ i : Fin n, b (γ i).1 then
              |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1|
            else 0
      Summable remTail ∧ ∑' n : ℕ, remTail n ≤ (U.card : ℝ) * η * Real.exp (-t) := by
    intro t ht
    have hnone_mem : none ∈ Λ_aug := Finset.mem_insert_self none _
    obtain ⟨haug_s, haug_le⟩ := hperk_aug none hnone_mem t ht
    have heq_n : ∀ n : ℕ,
        (if n = 0 then (0 : ℝ)
         else ((Nat.factorial n : ℝ)⁻¹) *
           ∑ γ : Fin n → Λ_bg,
             if (∃ i : Fin n, ¬Disjoint U (supp_bg (γ i).1)) ∧ t ≤ ∑ i : Fin n, b (γ i).1 then
               |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1|
             else 0) =
        (if n = 0 then (0 : ℝ)
         else ((Nat.factorial n : ℝ)⁻¹) *
           ∑ γ : Fin n → Λ_aug,
             if (∃ i : Fin n, G_aug.incomp none (γ i).1) ∧ t ≤ ∑ i : Fin n, b_aug (γ i).1 then
               |ursellCoeff G_aug (fun i => (γ i).1) * ∏ i : Fin n, G_aug.w (γ i).1|
             else 0) := by
      intro n
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        congr 1
        let lift : (Fin n → Λ_bg) → (Fin n → Λ_aug) := fun γ i =>
          ⟨some (γ i).1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (γ i).2)⟩
        have hlift_inj : Function.Injective lift := by
          intro γ₁ γ₂ h
          funext i
          have hi := congrFun h i
          exact Subtype.ext (Option.some.inj (congrArg Subtype.val hi))
        symm
        let imgLift : Finset (Fin n → Λ_aug) := Finset.univ.image lift
        have hzero_out : ∀ γ : Fin n → Λ_aug, γ ∉ imgLift →
            (if (∃ i : Fin n, G_aug.incomp none (γ i).1) ∧ t ≤ ∑ i : Fin n, b_aug (γ i).1 then
              |ursellCoeff G_aug (fun i => (γ i).1) * ∏ i : Fin n, G_aug.w (γ i).1|
            else 0) = 0 := by
          intro γ hγ
          have hex_none : ∃ i : Fin n, (γ i).1 = none := by
            by_contra hall
            push Not at hall
            apply hγ
            have hmem_bg : ∀ i : Fin n, ∃ x ∈ Λ_bg, (γ i).1 = some x := fun i => by
              have hmem := (γ i).2
              dsimp only [Λ_aug] at hmem
              rcases Finset.mem_insert.mp hmem with h0 | h1
              · exact absurd h0 (hall i)
              · rcases Finset.mem_image.mp h1 with ⟨x, hx, hxe⟩
                exact ⟨x, hx, hxe.symm⟩
            choose f hf_mem hf_eq using hmem_bg
            refine Finset.mem_image.mpr ⟨fun i => ⟨f i, hf_mem i⟩, Finset.mem_univ _, ?_⟩
            funext i; apply Subtype.ext; exact (hf_eq i).symm
          rcases hex_none with ⟨i₀, hi₀⟩
          have hprod0 : (∏ i : Fin n, G_aug.w (γ i).1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [G_aug, hi₀])
          rw [hprod0, mul_zero, abs_zero]
          split_ifs <;> rfl
        rw [← Finset.sum_subset (Finset.subset_univ imgLift) (fun γ _ hγ => hzero_out γ hγ),
          Finset.sum_image (fun γ₁ _ γ₂ _ h => hlift_inj h)]
        refine Finset.sum_congr rfl fun γ _ => ?_
        have hcond_iff :
            ((∃ i : Fin n, G_aug.incomp none (lift γ i).1) ∧ t ≤ ∑ i : Fin n, b_aug (lift γ i).1) ↔
            ((∃ i : Fin n, ¬Disjoint U (supp_bg (γ i).1)) ∧ t ≤ ∑ i : Fin n, b (γ i).1) :=
          Iff.rfl
        have hval_eq :
            |ursellCoeff G_aug (fun i => (lift γ i).1) * ∏ i : Fin n, G_aug.w (lift γ i).1| =
            |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1| := by
          dsimp only [lift]
          rw [hursell_some (fun i => (γ i).1)]
        by_cases hc : (∃ i : Fin n, ¬Disjoint U (supp_bg (γ i).1)) ∧ t ≤ ∑ i : Fin n, b (γ i).1
        · rw [ite_eq_left_iff.mpr (fun h => absurd (hcond_iff.mpr hc) h),
            ite_eq_left_iff.mpr (fun h => absurd hc h), hval_eq]
        · rw [ite_eq_right_iff.mpr (fun h => absurd (hcond_iff.mp h) hc),
            ite_eq_right_iff.mpr (fun h => absurd h hc)]
    have hfun_eq : (fun n : ℕ =>
        if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_bg,
            if (∃ i : Fin n, ¬Disjoint U (supp_bg (γ i).1)) ∧ t ≤ ∑ i : Fin n, b (γ i).1 then
              |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1|
            else 0) =
      (fun n : ℕ =>
        if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_aug,
            if (∃ i : Fin n, G_aug.incomp none (γ i).1) ∧ t ≤ ∑ i : Fin n, b_aug (γ i).1 then
              |ursellCoeff G_aug (fun i => (γ i).1) * ∏ i : Fin n, G_aug.w (γ i).1|
            else 0) := funext heq_n
    rw [hfun_eq]
    exact ⟨haug_s, haug_le⟩
  refine ⟨hrem_tail, ?_⟩
  -- Part 2: `|log Z(Λ_compat) - log Z(Λ_bg)| ≤ |U| * η` by subtracting the two KP Ursell series!
  have hKP_sub : ∀ (Λ : Finset Pol), ∀ γ ∈ Λ,
      ∑ γ' ∈ Λ.filter (fun γ' => G.incomp γ γ'), |G.w γ'| * Real.exp (s γ' + b γ') ≤ s γ := by
    intro Λ γ _
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun γ' => |G.w γ'| * Real.exp (s γ' + b γ'))
      (Finset.filter_subset_filter (fun γ' => G.incomp γ γ') (Finset.subset_univ Λ))
      (fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    linarith [hsub.trans (hKP_quarter γ), hs_nn γ]
  obtain ⟨_, hs_bg, hhas_bg, _⟩ :=
    H_kp.kotecky_preiss_finite_empty_bg G Λ_bg s b (fun γ _ => hs_nn γ) (fun γ _ => hb_nn γ)
      (hKP_sub Λ_bg)
  obtain ⟨_, hs_c, hhas_c, _⟩ :=
    H_kp.kotecky_preiss_finite_empty_bg G Λ_compat s b (fun γ _ => hs_nn γ) (fun γ _ => hb_nn γ)
      (hKP_sub Λ_compat)
  have hhas_diff := hhas_c.sub hhas_bg
  obtain ⟨hrem0_s, hrem0_le⟩ := hrem_tail 0 le_rfl
  rw [neg_zero, Real.exp_zero, mul_one] at hrem0_le
  have hterm_diff_le : ∀ n : ℕ,
      |(if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_compat, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1) -
       (if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_bg, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1)| ≤
      (if n = 0 then (0 : ℝ)
       else ((Nat.factorial n : ℝ)⁻¹) *
         ∑ γ : Fin n → Λ_bg,
           if (∃ i : Fin n, ¬Disjoint U (supp_bg (γ i).1)) ∧ (0 : ℝ) ≤ ∑ i : Fin n, b (γ i).1 then
             |ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1|
           else 0) := by
    intro n
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let emb : (Fin n → Λ_compat) → (Fin n → Λ_bg) := fun γ i =>
        ⟨(γ i).1, (Finset.mem_filter.mp (γ i).2).1⟩
      have hemb_inj : Function.Injective emb := by
        intro γ₁ γ₂ h
        funext i
        have hi : (emb γ₁ i).1 = (emb γ₂ i).1 := congrArg Subtype.val (congrFun h i)
        exact Subtype.ext hi
      let imgEmb : Finset (Fin n → Λ_bg) := Finset.univ.image emb
      have hcompat_eq : (∑ γ : Fin n → Λ_compat,
            ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1) =
          ∑ γ ∈ imgEmb, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1 := by
        rw [Finset.sum_image (fun γ₁ _ γ₂ _ h => hemb_inj h)]
      rw [hcompat_eq]
      have hsplit_bg : (∑ γ : Fin n → Λ_bg,
            ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1) =
          (∑ γ ∈ imgEmb, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1) +
          (∑ γ ∈ Finset.univ \ imgEmb,
            ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ imgEmb)]
      rw [hsplit_bg, show ∀ a b : ℝ, a - (a + b) = -b by intros; ring, abs_neg]
      have hsdiff_eq : Finset.univ \ imgEmb =
          Finset.univ.filter (fun γ : Fin n → Λ_bg =>
            (∃ i : Fin n, ¬Disjoint U (supp_bg (γ i).1)) ∧ (0 : ℝ) ≤ ∑ i : Fin n, b (γ i).1) := by
        ext γ
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.sum_nonneg fun i _ => hb_nn (γ i).1, and_true, imgEmb, Finset.mem_image]
        constructor
        · intro hnot
          by_contra hall
          push Not at hall
          apply hnot
          refine ⟨fun i => ⟨(γ i).1, Finset.mem_filter.mpr ⟨(γ i).2, hall i⟩⟩, ?_⟩
          funext i; apply Subtype.ext; rfl
        · rintro ⟨i₀, hi₀⟩ ⟨γ', hγ'⟩
          have hmem := (γ' i₀).2
          have heq : (γ i₀).1 = (γ' i₀).1 := (congrArg Subtype.val (congrFun hγ' i₀)).symm
          rw [heq] at hi₀
          exact hi₀ (Finset.mem_filter.mp hmem).2
      rw [hsdiff_eq, ← Finset.sum_filter]
      exact Finset.abs_sum_le_sum_abs _ _
  have habs_diff_s : Summable (fun n : ℕ =>
      |(if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_compat, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1) -
       (if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_bg, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_diff_le hrem0_s
  rw [← hhas_diff.tsum_eq]
  have hns_diff : Summable (fun n : ℕ =>
      ‖(if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_compat, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1) -
       (if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_bg, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1)‖) :=
    habs_diff_s.congr fun n => (Real.norm_eq_abs _).symm
  have hnorm : |∑' n : ℕ,
      ((if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_compat, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1) -
       (if n = 0 then (0 : ℝ)
        else ((Nat.factorial n : ℝ)⁻¹) *
          ∑ γ : Fin n → Λ_bg, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1))| ≤
      ∑' n : ℕ,
        |(if n = 0 then (0 : ℝ)
          else ((Nat.factorial n : ℝ)⁻¹) *
            ∑ γ : Fin n → Λ_compat, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1) -
         (if n = 0 then (0 : ℝ)
          else ((Nat.factorial n : ℝ)⁻¹) *
            ∑ γ : Fin n → Λ_bg, ursellCoeff G (fun i => (γ i).1) * ∏ i : Fin n, G.w (γ i).1)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns_diff
  exact hnorm.trans ((habs_diff_s.tsum_le_tsum hterm_diff_le hrem0_s).trans hrem0_le)

/-! ### 5. Torus Printed Mandatory-Cover Hit-Sum Closure -/

/-- **Concrete torus printed mandatory-cover hit-sum closure (`v1.tex:1132–1146`):**
for ANY bad bond set `Bad : Finset (TorusBond m)` on any finite torus `(ℤ / mℤ)²`,
every padded component `C ∈ paddedComponents Bad (2 * R_pad)` is nonempty and self-connected
(`CommonClosureAndLock30B.paddedComp_self_connected`), so at the single printed threshold `H₀`
of `PrintedMandatoryCover30B.printedH0_spin_site_hit_sum_le_exp_neg_quarter`, the weighted hit
sum over ALL padded components of `Bad` whose padded spin support hits ANY torus site `x₀` is
uniformly bounded by `exp(-(p_j ^ (1/4)))`! -/
public theorem torus_printed_mandatory_cover_weight_closure
    (M : PCMGroupRep) {R_star c_bad C_load : ℝ}
    (hR : 0 < R_star) (hcbad : 0 < c_bad) (hCload : 0 ≤ C_load) (P : ℝ) (hP : 2 ≤ P) :
    ∃ H₀ : ℝ, 8 ≤ H₀ ∧ Real.exp (2 * P) < H₀ ∧
      ∀ (H_j : ℝ), H₀ ≤ H_j →
        let p_j : ℝ := (Real.log H_j) ^ P
        let t : ℝ := H_j ^ (-(1 / 2 : ℝ)) * p_j
        let R_pad : ℕ := maskReadingRadius M t R_star
        ∀ (m : ℕ) [NeZero m] (Bad : Finset (TorusBond m)) (x₀ : TorusSite m),
          ∑ C ∈ (paddedComponents Bad (2 * R_pad)).filter (fun C => x₀ ∈ paddedSpinSupp R_pad C),
            Real.exp (C_load * (C.card : ℝ)) * Real.exp (-c_bad * p_j ^ 2 * (C.card : ℝ)) ≤
            Real.exp (-(p_j ^ (1 / 4 : ℝ))) := by
  classical
  let a : ℝ := min c_bad (1 / 4)
  have ha_pos : 0 < a := lt_min hcbad (by norm_num)
  have ha_le_c : a ≤ c_bad := min_le_left _ _
  have ha_le_q : a ≤ 1 / 4 := min_le_right _ _
  let d0 : ℝ := 1 / 2 - 2 * a
  have hd0 : 0 ≤ d0 := by dsimp only [d0]; linarith
  have hd0_lt : d0 < 1 / 2 := by dsimp only [d0]; linarith
  obtain ⟨H_hit, hHhit_8, hprinted⟩ :=
    printedH0_spin_site_hit_sum_le_exp_neg_quarter M hd0 hd0_lt hR hP hCload
  refine ⟨max H_hit (Real.exp (2 * P) + 1), le_trans hHhit_8 (le_max_left _ _),
    lt_of_lt_of_le (by linarith) (le_max_right _ _), fun H_j hHj => ?_⟩
  intro p_j t R_pad m _ Bad x₀
  have hHj_hit : H_hit ≤ H_j := le_trans (le_max_left _ _) hHj
  have hsub : (paddedComponents Bad (2 * R_pad)).filter (fun C => x₀ ∈ paddedSpinSupp R_pad C) ⊆
      Finset.univ.filter (fun C : Finset (TorusBond m) =>
        C.Nonempty ∧
        IsConnectedFinset (fun a b => endpointMinDist m a b ≤ 2 * R_pad) C ∧
        x₀ ∈ paddedSpinSupp R_pad C) := by
    intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hC_comp, hx₀⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ C, ?_, paddedComp_self_connected Bad (2 * R_pad) hC_comp, hx₀⟩
    rcases Finset.mem_image.mp hC_comp with ⟨seed, hseed, rfl⟩
    exact ⟨seed, Finset.mem_filter.mpr ⟨hseed, Relation.ReflTransGen.refl⟩⟩
  have hmono : ∑ C ∈ (paddedComponents Bad (2 * R_pad)).filter (fun C => x₀ ∈ paddedSpinSupp R_pad C),
        Real.exp (C_load * (C.card : ℝ)) * Real.exp (-c_bad * p_j ^ 2 * (C.card : ℝ)) ≤
      ∑ C ∈ (paddedComponents Bad (2 * R_pad)).filter (fun C => x₀ ∈ paddedSpinSupp R_pad C),
        Real.exp (C_load * (C.card : ℝ)) *
          Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ)) := by
    refine Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hcoeff : (1 / 2 - d0) / 2 = a := by dsimp only [d0]; ring
    rw [hcoeff]
    have hnn : 0 ≤ p_j ^ 2 * (C.card : ℝ) := by positivity
    nlinarith
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun C : Finset (TorusBond m) =>
      Real.exp (C_load * (C.card : ℝ)) *
        Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ)))
    hsub (fun C _ _ => by positivity)
  exact hmono.trans (hle.trans (hprinted m H_j hHj_hit x₀))

end PCMMassGap
