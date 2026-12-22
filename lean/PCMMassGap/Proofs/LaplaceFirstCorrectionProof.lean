-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import PCMMassGap.Proofs.LaplaceFirstCorrectionProofGauss
import PCMMassGap.Proofs.LaplaceFirstCorrectionProofScaled
import Mathlib

/-!
# The first correction in the method of Laplace

`laplace_unique_min_first_correction_proof` is the expansion
`log ∫ exp(-β S) dμ = c - (k/2) log β + A/β + o(1/β)` at a unique nondegenerate minimum of a continuous
action on a compact probability space, with `A = E (J₂(Z) - P₄(Z))` for the centered Gaussian vector `Z`
of covariance `Q⁻¹`, together with the moments of `Z` of order one, two and four.

1. The action is at least a multiple of `‖y‖²` on the whole chart: `chart_lower`.
2. The push-forward to the chart and the substitution `y = β^(-1/2) z`: `chart_integral`,
   `ball_integral_scale`.
3. The logarithm: `log_expansion`. The integral outside of the chart is at most `exp(-δ β)`.

The Gaussian weight and the limit of the scaled integral are in the two part files.
-/

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Filter

namespace LaplaceFirst

/-! ### 1. The lower bound of the action on the chart -/

/-- On the whole chart the action is at least a positive multiple of `‖y‖²`: near the origin by the
Taylor bound, elsewhere by compactness. -/
lemma chart_lower {X : Type} [TopologicalSpace X] [CompactSpace X] {k : ℕ} {S : X → ℝ}
    (hS : Continuous S) {x₀ : X} (hpos : ∀ x : X, x ≠ x₀ → 0 < S x) {U₀ : Set X} (hU : IsOpen U₀)
    (hx₀ : x₀ ∈ U₀) {r : ℝ} (hr : 0 < r) {φ : X → (Fin k → ℝ)} {φInv : (Fin k → ℝ) → X}
    (hφ : ContinuousOn φ U₀) (hφ0 : φ x₀ = 0)
    (hright : ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r, φ (φInv y) = y)
    {q P4 : (Fin k → ℝ) → ℝ} {c C4 CS : ℝ} (hc : 0 < c) (hq : ∀ y, c * ‖y‖ ^ 2 ≤ q y)
    (hC4 : 0 ≤ C4) (hP4 : ∀ y, |P4 y| ≤ C4 * ‖y‖ ^ 4) (hCS : 0 ≤ CS)
    (hrem : ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r,
      |S (φInv y) - (q y + P4 y)| ≤ CS * ‖y‖ ^ 5) :
    ∃ m : ℝ, 0 < m ∧ m ≤ c ∧ ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r, m * ‖y‖ ^ 2 ≤ S (φInv y) := by
  set K : ℝ := C4 + CS * r with hK
  have hK0 : 0 ≤ K := by positivity
  set ρ : ℝ := min 1 (c / (2 * (K + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  set A : Set X := (U₀ ∩ φ ⁻¹' Metric.ball 0 ρ)ᶜ with hA
  have hAc : IsCompact A := (hφ.isOpen_inter_preimage hU Metric.isOpen_ball).isClosed_compl.isCompact
  have hx₀A : x₀ ∉ A := by
    simp only [hA, Set.mem_compl_iff, not_not]
    exact ⟨hx₀, by simpa [hφ0] using hρ0⟩
  obtain ⟨m₀, hm₀, hmin⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x ∈ A, m₀ ≤ S x := by
    rcases A.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact absurd hx (Set.notMem_empty _)⟩
    · obtain ⟨u, hu, hle⟩ := hAc.exists_isMinOn hne hS.continuousOn
      exact ⟨S u, hpos u fun h => hx₀A (h ▸ hu), fun x hx => hle hx⟩
  refine ⟨min (c / 2) (m₀ / r ^ 2), lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans (by linarith), fun y hy => ?_⟩
  have hyr : ‖y‖ < r := by rwa [mem_ball_zero_iff] at hy
  have hy0 := norm_nonneg y
  rcases lt_or_ge ‖y‖ ρ with hlt | hge
  · have h1 : ‖y‖ ^ 2 ≤ c / (2 * (K + 1)) := by
      have h2 : ‖y‖ ≤ 1 := hlt.le.trans (min_le_left _ _)
      have h3 : ‖y‖ ≤ c / (2 * (K + 1)) := hlt.le.trans (min_le_right _ _)
      nlinarith
    have h2 : K * ‖y‖ ^ 2 ≤ c / 2 := by
      calc K * ‖y‖ ^ 2 ≤ (K + 1) * (c / (2 * (K + 1))) := by gcongr; linarith
        _ = c / 2 := by field_simp
    have h3 := (abs_le.1 (hrem y hy)).1
    have h4 := (abs_le.1 (hP4 y)).1
    have h5 : CS * ‖y‖ ^ 5 ≤ CS * (r * ‖y‖ ^ 4) := by
      rw [pow_succ']
      gcongr
    have h6 : K * ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ c / 2 * ‖y‖ ^ 2 := by gcongr
    have h7 : K * ‖y‖ ^ 2 * ‖y‖ ^ 2 = C4 * ‖y‖ ^ 4 + CS * (r * ‖y‖ ^ 4) := by rw [hK]; ring
    calc min (c / 2) (m₀ / r ^ 2) * ‖y‖ ^ 2 ≤ c / 2 * ‖y‖ ^ 2 := by
          gcongr
          exact min_le_left _ _
      _ ≤ S (φInv y) := by linarith [hq y]
  · have hyA : φInv y ∈ A := by
      simp only [hA, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, hright y hy,
        mem_ball_zero_iff, not_and, not_lt]
      exact fun _ => hge
    calc min (c / 2) (m₀ / r ^ 2) * ‖y‖ ^ 2 ≤ m₀ / r ^ 2 * r ^ 2 := by
          gcongr
          exact min_le_right _ _
      _ = m₀ := by field_simp
      _ ≤ S (φInv y) := hmin _ hyA

/-! ### 2. The push-forward to the chart -/

/-- The integral over the neighborhood is an integral over the ball with the density `J`. -/
lemma chart_integral {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {k : ℕ} {S : X → ℝ} {U₀ : Set X} (hU : IsOpen U₀) {r : ℝ}
    {φ : X → (Fin k → ℝ)} (hφ : Measurable φ) {J T : (Fin k → ℝ) → ℝ} (hJ : Measurable J)
    (hJ0 : ∀ y, 0 ≤ J y) (hT : Measurable T) (hTS : ∀ x ∈ U₀, T (φ x) = S x)
    (hmap : Measure.map φ (μ.restrict U₀) =
      (volume.restrict (Metric.ball (0 : Fin k → ℝ) r)).withDensity
        (fun y => ENNReal.ofReal (J y))) (β : ℝ) :
    ∫ x in U₀, Real.exp (-β * S x) ∂μ =
      ∫ y in Metric.ball (0 : Fin k → ℝ) r, Real.exp (-(β * T y)) * J y := by
  have hmeas : Measurable fun y => Real.exp (-(β * T y)) := by fun_prop
  calc ∫ x in U₀, Real.exp (-β * S x) ∂μ = ∫ x in U₀, Real.exp (-(β * T (φ x))) ∂μ :=
        setIntegral_congr_fun hU.measurableSet fun x hx => by simp only [hTS x hx, neg_mul]
    _ = ∫ y, Real.exp (-(β * T y)) ∂(Measure.map φ (μ.restrict U₀)) :=
        (integral_map (f := fun y => Real.exp (-(β * T y))) hφ.aemeasurable
          hmeas.aestronglyMeasurable).symm
    _ = _ := by
        rw [hmap, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [ENNReal.toReal_ofReal (hJ0 y), smul_eq_mul]
        ring

/-- The substitution `y = s z` in the integral over the ball. -/
lemma ball_integral_scale {k : ℕ} (T J : (Fin k → ℝ) → ℝ) (r : ℝ) {J₀ s : ℝ} (hJ₀ : J₀ ≠ 0)
    (hs : 0 < s) :
    ∫ y in Metric.ball (0 : Fin k → ℝ) r, Real.exp (-((s ^ 2)⁻¹ * T y)) * J y =
      J₀ * s ^ k * ∫ z, chartFun T (fun y => J y / J₀) r s (s • z) := by
  rw [Measure.integral_comp_smul_of_nonneg volume (chartFun T (fun y => J y / J₀) r s) s
    (hR := hs.le), Module.finrank_fin_fun, smul_eq_mul]
  unfold chartFun
  rw [integral_indicator measurableSet_ball]
  have h1 : ∀ y, Real.exp (-((s ^ 2)⁻¹ * T y)) * (J y / J₀) =
      J₀⁻¹ * (Real.exp (-((s ^ 2)⁻¹ * T y)) * J y) := fun y => by field_simp
  simp only [h1]
  rw [integral_const_mul]
  field_simp

/-! ### 3. The logarithm -/

/-- The expansion of the logarithm from the expansion of the scaled integral `I` and an
exponentially small rest `R`. -/
lemma log_expansion {Z I R : ℝ → ℝ} {k : ℕ} {J₀ G B δ : ℝ} (hJ₀ : 0 < J₀) (hG : 0 < G)
    (hδ : 0 < δ) (hZpos : ∀ β, 0 < β → 0 < Z β)
    (hZ : ∀ β, 0 < β → Z β = J₀ * ((√β)⁻¹) ^ k * I ((√β)⁻¹) + R β)
    (hR0 : ∀ β, 0 < β → 0 ≤ R β) (hR : ∀ β, 0 < β → R β ≤ Real.exp (-δ * β))
    (hI : Tendsto (fun s => (I s - G) / s ^ 2) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun β => β * (Real.log (Z β) -
      (Real.log (J₀ * G) - ((k : ℝ) / 2) * Real.log β))) atTop (𝓝 (B / G)) := by
  have hs : Tendsto (fun β : ℝ => (√β)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop
  have h1 : Tendsto (fun β : ℝ => (I ((√β)⁻¹) - G) / ((√β)⁻¹) ^ 2 / G) atTop (𝓝 (B / G)) :=
    (hI.comp hs).div_const G
  have h2 : Tendsto (fun β : ℝ => β * R β / (J₀ * ((√β)⁻¹) ^ k * G)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun β : ℝ => (J₀ * G)⁻¹ * (β ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-δ * β)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 1 : ℕ) : ℝ) δ hδ).const_mul
        (J₀ * G)⁻¹
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_gt_atTop 0] with β hβ
      have := hR0 β hβ
      positivity
    · filter_upwards [eventually_ge_atTop 1] with β hβ
      have hβ0 : 0 < β := by linarith
      have hsq : 0 < √β := Real.sqrt_pos.2 hβ0
      have h4 : √β ^ k ≤ β ^ k := by
        refine pow_le_pow_left₀ hsq.le ?_ k
        rw [Real.sqrt_le_left hβ0.le]
        nlinarith
      have h5 : β * R β / (J₀ * ((√β)⁻¹) ^ k * G) = (J₀ * G)⁻¹ * (β * √β ^ k * R β) := by
        rw [inv_pow]; field_simp
      rw [h5, Real.rpow_natCast, pow_succ']
      have h6 := hR β hβ0
      have h7 := hR0 β hβ0
      gcongr
  have h3 := h1.add h2
  rw [add_zero] at h3
  have h4 : Tendsto (fun β : ℝ => β * (Z β / (J₀ * ((√β)⁻¹) ^ k * G) - 1)) atTop (𝓝 (B / G)) := by
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    have hsq : 0 < √β := Real.sqrt_pos.2 hβ
    have h5 : ((√β)⁻¹) ^ 2 = β⁻¹ := by rw [inv_pow, Real.sq_sqrt hβ.le]
    have h6 : 0 < ((√β)⁻¹) ^ k := by positivity
    rw [h5, hZ β hβ]
    set w := ((√β)⁻¹) ^ k
    field_simp
    ring
  refine (Real.tendsto_mul_log_one_add_of_tendsto h4).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hsq : 0 < √β := Real.sqrt_pos.2 hβ
  have h6 : 0 < ((√β)⁻¹) ^ k := by positivity
  have h7 : Real.log (((√β)⁻¹) ^ k) = -((k : ℝ) / 2 * Real.log β) := by
    rw [Real.log_pow, Real.log_inv, Real.log_sqrt hβ.le]
    ring
  rw [add_sub_cancel, Real.log_div (hZpos β hβ).ne' (by positivity),
    Real.log_mul (by positivity) hG.ne', Real.log_mul hJ₀.ne' h6.ne', h7,
    Real.log_mul hJ₀.ne' hG.ne']
  ring
end LaplaceFirst

open LaplaceFirst

/-- **First correction in the method of Laplace at a unique nondegenerate minimum.** On a compact
probability space with a continuous action `S ≥ 0` that vanishes at one point `x₀` only, with a chart at
`x₀` in which `S = ½ ⟨y, Q y⟩ + P₄(y) + O(‖y‖⁵)` and the density of the measure is
`J(0) (1 + J₂(y) + O(‖y‖⁴))`, one has
`log ∫ exp(-β S) dμ = c - (k/2) log β + β⁻¹ E(J₂(Z) - P₄(Z)) + o(β⁻¹)`
for a centered vector `Z` with covariance `Q⁻¹` and the Gaussian moments of order one, two and four. -/
public theorem laplace_unique_min_first_correction_proof :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ]
      (k : ℕ), 1 ≤ k →
      ∀ (S : X → ℝ), Continuous S → ∀ (x₀ : X),
      S x₀ = 0 → (∀ x : X, x ≠ x₀ → 0 < S x) →
      ∀ (U₀ : Set X), IsOpen U₀ → x₀ ∈ U₀ →
      ∀ (r₀ : ℝ), 0 < r₀ →
      ∀ (φ : X → (Fin k → ℝ)) (φInv : (Fin k → ℝ) → X),
      Measurable φ → ContinuousOn φ U₀ → ContinuousOn φInv (Metric.ball 0 r₀) → φ x₀ = 0 →
      Set.MapsTo φ U₀ (Metric.ball 0 r₀) →
      Set.MapsTo φInv (Metric.ball 0 r₀) U₀ →
      (∀ x ∈ U₀, φInv (φ x) = x) →
      (∀ y ∈ Metric.ball 0 r₀, φ (φInv y) = y) →
      ∀ (J : (Fin k → ℝ) → ℝ), Measurable J → (∀ y, 0 ≤ J y) →
      0 < J 0 →
      Measure.map φ (μ.restrict U₀) =
        (volume.restrict (Metric.ball (0 : Fin k → ℝ) r₀)).withDensity
          (fun y => ENNReal.ofReal (J y)) →
      ∀ (δ : ℝ), 0 < δ → (∀ x : X, x ∉ U₀ → δ ≤ S x) →
      ∀ (Q Cov : Matrix (Fin k) (Fin k) ℝ),
      Q.IsHermitian →
      (∀ y : Fin k → ℝ, y ≠ 0 → 0 < dotProduct y (Q.mulVec y)) →
      Q * Cov = 1 →
      ∀ (P4 J2 : (Fin k → ℝ) → ℝ),
      Continuous P4 → Continuous J2 →
      (∀ (t : ℝ) (y : Fin k → ℝ), P4 (t • y) = t ^ 4 * P4 y) →
      (∀ (t : ℝ) (y : Fin k → ℝ), J2 (t • y) = t ^ 2 * J2 y) →
      (∃ CS ≥ 0, ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r₀,
        |S (φInv y) - ((1 / 2 : ℝ) * dotProduct y (Q.mulVec y) + P4 y)| ≤ CS * ‖y‖ ^ 5) →
      (∃ CJ ≥ 0, ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r₀,
        |J y / J 0 - (1 + J2 y)| ≤ CJ * ‖y‖ ^ 4) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : Fin k → Ω → ℝ) (c_gauss : ℝ),
        (∀ i : Fin k, Measurable (Z i)) ∧
        (∀ i : Fin k, Integrable (Z i) P) ∧
        (∀ i j : Fin k, Integrable (fun ω => Z i ω * Z j ω) P) ∧
        (∀ i j p q : Fin k, Integrable (fun ω => Z i ω * Z j ω * Z p ω * Z q ω) P) ∧
        (∀ i : Fin k, ∫ ω, Z i ω ∂P = 0) ∧
        (∀ i j : Fin k, ∫ ω, Z i ω * Z j ω ∂P = Cov i j) ∧
        (∀ i j p q : Fin k,
          ∫ ω, Z i ω * Z j ω * Z p ω * Z q ω ∂P =
            Cov i j * Cov p q + Cov i p * Cov j q + Cov i q * Cov j p) ∧
        (∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
          |β * (Real.log (∫ x, Real.exp (-β * S x) ∂μ) -
              (c_gauss - ((k : ℝ) / 2) * Real.log β)) -
            (∫ ω, (J2 (fun i => Z i ω) - P4 (fun i => Z i ω)) ∂P)| < ε) := by
  intro X _ _ _ _ μ _ k _hk S hS x₀ hS0 hSpos U₀ hU hx₀ r₀ hr₀ φ φInv hφm hφc hφIc hφ0 hmaps
    hmapsInv hleft hright J hJm hJ0 hJpos hmap δ hδ hgap Q Cov hQ hQpos hinv P4 J2 hP4c hJ2c hP4h
    hJ2h hSrem hJrem
  classical
  obtain ⟨CS, hCS, hSrem⟩ := hSrem
  obtain ⟨CJ, hCJ, hJrem⟩ := hJrem
  obtain ⟨C4, hC4, hP4⟩ := hom_abs_le (by norm_num) hP4c hP4h
  obtain ⟨c, hc, hq⟩ := hom_lower (n := 2) (by norm_num) (qf_continuous (Q := Q)) qf_smul
    fun y hy => mul_pos (by norm_num) (hQpos y hy)
  obtain ⟨m, hm, hmc, hSl⟩ := chart_lower hS hSpos hU hx₀ hr₀ hφc hφ0 hright hc hq hC4 hP4 hCS
    (fun y hy => hSrem y hy)
  -- the action in the chart, extended by zero
  set T : (Fin k → ℝ) → ℝ := (Metric.ball (0 : Fin k → ℝ) r₀).piecewise (S ∘ φInv) fun _ => 0
    with hT
  have hTball : ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r₀, T y = S (φInv y) := fun y hy => by
    rw [hT, Set.piecewise_eq_of_mem _ _ _ hy]; rfl
  have hTm : Measurable T :=
    (hS.comp_continuousOn hφIc).measurable_piecewise continuousOn_const measurableSet_ball
  have hqm : ∀ z : Fin k → ℝ, m * ‖z‖ ^ 2 ≤ qf Q z := fun z =>
    (mul_le_mul_of_nonneg_right hmc (by positivity)).trans (hq z)
  have hdata : ChartData (qf Q) P4 J2 T (fun y => J y / J 0) r₀ m CS CJ :=
    { hr := hr₀, hc := hm, hCS := hCS, hCJ := hCJ
      q_cont := qf_continuous, P4_cont := hP4c, J2_cont := hJ2c
      q_hom := qf_smul, P4_hom := hP4h, J2_hom := hJ2h
      T_meas := hTm, j_meas := hJm.div_const _
      q_lower := hqm
      T_lower := fun y hy => by rw [hTball y hy]; exact hSl y hy
      T_rem := fun y hy => by rw [hTball y hy]; exact hSrem y hy
      j_rem := hJrem }
  have hG := mass_pos hm hqm
  -- the integral over the space
  have hSnn : ∀ x, 0 ≤ S x := fun x => by
    rcases eq_or_ne x x₀ with rfl | hx
    · exact hS0.ge
    · exact (hSpos x hx).le
  have hint : ∀ β : ℝ, 0 < β → Integrable (fun x => Real.exp (-β * S x)) μ := fun β hβ => by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [hSnn x]
  have hlim := log_expansion (k := k) (Z := fun β => ∫ x, Real.exp (-β * S x) ∂μ)
    (I := fun s => ∫ z, chartFun T (fun y => J y / J 0) r₀ s (s • z))
    (R := fun β => ∫ x in U₀ᶜ, Real.exp (-β * S x) ∂μ) hJpos hG hδ
    (fun β hβ => integral_exp_pos (f := fun x => -β * S x) (hint β hβ))
    (fun β hβ => by
      have hs : 0 < (√β)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hβ)
      have h1 : (((√β)⁻¹) ^ 2)⁻¹ = β := by rw [inv_pow, Real.sq_sqrt hβ.le, inv_inv]
      have h2 := ball_integral_scale T J r₀ hJpos.ne' hs
      rw [h1] at h2
      rw [← h2, ← chart_integral hU hφm hJm hJ0 hTm
        (fun x hx => by rw [hTball _ (hmaps hx), hleft x hx]) hmap β]
      exact (integral_add_compl hU.measurableSet (hint β hβ)).symm)
    (fun β _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    (fun β hβ => by
      have h1 : ∫ x in U₀ᶜ, Real.exp (-β * S x) ∂μ ≤ ∫ _x in U₀ᶜ, Real.exp (-δ * β) ∂μ := by
        refine setIntegral_mono_on (hint β hβ).integrableOn (integrable_const _).integrableOn
          hU.measurableSet.compl fun x hx => Real.exp_le_exp.2 ?_
        nlinarith [hgap x hx]
      refine h1.trans ?_
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one)
    (scaled_limit hdata)
  refine ⟨Fin k → ℝ, inferInstance, gaussLaw Q, gaussLaw_prob hm hqm, fun i z => z i,
    Real.log (J 0 * ∫ z : Fin k → ℝ, Real.exp (-qf Q z)), fun i => measurable_pi_apply i,
    fun i => gaussLaw_integrable hm hqm (int_w1 hm hqm i),
    fun i j => gaussLaw_integrable hm hqm (int_w2 hm hqm i j),
    fun i j p l => gaussLaw_integrable hm hqm (int_w4 hm hqm i j p l), fun i => ?_, fun i j => ?_,
    fun i j p l => ?_, fun ε hε => ?_⟩
  · rw [gaussLaw_integral hm hqm, mom1 hQ hinv hm hqm, zero_div]
  · rw [gaussLaw_integral hm hqm, mom2 hQ hinv hm hqm, mul_div_cancel_right₀ _ hG.ne']
  · rw [gaussLaw_integral hm hqm, mom4 hQ hinv hm hqm, mul_div_cancel_right₀ _ hG.ne']
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
    refine ⟨max N 1, lt_max_of_lt_right one_pos, fun β hβ => ?_⟩
    have h1 := hN β ((le_max_left _ _).trans hβ)
    rw [Real.dist_eq] at h1
    rw [gaussLaw_integral hm hqm]
    exact h1

end PCMMassGap
