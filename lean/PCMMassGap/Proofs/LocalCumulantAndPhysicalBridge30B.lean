-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PCMMassGap.Proofs.OneStepRenewalClosure30B

/-!
# Local-Integrand Second-Order Cumulant Expansion & Growing-Cutoff `β⁻¹` Limit

Resolves unbounded polynomial blowup in Gaussian second-order cumulant expansions
(`v1.tex:1475–1478`, Section 4 fixed-volume Laplace matching):

1. **Explicit-Constant Bounded Cumulant Expansion (`cumulant_second_order_explicit`):**
   - Exposes the exact cutoff dependence `K := K₁ + K₂ + 1`, `t₀ = 1 / (8 * K²)`, and
     `C_cum = 40 * K⁶` directly in the theorem statement (no hidden existential constants),
     enabling growing polylogarithmic cutoffs `K(β) = O((log β)^A)` as `β → ∞`.
2. **Local-Integrand Cumulant Expansion (`local_cumulant_second_order_explicit` &
   `local_cumulant_exp_residual_explicit`):**
   - Applies to ANY actual nonnegative integrable physical integrand `F_phys : Ω → ℝ` that
     matches `exp(-t V₁ - t² V₂)` ONLY locally on a measurable good set `E_good` (up to an
     additive error `ε_loc` or multiplicative exponential residual `|R_loc| ≤ r_loc ≤ 1`), while
     controlling `E_goodᶜ` purely through the actual exterior integral `∫_{E_goodᶜ} F_phys ∂P ≤ ε_tail`
     and polynomial moment tails `δ₀, δ₁, δ₂, δ₁₂` of `V₁, V₂`.
   - NEVER assumes global integrability of `exp(-t V₁ - t² V₂)` on `Ω` (which fails even for a
     single `SU(2)` chord because `+t² x⁴ / 48` has non-integrable Gaussian tails!).
3. **Growing-Cutoff `β → ∞` Limit (`local_cumulant_growing_cutoff_inv_beta`):**
   - Plugs `t = β^{-1/2}` with polylogarithmically growing truncation bounds
     `K₁(β), K₂(β) ≤ C_K (log β)^A`, local residual `O(β^{-3/2} (log β)^B)`, and exterior/moment
     tails `O(β^{-2})` into `local_cumulant_second_order_explicit`, proving exact convergence of
     `β * (-log E[F_phys β] - β^{-1/2} E[V₁]) → E[V₂] - (1/2) Var(V₁)` as `β → ∞`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory

/-! ### 1. Elementary Taylor & Logarithm Bounds -/

private lemma abs_exp_sub_quad_le_loc {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have hbound := Real.exp_bound (x := u) (n := 3) (by linarith) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ)) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hbound
  have hcoeff : ((3 : ℕ) + 1 : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) ≤ 1 := by
    norm_num [Nat.factorial]
  exact hbound.trans (by
    have hmul := mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (abs_nonneg u) 3)
    linarith)

private lemma abs_exp_sub_one_le_two_mul {r : ℝ} (hr : |r| ≤ 1) :
    |Real.exp r - 1| ≤ 2 * |r| := by
  have hbound := Real.exp_bound (x := r) (n := 1) hr (by norm_num)
  have hsum : (∑ m ∈ Finset.range 1, r ^ m / (m.factorial : ℝ)) = 1 := by
    simp [Nat.factorial]
  rw [hsum] at hbound
  norm_num [Nat.factorial] at hbound
  linarith

private lemma abs_log_one_add_sub_quad_le_loc {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.log (1 + w) - (w - w ^ 2 / 2)| ≤ |w| ^ 3 := by
  have h1w_pos : 0 < 1 + w := by linarith [(abs_le.mp hw).1]
  have h1w_ge : 1 / 2 ≤ 1 + w := by linarith [(abs_le.mp hw).1]
  let g : ℝ → ℝ := fun s => Real.log (1 + s) - (s - s ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (s ^ 2 / (1 + s)) s := by
    intro s hs
    have hs_pos : 0 < 1 + s := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
      simpa using h1.log hs_pos.ne'
    have hpoly : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - s) s := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * s ^ (2 - 1)) / 2) s :=
        (hasDerivAt_pow 2 s).div_const 2
      have hsub : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - (2 * s ^ (2 - 1)) / 2) s :=
        (hasDerivAt_id s).sub hsq
      have hval : 1 - (2 * s ^ (2 - 1)) / 2 = 1 - s := by norm_num
      rwa [hval] at hsub
    have hdiff := hlog.sub hpoly
    convert hdiff using 1
    field_simp [hs_pos.ne']; ring
  have hbound_s : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |s ^ 2 / (1 + s)| ≤ 2 * s ^ 2 := by
    intro s hs
    have hs_ge : 1 / 2 ≤ 1 + s := by linarith [hs.1]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg s) (by linarith))]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg s]
  rcases le_total 0 w with hw_nn | hw_np
  · have hsub : Set.Icc (0 : ℝ) w ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun s hs =>
      ⟨by linarith [hs.1], hs.2.trans (abs_le.mp hw).2⟩
    have hcont : ContinuousOn g (Set.Icc 0 w) := fun s hs =>
      (hderiv s (hsub hs)).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) w, HasDerivAt g (s ^ 2 / (1 + s)) s := fun s hs =>
      hderiv s (hsub ⟨hs.1.le, hs.2.le⟩)
    have hup : g w ≤ w ^ 3 := by
      let φ : ℝ → ℝ := fun s => s ^ 3 - g s
      have hφ0 : φ 0 = 0 := by simp [φ, hg0]
      have hφ_mono : MonotoneOn φ (Set.Icc 0 w) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 w) ?_ ?_ ?_
        · exact (continuousOn_pow 3).sub hcont
        · have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 w)) := fun s hs =>
            (hdiff s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt
          exact (differentiableOn_pow 3).sub hg_diff
        · intro s hs
          rw [interior_Icc] at hs
          have hd : HasDerivAt φ (3 * s ^ 2 - s ^ 2 / (1 + s)) s :=
            (by simpa using hasDerivAt_pow 3 s : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s).sub
              (hdiff s hs)
          rw [hd.deriv]
          have h1s : 1 ≤ 1 + s := by linarith [hs.1]
          have hdiv : s ^ 2 / (1 + s) ≤ s ^ 2 := div_le_self (sq_nonneg s) h1s
          linarith [sq_nonneg s]
      have := hφ_mono ⟨le_rfl, hw_nn⟩ ⟨hw_nn, le_rfl⟩ hw_nn
      dsimp only [φ] at this; linarith
    have hlo : 0 ≤ g w := by
      have hg_mono : MonotoneOn g (Set.Icc 0 w) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 w) hcont
          (fun s hs => (hdiff s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        rw [interior_Icc] at hs
        rw [(hdiff s hs).deriv]
        exact div_nonneg (sq_nonneg s) (by linarith [hs.1])
      have := hg_mono ⟨le_rfl, hw_nn⟩ ⟨hw_nn, le_rfl⟩ hw_nn
      linarith
    rw [abs_of_nonneg hlo, abs_of_nonneg hw_nn]; exact hup
  · have hsub : Set.Icc w (0 : ℝ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun s hs =>
      ⟨by linarith only [(abs_le.mp hw).1, hs.1], by linarith only [hs.2]⟩
    have hcont : ContinuousOn g (Set.Icc w 0) := fun s hs =>
      (hderiv s (hsub hs)).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo w (0 : ℝ), HasDerivAt g (s ^ 2 / (1 + s)) s := fun s hs =>
      hderiv s (hsub ⟨hs.1.le, hs.2.le⟩)
    have hlo : w ^ 3 ≤ g w := by
      let φ : ℝ → ℝ := fun s => g s - s ^ 3
      have hφ0 : φ 0 = 0 := by simp [φ, hg0]
      have hφ_anti : AntitoneOn φ (Set.Icc w 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc w 0) ?_ ?_ ?_
        · exact hcont.sub (continuousOn_pow 3)
        · have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc w 0)) := fun s hs =>
            (hdiff s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt
          exact hg_diff.sub (differentiableOn_pow 3)
        · intro s hs
          rw [interior_Icc] at hs
          have hd : HasDerivAt φ (s ^ 2 / (1 + s) - 3 * s ^ 2) s :=
            (hdiff s hs).sub (by simpa using hasDerivAt_pow 3 s : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s)
          rw [hd.deriv]
          have h1s : 1 / 2 ≤ 1 + s := by linarith [(hsub ⟨hs.1.le, hs.2.le⟩).1]
          have hdiv : s ^ 2 / (1 + s) ≤ 2 * s ^ 2 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg s]
          linarith [sq_nonneg s]
      have := hφ_anti ⟨le_rfl, hw_np⟩ ⟨hw_np, le_rfl⟩ hw_np
      dsimp only [φ] at this; linarith
    have hup : g w ≤ 0 := by
      have hg_mono : MonotoneOn g (Set.Icc w 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc w 0) hcont
          (fun s hs => (hdiff s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        rw [interior_Icc] at hs
        rw [(hdiff s hs).deriv]
        exact div_nonneg (sq_nonneg s) (by linarith [(hsub ⟨hs.1.le, hs.2.le⟩).1])
      have := hg_mono ⟨le_rfl, hw_np⟩ ⟨hw_np, le_rfl⟩ hw_np
      linarith
    rw [abs_of_nonpos hup, abs_of_nonpos hw_np]
    have hneg : (-w) ^ 3 = -w ^ 3 := by ring
    linarith

private lemma abs_log_sub_log_le_div_loc {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have hle_case : ∀ u v : ℝ, a ≤ u → u ≤ v → Real.log v - Real.log u ≤ (v - u) / a := by
    intro u v hau huv
    have hu : 0 < u := lt_of_lt_of_le ha hau
    have hv : 0 < v := lt_of_lt_of_le hu huv
    rw [← Real.log_div hv.ne' hu.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu)
    have hsub : v / u - 1 = (v - u) / u := by field_simp [hu.ne']
    rw [hsub] at hlog
    exact hlog.trans (div_le_div_of_nonneg_left (by linarith) ha hau)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le ha hx) hxy)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle_case x y hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le ha hy) hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle_case y x hy hyx

/-! ### 2. Explicit-Constant Bounded Second-Order Cumulant Expansion -/

/-- **Explicit-constant bounded second-order cumulant expansion (`v1.tex:1475–1478`):**
exposes `K := K₁ + K₂ + 1`, `|t| ≤ 1 / (8 * K²)`, and `C_cum = 40 * K⁶` explicitly! -/
public theorem cumulant_second_order_explicit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (V₁ V₂ : Ω → ℝ) (hV₁_meas : Measurable V₁) (hV₂_meas : Measurable V₂)
    {K₁ K₂ t : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hV₁_bdd : ∀ ω, |V₁ ω| ≤ K₁) (hV₂_bdd : ∀ ω, |V₂ ω| ≤ K₂)
    (ht : |t| ≤ 1 / (8 * (K₁ + K₂ + 1) ^ 2)) :
    |(-Real.log (∫ ω, Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) ∂P)) -
      (t * (∫ ω, V₁ ω ∂P) +
        t ^ 2 * ((∫ ω, V₂ ω ∂P) -
          (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2)))| ≤
      40 * (K₁ + K₂ + 1) ^ 6 * |t| ^ 3 := by
  let K : ℝ := K₁ + K₂ + 1
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  have hK2_ge1 : 1 ≤ K ^ 2 := by nlinarith
  have ht_le1 : |t| ≤ 1 := ht.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have htK_le : |t| * K ≤ 1 / 8 := by
    have h1 : |t| * K ≤ (1 / (8 * K ^ 2)) * K := mul_le_mul_of_nonneg_right ht hK_pos.le
    have h2 : (1 / (8 * K ^ 2)) * K = 1 / (8 * K) := by field_simp [hK_pos.ne']
    have h3 : 1 / (8 * K) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let u : Ω → ℝ := fun ω => -t * V₁ ω - t ^ 2 * V₂ ω
  have hu_bdd : ∀ ω, |u ω| ≤ |t| * K := fun ω => by
    have h1 := abs_sub (-t * V₁ ω) (t ^ 2 * V₂ ω)
    rw [abs_mul, abs_neg, abs_mul, abs_pow] at h1
    have h2 : |t| * |V₁ ω| ≤ |t| * K₁ := mul_le_mul_of_nonneg_left (hV₁_bdd ω) (abs_nonneg t)
    have h3 : |t| ^ 2 * |V₂ ω| ≤ |t| * K₂ := by
      have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
      calc |t| ^ 2 * |V₂ ω| ≤ |t| * |V₂ ω| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
        _ ≤ |t| * K₂ := mul_le_mul_of_nonneg_left (hV₂_bdd ω) (abs_nonneg t)
    dsimp only [u, K]; linarith [abs_nonneg t]
  have hu_half : ∀ ω, |u ω| ≤ 1 / 2 := fun ω => (hu_bdd ω).trans (htK_le.trans (by norm_num))
  have hint_V1 : Integrable V₁ P :=
    Integrable.of_bound hV₁_meas.aestronglyMeasurable K₁ (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hV₁_bdd ω)
  have hint_V2 : Integrable V₂ P :=
    Integrable.of_bound hV₂_meas.aestronglyMeasurable K₂ (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hV₂_bdd ω)
  have hint_V1sq : Integrable (fun ω => (V₁ ω) ^ 2) P :=
    Integrable.of_bound (hV₁_meas.pow_const 2).aestronglyMeasurable (K₁ ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hV₁_bdd ω) 2)
  have hu_meas : Measurable u := (hV₁_meas.const_mul (-t)).sub (hV₂_meas.const_mul (t ^ 2))
  have hint_exp : Integrable (fun ω => Real.exp (u ω)) P :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hu_meas).aestronglyMeasurable
      (Real.exp (1 / 2)) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((abs_le.mp (hu_half ω)).2))
  let Q : Ω → ℝ := fun ω => 1 - t * V₁ ω + t ^ 2 * (-V₂ ω + (V₁ ω) ^ 2 / 2)
  have hint_Q : Integrable Q P :=
    ((integrable_const (1 : ℝ)).sub (hint_V1.const_mul t)).add
      (((hint_V2.neg).add (hint_V1sq.div_const 2)).const_mul (t ^ 2))
  have hpt_err : ∀ ω, |Real.exp (u ω) - Q ω| ≤ 3 * K ^ 3 * |t| ^ 3 := fun ω => by
    have h1 := abs_exp_sub_quad_le_loc (hu_half ω)
    have hdiff : (1 + u ω + (u ω) ^ 2 / 2) - Q ω =
        t ^ 3 * (V₁ ω * V₂ ω) + t ^ 4 * ((V₂ ω) ^ 2 / 2) := by dsimp only [u, Q]; ring
    have h2 : |(1 + u ω + (u ω) ^ 2 / 2) - Q ω| ≤ 2 * K ^ 2 * |t| ^ 3 := by
      rw [hdiff]
      have ht_a := abs_add_le (t ^ 3 * (V₁ ω * V₂ ω)) (t ^ 4 * ((V₂ ω) ^ 2 / 2))
      rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_pow, abs_div, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht_a
      have hv12 : |V₁ ω| * |V₂ ω| ≤ K ^ 2 := by
        have h1' : |V₁ ω| ≤ K := (hV₁_bdd ω).trans (by dsimp only [K]; linarith)
        have h2' : |V₂ ω| ≤ K := (hV₂_bdd ω).trans (by dsimp only [K]; linarith)
        nlinarith [abs_nonneg (V₁ ω), abs_nonneg (V₂ ω)]
      have hv22 : |V₂ ω| ^ 2 / 2 ≤ K ^ 2 := by
        have h2' : |V₂ ω| ≤ K := (hV₂_bdd ω).trans (by dsimp only [K]; linarith)
        nlinarith [abs_nonneg (V₂ ω)]
      have ht4 : |t| ^ 4 ≤ |t| ^ 3 := by
        rw [pow_succ]; nlinarith [pow_nonneg (abs_nonneg t) 3]
      calc |t ^ 3 * (V₁ ω * V₂ ω) + t ^ 4 * ((V₂ ω) ^ 2 / 2)|
          ≤ |t| ^ 3 * (|V₁ ω| * |V₂ ω|) + |t| ^ 4 * (|V₂ ω| ^ 2 / 2) := ht_a
        _ ≤ |t| ^ 3 * K ^ 2 + |t| ^ 3 * K ^ 2 := by
            have hA := mul_le_mul_of_nonneg_left hv12 (pow_nonneg (abs_nonneg t) 3)
            have hB := mul_le_mul ht4 hv22 (by positivity) (pow_nonneg (abs_nonneg t) 3)
            linarith
        _ = 2 * K ^ 2 * |t| ^ 3 := by ring
    have hu3 : |u ω| ^ 3 ≤ K ^ 3 * |t| ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hu_bdd ω) 3
      rw [mul_pow] at this; linarith
    have hK23 : 2 * K ^ 2 ≤ 2 * K ^ 3 := by nlinarith [sq_nonneg K]
    have htri := abs_sub_le (Real.exp (u ω)) (1 + u ω + (u ω) ^ 2 / 2) (Q ω)
    have hmul : 2 * K ^ 2 * |t| ^ 3 ≤ 2 * K ^ 3 * |t| ^ 3 :=
      mul_le_mul_of_nonneg_right hK23 (pow_nonneg (abs_nonneg t) 3)
    linarith
  let m₁ : ℝ := ∫ ω, V₁ ω ∂P
  let m₂ : ℝ := ∫ ω, V₂ ω ∂P
  let s₁ : ℝ := ∫ ω, (V₁ ω) ^ 2 ∂P
  have hm₁_bdd : |m₁| ≤ K₁ := by
    calc |∫ ω, V₁ ω ∂P| ≤ ∫ ω, |V₁ ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, K₁ ∂P := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const K₁) (Filter.Eventually.of_forall hV₁_bdd)
      _ = K₁ := by simp [MeasureTheory.integral_const]
  have hm₂_bdd : |m₂| ≤ K₂ := by
    calc |∫ ω, V₂ ω ∂P| ≤ ∫ ω, |V₂ ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, K₂ ∂P := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const K₂) (Filter.Eventually.of_forall hV₂_bdd)
      _ = K₂ := by simp [MeasureTheory.integral_const]
  have hs₁_bdd : |s₁| ≤ K₁ ^ 2 := by
    rw [abs_of_nonneg (integral_nonneg fun ω => sq_nonneg (V₁ ω))]
    calc ∫ ω, (V₁ ω) ^ 2 ∂P ≤ ∫ _ω, K₁ ^ 2 ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
            (integrable_const (K₁ ^ 2)) (Filter.Eventually.of_forall fun ω => by
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (hV₁_bdd ω) 2; rwa [sq_abs] at h1)
      _ = K₁ ^ 2 := by simp [MeasureTheory.integral_const]
  have hEQ : (∫ ω, Q ω ∂P) = 1 - t * m₁ + t ^ 2 * (-m₂ + s₁ / 2) := by
    dsimp only [Q, m₁, m₂, s₁]
    have h1 : (∫ ω, (1 - t * V₁ ω) + t ^ 2 * (-V₂ ω + (V₁ ω) ^ 2 / 2) ∂P) =
        (∫ ω, (1 - t * V₁ ω) ∂P) + ∫ ω, t ^ 2 * (-V₂ ω + (V₁ ω) ^ 2 / 2) ∂P :=
      integral_add ((integrable_const (1 : ℝ)).sub (hint_V1.const_mul t))
        (((hint_V2.neg).add (hint_V1sq.div_const 2)).const_mul (t ^ 2))
    have h2 : (∫ ω, (1 - t * V₁ ω) ∂P) = 1 - t * ∫ ω, V₁ ω ∂P := by
      rw [integral_sub (integrable_const (1 : ℝ)) (hint_V1.const_mul t), integral_const_mul]
      simp [MeasureTheory.integral_const]
    have h3 : (∫ ω, t ^ 2 * (-V₂ ω + (V₁ ω) ^ 2 / 2) ∂P) =
        t ^ 2 * (-(∫ ω, V₂ ω ∂P) + (∫ ω, (V₁ ω) ^ 2 ∂P) / 2) := by
      rw [integral_const_mul,
          integral_add (f := fun ω => -V₂ ω) (g := fun ω => (V₁ ω) ^ 2 / 2)
            hint_V2.neg (hint_V1sq.div_const 2),
          integral_neg, integral_div]
    rw [h1, h2, h3]
  let w : ℝ := (∫ ω, Real.exp (u ω) ∂P) - 1
  let p : ℝ := -t * m₁ + t ^ 2 * (-m₂ + s₁ / 2)
  have hw_sub : |w - p| ≤ 3 * K ^ 3 * |t| ^ 3 := by
    have heq : w - p = ∫ ω, (Real.exp (u ω) - Q ω) ∂P := by
      dsimp only [w, p]; rw [integral_sub hint_exp hint_Q, hEQ]; ring
    rw [heq]
    calc |∫ ω, (Real.exp (u ω) - Q ω) ∂P|
        ≤ ∫ ω, |Real.exp (u ω) - Q ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, (3 * K ^ 3 * |t| ^ 3) ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hpt_err)
      _ = 3 * K ^ 3 * |t| ^ 3 := by simp [MeasureTheory.integral_const]
  -- Algebraic assembly via `abs_log_one_add_sub_quad_le_loc`
  have hm₁_K : |m₁| ≤ K := hm₁_bdd.trans (by dsimp only [K]; linarith)
  have hm₂_K : |m₂| ≤ K := hm₂_bdd.trans (by dsimp only [K]; linarith)
  have hs₁_K2 : |s₁| ≤ K ^ 2 := hs₁_bdd.trans (by
    have : K₁ ≤ K := by dsimp only [K]; linarith
    nlinarith)
  have hp_le3 : |p| ≤ 3 * K ^ 2 * |t| := by
    have h1 := abs_add_le (-t * m₁) (t ^ 2 * (-m₂ + s₁ / 2))
    rw [abs_mul, abs_neg, abs_mul, abs_pow] at h1
    have h2 : |-m₂ + s₁ / 2| ≤ K + K ^ 2 / 2 := by
      have ha := abs_add_le (-m₂) (s₁ / 2)
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
      linarith
    have h3 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    have h4 : |t| * |m₁| ≤ |t| * K := mul_le_mul_of_nonneg_left hm₁_K (abs_nonneg t)
    have h5 : |t| ^ 2 * |-m₂ + s₁ / 2| ≤ |t| * (K + K ^ 2 / 2) :=
      mul_le_mul h3 h2 (abs_nonneg _) (abs_nonneg t)
    have hK_le : K ≤ K ^ 2 := by nlinarith
    have hsum : K + (K + K ^ 2 / 2) ≤ 3 * K ^ 2 := by linarith
    calc |p| ≤ |t| * |m₁| + |t| ^ 2 * |-m₂ + s₁ / 2| := h1
      _ ≤ |t| * K + |t| * (K + K ^ 2 / 2) := by linarith
      _ = |t| * (K + (K + K ^ 2 / 2)) := by ring
      _ ≤ |t| * (3 * K ^ 2) := mul_le_mul_of_nonneg_left hsum (abs_nonneg t)
      _ = 3 * K ^ 2 * |t| := by ring
  have htK2 : |t| * K ^ 2 ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_right ht (sq_nonneg K)
    have h2 : (1 / (8 * K ^ 2)) * K ^ 2 = 1 / 8 := by field_simp [(sq_pos_of_pos hK_pos).ne']
    linarith
  have hw_le_31 : |w| ≤ (31 / 10 : ℝ) * K ^ 2 * |t| := by
    have h1 := abs_sub_le w p 0
    rw [sub_zero, sub_zero] at h1
    have h2 : 3 * K ^ 3 * |t| ^ 3 ≤ (1 / 10 : ℝ) * K ^ 2 * |t| := by
      have hkt : K * |t| ≤ 1 / 8 := by rw [mul_comm]; exact htK_le
      have ht8 : |t| ≤ 1 / 8 := (le_mul_of_one_le_right (abs_nonneg t) hK_ge1).trans htK_le
      have hkt2 : K * |t| ^ 2 ≤ 1 / 64 := by
        calc K * |t| ^ 2 = (K * |t|) * |t| := by ring
          _ ≤ (1 / 8 : ℝ) * (1 / 8 : ℝ) := mul_le_mul hkt ht8 (abs_nonneg t) (by norm_num)
          _ = 1 / 64 := by norm_num
      have h3c : 3 * (K * |t| ^ 2) ≤ 1 / 10 := by linarith
      calc 3 * K ^ 3 * |t| ^ 3 = (3 * (K * |t| ^ 2)) * (K ^ 2 * |t|) := by ring
        _ ≤ (1 / 10 : ℝ) * (K ^ 2 * |t|) :=
            mul_le_mul_of_nonneg_right h3c (mul_nonneg (sq_nonneg K) (abs_nonneg t))
        _ = (1 / 10 : ℝ) * K ^ 2 * |t| := by ring
    linarith
  have hw_half : |w| ≤ 1 / 2 := by
    calc |w| ≤ (31 / 10 : ℝ) * K ^ 2 * |t| := hw_le_31
      _ = (31 / 10 : ℝ) * (|t| * K ^ 2) := by ring
      _ ≤ (31 / 10 : ℝ) * (1 / 8 : ℝ) := by linarith
      _ ≤ 1 / 2 := by norm_num
  have hlog_w := abs_log_one_add_sub_quad_le_loc hw_half
  have h1w_eq : 1 + w = ∫ ω, Real.exp (u ω) ∂P := by dsimp only [w]; ring
  rw [h1w_eq] at hlog_w
  -- Split `|(-log(1 + w)) - target| ≤ |log(1+w) - (w - w^2/2)| + |w - p| + |(w^2 - p^2)/2| + |(p^2 - t^2 m_1^2)/2|`
  have hw3 : |w| ^ 3 ≤ 30 * K ^ 6 * |t| ^ 3 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg w) hw_le_31 3
    have h2 : ((31 / 10 : ℝ) * K ^ 2 * |t|) ^ 3 = ((31 / 10 : ℝ) ^ 3) * K ^ 6 * |t| ^ 3 := by ring
    have h3 : (31 / 10 : ℝ) ^ 3 ≤ 30 := by norm_num
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3 (pow_nonneg hK_pos.le 6)) (pow_nonneg (abs_nonneg t) 3))
  have hw2_p2 : |(w ^ 2 - p ^ 2) / 2| ≤ 3 * K ^ 3 * |t| ^ 3 := by
    rw [show (w ^ 2 - p ^ 2) / 2 = (w - p) * ((w + p) / 2) by ring, abs_mul]
    have hwp : |(w + p) / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hp_half : |p| ≤ 1 / 2 := by
        calc |p| ≤ 3 * K ^ 2 * |t| := hp_le3
          _ = 3 * (|t| * K ^ 2) := by ring
          _ ≤ 3 * (1 / 8 : ℝ) := by linarith
          _ ≤ 1 / 2 := by norm_num
      linarith [abs_add_le w p]
    calc |w - p| * |(w + p) / 2| ≤ |w - p| * 1 := mul_le_mul_of_nonneg_left hwp (abs_nonneg _)
      _ = |w - p| := mul_one _
      _ ≤ 3 * K ^ 3 * |t| ^ 3 := hw_sub
  have hp2_m1 : |(p ^ 2 - (t * m₁) ^ 2) / 2| ≤ 4 * K ^ 4 * |t| ^ 3 := by
    let b2 : ℝ := -m₂ + s₁ / 2
    have hb2 : |b2| ≤ 2 * K ^ 2 := by
      have ha := abs_add_le (-m₂) (s₁ / 2)
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
      have hK_le : K ≤ K ^ 2 := by nlinarith only [hK_ge1]
      dsimp only [b2]; linarith only [ha, hm₂_K, hs₁_K2, hK_le, hK2_ge1]
    have hrew : (p ^ 2 - (t * m₁) ^ 2) / 2 = t ^ 3 * (-m₁ * b2) + t ^ 4 * (b2 ^ 2 / 2) := by
      dsimp only [p, b2]; ring
    rw [hrew]
    have ha := abs_add_le (t ^ 3 * (-m₁ * b2)) (t ^ 4 * (b2 ^ 2 / 2))
    rw [abs_mul, abs_pow, abs_mul, abs_neg, abs_mul, abs_pow, abs_div, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
    have h1 : |m₁| * |b2| ≤ 2 * K ^ 3 := by
      have hmul := mul_le_mul hm₁_K hb2 (abs_nonneg _) hK_pos.le
      calc |m₁| * |b2| ≤ K * (2 * K ^ 2) := hmul
        _ = 2 * K ^ 3 := by ring
    have h2 : |b2| ^ 2 / 2 ≤ 2 * K ^ 4 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hb2 2
      have hpow : (2 * K ^ 2) ^ 2 = 4 * K ^ 4 := by ring
      linarith only [hsq, hpow]
    have ht4 : |t| ^ 4 ≤ |t| ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 3) ht_le1
    have hK34 : 2 * K ^ 3 ≤ 2 * K ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK_ge1 (by norm_num)) (by norm_num)
    calc |t ^ 3 * (-m₁ * b2) + t ^ 4 * (b2 ^ 2 / 2)|
        ≤ |t| ^ 3 * (|m₁| * |b2|) + |t| ^ 4 * (|b2| ^ 2 / 2) := ha
      _ ≤ |t| ^ 3 * (2 * K ^ 3) + |t| ^ 3 * (2 * K ^ 4) := by
          have hA := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg t) 3)
          have hB := mul_le_mul ht4 h2 (by positivity) (pow_nonneg (abs_nonneg t) 3)
          exact add_le_add hA hB
      _ ≤ 4 * K ^ 4 * |t| ^ 3 := by
          have hC := mul_le_mul_of_nonneg_left hK34 (pow_nonneg (abs_nonneg t) 3)
          linarith only [hC]
  have hident : (-Real.log (∫ ω, Real.exp (u ω) ∂P)) -
        (t * m₁ + t ^ 2 * (m₂ - (1 / 2 : ℝ) * (s₁ - m₁ ^ 2))) =
      -(Real.log (∫ ω, Real.exp (u ω) ∂P) - (w - w ^ 2 / 2)) -
        (w - p) + (w ^ 2 - p ^ 2) / 2 + (p ^ 2 - (t * m₁) ^ 2) / 2 := by
    dsimp only [p]; ring
  rw [show (∫ ω, Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) ∂P) = ∫ ω, Real.exp (u ω) ∂P from rfl,
      show (∫ ω, V₁ ω ∂P) = m₁ from rfl, show (∫ ω, V₂ ω ∂P) = m₂ from rfl,
      show (∫ ω, (V₁ ω) ^ 2 ∂P) = s₁ from rfl, hident]
  have htri : |-(Real.log (∫ ω, Real.exp (u ω) ∂P) - (w - w ^ 2 / 2)) -
        (w - p) + (w ^ 2 - p ^ 2) / 2 + (p ^ 2 - (t * m₁) ^ 2) / 2| ≤
      |Real.log (∫ ω, Real.exp (u ω) ∂P) - (w - w ^ 2 / 2)| +
        |w - p| + |(w ^ 2 - p ^ 2) / 2| + |(p ^ 2 - (t * m₁) ^ 2) / 2| := by
    have h1 := abs_add_le (-(Real.log (∫ ω, Real.exp (u ω) ∂P) - (w - w ^ 2 / 2)) - (w - p) +
        (w ^ 2 - p ^ 2) / 2) ((p ^ 2 - (t * m₁) ^ 2) / 2)
    have h2 := abs_add_le (-(Real.log (∫ ω, Real.exp (u ω) ∂P) - (w - w ^ 2 / 2)) - (w - p))
        ((w ^ 2 - p ^ 2) / 2)
    have h3 := abs_sub (-(Real.log (∫ ω, Real.exp (u ω) ∂P) - (w - w ^ 2 / 2))) (w - p)
    rw [abs_neg] at h3
    exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
  have hK36 : K ^ 3 ≤ K ^ 6 := pow_le_pow_right₀ hK_ge1 (by norm_num)
  have hK46 : K ^ 4 ≤ K ^ 6 := pow_le_pow_right₀ hK_ge1 (by norm_num)
  have ht3_nn : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
  have hsum_K : 30 * K ^ 6 * |t| ^ 3 + 3 * K ^ 3 * |t| ^ 3 + 3 * K ^ 3 * |t| ^ 3 +
      4 * K ^ 4 * |t| ^ 3 ≤ 40 * K ^ 6 * |t| ^ 3 := by
    have hA := mul_le_mul_of_nonneg_right hK36 ht3_nn
    have hB := mul_le_mul_of_nonneg_right hK46 ht3_nn
    linarith only [hA, hB]
  calc |-(Real.log (∫ ω, Real.exp (u ω) ∂P) - (w - w ^ 2 / 2)) -
          (w - p) + (w ^ 2 - p ^ 2) / 2 + (p ^ 2 - (t * m₁) ^ 2) / 2|
      ≤ |Real.log (∫ ω, Real.exp (u ω) ∂P) - (w - w ^ 2 / 2)| +
          |w - p| + |(w ^ 2 - p ^ 2) / 2| + |(p ^ 2 - (t * m₁) ^ 2) / 2| := htri
    _ ≤ 30 * K ^ 6 * |t| ^ 3 + 3 * K ^ 3 * |t| ^ 3 +
          3 * K ^ 3 * |t| ^ 3 + 4 * K ^ 4 * |t| ^ 3 :=
        add_le_add (add_le_add (add_le_add (hlog_w.trans hw3) hw_sub) hw2_p2) hp2_m1
    _ ≤ 40 * K ^ 6 * |t| ^ 3 := hsum_K

/-! ### 3. Local-Integrand Cumulant Expansion (Zero Global Exponential Integrability Needed!) -/

/-- **Local-Integrand Second-Order Cumulant Expansion with Explicit Constants (`v1.tex:1475–1478`):**
handles ANY actual nonnegative integrable physical integrand `F_phys : Ω → ℝ` matching
`exp(-t V₁ - t² V₂)` ONLY locally on `E_good` (up to `ε_loc`), with exterior integral
`∫_{E_goodᶜ} F_phys ∂P ≤ ε_tail` and polynomial moment tails `δ₀, δ₁, δ₂, δ₁₂`.
NEVER requires `exp(-t V₁ - t² V₂)` to be integrable on `E_goodᶜ`! -/
public theorem local_cumulant_second_order_explicit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F_phys V₁ V₂ : Ω → ℝ)
    (hF_nn : ∀ ω, 0 ≤ F_phys ω) (hF_int : Integrable F_phys P)
    (hV₁_meas : Measurable V₁) (hV₂_meas : Measurable V₂)
    (hV₁_int : Integrable V₁ P) (hV₂_int : Integrable V₂ P)
    (hV₁sq_int : Integrable (fun ω => (V₁ ω) ^ 2) P)
    (E_good : Set Ω) (hE_meas : MeasurableSet E_good)
    {K₁ K₂ t ε_loc ε_tail δ₀ δ₁ δ₂ δ₁₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hε_loc : 0 ≤ ε_loc)
    (hδ₁ : 0 ≤ δ₁)
    (hV₁_good : ∀ ω ∈ E_good, |V₁ ω| ≤ K₁) (hV₂_good : ∀ ω ∈ E_good, |V₂ ω| ≤ K₂)
    (ht : |t| ≤ 1 / (8 * (K₁ + K₂ + 1) ^ 2))
    (hlocal : ∀ ω ∈ E_good, |F_phys ω - Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω)| ≤ ε_loc)
    (hF_tail : (∫ ω in E_goodᶜ, F_phys ω ∂P) ≤ ε_tail)
    (hP_bad : (P E_goodᶜ).toReal ≤ δ₀)
    (htail_V₁ : (∫ ω in E_goodᶜ, |V₁ ω| ∂P) ≤ δ₁)
    (htail_V₂ : (∫ ω in E_goodᶜ, |V₂ ω| ∂P) ≤ δ₂)
    (htail_V₁sq : (∫ ω in E_goodᶜ, (V₁ ω) ^ 2 ∂P) ≤ δ₁₂)
    (hsmall : ε_loc + ε_tail + δ₀ ≤ 1 / 4) :
    |(-Real.log (∫ ω, F_phys ω ∂P)) -
      (t * (∫ ω, V₁ ω ∂P) +
        t ^ 2 * ((∫ ω, V₂ ω ∂P) -
          (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2)))| ≤
      40 * (K₁ + K₂ + 1) ^ 6 * |t| ^ 3 + 4 * (ε_loc + ε_tail + δ₀) +
        |t| * δ₁ + t ^ 2 * (δ₂ + (1 / 2 : ℝ) * (δ₁₂ + δ₁ * (2 * K₁ + δ₁))) := by
  let W₁ : Ω → ℝ := E_good.indicator V₁
  let W₂ : Ω → ℝ := E_good.indicator V₂
  have hW₁_meas : Measurable W₁ := hV₁_meas.indicator hE_meas
  have hW₂_meas : Measurable W₂ := hV₂_meas.indicator hE_meas
  have hW₁_bdd : ∀ ω, |W₁ ω| ≤ K₁ := fun ω => by
    dsimp only [W₁, Set.indicator]; split_ifs with h
    · exact hV₁_good ω h
    · simpa using hK₁
  have hW₂_bdd : ∀ ω, |W₂ ω| ≤ K₂ := fun ω => by
    dsimp only [W₂, Set.indicator]; split_ifs with h
    · exact hV₂_good ω h
    · simpa using hK₂
  let K : ℝ := K₁ + K₂ + 1
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  have ht_le1 : |t| ≤ 1 := ht.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have htK_half : |t| * K ≤ 1 / 2 := by
    have h1 : |t| * K ≤ (1 / (8 * K ^ 2)) * K := mul_le_mul_of_nonneg_right ht hK_pos.le
    have h2 : (1 / (8 * K ^ 2)) * K = 1 / (8 * K) := by field_simp [hK_pos.ne']
    have h3 : 1 / (8 * K) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let f_W : Ω → ℝ := fun ω => Real.exp (-t * W₁ ω - t ^ 2 * W₂ ω)
  have huW_half : ∀ ω, |-t * W₁ ω - t ^ 2 * W₂ ω| ≤ 1 / 2 := fun ω => by
    have h1 : |-t * W₁ ω - t ^ 2 * W₂ ω| ≤ |t| * K := by
      have ha := abs_sub (-t * W₁ ω) (t ^ 2 * W₂ ω)
      rw [abs_mul, abs_neg, abs_mul, abs_pow] at ha
      have h1' : |t| * |W₁ ω| ≤ |t| * K₁ := mul_le_mul_of_nonneg_left (hW₁_bdd ω) (abs_nonneg t)
      have h2' : |t| ^ 2 * |W₂ ω| ≤ |t| * K₂ := by
        have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
        calc |t| ^ 2 * |W₂ ω| ≤ |t| * |W₂ ω| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
          _ ≤ |t| * K₂ := mul_le_mul_of_nonneg_left (hW₂_bdd ω) (abs_nonneg t)
      dsimp only [K]; linarith [abs_nonneg t]
    exact h1.trans htK_half
  have hfW_lo : ∀ ω, (1 / 2 : ℝ) ≤ f_W ω := fun ω => by
    have harg : -1 / 2 ≤ -t * W₁ ω - t ^ 2 * W₂ ω := by linarith [(abs_le.mp (huW_half ω)).1]
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
    exact hexp_half.trans (Real.exp_le_exp.mpr harg)
  have hfW_int : Integrable f_W P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        ((hW₁_meas.const_mul (-t)).sub (hW₂_meas.const_mul (t ^ 2)))).aestronglyMeasurable
      (Real.exp (1 / 2)) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (abs_le.mp (huW_half ω)).2)
  have hZ_W_ge : (1 / 2 : ℝ) ≤ ∫ ω, f_W ω ∂P := by
    have h := integral_mono (integrable_const (1 / 2 : ℝ)) hfW_int hfW_lo
    simpa [MeasureTheory.integral_const, measureReal_def] using h
  -- Compare `∫ F_phys` and `∫ f_W`: locally `≤ ε_loc` on `E_good`, tail `≤ ε_tail + δ₀` on `E_goodᶜ`!
  have hZ_diff : |(∫ ω, F_phys ω ∂P) - (∫ ω, f_W ω ∂P)| ≤ ε_loc + ε_tail + δ₀ := by
    rw [← integral_add_compl hE_meas hF_int, ← integral_add_compl hE_meas hfW_int]
    have hsplit : ((∫ ω in E_good, F_phys ω ∂P) + (∫ ω in E_goodᶜ, F_phys ω ∂P)) -
          ((∫ ω in E_good, f_W ω ∂P) + (∫ ω in E_goodᶜ, f_W ω ∂P)) =
        ((∫ ω in E_good, F_phys ω ∂P) - (∫ ω in E_good, f_W ω ∂P)) +
          ((∫ ω in E_goodᶜ, F_phys ω ∂P) - (∫ ω in E_goodᶜ, f_W ω ∂P)) := by ring
    rw [hsplit]
    have hgood_diff : |(∫ ω in E_good, F_phys ω ∂P) - (∫ ω in E_good, f_W ω ∂P)| ≤ ε_loc := by
      rw [← integral_sub hF_int.integrableOn hfW_int.integrableOn]
      calc |∫ ω in E_good, (F_phys ω - f_W ω) ∂P|
          ≤ ∫ ω in E_good, |F_phys ω - f_W ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ω in E_good, ε_loc ∂P := by
            refine setIntegral_mono_on (hF_int.integrableOn.sub hfW_int.integrableOn).abs
              (integrable_const ε_loc).integrableOn hE_meas fun ω hω => ?_
            simpa [f_W, W₁, W₂, hω] using hlocal ω hω
        _ = (P E_good).toReal * ε_loc := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
        _ ≤ 1 * ε_loc := by
            have hP1 : (P E_good).toReal ≤ 1 := by
              have h1 : P E_good ≤ P Set.univ := measure_mono (Set.subset_univ _)
              rw [measure_univ] at h1
              exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
            exact mul_le_mul_of_nonneg_right hP1 hε_loc
        _ = ε_loc := one_mul _
    have hbad_diff : |(∫ ω in E_goodᶜ, F_phys ω ∂P) - (∫ ω in E_goodᶜ, f_W ω ∂P)| ≤ ε_tail + δ₀ := by
      have hbad_W : ∫ ω in E_goodᶜ, f_W ω ∂P = (P E_goodᶜ).toReal := by
        have heq : ∫ ω in E_goodᶜ, f_W ω ∂P = ∫ _ω in E_goodᶜ, (1 : ℝ) ∂P :=
          setIntegral_congr_fun hE_meas.compl fun ω hω => by
            have hnot : ω ∉ E_good := hω
            simp [f_W, W₁, W₂, Set.indicator_of_notMem hnot]
        rw [heq, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      rw [hbad_W]
      have h1 : 0 ≤ ∫ ω in E_goodᶜ, F_phys ω ∂P :=
        setIntegral_nonneg hE_meas.compl fun ω _ => hF_nn ω
      have h2 : 0 ≤ (P E_goodᶜ).toReal := ENNReal.toReal_nonneg
      calc |(∫ ω in E_goodᶜ, F_phys ω ∂P) - (P E_goodᶜ).toReal|
          ≤ |∫ ω in E_goodᶜ, F_phys ω ∂P| + |(P E_goodᶜ).toReal| := abs_sub _ _
        _ = (∫ ω in E_goodᶜ, F_phys ω ∂P) + (P E_goodᶜ).toReal := by
            rw [abs_of_nonneg h1, abs_of_nonneg h2]
        _ ≤ ε_tail + δ₀ := add_le_add hF_tail hP_bad
    exact (abs_add_le _ _).trans (by linarith)
  have hZ_F_ge : (1 / 4 : ℝ) ≤ ∫ ω, F_phys ω ∂P := by
    have := (abs_le.mp hZ_diff).1; linarith
  have hZ_W_ge' : (1 / 4 : ℝ) ≤ ∫ ω, f_W ω ∂P := le_trans (by norm_num) hZ_W_ge
  have hlog_diff : |(-Real.log (∫ ω, F_phys ω ∂P)) - (-Real.log (∫ ω, f_W ω ∂P))| ≤
      4 * (ε_loc + ε_tail + δ₀) := by
    rw [show -Real.log (∫ ω, F_phys ω ∂P) - -Real.log (∫ ω, f_W ω ∂P) =
        -(Real.log (∫ ω, F_phys ω ∂P) - Real.log (∫ ω, f_W ω ∂P)) by ring, abs_neg]
    have h1 := abs_log_sub_log_le_div_loc (by norm_num : (0 : ℝ) < 1 / 4) hZ_F_ge hZ_W_ge'
    calc |Real.log (∫ ω, F_phys ω ∂P) - Real.log (∫ ω, f_W ω ∂P)|
        ≤ |(∫ ω, F_phys ω ∂P) - (∫ ω, f_W ω ∂P)| / (1 / 4 : ℝ) := h1
      _ = 4 * |(∫ ω, F_phys ω ∂P) - (∫ ω, f_W ω ∂P)| := by ring
      _ ≤ 4 * (ε_loc + ε_tail + δ₀) := by linarith
  -- Compare moments of `V` and `W`
  have hW₁_int : Integrable W₁ P := hV₁_int.indicator hE_meas
  have hW₂_int : Integrable W₂ P := hV₂_int.indicator hE_meas
  have hW₁sq_int : Integrable (fun ω => (W₁ ω) ^ 2) P :=
    Integrable.of_bound (hW₁_meas.pow_const 2).aestronglyMeasurable (K₁ ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW₁_bdd ω) 2)
  have hm1_diff : |(∫ ω, V₁ ω ∂P) - (∫ ω, W₁ ω ∂P)| ≤ δ₁ := by
    rw [← integral_add_compl hE_meas hV₁_int, ← integral_add_compl hE_meas hW₁_int]
    have hge : ∫ ω in E_good, V₁ ω ∂P = ∫ ω in E_good, W₁ ω ∂P :=
      setIntegral_congr_fun hE_meas fun ω hω => by simp [W₁, hω]
    have hbc : ∫ ω in E_goodᶜ, W₁ ω ∂P = 0 := by
      have : ∫ ω in E_goodᶜ, W₁ ω ∂P = ∫ _ω in E_goodᶜ, (0 : ℝ) ∂P :=
        setIntegral_congr_fun hE_meas.compl fun ω hω => by
          have hnot : ω ∉ E_good := hω
          simp [W₁, Set.indicator_of_notMem hnot]
      rw [this, integral_zero]
    rw [hge, hbc, add_zero, add_sub_cancel_left]
    exact (abs_integral_le_integral_abs).trans htail_V₁
  have hm2_diff : |(∫ ω, V₂ ω ∂P) - (∫ ω, W₂ ω ∂P)| ≤ δ₂ := by
    rw [← integral_add_compl hE_meas hV₂_int, ← integral_add_compl hE_meas hW₂_int]
    have hge : ∫ ω in E_good, V₂ ω ∂P = ∫ ω in E_good, W₂ ω ∂P :=
      setIntegral_congr_fun hE_meas fun ω hω => by simp [W₂, hω]
    have hbc : ∫ ω in E_goodᶜ, W₂ ω ∂P = 0 := by
      have : ∫ ω in E_goodᶜ, W₂ ω ∂P = ∫ _ω in E_goodᶜ, (0 : ℝ) ∂P :=
        setIntegral_congr_fun hE_meas.compl fun ω hω => by
          have hnot : ω ∉ E_good := hω
          simp [W₂, Set.indicator_of_notMem hnot]
      rw [this, integral_zero]
    rw [hge, hbc, add_zero, add_sub_cancel_left]
    exact (abs_integral_le_integral_abs).trans htail_V₂
  have hm1sq_diff : |(∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, (W₁ ω) ^ 2 ∂P)| ≤ δ₁₂ := by
    rw [← integral_add_compl hE_meas hV₁sq_int, ← integral_add_compl hE_meas hW₁sq_int]
    have hge : ∫ ω in E_good, (V₁ ω) ^ 2 ∂P = ∫ ω in E_good, (W₁ ω) ^ 2 ∂P :=
      setIntegral_congr_fun hE_meas fun ω hω => by simp [W₁, hω]
    have hbc : ∫ ω in E_goodᶜ, (W₁ ω) ^ 2 ∂P = 0 := by
      have : ∫ ω in E_goodᶜ, (W₁ ω) ^ 2 ∂P = ∫ _ω in E_goodᶜ, (0 : ℝ) ∂P :=
        setIntegral_congr_fun hE_meas.compl fun ω hω => by
          have hnot : ω ∉ E_good := hω
          simp [W₁, Set.indicator_of_notMem hnot]
      rw [this, integral_zero]
    rw [hge, hbc, add_zero, add_sub_cancel_left]
    rw [abs_of_nonneg (setIntegral_nonneg hE_meas.compl fun ω _ => sq_nonneg _)]
    exact htail_V₁sq
  have hEW1_abs : |∫ ω, W₁ ω ∂P| ≤ K₁ := by
    calc |∫ ω, W₁ ω ∂P| ≤ ∫ ω, |W₁ ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, K₁ ∂P := integral_mono hW₁_int.abs (integrable_const K₁) hW₁_bdd
      _ = K₁ := by simp [MeasureTheory.integral_const, measureReal_def]
  have hm1_sq_diff : |(∫ ω, V₁ ω ∂P) ^ 2 - (∫ ω, W₁ ω ∂P) ^ 2| ≤ δ₁ * (2 * K₁ + δ₁) := by
    rw [show (∫ ω, V₁ ω ∂P) ^ 2 - (∫ ω, W₁ ω ∂P) ^ 2 =
        ((∫ ω, V₁ ω ∂P) - (∫ ω, W₁ ω ∂P)) * ((∫ ω, V₁ ω ∂P) + (∫ ω, W₁ ω ∂P)) by ring,
        abs_mul]
    have hsum : |(∫ ω, V₁ ω ∂P) + (∫ ω, W₁ ω ∂P)| ≤ 2 * K₁ + δ₁ := by
      have hEV1 : |∫ ω, V₁ ω ∂P| ≤ K₁ + δ₁ := by
        have := abs_sub_abs_le_abs_sub (∫ ω, V₁ ω ∂P) (∫ ω, W₁ ω ∂P)
        linarith
      linarith [abs_add_le (∫ ω, V₁ ω ∂P) (∫ ω, W₁ ω ∂P)]
    exact mul_le_mul hm1_diff hsum (abs_nonneg _) hδ₁
  have hW_asymp := cumulant_second_order_explicit P W₁ W₂ hW₁_meas hW₂_meas hK₁ hK₂ hW₁_bdd hW₂_bdd ht
  let T_V : ℝ := t * (∫ ω, V₁ ω ∂P) +
    t ^ 2 * ((∫ ω, V₂ ω ∂P) - (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2))
  let T_W : ℝ := t * (∫ ω, W₁ ω ∂P) +
    t ^ 2 * ((∫ ω, W₂ ω ∂P) - (1 / 2 : ℝ) * ((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, W₁ ω ∂P) ^ 2))
  have hT_diff : |T_W - T_V| ≤
      |t| * δ₁ + t ^ 2 * (δ₂ + (1 / 2 : ℝ) * (δ₁₂ + δ₁ * (2 * K₁ + δ₁))) := by
    have hrew : T_W - T_V =
        t * ((∫ ω, W₁ ω ∂P) - (∫ ω, V₁ ω ∂P)) +
        t ^ 2 * (((∫ ω, W₂ ω ∂P) - (∫ ω, V₂ ω ∂P)) -
          (1 / 2 : ℝ) * (((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P)) -
            ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2))) := by dsimp only [T_W, T_V]; ring
    rw [hrew]
    have h1 := abs_add_le (t * ((∫ ω, W₁ ω ∂P) - (∫ ω, V₁ ω ∂P)))
      (t ^ 2 * (((∫ ω, W₂ ω ∂P) - (∫ ω, V₂ ω ∂P)) -
        (1 / 2 : ℝ) * (((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P)) -
          ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2))))
    rw [abs_mul, abs_sub_comm (∫ ω, W₁ ω ∂P), abs_mul, abs_of_nonneg (sq_nonneg t)] at h1
    have h2 : |((∫ ω, W₂ ω ∂P) - (∫ ω, V₂ ω ∂P)) -
        (1 / 2 : ℝ) * (((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P)) -
          ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2))| ≤
        δ₂ + (1 / 2 : ℝ) * (δ₁₂ + δ₁ * (2 * K₁ + δ₁)) := by
      have ha := abs_sub ((∫ ω, W₂ ω ∂P) - (∫ ω, V₂ ω ∂P))
        ((1 / 2 : ℝ) * (((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P)) -
          ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2)))
      rw [abs_sub_comm (∫ ω, W₂ ω ∂P), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha
      have hb := abs_sub ((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P))
        ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2)
      rw [abs_sub_comm (∫ ω, (W₁ ω) ^ 2 ∂P), abs_sub_comm ((∫ ω, W₁ ω ∂P) ^ 2)] at hb
      linarith
    have h3 : |t| * |(∫ ω, V₁ ω ∂P) - (∫ ω, W₁ ω ∂P)| ≤ |t| * δ₁ :=
      mul_le_mul_of_nonneg_left hm1_diff (abs_nonneg t)
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
    linarith
  have hfinal : |(-Real.log (∫ ω, F_phys ω ∂P)) - T_V| ≤
      |(-Real.log (∫ ω, F_phys ω ∂P)) - (-Real.log (∫ ω, f_W ω ∂P))| +
      |(-Real.log (∫ ω, f_W ω ∂P)) - T_W| + |T_W - T_V| := by
    have h1 := abs_sub_le (-Real.log (∫ ω, F_phys ω ∂P)) (-Real.log (∫ ω, f_W ω ∂P)) T_V
    have h2 := abs_sub_le (-Real.log (∫ ω, f_W ω ∂P)) T_W T_V
    linarith
  dsimp only [f_W, T_V, T_W] at hfinal hlog_diff hW_asymp hT_diff
  linarith

/-- Convenience exponential-residual form on `E_good`: if
`F_phys ω = Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω + R_loc ω)` on `E_good` with `|R_loc ω| ≤ r_loc ≤ 1`,
then `|F_phys ω - Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω)| ≤ 4 * r_loc` on `E_good` (since
`|-t V₁ - t² V₂| ≤ 1/2 ⟹ exp(...) ≤ 2`), plugging straight into `local_cumulant_second_order_explicit`! -/
public theorem local_cumulant_exp_residual_explicit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F_phys V₁ V₂ R_loc : Ω → ℝ)
    (hF_nn : ∀ ω, 0 ≤ F_phys ω) (hF_int : Integrable F_phys P)
    (hV₁_meas : Measurable V₁) (hV₂_meas : Measurable V₂)
    (hV₁_int : Integrable V₁ P) (hV₂_int : Integrable V₂ P)
    (hV₁sq_int : Integrable (fun ω => (V₁ ω) ^ 2) P)
    (E_good : Set Ω) (hE_meas : MeasurableSet E_good)
    {K₁ K₂ t r_loc ε_tail δ₀ δ₁ δ₂ δ₁₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hr_nn : 0 ≤ r_loc) (hr_le1 : r_loc ≤ 1)
    (hδ₁ : 0 ≤ δ₁)
    (hV₁_good : ∀ ω ∈ E_good, |V₁ ω| ≤ K₁) (hV₂_good : ∀ ω ∈ E_good, |V₂ ω| ≤ K₂)
    (ht : |t| ≤ 1 / (8 * (K₁ + K₂ + 1) ^ 2))
    (hF_eq : ∀ ω ∈ E_good, F_phys ω = Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω + R_loc ω))
    (hR_bdd : ∀ ω ∈ E_good, |R_loc ω| ≤ r_loc)
    (hF_tail : (∫ ω in E_goodᶜ, F_phys ω ∂P) ≤ ε_tail)
    (hP_bad : (P E_goodᶜ).toReal ≤ δ₀)
    (htail_V₁ : (∫ ω in E_goodᶜ, |V₁ ω| ∂P) ≤ δ₁)
    (htail_V₂ : (∫ ω in E_goodᶜ, |V₂ ω| ∂P) ≤ δ₂)
    (htail_V₁sq : (∫ ω in E_goodᶜ, (V₁ ω) ^ 2 ∂P) ≤ δ₁₂)
    (hsmall : 4 * r_loc + ε_tail + δ₀ ≤ 1 / 4) :
    |(-Real.log (∫ ω, F_phys ω ∂P)) -
      (t * (∫ ω, V₁ ω ∂P) +
        t ^ 2 * ((∫ ω, V₂ ω ∂P) -
          (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2)))| ≤
      40 * (K₁ + K₂ + 1) ^ 6 * |t| ^ 3 + 4 * (4 * r_loc + ε_tail + δ₀) +
        |t| * δ₁ + t ^ 2 * (δ₂ + (1 / 2 : ℝ) * (δ₁₂ + δ₁ * (2 * K₁ + δ₁))) := by
  have hlocal : ∀ ω ∈ E_good, |F_phys ω - Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω)| ≤ 4 * r_loc := by
    intro ω hω
    let K : ℝ := K₁ + K₂ + 1
    have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith
    have hK_pos : 0 < K := by linarith
    have ht_le1 : |t| ≤ 1 := ht.trans (by rw [div_le_one (by positivity)]; nlinarith)
    have htK_half : |t| * K ≤ 1 / 2 := by
      have h1 : |t| * K ≤ (1 / (8 * K ^ 2)) * K := mul_le_mul_of_nonneg_right ht hK_pos.le
      have h2 : (1 / (8 * K ^ 2)) * K = 1 / (8 * K) := by field_simp [hK_pos.ne']
      have h3 : 1 / (8 * K) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hu_half : |-t * V₁ ω - t ^ 2 * V₂ ω| ≤ 1 / 2 := by
      have ha := abs_sub (-t * V₁ ω) (t ^ 2 * V₂ ω)
      rw [abs_mul, abs_neg, abs_mul, abs_pow] at ha
      have h1' : |t| * |V₁ ω| ≤ |t| * K₁ := mul_le_mul_of_nonneg_left (hV₁_good ω hω) (abs_nonneg t)
      have h2' : |t| ^ 2 * |V₂ ω| ≤ |t| * K₂ := by
        have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
        calc |t| ^ 2 * |V₂ ω| ≤ |t| * |V₂ ω| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
          _ ≤ |t| * K₂ := mul_le_mul_of_nonneg_left (hV₂_good ω hω) (abs_nonneg t)
      have hle : |-t * V₁ ω - t ^ 2 * V₂ ω| ≤ |t| * K := by dsimp only [K]; linarith [abs_nonneg t]
      exact hle.trans htK_half
    have hexp_le2 : Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) ≤ 2 := by
      have h1 : Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) ≤ Real.exp (1 / 2 : ℝ) :=
        Real.exp_le_exp.mpr (abs_le.mp hu_half).2
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact h1.trans h2
    rw [hF_eq ω hω, Real.exp_add, show Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) * Real.exp (R_loc ω) -
        Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) =
        Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) * (Real.exp (R_loc ω) - 1) by ring,
        abs_mul, abs_of_pos (Real.exp_pos _)]
    have hr1 : |R_loc ω| ≤ 1 := (hR_bdd ω hω).trans hr_le1
    have hdiff : |Real.exp (R_loc ω) - 1| ≤ 2 * r_loc :=
      (abs_exp_sub_one_le_two_mul hr1).trans (mul_le_mul_of_nonneg_left (hR_bdd ω hω) (by norm_num))
    calc Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) * |Real.exp (R_loc ω) - 1|
        ≤ 2 * (2 * r_loc) := mul_le_mul hexp_le2 hdiff (abs_nonneg _) (by norm_num)
      _ = 4 * r_loc := by ring
  exact local_cumulant_second_order_explicit P F_phys V₁ V₂ hF_nn hF_int hV₁_meas hV₂_meas
    hV₁_int hV₂_int hV₁sq_int E_good hE_meas hK₁ hK₂ (by positivity) hδ₁ hV₁_good hV₂_good
    ht hlocal hF_tail hP_bad htail_V₁ htail_V₂ htail_V₁sq hsmall

/-! ### 4. Growing-Cutoff `β → ∞` Exact `β⁻¹` Cumulant Limit (`v1.tex:1475–1478`) -/

/-- **Growing-cutoff `β → ∞` exact `β⁻¹` limit for actual physical integrands (`v1.tex:1475–1478`):**
with `t = β^{-1/2}`, polylogarithmically growing truncation bounds `K₁(β), K₂(β) ≤ C_K (log β)^A`,
local expansion residual `ε_loc(β) ≤ C_loc β^{-3/2} (log β)^B`, and exterior/moment tails
`O(β^{-2})` (e.g. from Gaussian/exterior action gap `exp(-c (log β)²)`), proves:
`∀ ε > 0, ∃ β₀ ≥ 8, ∀ β ≥ β₀, |β * (-log E[F_phys β] - β^{-1/2} E[V₁]) - (E[V₂] - (1/2) Var(V₁))| < ε`!
Closes the unbounded Gaussian-polynomial application (including `SU(2)` chords) cleanly! -/
public theorem local_cumulant_growing_cutoff_inv_beta {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F_phys : ℝ → Ω → ℝ) (V₁ V₂ : Ω → ℝ)
    (hV₁_meas : Measurable V₁) (hV₂_meas : Measurable V₂)
    (hV₁_int : Integrable V₁ P) (hV₂_int : Integrable V₂ P)
    (hV₁sq_int : Integrable (fun ω => (V₁ ω) ^ 2) P)
    (E_good : ℝ → Set Ω) (K₁ K₂ ε_loc ε_tail : ℝ → ℝ)
    (C_K C_loc C_tail : ℝ) (A B : ℕ)
    (hCK : 0 ≤ C_K) (hCloc : 0 ≤ C_loc) (hCtail : 0 ≤ C_tail)
    (hβ_hyp : ∀ β : ℝ, 8 ≤ β →
      (∀ ω, 0 ≤ F_phys β ω) ∧
      Integrable (F_phys β) P ∧
      MeasurableSet (E_good β) ∧
      0 ≤ K₁ β ∧ K₁ β ≤ C_K * (Real.log β) ^ A ∧
      0 ≤ K₂ β ∧ K₂ β ≤ C_K * (Real.log β) ^ A ∧
      0 ≤ ε_loc β ∧ ε_loc β ≤ C_loc * β ^ (-(3 / 2 : ℝ)) * (Real.log β) ^ B ∧
      (∀ ω ∈ E_good β, |V₁ ω| ≤ K₁ β) ∧
      (∀ ω ∈ E_good β, |V₂ ω| ≤ K₂ β) ∧
      (∀ ω ∈ E_good β,
        |F_phys β ω - Real.exp (-(β ^ (-(1 / 2 : ℝ))) * V₁ ω - β⁻¹ * V₂ ω)| ≤ ε_loc β) ∧
      (∫ ω in (E_good β)ᶜ, F_phys β ω ∂P) ≤ ε_tail β ∧
      ε_tail β ≤ C_tail * β ^ (-(2 : ℝ)) ∧
      (P (E_good β)ᶜ).toReal ≤ C_tail * β ^ (-(2 : ℝ)) ∧
      (∫ ω in (E_good β)ᶜ, |V₁ ω| ∂P) ≤ C_tail * β ^ (-(2 : ℝ)) ∧
      (∫ ω in (E_good β)ᶜ, |V₂ ω| ∂P) ≤ C_tail * β ^ (-(2 : ℝ)) ∧
      (∫ ω in (E_good β)ᶜ, (V₁ ω) ^ 2 ∂P) ≤ C_tail * β ^ (-(2 : ℝ))) :
    ∀ ε > 0, ∃ β₀ : ℝ, 8 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      |β * (-Real.log (∫ ω, F_phys β ω ∂P) - β ^ (-(1 / 2 : ℝ)) * (∫ ω, V₁ ω ∂P)) -
        ((∫ ω, V₂ ω ∂P) - (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2))| < ε := by
  intro ε hε
  -- Let `u = log β ≥ 2`, so `β = exp u`, `β^{-1/2} = exp(-u/2)`.
  -- All error terms scale as `poly(u) * exp(-u/2)` or `poly(u) * exp(-u)` -> strictly `< ε`!
  let M_K : ℝ := 2 * C_K + 1
  -- (1) `8 * (M_K * u^A)^2 * exp(-u/2) ≤ 1` -> `|t| ≤ 1 / (8 K^2)`
  obtain ⟨u₁, hu₁, h1⟩ := poly_exp_decay_single (c := 1 / 2)
    (C := 8 * M_K ^ 2) (ε := 1) (by norm_num) (by positivity) zero_lt_one (2 * A)
  -- (2) `ε_loc + ε_tail + δ₀ ≤ C_loc * u^B * exp(-3u/2) + 2 C_tail * exp(-2u) ≤ 1/4`
  obtain ⟨u₂a, hu₂a, h2a⟩ := poly_exp_decay_single (c := 3 / 2)
    (C := C_loc) (ε := 1 / 8) (by norm_num) hCloc (by norm_num) B
  obtain ⟨u₂b, hu₂b, h2b⟩ := poly_exp_decay_single (c := 2)
    (C := 2 * C_tail) (ε := 1 / 8) (by norm_num) (by positivity) (by norm_num) 0
  -- (3) Main `β`-scaled error terms (`< ε / 4` each!):
  --   (3a) `40 * M_K^6 * u^(6 A) * exp(-u/2) ≤ ε / 4`
  obtain ⟨u₃a, hu₃a, h3a⟩ := poly_exp_decay_single (c := 1 / 2)
    (C := 40 * M_K ^ 6) (ε := ε / 4) (by norm_num) (by positivity) (by positivity) (6 * A)
  --   (3b) `4 * C_loc * u^B * exp(-u/2) ≤ ε / 4`
  obtain ⟨u₃b, hu₃b, h3b⟩ := poly_exp_decay_single (c := 1 / 2)
    (C := 4 * C_loc) (ε := ε / 4) (by norm_num) (by positivity) (by positivity) B
  --   (3c) `(9 * C_tail + C_tail * (2 C_K + C_tail) / 2 + 2 C_tail) * u^A * exp(-u/2) ≤ ε / 4`
  let C_rem : ℝ := 12 * C_tail + C_tail * (2 * C_K + C_tail + 1)
  obtain ⟨u₃c, hu₃c, h3c⟩ := poly_exp_decay_single (c := 1 / 2)
    (C := C_rem) (ε := ε / 4) (by norm_num) (by positivity) (by positivity) A
  let u₀ : ℝ := max (max u₁ (max u₂a u₂b)) (max u₃a (max u₃b u₃c))
  refine ⟨max 8 (Real.exp u₀), le_max_left _ _, fun β hβ => ?_⟩
  have hβ8 : 8 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_pos : 0 < β := by linarith
  let u : ℝ := Real.log β
  have hu_ge : u₀ ≤ u := by
    have h := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hβ)
    rwa [Real.log_exp] at h
  have hu₁' : u₁ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_ge
  have hu₂a' : u₂a ≤ u := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hu_ge
  have hu₂b' : u₂b ≤ u := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hu_ge
  have hu₃a' : u₃a ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu_ge
  have hu₃b' : u₃b ≤ u := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hu_ge
  have hu₃c' : u₃c ≤ u := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hu_ge
  have hu_ge2 : 2 ≤ u := le_trans hu₁ hu₁'
  have hu_ge1 : 1 ≤ u := by linarith
  have hβ_eq : β = Real.exp u := (Real.exp_log hβ_pos).symm
  obtain ⟨hF_nn, hF_int, hE_meas, hK1_nn, hK1_le, hK2_nn, hK2_le, hεloc_nn, hεloc_le,
    hV1_good, hV2_good, hlocal_raw, hF_tail, hεtail_le, hP_bad, htail_V1, htail_V2, htail_V1sq⟩ :=
    hβ_hyp β hβ8
  let t : ℝ := β ^ (-(1 / 2 : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hβ_pos _
  have ht_sq : t ^ 2 = β⁻¹ := by
    dsimp only [t]
    rw [← Real.rpow_natCast (β ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hβ_pos.le]
    norm_num
    exact Real.rpow_neg_one β
  have ht_eq_exp : t = Real.exp (-(1 / 2 : ℝ) * u) := by
    dsimp only [t]; rw [hβ_eq, ← Real.exp_mul]; congr 1; ring
  have hK_le : K₁ β + K₂ β + 1 ≤ M_K * u ^ A := by
    have huA : 1 ≤ u ^ A := one_le_pow₀ hu_ge1
    dsimp only [M_K]; nlinarith
  have ht_small : |t| ≤ 1 / (8 * (K₁ β + K₂ β + 1) ^ 2) := by
    rw [abs_of_pos ht_pos, le_div_iff₀ (by positivity)]
    have hK2 : (K₁ β + K₂ β + 1) ^ 2 ≤ M_K ^ 2 * u ^ (2 * A) := by
      calc (K₁ β + K₂ β + 1) ^ 2 ≤ (M_K * u ^ A) ^ 2 := pow_le_pow_left₀ (by linarith) hK_le 2
        _ = M_K ^ 2 * u ^ (2 * A) := by rw [mul_pow, ← pow_mul]; ring
    calc t * (8 * (K₁ β + K₂ β + 1) ^ 2)
        ≤ Real.exp (-(1 / 2 : ℝ) * u) * (8 * (M_K ^ 2 * u ^ (2 * A))) := by
          rw [ht_eq_exp]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 8 * M_K ^ 2 * u ^ (2 * A) * Real.exp (-(1 / 2 : ℝ) * u) := by ring
      _ ≤ 1 := h1 u hu₁'
  have hsmall_tail : ε_loc β + C_tail * β ^ (-(2 : ℝ)) + C_tail * β ^ (-(2 : ℝ)) ≤ 1 / 4 := by
    have h1' : ε_loc β ≤ 1 / 8 := by
      have hr : β ^ (-(3 / 2 : ℝ)) = Real.exp (-(3 / 2 : ℝ) * u) := by
        rw [hβ_eq, ← Real.exp_mul]; congr 1; ring
      calc ε_loc β ≤ C_loc * β ^ (-(3 / 2 : ℝ)) * u ^ B := hεloc_le
        _ = C_loc * u ^ B * Real.exp (-(3 / 2 : ℝ) * u) := by rw [hr]; ring
        _ ≤ 1 / 8 := h2a u hu₂a'
    have h2' : 2 * C_tail * β ^ (-(2 : ℝ)) ≤ 1 / 8 := by
      have hr : β ^ (-(2 : ℝ)) = Real.exp (-2 * u) := by
        rw [hβ_eq, ← Real.exp_mul]; congr 1; ring
      have hb := h2b u hu₂b'
      simp only [pow_zero, mul_one] at hb
      rwa [hr]
    linarith
  have hlocal : ∀ ω ∈ E_good β,
      |F_phys β ω - Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω)| ≤ ε_loc β := by
    intro ω hω
    simpa only [ht_sq] using hlocal_raw ω hω
  have hmain := local_cumulant_second_order_explicit P (F_phys β) V₁ V₂ hF_nn hF_int
    hV₁_meas hV₂_meas hV₁_int hV₂_int hV₁sq_int (E_good β) hE_meas
    hK1_nn hK2_nn hεloc_nn (mul_nonneg hCtail (Real.rpow_nonneg hβ_pos.le _))
    hV1_good hV2_good ht_small hlocal (hF_tail.trans hεtail_le) hP_bad
    htail_V1 htail_V2 htail_V1sq hsmall_tail
  -- Multiply both sides by `β > 0`!
  have hβ_mul :
      |β * (-Real.log (∫ ω, F_phys β ω ∂P) - t * (∫ ω, V₁ ω ∂P)) -
        ((∫ ω, V₂ ω ∂P) - (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2))| =
      β * |(-Real.log (∫ ω, F_phys β ω ∂P)) -
        (t * (∫ ω, V₁ ω ∂P) +
          t ^ 2 * ((∫ ω, V₂ ω ∂P) -
            (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2)))| := by
    rw [← abs_of_pos hβ_pos, ← abs_mul, abs_of_pos hβ_pos]
    congr 1; rw [ht_sq]; field_simp [hβ_pos.ne']; ring
  rw [hβ_mul]
  have hscaled := mul_le_mul_of_nonneg_left hmain hβ_pos.le
  -- Bound each of the 3 pieces of `β * RHS` by `ε / 4`!
  have hβ_t3 : β * |t| ^ 3 = Real.exp (-(1 / 2 : ℝ) * u) := by
    rw [abs_of_pos ht_pos]
    have h1' : t ^ 3 = t ^ 2 * t := by ring
    rw [h1', ht_sq, ← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul, ht_eq_exp]
  have hp1 : β * (40 * (K₁ β + K₂ β + 1) ^ 6 * |t| ^ 3) ≤ ε / 4 := by
    have hK6 : (K₁ β + K₂ β + 1) ^ 6 ≤ M_K ^ 6 * u ^ (6 * A) := by
      calc (K₁ β + K₂ β + 1) ^ 6 ≤ (M_K * u ^ A) ^ 6 := pow_le_pow_left₀ (by linarith) hK_le 6
        _ = M_K ^ 6 * u ^ (6 * A) := by rw [mul_pow, ← pow_mul]; ring
    calc β * (40 * (K₁ β + K₂ β + 1) ^ 6 * |t| ^ 3)
        = 40 * (K₁ β + K₂ β + 1) ^ 6 * (β * |t| ^ 3) := by ring
      _ ≤ 40 * (M_K ^ 6 * u ^ (6 * A)) * Real.exp (-(1 / 2 : ℝ) * u) := by
          rw [hβ_t3]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 40 * M_K ^ 6 * u ^ (6 * A) * Real.exp (-(1 / 2 : ℝ) * u) := by ring
      _ ≤ ε / 4 := h3a u hu₃a'
  have hp2 : β * (4 * ε_loc β) ≤ ε / 4 := by
    have hβ_r : β * β ^ (-(3 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ) * u) := by
      conv_lhs => arg 1; rw [← Real.rpow_one β]
      rw [← Real.rpow_add hβ_pos, show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
      exact ht_eq_exp
    calc β * (4 * ε_loc β)
        ≤ β * (4 * (C_loc * β ^ (-(3 / 2 : ℝ)) * u ^ B)) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
      _ = 4 * C_loc * u ^ B * (β * β ^ (-(3 / 2 : ℝ))) := by ring
      _ = 4 * C_loc * u ^ B * Real.exp (-(1 / 2 : ℝ) * u) := by rw [hβ_r]
      _ ≤ ε / 4 := h3b u hu₃b'
  have hp3 : β * (4 * (C_tail * β ^ (-(2 : ℝ)) + C_tail * β ^ (-(2 : ℝ))) +
      |t| * (C_tail * β ^ (-(2 : ℝ))) +
      t ^ 2 * (C_tail * β ^ (-(2 : ℝ)) +
        (1 / 2 : ℝ) * (C_tail * β ^ (-(2 : ℝ)) +
          C_tail * β ^ (-(2 : ℝ)) * (2 * K₁ β + C_tail * β ^ (-(2 : ℝ)))))) ≤ ε / 4 := by
    have hβ_m2 : β ^ (-(2 : ℝ)) = (β⁻¹) ^ 2 := by
      rw [Real.rpow_neg hβ_pos.le, Real.rpow_two, inv_pow]
    have hu_nn : 0 ≤ u := le_trans zero_le_one hu_ge1
    have ht_le1' : t ≤ 1 := by
      rw [ht_eq_exp]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hu_nn)
    have hβ_inv_le_t : β⁻¹ ≤ Real.exp (-(1 / 2 : ℝ) * u) := by
      rw [← ht_eq_exp, ← ht_sq, sq]
      exact mul_le_of_le_one_left ht_pos.le ht_le1'
    have hβ_inv_le1 : β⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hβ_pos]
      exact le_trans (by norm_num) hβ8
    have hβ_m2_le1 : β ^ (-(2 : ℝ)) ≤ 1 := by
      rw [hβ_m2, sq]
      exact (mul_le_of_le_one_left (inv_nonneg.mpr hβ_pos.le) hβ_inv_le1).trans hβ_inv_le1
    have hβ_m1 : β * β ^ (-(2 : ℝ)) = β⁻¹ := by
      rw [hβ_m2]; field_simp [hβ_pos.ne']
    have hβ_t_m2 : β * (|t| * β ^ (-(2 : ℝ))) ≤ β⁻¹ := by
      rw [abs_of_pos ht_pos]
      calc β * (t * β ^ (-(2 : ℝ))) = t * (β * β ^ (-(2 : ℝ))) := by ring
        _ = t * β⁻¹ := by rw [hβ_m1]
        _ ≤ 1 * β⁻¹ := mul_le_mul_of_nonneg_right ht_le1' (inv_nonneg.mpr hβ_pos.le)
        _ = β⁻¹ := one_mul _
    have hβ_t2_m2 : β * (t ^ 2 * β ^ (-(2 : ℝ))) ≤ β⁻¹ := by
      rw [ht_sq, ← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul, hβ_m2, sq]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hβ_pos.le) hβ_inv_le1
    have huA_ge1 : 1 ≤ u ^ A := one_le_pow₀ hu_ge1
    have hK1_u : 2 * K₁ β + C_tail * β ^ (-(2 : ℝ)) ≤ (2 * C_K + C_tail + 1) * u ^ A := by
      have h1' : 2 * K₁ β ≤ 2 * C_K * u ^ A := by linarith only [hK1_le]
      have h2' : C_tail * β ^ (-(2 : ℝ)) ≤ C_tail := by
        simpa using mul_le_mul_of_nonneg_left hβ_m2_le1 hCtail
      have h3' : C_tail ≤ (C_tail + 1) * u ^ A := by
        calc C_tail ≤ C_tail + 1 := by linarith only []
          _ ≤ (C_tail + 1) * u ^ A := le_mul_of_one_le_right (by linarith only [hCtail]) huA_ge1
      linarith only [h1', h2', h3']
    have hlast : β * (t ^ 2 * ((1 / 2 : ℝ) * (C_tail * β ^ (-(2 : ℝ)) *
        (2 * K₁ β + C_tail * β ^ (-(2 : ℝ)))))) ≤
        C_tail * (2 * C_K + C_tail + 1) * u ^ A * β⁻¹ := by
      have h1' : β * (t ^ 2 * ((1 / 2 : ℝ) * (C_tail * β ^ (-(2 : ℝ)) *
            (2 * K₁ β + C_tail * β ^ (-(2 : ℝ)))))) =
          (1 / 2 : ℝ) * (β * (t ^ 2 * β ^ (-(2 : ℝ)))) * (C_tail * (2 * K₁ β + C_tail * β ^ (-(2 : ℝ)))) := by
        ring
      rw [h1']
      have h2' : C_tail * (2 * K₁ β + C_tail * β ^ (-(2 : ℝ))) ≤
          C_tail * ((2 * C_K + C_tail + 1) * u ^ A) := mul_le_mul_of_nonneg_left hK1_u hCtail
      have h3' : (1 / 2 : ℝ) * (β * (t ^ 2 * β ^ (-(2 : ℝ)))) ≤ β⁻¹ := by
        have hnn : 0 ≤ β * (t ^ 2 * β ^ (-(2 : ℝ))) :=
          mul_nonneg hβ_pos.le (mul_nonneg (sq_nonneg t) (Real.rpow_nonneg hβ_pos.le _))
        linarith only [hβ_t2_m2, hnn]
      calc (1 / 2 : ℝ) * (β * (t ^ 2 * β ^ (-(2 : ℝ)))) *
            (C_tail * (2 * K₁ β + C_tail * β ^ (-(2 : ℝ))))
          ≤ β⁻¹ * (C_tail * ((2 * C_K + C_tail + 1) * u ^ A)) :=
            mul_le_mul h3' h2' (mul_nonneg hCtail (add_nonneg (by linarith only [hK1_nn])
              (mul_nonneg hCtail (Real.rpow_nonneg hβ_pos.le _)))) (inv_nonneg.mpr hβ_pos.le)
        _ = C_tail * (2 * C_K + C_tail + 1) * u ^ A * β⁻¹ := by ring
    have hcomb : β * (4 * (C_tail * β ^ (-(2 : ℝ)) + C_tail * β ^ (-(2 : ℝ))) +
          |t| * (C_tail * β ^ (-(2 : ℝ))) +
          t ^ 2 * (C_tail * β ^ (-(2 : ℝ)) +
            (1 / 2 : ℝ) * (C_tail * β ^ (-(2 : ℝ)) +
              C_tail * β ^ (-(2 : ℝ)) * (2 * K₁ β + C_tail * β ^ (-(2 : ℝ)))))) ≤
        C_rem * u ^ A * β⁻¹ := by
      have hsplit : β * (4 * (C_tail * β ^ (-(2 : ℝ)) + C_tail * β ^ (-(2 : ℝ))) +
            |t| * (C_tail * β ^ (-(2 : ℝ))) +
            t ^ 2 * (C_tail * β ^ (-(2 : ℝ)) +
              (1 / 2 : ℝ) * (C_tail * β ^ (-(2 : ℝ)) +
                C_tail * β ^ (-(2 : ℝ)) * (2 * K₁ β + C_tail * β ^ (-(2 : ℝ)))))) =
          8 * C_tail * (β * β ^ (-(2 : ℝ))) +
          C_tail * (β * (|t| * β ^ (-(2 : ℝ)))) +
          (3 / 2 : ℝ) * C_tail * (β * (t ^ 2 * β ^ (-(2 : ℝ)))) +
          β * (t ^ 2 * ((1 / 2 : ℝ) * (C_tail * β ^ (-(2 : ℝ)) *
            (2 * K₁ β + C_tail * β ^ (-(2 : ℝ)))))) := by ring
      rw [hsplit, hβ_m1]
      have hA : C_tail * (β * (|t| * β ^ (-(2 : ℝ)))) ≤ C_tail * β⁻¹ :=
        mul_le_mul_of_nonneg_left hβ_t_m2 hCtail
      have hB : (3 / 2 : ℝ) * C_tail * (β * (t ^ 2 * β ^ (-(2 : ℝ)))) ≤ (3 / 2 : ℝ) * C_tail * β⁻¹ :=
        mul_le_mul_of_nonneg_left hβ_t2_m2 (by linarith only [hCtail])
      have hC12 : (8 * C_tail + C_tail + (3 / 2 : ℝ) * C_tail) * β⁻¹ ≤ 12 * C_tail * u ^ A * β⁻¹ := by
        have h1' : 8 * C_tail + C_tail + (3 / 2 : ℝ) * C_tail ≤ 12 * C_tail := by linarith only [hCtail]
        have h2' : 12 * C_tail ≤ 12 * C_tail * u ^ A :=
          le_mul_of_one_le_right (by linarith only [hCtail]) huA_ge1
        exact mul_le_mul_of_nonneg_right (h1'.trans h2') (inv_nonneg.mpr hβ_pos.le)
      dsimp only [C_rem]; linarith only [hA, hB, hC12, hlast]
    calc _ ≤ C_rem * u ^ A * β⁻¹ := hcomb
      _ ≤ C_rem * u ^ A * Real.exp (-(1 / 2 : ℝ) * u) :=
          mul_le_mul_of_nonneg_left hβ_inv_le_t (by positivity)
      _ ≤ ε / 4 := h3c u hu₃c'
  have hRHS_eq : β * (40 * (K₁ β + K₂ β + 1) ^ 6 * |t| ^ 3 +
        4 * (ε_loc β + C_tail * β ^ (-(2 : ℝ)) + C_tail * β ^ (-(2 : ℝ))) +
        |t| * (C_tail * β ^ (-(2 : ℝ))) +
        t ^ 2 * (C_tail * β ^ (-(2 : ℝ)) +
          (1 / 2 : ℝ) * (C_tail * β ^ (-(2 : ℝ)) +
            C_tail * β ^ (-(2 : ℝ)) * (2 * K₁ β + C_tail * β ^ (-(2 : ℝ)))))) =
      β * (40 * (K₁ β + K₂ β + 1) ^ 6 * |t| ^ 3) + β * (4 * ε_loc β) +
      β * (4 * (C_tail * β ^ (-(2 : ℝ)) + C_tail * β ^ (-(2 : ℝ))) +
        |t| * (C_tail * β ^ (-(2 : ℝ))) +
        t ^ 2 * (C_tail * β ^ (-(2 : ℝ)) +
          (1 / 2 : ℝ) * (C_tail * β ^ (-(2 : ℝ)) +
            C_tail * β ^ (-(2 : ℝ)) * (2 * K₁ β + C_tail * β ^ (-(2 : ℝ)))))) := by ring
  linarith

end PCMMassGap
