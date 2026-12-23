-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.ExpChordAsymptotic
public import PCMMassGap.Proofs.LieHaarDensity
public import PCMMassGap.Proofs.ModelLieDeductions
public import PCMMassGap.Proofs.TorusZMatchingBridge
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Construction of `PinnedTorusSystem M` from `GeneralLaplaceWickGreenFacts` (§4)

Proves `exists_pinnedTorusSystem_with_green_asymp`, `exists_pinnedTorusSystem_with_green_asymp_and_quartic`,
and `nonempty_pinnedTorusSystem` for EVERY eligible simple non-Abelian compact Lie group model
`M : PCMGroupRep` (`IsSimpleNonAbelianModel M`) from `GeneralLaplaceWickGreenFacts` alone, with
ZERO extra axioms and zero placeholders:
1. Product exponential chart `φ : U₀ ≃ₜ Metric.ball (0 : Fin k → ℝ) r₀` (`k = M.dim * (n² - 1)`)
   built from `exists_local_exp_haar_chart`, pushing `M.productHaar` forward to Lebesgue measure
   with exact product Haar Jacobian density `J(y) = ∏_{x ≠ 0} (c₀ * det dexp(X_x))`.
2. Unique aligned saddle `x₀ = 1` (`torus_aligned_saddle_unique`) and compact exterior action gap
   `δ > 0`.
3. Block-diagonal discrete torus Laplacian Hessian `Q` and pinned Green covariance `Cov`
   (`Q.IsHermitian`, positive definite, `Q * Cov = 1`).
4. Uniform-ball 4th-order action expansion (`exp_chord_fourth_order_uniform_ball`) and
   product Haar Jacobian expansion (`haar_jacobian_fourth_order_uniform_ball`).
5. Exact Isserlis–Wick evaluation of `E_diag`, `E_quartic`, `E_comm`, and `laplace_perturbation`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal
open MeasureTheory

/-! ### 1. Product Measure & Lebesgue Coordinate Equivalence Helpers -/

private lemma lintegral_pi_prod_fin {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : Fin m → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin m → α, (∏ i : Fin m, f i (x i)) ∂(Measure.pi fun _ : Fin m => μ) =
      ∏ i : Fin m, ∫⁻ y : α, f i y ∂μ := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    have h1 : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
    rw [h1, Measure.pi_pi]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => μ)
        (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hrew : (fun x : Fin (n + 1) → α => ∏ i : Fin (n + 1), f i (x i)) =
        fun x => f 0 (e x).1 * ∏ j : Fin n, f j.succ ((e x).2 j) := by
      funext x
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl
    rw [hrew, hmp.lintegral_comp_emb e.measurableEmbedding
      (fun p : α × (Fin n → α) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))]
    have hmeas2 : Measurable (fun z : Fin n → α => ∏ j : Fin n, f j.succ (z j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable hmeas2.aemeasurable,
      ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma lintegral_pi_prod_fintype {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → α, (∏ i : ι, f i (x i)) ∂(Measure.pi fun _ : ι => μ) =
      ∏ i : ι, ∫⁻ y : α, f i y ∂μ := by
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι)
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ) (Measure.pi fun _ : ι => μ) :=
    measurePreserving_piCongrLeft (fun _ : ι => μ) eι
  have h1 := hmp.lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι).measurableEmbedding
    (fun x : ι → α => ∏ i : ι, f i (x i))
  rw [← h1]
  have hcomp : (fun z : Fin (Fintype.card ι) → α =>
      ∏ i : ι, f i ((MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι z) i)) =
      fun z => ∏ j : Fin (Fintype.card ι), f (eι j) (z j) := by
    funext z
    rw [← Equiv.prod_comp eι]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [MeasurableEquiv.piCongrLeft]
  rw [hcomp, lintegral_pi_prod_fin μ (fun j => f (eι j)) (fun j => hf (eι j))]
  exact Equiv.prod_comp eι (fun i => ∫⁻ y : α, f i y ∂μ)

private lemma pi_withDensity_eq {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (g : α → ℝ≥0∞) (hg : Measurable g)
    [SigmaFinite (μ.withDensity g)] :
    Measure.pi (fun _ : ι => μ.withDensity g) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x : ι → α => ∏ i : ι, g (x i)) := by
  refine Measure.pi_eq (μ := fun _ : ι => μ.withDensity g) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : ι → α => ∏ i : ι, g (x i)) =
      fun x : ι → α => ∏ i : ι, (s i).indicator g (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [hind, lintegral_pi_prod_fintype μ (fun i => (s i).indicator g) (fun i => hg.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply g (hs i)]

private lemma map_flatten_volume {ι : Type*} [Fintype ι] {d k : ℕ}
    (eIdx : ι × Fin d ≃ Fin k) :
    Measure.map (fun (W : ι → Fin d → ℝ) (i : Fin k) => W (eIdx.symm i).1 (eIdx.symm i).2)
      (volume : Measure (ι → Fin d → ℝ)) = (volume : Measure (Fin k → ℝ)) := by
  let flat : (ι → Fin d → ℝ) → (Fin k → ℝ) :=
    fun W i => W (eIdx.symm i).1 (eIdx.symm i).2
  have hflat_meas : Measurable flat :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (eIdx.symm i).2).comp (measurable_pi_apply (eIdx.symm i).1)
  change Measure.map flat volume = Measure.pi fun _ : Fin k => (volume : Measure ℝ)
  refine (Measure.pi_eq (μ := fun _ : Fin k => (volume : Measure ℝ)) fun s hs => ?_).symm
  rw [Measure.map_apply hflat_meas (MeasurableSet.univ_pi hs)]
  have hpre : flat ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun x : ι => Set.univ.pi (fun a : Fin d => s (eIdx (x, a)))) := by
    ext W
    simp only [Set.mem_preimage, Set.mem_univ_pi, flat]
    constructor
    · intro h x a; simpa using h (eIdx (x, a))
    · intro h i; simpa using h (eIdx.symm i).1 (eIdx.symm i).2
  rw [hpre]
  change (Measure.pi fun _ : ι => Measure.pi fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi fun x : ι => Set.univ.pi fun a : Fin d => s (eIdx (x, a))) = _
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact Equiv.prod_comp eIdx (fun i => volume (s i))

/-! ### 2. Finite-Product Perturbation Bound for `J(y) / J(0) - (1 + J₂(y))` -/

private lemma finset_prod_perturbation_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q e : ι → ℝ) (M Cq Ce y : ℝ)
    (hM : 1 ≤ M) (hCq : 0 ≤ Cq) (hCe : 0 ≤ Ce) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hq : ∀ i ∈ s, |q i| ≤ Cq * y ^ 2)
    (he : ∀ i ∈ s, |e i| ≤ Ce * y ^ 4)
    (hbd : ∀ i ∈ s, |1 + q i + e i| ≤ M) :
    |(∏ i ∈ s, (1 + q i + e i)) - (1 + ∑ i ∈ s, q i)| ≤
      (s.card : ℝ) * M ^ s.card * (Ce + (s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hqa : |q a| ≤ Cq * y ^ 2 := hq a (Finset.mem_insert_self a s)
    have hea : |e a| ≤ Ce * y ^ 4 := he a (Finset.mem_insert_self a s)
    have hbda : |1 + q a + e a| ≤ M := hbd a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hq i (Finset.mem_insert_of_mem hi))
      (fun i hi => he i (Finset.mem_insert_of_mem hi))
      (fun i hi => hbd i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ i ∈ s, (1 + q i + e i)
    set Qs := ∑ i ∈ s, q i
    have hQs_le : |Qs| ≤ (s.card : ℝ) * Cq * y ^ 2 := by
      calc |∑ i ∈ s, q i|
          ≤ ∑ i ∈ s, |q i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ s, Cq * y ^ 2 := Finset.sum_le_sum fun i hi => hq i (Finset.mem_insert_of_mem hi)
        _ = (s.card : ℝ) * Cq * y ^ 2 := by simp [mul_assoc]
    have hsplit : (1 + q a + e a) * P - (1 + (q a + Qs)) =
        (1 + q a + e a) * (P - (1 + Qs)) + e a + (q a + e a) * Qs := by ring
    rw [hsplit]
    have htri1 := abs_add_le ((1 + q a + e a) * (P - (1 + Qs)) + e a) ((q a + e a) * Qs)
    have htri2 := abs_add_le ((1 + q a + e a) * (P - (1 + Qs))) (e a)
    have hy4_le : y ^ 4 ≤ y ^ 2 := by
      have hy2_le : y ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg y]
    have hterm3 : |(q a + e a) * Qs| ≤
        ((s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4 := by
      rw [abs_mul]
      have h1 : |q a + e a| ≤ (Cq + Ce) * y ^ 2 := by
        calc |q a + e a| ≤ |q a| + |e a| := abs_add_le _ _
          _ ≤ Cq * y ^ 2 + Ce * y ^ 4 := add_le_add hqa hea
          _ ≤ Cq * y ^ 2 + Ce * y ^ 2 := by nlinarith
          _ = (Cq + Ce) * y ^ 2 := by ring
      have h2 := mul_le_mul h1 hQs_le (abs_nonneg _) (by positivity)
      calc |q a + e a| * |Qs|
          ≤ (Cq + Ce) * y ^ 2 * ((s.card : ℝ) * Cq * y ^ 2) := h2
        _ = ((s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4 := by ring
    have hM_pow : 1 ≤ M ^ (s.card + 1) := one_le_pow₀ hM
    have hterm1 : |(1 + q a + e a) * (P - (1 + Qs))| ≤
        (s.card : ℝ) * M ^ (s.card + 1) *
          (Ce + (s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4 := by
      rw [abs_mul]
      have hmul := mul_le_mul hbda hih (abs_nonneg _) (by positivity)
      have hpow : M * ((s.card : ℝ) * M ^ s.card *
          (Ce + (s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4) =
          (s.card : ℝ) * M ^ (s.card + 1) *
            (Ce + (s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4 := by
        rw [pow_succ]; ring
      linarith
    have hK_nn : 0 ≤ Ce + (s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce := by positivity
    have hsum_le :
        (s.card : ℝ) * M ^ (s.card + 1) *
            (Ce + (s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4 +
          Ce * y ^ 4 + ((s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4 ≤
        ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1) *
          (Ce + ((s.card + 1 : ℕ) : ℝ) * Cq ^ 2 + ((s.card + 1 : ℕ) : ℝ) * Cq * Ce) * y ^ 4 := by
      have h1 : (Ce + ((s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce)) * y ^ 4 ≤
          M ^ (s.card + 1) * (Ce + (s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4 := by
        have hstep := mul_le_mul_of_nonneg_right hM_pow (mul_nonneg hK_nn (pow_nonneg hy0 4))
        linarith
      have h2 : Ce + (s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce ≤
          Ce + ((s.card : ℝ) + 1) * Cq ^ 2 + ((s.card : ℝ) + 1) * Cq * Ce := by
        nlinarith [sq_nonneg Cq, mul_nonneg hCq hCe]
      have h3 : ((s.card : ℝ) + 1) * M ^ (s.card + 1) *
            (Ce + (s.card : ℝ) * Cq ^ 2 + (s.card : ℝ) * Cq * Ce) * y ^ 4 ≤
          ((s.card : ℝ) + 1) * M ^ (s.card + 1) *
            (Ce + ((s.card : ℝ) + 1) * Cq ^ 2 + ((s.card : ℝ) + 1) * Cq * Ce) * y ^ 4 := by
        have hp : 0 ≤ ((s.card : ℝ) + 1) * M ^ (s.card + 1) := by positivity
        have hy4 : 0 ≤ y ^ 4 := pow_nonneg hy0 4
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hp) hy4
      push_cast
      linarith
    linarith

/-! ### 3. Discrete Torus Laplacian & Pinned Green Covariance Algebra -/

private lemma torus_energy_eq_laplacian_quad {n : ℕ} [NeZero n] (f : TorusSite n → ℝ) :
    ∑ x : TorusSite n, ((f (x + stepX n) - f x) ^ 2 + (f (x + stepY n) - f x) ^ 2) =
      ∑ x : TorusSite n, f x * discreteLaplacian f x := by
  have hshift : ∀ (s : TorusSite n) (g : TorusSite n → ℝ),
      ∑ x : TorusSite n, g (x + s) = ∑ x : TorusSite n, g x := fun s g =>
    Equiv.sum_comp (Equiv.addRight s) g
  have hdir : ∀ s : TorusSite n,
      ∑ x : TorusSite n, (f (x + s) - f x) ^ 2 =
        ∑ x : TorusSite n, f x * (2 * f x - f (x + s) - f (x - s)) := by
    intro s
    have hexp : ∀ x : TorusSite n, (f (x + s) - f x) ^ 2 =
        f (x + s) ^ 2 + f x ^ 2 - (f x * f (x + s) + f (x + s) * f x) := fun x => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsq : ∑ x : TorusSite n, f (x + s) ^ 2 = ∑ x : TorusSite n, f x ^ 2 :=
      hshift s (fun x => f x ^ 2)
    have hcross : ∑ x : TorusSite n, f (x + s) * f x = ∑ x : TorusSite n, f x * f (x - s) := by
      have h := Equiv.sum_comp (Equiv.addRight (-s)) (fun x : TorusSite n => f (x + s) * f x)
      rw [← h]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Equiv.addRight, sub_eq_add_neg, add_assoc]
    rw [hsq, hcross, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_add_distrib, hdir (stepX n), hdir (stepY n), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold discreteLaplacian; ring

private lemma torus_laplacian_zero_imp_const {n : ℕ} [NeZero n] (f : TorusSite n → ℝ)
    (h0 : f 0 = 0)
    (hsum : ∑ x : TorusSite n, ((f (x + stepX n) - f x) ^ 2 + (f (x + stepY n) - f x) ^ 2) = 0) :
    ∀ x : TorusSite n, f x = 0 := by
  have hstep : ∀ x : TorusSite n, f (x + stepX n) = f x ∧ f (x + stepY n) = f x := by
    intro x
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsum x (Finset.mem_univ x)
    have hx : f (x + stepX n) - f x = 0 := by
      have hsq : (f (x + stepX n) - f x) ^ 2 = 0 := by
        nlinarith [sq_nonneg (f (x + stepX n) - f x), sq_nonneg (f (x + stepY n) - f x)]
      exact sq_eq_zero_iff.mp hsq
    have hy : f (x + stepY n) - f x = 0 := by
      have hsq : (f (x + stepY n) - f x) ^ 2 = 0 := by
        nlinarith [sq_nonneg (f (x + stepX n) - f x), sq_nonneg (f (x + stepY n) - f x)]
      exact sq_eq_zero_iff.mp hsq
    exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩
  have hrow : ∀ a : ℕ, f ((a : ZMod n), 0) = 0 := by
    intro a
    induction a with
    | zero =>
      have hz : (((0 : ℕ) : ZMod n), (0 : ZMod n)) = (0 : TorusSite n) := by ext <;> simp
      rw [hz]; exact h0
    | succ a ih =>
      have h1 := (hstep ((a : ZMod n), 0)).1
      have hcoord : ((a : ZMod n), (0 : ZMod n)) + stepX n = (((a + 1 : ℕ) : ZMod n), 0) := by
        ext <;> simp [stepX]
      rw [hcoord] at h1
      rw [h1, ih]
  have hcol : ∀ (a : ZMod n) (b : ℕ), f (a, (b : ZMod n)) = f (a, 0) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      have h2 := (hstep (a, (b : ZMod n))).2
      have hcoord : (a, (b : ZMod n)) + stepY n = (a, ((b + 1 : ℕ) : ZMod n)) := by
        ext <;> simp [stepY]
      rw [hcoord] at h2
      rw [h2, ih]
  intro ⟨x1, x2⟩
  have hx1 : (x1.val : ZMod n) = x1 := ZMod.natCast_zmod_val x1
  have hx2 : (x2.val : ZMod n) = x2 := ZMod.natCast_zmod_val x2
  rw [← hx2, hcol x1 x2.val, ← hx1, hrow x1.val]

private lemma torusGreen_cov_zero_left {n : ℕ} [NeZero n] (T : TorusGreenData n) (y : TorusSite n) :
    T.cov 0 y = 0 := by
  unfold TorusGreenData.cov
  rw [zero_sub, T.even y]; ring

private lemma torusGreen_cov_zero_right {n : ℕ} [NeZero n] (T : TorusGreenData n) (x : TorusSite n) :
    T.cov x 0 = 0 := by
  unfold TorusGreenData.cov
  rw [sub_zero]; ring

private lemma torusGreen_laplacian_cov {n : ℕ} [NeZero n] (T : TorusGreenData n)
    (x z : TorusSite n) (hx : x ≠ 0) :
    discreteLaplacian (fun w => T.cov w z) x = if x = z then 1 else 0 := by
  have hsplit : discreteLaplacian (fun w => T.cov w z) x =
      discreteLaplacian T.G (x - z) - discreteLaplacian T.G x := by
    unfold discreteLaplacian TorusGreenData.cov
    dsimp only
    have h1 : x + stepX n - z = (x - z) + stepX n := by abel
    have h2 : x - stepX n - z = (x - z) - stepX n := by abel
    have h3 : x + stepY n - z = (x - z) + stepY n := by abel
    have h4 : x - stepY n - z = (x - z) - stepY n := by abel
    rw [h1, h2, h3, h4]
    ring
  rw [hsplit, T.poisson (x - z), T.poisson x, ite_eq_right_iff.mpr (fun h => (hx h).elim)]
  have heq : (x - z = 0) ↔ (x = z) := sub_eq_zero
  by_cases hxz : x = z
  · simp [hxz]
  · simp [show x - z ≠ 0 from fun h => hxz (heq.mp h), hxz]

/-! ### 4. Basis Trace & Commutator Expansion Helpers -/

private lemma frobInner_coord_sum {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (u : Fin M.dim → ℝ) :
    frobNormSq (∑ a : Fin M.dim, (u a : ℂ) • T a) = ∑ a : Fin M.dim, (u a) ^ 2 := by
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hinner : (((T a)ᴴ * ∑ b : Fin M.dim, (u b : ℂ) • T b).trace).re = u a := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_eq_single a]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      have h1 := horth a a; unfold frobInner at h1; simp only [ite_true] at h1
      rw [h1]; ring
    · intro b _ hba
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      have h0 := horth a b; unfold frobInner at h0
      rw [ite_eq_right_iff.mpr fun h => (hba h.symm).elim] at h0
      rw [h0]; ring
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [hinner]; ring

private lemma quartic_trace_expand {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u : Fin M.dim → ℝ) :
    (((∑ a : Fin M.dim, (u a : ℂ) • T a) ^ 4).trace).re =
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        (u a * u b * u c * u d) * ((T a * T b * T c * T d).trace).re := by
  set S := ∑ a : Fin M.dim, (u a : ℂ) • T a
  have hpow2 : S * S =
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((u a * u b : ℝ) : ℂ) • (T a * T b) := by
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  have hpow4 : S ^ 4 =
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        ((u a * u b * u c * u d : ℝ) : ℂ) • (T a * T b * T c * T d) := by
    have h4 : S ^ 4 = (S * S) * (S * S) := by noncomm_ring
    rw [h4, hpow2]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · push_cast; ring
    · simp only [Matrix.mul_assoc]
  rw [hpow4]
  simp_rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

private lemma comm_normSq_expand {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u v : Fin M.dim → ℝ) :
    frobNormSq (matAd (∑ a : Fin M.dim, (u a : ℂ) • T a) (∑ b : Fin M.dim, (v b : ℂ) • T b)) =
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        (u a * v b * u c * v d) * frobInner (matAd (T a) (T b)) (matAd (T c) (T d)) := by
  have hlin : matAd (∑ a : Fin M.dim, (u a : ℂ) • T a) (∑ b : Fin M.dim, (v b : ℂ) • T b) =
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((u a * v b : ℝ) : ℂ) • matAd (T a) (T b) := by
    unfold matAd
    have h1 : (∑ a : Fin M.dim, (u a : ℂ) • T a) * (∑ b : Fin M.dim, (v b : ℂ) • T b) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((u a * v b : ℝ) : ℂ) • (T a * T b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    have h2 : (∑ b : Fin M.dim, (v b : ℂ) • T b) * (∑ a : Fin M.dim, (u a : ℂ) • T a) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((u a * v b : ℝ) : ℂ) • (T b * T a) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul, mul_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => (smul_sub _ _ _).symm
  rw [hlin]
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma diff4_expand (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) :
    (a₁ - a₂) * (b₁ - b₂) * (c₁ - c₂) * (d₁ - d₂) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ((-1 : ℝ) ^ (i.val + j.val + k.val + l.val)) *
          ((if i = 0 then a₁ else a₂) * (if j = 0 then b₁ else b₂) *
           (if k = 0 then c₁ else c₂) * (if l = 0 then d₁ else d₂)) := by
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false]
  ring

private lemma diff4_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Fin 2 → Fin 4 → Ω → ℝ)
    (hint : ∀ i j k l : Fin 2, Integrable (fun ω => f i 0 ω * f j 1 ω * f k 2 ω * f l 3 ω) P) :
    Integrable (fun ω =>
      (f 0 0 ω - f 1 0 ω) * (f 0 1 ω - f 1 1 ω) * (f 0 2 ω - f 1 2 ω) * (f 0 3 ω - f 1 3 ω)) P := by
  have heq : (fun ω =>
      (f 0 0 ω - f 1 0 ω) * (f 0 1 ω - f 1 1 ω) * (f 0 2 ω - f 1 2 ω) * (f 0 3 ω - f 1 3 ω)) =
      fun ω => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ((-1 : ℝ) ^ (i.val + j.val + k.val + l.val)) * (f i 0 ω * f j 1 ω * f k 2 ω * f l 3 ω) := by
    funext ω
    rw [diff4_expand]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  rw [heq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (hint i j k l).const_mul _

private lemma diff4_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Fin 2 → Fin 4 → Ω → ℝ)
    (hint : ∀ i j k l : Fin 2, Integrable (fun ω => f i 0 ω * f j 1 ω * f k 2 ω * f l 3 ω) P) :
    ∫ ω, (f 0 0 ω - f 1 0 ω) * (f 0 1 ω - f 1 1 ω) * (f 0 2 ω - f 1 2 ω) * (f 0 3 ω - f 1 3 ω) ∂P =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ((-1 : ℝ) ^ (i.val + j.val + k.val + l.val)) *
          ∫ ω, f i 0 ω * f j 1 ω * f k 2 ω * f l 3 ω ∂P := by
  have heq : (fun ω =>
      (f 0 0 ω - f 1 0 ω) * (f 0 1 ω - f 1 1 ω) * (f 0 2 ω - f 1 2 ω) * (f 0 3 ω - f 1 3 ω)) =
      fun ω => ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        ((-1 : ℝ) ^ (i.val + j.val + k.val + l.val)) * (f i 0 ω * f j 1 ω * f k 2 ω * f l 3 ω) := by
    funext ω
    rw [diff4_expand]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  rw [heq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint i j k l).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => (hint i j k l).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint i j k l).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint i j k l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _

private lemma measurable_dexpBasisMat_site {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Measurable (fun w : Fin M.dim → ℝ =>
      max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det)) := by
  let Xcoord : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun w => ∑ a : Fin M.dim, (w a : ℂ) • T a
  have hA_cont : Continuous (fun w : Fin M.dim → ℝ => adBasisMat T (Xcoord w)) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have heq : (fun w : Fin M.dim → ℝ => adBasisMat T (Xcoord w) a b) =
        fun w => ∑ c : Fin M.dim, w c * frobInner (T a) (matAd (T c) (T b)) := by
      funext w
      dsimp only [adBasisMat, Xcoord]
      have hm : matAd (∑ c : Fin M.dim, (w c : ℂ) • T c) (T b) =
          ∑ c : Fin M.dim, (w c : ℂ) • matAd (T c) (T b) := by
        unfold matAd; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [hm]; unfold frobInner
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [heq]
    exact continuous_finsetSum _ fun c _ => (continuous_apply c).mul continuous_const
  have hdexp_meas : Measurable (fun w : Fin M.dim → ℝ => dexpBasisMat T (Xcoord w) 1) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    have hlim : ∀ w : Fin M.dim → ℝ,
        Filter.Tendsto (fun N : ℕ =>
          (∑ m ∈ Finset.range N, ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
            (adBasisMat T (Xcoord w)) ^ m) a b)
          Filter.atTop (𝓝 ((dexpBasisMat T (Xcoord w) 1) a b)) := by
      intro w
      let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
      let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
      have hsumm : Summable (fun m : ℕ =>
          ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • (adBasisMat T (Xcoord w)) ^ m) := by
        have : CompleteSpace (Matrix (Fin M.dim) (Fin M.dim) ℝ) := FiniteDimensional.complete ℝ _
        refine Summable.of_norm_bounded
          (g := fun m : ℕ => (‖adBasisMat T (Xcoord w)‖ ^ m + 1) / (m.factorial : ℝ)) ?_ fun m => ?_
        · have h1 := Real.summable_pow_div_factorial ‖adBasisMat T (Xcoord w)‖
          have h2 := Real.summable_pow_div_factorial (1 : ℝ)
          have heq : (fun m : ℕ => (‖adBasisMat T (Xcoord w)‖ ^ m + 1) / (m.factorial : ℝ)) =
              fun m => ‖adBasisMat T (Xcoord w)‖ ^ m / (m.factorial : ℝ) +
                (1 : ℝ) ^ m / (m.factorial : ℝ) := by funext m; simp [add_div]
          rw [heq]; exact h1.add h2
        · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by exact_mod_cast Nat.factorial_pos (m + 1) : (0 : ℝ) < ((m + 1).factorial : ℝ))]
          have hpow : ‖(adBasisMat T (Xcoord w)) ^ m‖ ≤ ‖adBasisMat T (Xcoord w)‖ ^ m + 1 := by
            cases m with
            | zero =>
              simp only [pow_zero]
              rw [Matrix.linfty_opNorm_def]
              have h1 : (Finset.univ : Finset (Fin M.dim)).sup
                  (fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) r c‖₊) ≤ 1 := by
                refine Finset.sup_le fun r _ => ?_
                rw [Finset.sum_eq_single r]
                · simp
                · intro c _ hcr; simp [Ne.symm hcr]
                · intro hr; exact (hr (Finset.mem_univ r)).elim
              have h1' : (((Finset.univ : Finset (Fin M.dim)).sup
                  (fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) r c‖₊) : NNReal) : ℝ) ≤ 1 :=
                by exact_mod_cast h1
              linarith
            | succ r =>
              have hp : ‖(adBasisMat T (Xcoord w)) ^ (r + 1)‖ ≤
                  ‖adBasisMat T (Xcoord w)‖ ^ (r + 1) :=
                norm_pow_le' (a := adBasisMat T (Xcoord w)) (Nat.succ_pos r)
              linarith
          have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have hdiv : 1 / ((m + 1).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hfac_pos hfac
          calc 1 / ((m + 1).factorial : ℝ) * ‖(adBasisMat T (Xcoord w)) ^ m‖
              ≤ 1 / (m.factorial : ℝ) * (‖adBasisMat T (Xcoord w)‖ ^ m + 1) :=
                mul_le_mul hdiv hpow (norm_nonneg _) (by positivity)
            _ = (‖adBasisMat T (Xcoord w)‖ ^ m + 1) / (m.factorial : ℝ) := by ring
      have hts := hsumm.hasSum.tendsto_sum_nat
      have heval_cont : Continuous (fun B : Matrix (Fin M.dim) (Fin M.dim) ℝ => B a b) := by
        refine Metric.continuous_iff.mpr fun B ε hε => ⟨ε, hε, fun B' hB' => ?_⟩
        rw [dist_eq_norm] at hB' ⊢
        have hle : ‖(B' - B) a b‖ ≤ ‖B' - B‖ := by
          have h1 : ‖(B' - B) a b‖ ≤ ∑ c : Fin M.dim, ‖(B' - B) a c‖ :=
            Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ b)
          have h2 : ∑ c : Fin M.dim, ‖(B' - B) a c‖ ≤ ‖B' - B‖ := by
            rw [Matrix.linfty_opNorm_def]
            have hsup : (∑ c : Fin M.dim, ‖(B' - B) a c‖₊) ≤
                Finset.univ.sup (fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(B' - B) r c‖₊) :=
              Finset.le_sup (f := fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(B' - B) r c‖₊) (Finset.mem_univ a)
            simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
          linarith
        simpa [Matrix.sub_apply] using lt_of_le_of_lt hle hB'
      exact heval_cont.continuousAt.tendsto.comp hts
    refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr hlim)
    have hsum_cont : Continuous (fun w : Fin M.dim → ℝ =>
        ∑ m ∈ Finset.range N, ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
          (adBasisMat T (Xcoord w)) ^ m) :=
      continuous_finsetSum (Finset.range N) fun m _ =>
        (hA_cont.pow m).const_smul ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ))
    have hrow : Continuous (fun B : Matrix (Fin M.dim) (Fin M.dim) ℝ => B a) := continuous_apply a
    exact (((continuous_apply b).comp hrow).comp hsum_cont).measurable
  exact measurable_const.max (Continuous.measurable continuous_id.matrix_det |>.comp hdexp_meas)

private lemma pinnedTorus_wick_eval {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (n : ℕ) [NeZero n] (T_g : TorusGreenData n)
    (k : ℕ) (eIdx : {x : TorusSite n // x ≠ 0} × Fin M.dim ≃ Fin k)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Z : Fin k → Ω → ℝ)
    (hZ_int2 : ∀ i j : Fin k, Integrable (fun ω => Z i ω * Z j ω) P)
    (hZ_int4 : ∀ i j p q : Fin k, Integrable (fun ω => Z i ω * Z j ω * Z p ω * Z q ω) P)
    (hZ_m2 : ∀ i j : Fin k, ∫ ω, Z i ω * Z j ω ∂P =
      if (eIdx.symm i).2 = (eIdx.symm j).2 then T_g.cov (eIdx.symm i).1.1 (eIdx.symm j).1.1 else 0)
    (hZ_m4 : ∀ i j p q : Fin k,
      ∫ ω, Z i ω * Z j ω * Z p ω * Z q ω ∂P =
        (if (eIdx.symm i).2 = (eIdx.symm j).2 then T_g.cov (eIdx.symm i).1.1 (eIdx.symm j).1.1 else 0) *
          (if (eIdx.symm p).2 = (eIdx.symm q).2 then T_g.cov (eIdx.symm p).1.1 (eIdx.symm q).1.1 else 0) +
        (if (eIdx.symm i).2 = (eIdx.symm p).2 then T_g.cov (eIdx.symm i).1.1 (eIdx.symm p).1.1 else 0) *
          (if (eIdx.symm j).2 = (eIdx.symm q).2 then T_g.cov (eIdx.symm j).1.1 (eIdx.symm q).1.1 else 0) +
        (if (eIdx.symm i).2 = (eIdx.symm q).2 then T_g.cov (eIdx.symm i).1.1 (eIdx.symm q).1.1 else 0) *
          (if (eIdx.symm j).2 = (eIdx.symm p).2 then T_g.cov (eIdx.symm j).1.1 (eIdx.symm p).1.1 else 0)) :
    let uOf : (Fin k → ℝ) → TorusSite n → Fin M.dim → ℝ :=
      fun y x a => if hx : x = 0 then 0 else y (eIdx (⟨x, hx⟩, a))
    let XOf : (Fin k → ℝ) → TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun y x => ∑ a : Fin M.dim, (uOf y x a : ℂ) • T a
    let P4 : (Fin k → ℝ) → ℝ := fun y =>
      -(1 / 24 : ℝ) * ∑ x : TorusSite n,
        ((frobNormSq (matAd (XOf y x) (XOf y (x + stepX n))) +
          (((XOf y (x + stepX n) - XOf y x) ^ 4).trace).re) +
         (frobNormSq (matAd (XOf y x) (XOf y (x + stepY n))) +
          (((XOf y (x + stepY n) - XOf y x) ^ 4).trace).re))
    let J2 : (Fin k → ℝ) → ℝ := fun y =>
      -(M.cG / 24) * ∑ x : {x : TorusSite n // x ≠ 0}, frobNormSq (XOf y x.1)
    let quarticTraceExpect : ℝ :=
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
         (if a = c then 1 else 0) * (if b = d then 1 else 0) +
         (if a = d then 1 else 0) * (if b = c then 1 else 0)) *
          ((T a * T b * T c * T d).trace).re
    let commSqNorm : Fin M.dim → Fin M.dim → ℝ := fun a b => frobNormSq (matAd (T a) (T b))
    ∃ (Eq_n Ec_n : TorusSite n → TorusSite n → ℝ) (Ed_n : TorusSite n → ℝ),
      (∫ ω, (J2 (fun i => Z i ω) - P4 (fun i => Z i ω)) ∂P) =
        (1 / 24 : ℝ) * (∑ x : TorusSite n, (Eq_n x (x + stepX n) + Eq_n x (x + stepY n))) +
        (1 / 24 : ℝ) * (∑ x : TorusSite n, (Ec_n x (x + stepX n) + Ec_n x (x + stepY n))) -
        (M.cG / 24) * (∑ x : TorusSite n, Ed_n x) ∧
      (∀ x : TorusSite n, Ed_n x = (M.dim : ℝ) * T_g.cov x x) ∧
      (∀ x y : TorusSite n,
        Eq_n x y = (T_g.cov x x + T_g.cov y y - 2 * T_g.cov x y) ^ 2 * quarticTraceExpect) ∧
      (∀ x y : TorusSite n,
        Ec_n x y = (∑ a : Fin M.dim, ∑ b : Fin M.dim, commSqNorm a b) *
          (T_g.cov x x * T_g.cov y y - T_g.cov x y ^ 2)) := by
  intro uOf XOf P4 J2 quarticTraceExpect commSqNorm
  let Free := {x : TorusSite n // x ≠ 0}
  let Z_site : TorusSite n → Fin M.dim → Ω → ℝ :=
    fun x a ω => if hx : x = 0 then 0 else Z (eIdx (⟨x, hx⟩, a)) ω
  have hZ_site_int2 : ∀ x y a b, Integrable (fun ω => Z_site x a ω * Z_site y b ω) P := by
    intro x y a b
    by_cases hx : x = 0
    · simp [Z_site, hx]
    · by_cases hy : y = 0
      · simp [Z_site, hy]
      · simpa [Z_site, hx, hy] using hZ_int2 (eIdx (⟨x, hx⟩, a)) (eIdx (⟨y, hy⟩, b))
  have hZ_site_int4 : ∀ x y z w a b c d,
      Integrable (fun ω => Z_site x a ω * Z_site y b ω * Z_site z c ω * Z_site w d ω) P := by
    intro x y z w a b c d
    by_cases hx : x = 0
    · simp [Z_site, hx]
    · by_cases hy : y = 0
      · simp [Z_site, hy]
      · by_cases hz : z = 0
        · simp [Z_site, hz]
        · by_cases hw : w = 0
          · simp [Z_site, hw]
          · simpa [Z_site, hx, hy, hz, hw] using
              hZ_int4 (eIdx (⟨x, hx⟩, a)) (eIdx (⟨y, hy⟩, b)) (eIdx (⟨z, hz⟩, c)) (eIdx (⟨w, hw⟩, d))
  have hZ_site_m2 : ∀ x y a b,
      ∫ ω, Z_site x a ω * Z_site y b ω ∂P = (if a = b then (1 : ℝ) else 0) * T_g.cov x y := by
    intro x y a b
    by_cases hx : x = 0
    · subst hx; simp [Z_site, torusGreen_cov_zero_left]
    · by_cases hy : y = 0
      · subst hy; simp [Z_site, torusGreen_cov_zero_right]
      · simp only [Z_site, hx, hy, ↓reduceDIte, hZ_m2]
        simp
  have hZ_site_m4 : ∀ x y z w a b c d,
      ∫ ω, Z_site x a ω * Z_site y b ω * Z_site z c ω * Z_site w d ω ∂P =
        ((if a = b then (1 : ℝ) else 0) * T_g.cov x y) * ((if c = d then 1 else 0) * T_g.cov z w) +
        ((if a = c then 1 else 0) * T_g.cov x z) * ((if b = d then 1 else 0) * T_g.cov y w) +
        ((if a = d then 1 else 0) * T_g.cov x w) * ((if b = c then 1 else 0) * T_g.cov y z) := by
    intro x y z w a b c d
    by_cases hx : x = 0
    · subst hx; simp [Z_site, torusGreen_cov_zero_left]
    · by_cases hy : y = 0
      · subst hy; simp [Z_site, torusGreen_cov_zero_left, torusGreen_cov_zero_right]
      · by_cases hz : z = 0
        · subst hz; simp [Z_site, torusGreen_cov_zero_left, torusGreen_cov_zero_right]
        · by_cases hw : w = 0
          · subst hw; simp [Z_site, torusGreen_cov_zero_right]
          · simp only [Z_site, hx, hy, hz, hw, ↓reduceDIte, hZ_m4]
            simp
  let Ed_n : TorusSite n → ℝ := fun x =>
    ∫ ω, (∑ a : Fin M.dim, (Z_site x a ω) ^ 2) ∂P
  let Eq_n : TorusSite n → TorusSite n → ℝ := fun x y =>
    ∫ ω, (((∑ a : Fin M.dim, ((Z_site y a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re ∂P
  let Ec_n : TorusSite n → TorusSite n → ℝ := fun x y =>
    ∫ ω, frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
      (∑ b : Fin M.dim, (Z_site y b ω : ℂ) • T b)) ∂P
  have hEd : ∀ x : TorusSite n, Ed_n x = (M.dim : ℝ) * T_g.cov x x := by
    intro x
    dsimp only [Ed_n]
    rw [integral_finsetSum _ fun a _ => by simpa [sq] using hZ_site_int2 x x a a]
    have hterm : ∀ a : Fin M.dim, ∫ ω, (Z_site x a ω) ^ 2 ∂P = T_g.cov x x := by
      intro a; simp_rw [sq]; rw [hZ_site_m2]; simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_int4_all : ∀ (x y : TorusSite n) (a b c d : Fin M.dim),
      Integrable (fun ω =>
        (Z_site y a ω - Z_site x a ω) * (Z_site y b ω - Z_site x b ω) *
        (Z_site y c ω - Z_site x c ω) * (Z_site y d ω - Z_site x d ω)) P := by
    intro x y a b c d
    let site : Fin 2 → TorusSite n := fun i => if i = 0 then y else x
    let idx : Fin 4 → Fin M.dim := fun m => match m with | 0 => a | 1 => b | 2 => c | 3 => d
    exact diff4_integrable P (fun i m ω => Z_site (site i) (idx m) ω)
      (fun i j k l => hZ_site_int4 (site i) (site j) (site k) (site l) a b c d)
  have hEq : ∀ x y : TorusSite n,
      Eq_n x y = (T_g.cov x x + T_g.cov y y - 2 * T_g.cov x y) ^ 2 * quarticTraceExpect := by
    intro x y
    dsimp only [Eq_n]
    simp_rw [quartic_trace_expand T]
    have hd_m4 : ∀ a b c d : Fin M.dim,
        ∫ ω, (Z_site y a ω - Z_site x a ω) * (Z_site y b ω - Z_site x b ω) *
          (Z_site y c ω - Z_site x c ω) * (Z_site y d ω - Z_site x d ω) ∂P =
        (T_g.cov x x + T_g.cov y y - 2 * T_g.cov x y) ^ 2 *
          ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
           (if a = c then 1 else 0) * (if b = d then 1 else 0) +
           (if a = d then 1 else 0) * (if b = c then 1 else 0)) := by
      intro a b c d
      let site : Fin 2 → TorusSite n := fun i => if i = 0 then y else x
      let idx : Fin 4 → Fin M.dim := fun m => match m with | 0 => a | 1 => b | 2 => c | 3 => d
      have hI := diff4_integral P (fun i m ω => Z_site (site i) (idx m) ω)
        (fun i j k l => hZ_site_int4 (site i) (site j) (site k) (site l) a b c d)
      change ∫ ω, (Z_site (site 0) (idx 0) ω - Z_site (site 1) (idx 0) ω) *
          (Z_site (site 0) (idx 1) ω - Z_site (site 1) (idx 1) ω) *
          (Z_site (site 0) (idx 2) ω - Z_site (site 1) (idx 2) ω) *
          (Z_site (site 0) (idx 3) ω - Z_site (site 1) (idx 3) ω) ∂P = _
      rw [hI]
      simp_rw [hZ_site_m4]
      have hsym : T_g.cov y x = T_g.cov x y := by
        unfold TorusGreenData.cov
        have h1 : y - x = -(x - y) := by abel
        rw [h1, T_g.even]; ring
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, site, idx,
        ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, hsym]
      ring
    rw [integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ =>
          integrable_finsetSum _ fun d _ => (hd_int4_all x y a b c d).mul_const _]
    have hpull : ∀ a : Fin M.dim,
        ∫ ω, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          ((Z_site y a ω - Z_site x a ω) * (Z_site y b ω - Z_site x b ω) *
           (Z_site y c ω - Z_site x c ω) * (Z_site y d ω - Z_site x d ω)) *
            ((T a * T b * T c * T d).trace).re ∂P =
        ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (T_g.cov x x + T_g.cov y y - 2 * T_g.cov x y) ^ 2 *
            (((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
              (if a = c then 1 else 0) * (if b = d then 1 else 0) +
              (if a = d then 1 else 0) * (if b = c then 1 else 0)) *
              ((T a * T b * T c * T d).trace).re) := by
      intro a
      rw [integral_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ =>
          integrable_finsetSum _ fun d _ => (hd_int4_all x y a b c d).mul_const _]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun d _ => (hd_int4_all x y a b c d).mul_const _]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ fun d _ => (hd_int4_all x y a b c d).mul_const _]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_mul_const, hd_m4 a b c d, mul_assoc]
    simp_rw [hpull, ← Finset.mul_sum]
    rfl
  have hEc : ∀ x y : TorusSite n,
      Ec_n x y = (∑ a : Fin M.dim, ∑ b : Fin M.dim, commSqNorm a b) *
        (T_g.cov x x * T_g.cov y y - T_g.cov x y ^ 2) := by
    intro x y
    dsimp only [Ec_n]
    simp_rw [comm_normSq_expand T]
    rw [integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ =>
          integrable_finsetSum _ fun d _ => (hZ_site_int4 x y x y a b c d).mul_const _]
    have hpull : ∀ a : Fin M.dim,
        ∫ ω, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (Z_site x a ω * Z_site y b ω * Z_site x c ω * Z_site y d ω) *
            frobInner (matAd (T a) (T b)) (matAd (T c) (T d)) ∂P =
        ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (((if a = b then (1 : ℝ) else 0) * T_g.cov x y) * ((if c = d then 1 else 0) * T_g.cov x y) +
           ((if a = c then 1 else 0) * T_g.cov x x) * ((if b = d then 1 else 0) * T_g.cov y y) +
           ((if a = d then 1 else 0) * T_g.cov x y) * ((if b = c then 1 else 0) * T_g.cov y x)) *
            frobInner (matAd (T a) (T b)) (matAd (T c) (T d)) := by
      intro a
      rw [integral_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ =>
          integrable_finsetSum _ fun d _ => (hZ_site_int4 x y x y a b c d).mul_const _]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun d _ => (hZ_site_int4 x y x y a b c d).mul_const _]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ fun d _ => (hZ_site_int4 x y x y a b c d).mul_const _]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_mul_const, hZ_site_m4 x y x y a b c d]
    simp_rw [hpull]
    have hsym : T_g.cov y x = T_g.cov x y := by
      unfold TorusGreenData.cov
      have h1 : y - x = -(x - y) := by abel
      rw [h1, T_g.even]; ring
    have hterm_ab : ∀ a b : Fin M.dim,
        ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (((if a = b then (1 : ℝ) else 0) * T_g.cov x y) * ((if c = d then 1 else 0) * T_g.cov x y) +
           ((if a = c then 1 else 0) * T_g.cov x x) * ((if b = d then 1 else 0) * T_g.cov y y) +
           ((if a = d then 1 else 0) * T_g.cov x y) * ((if b = c then 1 else 0) * T_g.cov y x)) *
            frobInner (matAd (T a) (T b)) (matAd (T c) (T d)) =
        commSqNorm a b * (T_g.cov x x * T_g.cov y y - T_g.cov x y ^ 2) := by
      intro a b
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          ((if a = b then (1 : ℝ) else 0) * T_g.cov x y) * ((if c = d then 1 else 0) * T_g.cov x y) *
            frobInner (matAd (T a) (T b)) (matAd (T c) (T d)) = 0 := by
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
        by_cases hcd : c = d
        · subst hcd; unfold matAd frobInner; simp
        · simp [hcd]
      have h2 : ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          ((if a = c then (1 : ℝ) else 0) * T_g.cov x x) * ((if b = d then 1 else 0) * T_g.cov y y) *
            frobInner (matAd (T a) (T b)) (matAd (T c) (T d)) =
          commSqNorm a b * (T_g.cov x x * T_g.cov y y) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp only [ite_true, one_mul]; dsimp only [commSqNorm, frobNormSq]; ring
          · intro d _ hdb; simp [Ne.symm hdb]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        · intro c _ hca
          refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hca]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      have h3 : ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          ((if a = d then (1 : ℝ) else 0) * T_g.cov x y) * ((if b = c then 1 else 0) * T_g.cov y x) *
            frobInner (matAd (T a) (T b)) (matAd (T c) (T d)) =
          -(commSqNorm a b * T_g.cov x y ^ 2) := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp only [ite_true, one_mul, hsym]
            have hanti : frobInner (matAd (T a) (T b)) (matAd (T b) (T a)) = -commSqNorm a b := by
              have hm : matAd (T b) (T a) = -matAd (T a) (T b) := by unfold matAd; abel
              rw [hm]; dsimp only [commSqNorm, frobNormSq]; unfold frobInner
              rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
            rw [hanti]; ring
          · intro d _ hda; simp [Ne.symm hda]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        · intro c _ hcb
          refine Finset.sum_eq_zero fun d _ => by simp [Ne.symm hcb]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      rw [h1, h2, h3]; ring
    simp_rw [hterm_ab, ← Finset.sum_mul]
  have hLap : (∫ ω, (J2 (fun i => Z i ω) - P4 (fun i => Z i ω)) ∂P) =
      (1 / 24 : ℝ) * (∑ x : TorusSite n, (Eq_n x (x + stepX n) + Eq_n x (x + stepY n))) +
      (1 / 24 : ℝ) * (∑ x : TorusSite n, (Ec_n x (x + stepX n) + Ec_n x (x + stepY n))) -
      (M.cG / 24) * (∑ x : TorusSite n, Ed_n x) := by
    have hXOf_Z : ∀ (ω : Ω) (x : TorusSite n),
        XOf (fun i => Z i ω) x = ∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a := fun _ _ => rfl
    have hdiff_Z : ∀ (ω : Ω) (x y : TorusSite n),
        XOf (fun i => Z i ω) y - XOf (fun i => Z i ω) x =
          ∑ a : Fin M.dim, ((Z_site y a ω - Z_site x a ω : ℝ) : ℂ) • T a := by
      intro ω x y; rw [hXOf_Z, hXOf_Z, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
    have hJ2_Z : ∀ ω : Ω,
        J2 (fun i => Z i ω) = -(M.cG / 24) * ∑ x : TorusSite n, ∑ a : Fin M.dim, (Z_site x a ω) ^ 2 := by
      intro ω
      dsimp only [J2]
      congr 1
      have hterm : ∀ x : Free, frobNormSq (XOf (fun i => Z i ω) x.1) =
          ∑ a : Fin M.dim, (Z_site x.1 a ω) ^ 2 := by
        intro x; rw [hXOf_Z, frobInner_coord_sum T horth]
      simp_rw [hterm]
      rw [← Finset.sum_subtype (Finset.univ.filter (fun x : TorusSite n => x ≠ 0))
        (fun x => by simp) (fun x => ∑ a : Fin M.dim, (Z_site x a ω) ^ 2)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      simp [Z_site, hx]
    have hP4_Z : ∀ ω : Ω,
        -P4 (fun i => Z i ω) =
          (1 / 24 : ℝ) * ∑ x : TorusSite n,
            (((((∑ a : Fin M.dim, ((Z_site (x + stepX n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re +
              (((∑ a : Fin M.dim, ((Z_site (x + stepY n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re) +
             (frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
                (∑ b : Fin M.dim, (Z_site (x + stepX n) b ω : ℂ) • T b)) +
              frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
                (∑ b : Fin M.dim, (Z_site (x + stepY n) b ω : ℂ) • T b)))) := by
      intro ω
      dsimp only [P4]
      simp_rw [hdiff_Z, hXOf_Z]
      rw [neg_mul, neg_neg]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    have hint_diag : ∀ x : TorusSite n,
        Integrable (fun ω => ∑ a : Fin M.dim, (Z_site x a ω) ^ 2) P := fun x =>
      integrable_finsetSum _ fun a _ => by simpa [sq] using hZ_site_int2 x x a a
    have hint_quart : ∀ x y : TorusSite n,
        Integrable (fun ω =>
          (((∑ a : Fin M.dim, ((Z_site y a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re) P := by
      intro x y
      simp_rw [quartic_trace_expand T]
      exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
          (hd_int4_all x y a b c d).mul_const _
    have hint_comm : ∀ x y : TorusSite n,
        Integrable (fun ω =>
          frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
            (∑ b : Fin M.dim, (Z_site y b ω : ℂ) • T b))) P := by
      intro x y
      simp_rw [comm_normSq_expand T]
      exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
          (hZ_site_int4 x y x y a b c d).mul_const _
    have hint_J2 : Integrable (fun ω => J2 (fun i => Z i ω)) P := by
      simp_rw [hJ2_Z]
      exact (integrable_finsetSum _ fun x _ => hint_diag x).const_mul _
    have hint_negP4 : Integrable (fun ω => -P4 (fun i => Z i ω)) P := by
      simp_rw [hP4_Z]
      exact (integrable_finsetSum _ fun x _ =>
        ((hint_quart x (x + stepX n)).add (hint_quart x (x + stepY n))).add
          ((hint_comm x (x + stepX n)).add (hint_comm x (x + stepY n)))).const_mul _
    have hsub_add : (fun ω => J2 (fun i => Z i ω) - P4 (fun i => Z i ω)) =
        fun ω => J2 (fun i => Z i ω) + (-P4 (fun i => Z i ω)) := by
      funext ω; ring
    rw [hsub_add, integral_add hint_J2 hint_negP4]
    have hI_J2 : ∫ ω, J2 (fun i => Z i ω) ∂P = -(M.cG / 24) * ∑ x : TorusSite n, Ed_n x := by
      simp_rw [hJ2_Z]
      rw [integral_const_mul, integral_finsetSum _ fun x _ => hint_diag x]
    have hI_negP4 : ∫ ω, -P4 (fun i => Z i ω) ∂P =
        (1 / 24 : ℝ) * (∑ x : TorusSite n, (Eq_n x (x + stepX n) + Eq_n x (x + stepY n))) +
        (1 / 24 : ℝ) * (∑ x : TorusSite n, (Ec_n x (x + stepX n) + Ec_n x (x + stepY n))) := by
      simp_rw [hP4_Z]
      rw [integral_const_mul]
      have hsum_int :
          ∫ ω, ∑ x : TorusSite n,
            (((((∑ a : Fin M.dim, ((Z_site (x + stepX n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re +
              (((∑ a : Fin M.dim, ((Z_site (x + stepY n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re) +
             (frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
                (∑ b : Fin M.dim, (Z_site (x + stepX n) b ω : ℂ) • T b)) +
              frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
                (∑ b : Fin M.dim, (Z_site (x + stepY n) b ω : ℂ) • T b)))) ∂P =
          ∑ x : TorusSite n,
            ∫ ω, (((((∑ a : Fin M.dim, ((Z_site (x + stepX n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re +
              (((∑ a : Fin M.dim, ((Z_site (x + stepY n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re) +
             (frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
                (∑ b : Fin M.dim, (Z_site (x + stepX n) b ω : ℂ) • T b)) +
              frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
                (∑ b : Fin M.dim, (Z_site (x + stepY n) b ω : ℂ) • T b)))) ∂P :=
        integral_finsetSum Finset.univ fun x _ =>
          ((hint_quart x (x + stepX n)).add (hint_quart x (x + stepY n))).add
            ((hint_comm x (x + stepX n)).add (hint_comm x (x + stepY n)))
      rw [hsum_int]
      have hterm : ∀ x : TorusSite n,
          ∫ ω, (((((∑ a : Fin M.dim, ((Z_site (x + stepX n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re +
              (((∑ a : Fin M.dim, ((Z_site (x + stepY n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re) +
             (frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
                (∑ b : Fin M.dim, (Z_site (x + stepX n) b ω : ℂ) • T b)) +
              frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
                (∑ b : Fin M.dim, (Z_site (x + stepY n) b ω : ℂ) • T b)))) ∂P =
          (Eq_n x (x + stepX n) + Eq_n x (x + stepY n)) +
          (Ec_n x (x + stepX n) + Ec_n x (x + stepY n)) := by
        intro x
        have h12 : Integrable (fun ω =>
            (((∑ a : Fin M.dim, ((Z_site (x + stepX n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re +
            (((∑ a : Fin M.dim, ((Z_site (x + stepY n) a ω - Z_site x a ω : ℝ) : ℂ) • T a) ^ 4).trace).re) P :=
          (hint_quart x (x + stepX n)).add (hint_quart x (x + stepY n))
        have h34 : Integrable (fun ω =>
            frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
              (∑ b : Fin M.dim, (Z_site (x + stepX n) b ω : ℂ) • T b)) +
            frobNormSq (matAd (∑ a : Fin M.dim, (Z_site x a ω : ℂ) • T a)
              (∑ b : Fin M.dim, (Z_site (x + stepY n) b ω : ℂ) • T b))) P :=
          (hint_comm x (x + stepX n)).add (hint_comm x (x + stepY n))
        rw [integral_add h12 h34,
          integral_add (hint_quart x (x + stepX n)) (hint_quart x (x + stepY n)),
          integral_add (hint_comm x (x + stepX n)) (hint_comm x (x + stepY n))]
      simp_rw [hterm, Finset.sum_add_distrib, mul_add]
    rw [hI_J2, hI_negP4]; ring
  exact ⟨Eq_n, Ec_n, Ed_n, hLap, hEd, hEq, hEc⟩

/-! ### 5. Main Construction of `PinnedTorusSystem M` -/

/-- Exact fixed-`n` Laplace + Wick construction for a single torus size `n ≥ 4`. -/
private theorem pinnedTorus_fixed_n (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_lap : GeneralLaplaceWickGreenFacts)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (n : ℕ) [NeZero n] (hn : 4 ≤ n) (T_g : TorusGreenData n) :
    let quarticTraceExpect : ℝ :=
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
         (if a = c then 1 else 0) * (if b = d then 1 else 0) +
         (if a = d then 1 else 0) * (if b = c then 1 else 0)) *
          ((T a * T b * T c * T d).trace).re
    let commSqNorm : Fin M.dim → Fin M.dim → ℝ := fun a b => frobNormSq (matAd (T a) (T b))
    ∃ (c_g A_n : ℝ)
      (Eq_n Ec_n : TorusSite n → TorusSite n → ℝ) (Ed_n : TorusSite n → ℝ),
      (∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
        |β * (Real.log (pinnedTorusZ M n β) -
            (c_g - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - A_n| < ε) ∧
      A_n =
        (1 / 24 : ℝ) * (∑ x : TorusSite n, (Eq_n x (x + stepX n) + Eq_n x (x + stepY n))) +
        (1 / 24 : ℝ) * (∑ x : TorusSite n, (Ec_n x (x + stepX n) + Ec_n x (x + stepY n))) -
        (M.cG / 24) * (∑ x : TorusSite n, Ed_n x) ∧
      (∀ x : TorusSite n, Ed_n x = (M.dim : ℝ) * T_g.cov x x) ∧
      (∀ x y : TorusSite n,
        Eq_n x y = (T_g.cov x x + T_g.cov y y - 2 * T_g.cov x y) ^ 2 * quarticTraceExpect) ∧
      (∀ x y : TorusSite n,
        Ec_n x y = (∑ a : Fin M.dim, ∑ b : Fin M.dim, commSqNorm a b) *
          (T_g.cov x x * T_g.cov y y - T_g.cov x y ^ 2)) := by
  intro quarticTraceExpect commSqNorm
  -- Obtain 1-site local exponential Haar chart.
  rcases exists_local_exp_haar_chart M T hskew horth hexp hspan hclosed with
    ⟨r₀, hr₀_pos, W₀, hW₀_open, h1_W₀, ψ, expMap, c₀, hc₀_pos,
      hψ_meas, hψ_contOn, hexpMap_cont, hψ_one, hexpMap_zero, hexpMap_spec,
      hmaps_ψ, hmaps_exp, hleft_inv, hright_inv, hρ_pos, hmap_haar⟩
  let Free := {x : TorusSite n // x ≠ 0}
  have hcard_torus : Fintype.card (TorusSite n) = n ^ 2 := by
    simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
  have hcard_free : Fintype.card Free = n ^ 2 - 1 := by
    have h := Fintype.card_subtype_compl (p := fun x : TorusSite n => x = 0)
    simp [Free, hcard_torus]
  let k : ℕ := M.dim * (n ^ 2 - 1)
  have hk_pos : 1 ≤ k := by
    have hd : 1 ≤ M.dim := M.dim_pos
    have hn2 : 1 ≤ n ^ 2 - 1 := by
      have h16 : 16 ≤ n ^ 2 := by nlinarith
      omega
    exact Nat.mul_le_mul hd hn2
  have hk_cast : ((k : ℝ) / 2) = (M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2 := by
    dsimp only [k]
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  let eIdx : Free × Fin M.dim ≃ Fin k :=
    Fintype.equivFinOfCardEq (by simp [k, Fintype.card_prod, hcard_free]; ring)
  -- Setup space `X = Free → M.G`, action `S`, saddle `x₀ = 1`, open chart `(U₀, φ, φInv)`.
  let X := Free → M.G
  let μ : Measure X := M.productHaar Free
  let extendPin : X → TorusConfig M n := fun V x => if hx : x = 0 then 1 else V ⟨x, hx⟩
  let S : X → ℝ := fun V => (1 / 2 : ℝ) * torusSqChordEnergy M (extendPin V)
  have hS_cont : Continuous S := by
    refine continuous_const.mul ?_
    unfold torusSqChordEnergy torusEdgeChord PCMGroupRep.chordDist
    have hcont_ext : ∀ x : TorusSite n, Continuous (fun V : X => extendPin V x) := by
      intro x
      by_cases hx : x = 0
      · simp [extendPin, hx]; exact continuous_const
      · simp [extendPin, hx]; exact continuous_apply (⟨x, hx⟩ : Free)
    have hcont_frob : ∀ x s : TorusSite n,
        Continuous (fun V : X => frobNormSq (M.ρ (extendPin V x) - M.ρ (extendPin V (x + s)))) := by
      intro x s
      have heq : (fun V : X => frobNormSq (M.ρ (extendPin V x) - M.ρ (extendPin V (x + s)))) =
          fun V => ∑ i : Fin M.repDim, ∑ j : Fin M.repDim,
            ‖(M.ρ (extendPin V x) - M.ρ (extendPin V (x + s))) j i‖ ^ 2 := by
        funext V; unfold frobNormSq frobInner
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring
      rw [heq]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_norm.comp (((continuous_apply i).comp (continuous_apply j)).comp
          ((M.ρ_continuous.comp (hcont_ext x)).sub (M.ρ_continuous.comp (hcont_ext (x + s)))))).pow 2
    exact continuous_finsetSum _ fun x _ =>
      ((Real.continuous_sqrt.comp (hcont_frob x (stepX n))).pow 2).add
        ((Real.continuous_sqrt.comp (hcont_frob x (stepY n))).pow 2)
  let x₀ : X := fun _ => (1 : M.G)
  have hS_zero : S x₀ = 0 := by
    have hext1 : extendPin x₀ = fun _ => (1 : M.G) := by
      funext x; by_cases hx : x = 0 <;> simp [extendPin, x₀, hx]
    dsimp only [S]
    rw [hext1]
    unfold torusSqChordEnergy torusEdgeChord PCMGroupRep.chordDist frobNormSq frobInner
    simp
  have hS_pos : ∀ V : X, V ≠ x₀ → 0 < S V := by
    intro V hne
    have hnn : 0 ≤ torusSqChordEnergy M (extendPin V) := by
      unfold torusSqChordEnergy
      exact Finset.sum_nonneg fun x _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hne0 : torusSqChordEnergy M (extendPin V) ≠ 0 := by
      intro hz
      have hall := torus_aligned_saddle_unique M (extendPin V) (by simp [extendPin]) hz
      apply hne; funext ⟨x, hx⟩
      have h := hall x
      simp [extendPin, hx] at h
      exact h
    have hpos : 0 < torusSqChordEnergy M (extendPin V) := lt_of_le_of_ne hnn (Ne.symm hne0)
    dsimp only [S]; linarith
  -- Open neighborhood `U₀` and coordinate maps `φ`, `φInv`.
  let U₀ : Set X := Set.univ.pi (fun _ : Free => W₀)
  have hU₀_open : IsOpen U₀ := isOpen_set_pi Set.finite_univ (fun _ _ => hW₀_open)
  have hx₀_U₀ : x₀ ∈ U₀ := fun _ _ => h1_W₀
  let φ : X → (Fin k → ℝ) := fun V i => ψ (V (eIdx.symm i).1) (eIdx.symm i).2
  let φInv : (Fin k → ℝ) → X := fun y x => expMap (fun a => y (eIdx (x, a)))
  have hφ_meas : Measurable φ :=
    Measurable.of_eval fun i =>
      (measurable_pi_apply (eIdx.symm i).2).comp (hψ_meas.comp (measurable_pi_apply (eIdx.symm i).1))
  have hφ_contOn : ContinuousOn φ U₀ := by
    rw [continuousOn_pi]
    intro i
    refine (continuous_apply (eIdx.symm i).2).comp_continuousOn ?_
    exact hψ_contOn.comp (continuous_apply (eIdx.symm i).1).continuousOn
      (fun V hV => hV (eIdx.symm i).1 (Set.mem_univ _))
  have hφInv_contOn : ContinuousOn φInv (Metric.ball 0 r₀) := by
    refine Continuous.continuousOn ?_
    exact continuous_pi fun x => hexpMap_cont.comp (continuous_pi fun a => continuous_apply (eIdx (x, a)))
  have hφ_x₀ : φ x₀ = 0 := by
    funext i; dsimp only [φ, x₀]; rw [hψ_one]; rfl
  have hball_iff_k : ∀ y : Fin k → ℝ,
      y ∈ Metric.ball (0 : Fin k → ℝ) r₀ ↔ ∀ i : Fin k, |y i| < r₀ := by
    intro y
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₀_pos]
    simp only [Real.norm_eq_abs]
  have hball_iff_d : ∀ w : Fin M.dim → ℝ,
      w ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀ ↔ ∀ a : Fin M.dim, |w a| < r₀ := by
    intro w
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₀_pos]
    simp only [Real.norm_eq_abs]
  have hmaps_φ : Set.MapsTo φ U₀ (Metric.ball 0 r₀) := by
    intro V hV
    rw [hball_iff_k]
    intro i
    exact (hball_iff_d _).mp (hmaps_ψ (hV (eIdx.symm i).1 (Set.mem_univ _))) (eIdx.symm i).2
  have hmaps_φInv : Set.MapsTo φInv (Metric.ball 0 r₀) U₀ := by
    intro y hy x _
    refine hmaps_exp ((hball_iff_d _).mpr fun a => (hball_iff_k y).mp hy (eIdx (x, a)))
  have hφInv_φ : ∀ V ∈ U₀, φInv (φ V) = V := by
    intro V hV; funext x
    have harg : (fun a : Fin M.dim => φ V (eIdx (x, a))) = ψ (V x) := by
      funext a; simp [φ]
    dsimp only [φInv]; rw [harg]
    exact hleft_inv (V x) (hV x (Set.mem_univ _))
  have hφ_φInv : ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r₀, φ (φInv y) = y := by
    intro y hy; funext i
    dsimp only [φ, φInv]
    have hball_site : (fun a : Fin M.dim => y (eIdx ((eIdx.symm i).1, a))) ∈
        Metric.ball (0 : Fin M.dim → ℝ) r₀ :=
      (hball_iff_d _).mpr fun a => (hball_iff_k y).mp hy _
    rw [hright_inv _ hball_site]
    simp
  -- Density `J` and pushforward measure identity.
  let Xcoord : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun w => ∑ a : Fin M.dim, (w a : ℂ) • T a
  let ρ_site : (Fin M.dim → ℝ) → ℝ := fun w => max 0 ((dexpBasisMat T (Xcoord w) 1).det)
  let J : (Fin k → ℝ) → ℝ := fun y => ∏ x : Free, (c₀ * ρ_site (fun a => y (eIdx (x, a))))
  have hρ_site_meas : Measurable ρ_site := measurable_dexpBasisMat_site T
  have hJ_meas : Measurable J :=
    Finset.measurable_prod _ fun x _ =>
      measurable_const.mul (hρ_site_meas.comp (Measurable.of_eval fun a => measurable_pi_apply (eIdx (x, a))))
  have hJ_nonneg : ∀ y, 0 ≤ J y := fun y =>
    Finset.prod_nonneg fun x _ => mul_nonneg hc₀_pos.le (le_max_left _ _)
  have hJ_zero_eq : J 0 = c₀ ^ Fintype.card Free := by
    dsimp only [J, ρ_site]
    have hdet0 : (dexpBasisMat T (Xcoord 0) 1).det = 1 := by
      dsimp only [dexpBasisMat, dexpSeries]
      have h0 : Xcoord 0 = 0 := by dsimp only [Xcoord]; simp
      have hA0 : adBasisMat T (Xcoord 0) = (0 : Matrix (Fin M.dim) (Fin M.dim) ℝ) := by
        ext a b; dsimp only [adBasisMat]; rw [h0]; unfold matAd frobInner; simp
      have htsum0 : (letI := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
          ∑' m : ℕ, ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
            (0 : Matrix (Fin M.dim) (Fin M.dim) ℝ) ^ m) = 1 := by
        let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
        rw [tsum_eq_single 0]
        · simp
        · intro m hm; rw [zero_pow hm, smul_zero]
      rw [hA0]
      have hdet1 : (letI := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
          ∑' m : ℕ, ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) •
            (0 : Matrix (Fin M.dim) (Fin M.dim) ℝ) ^ m).det = 1 := by
        rw [htsum0, Matrix.det_one]
      exact hdet1
    have hterm : ∀ x : Free, c₀ * max 0 ((dexpBasisMat T (Xcoord (fun a => (0 : Fin k → ℝ) (eIdx (x, a)))) 1).det) = c₀ := by
      intro x
      change c₀ * max 0 ((dexpBasisMat T (Xcoord 0) 1).det) = c₀
      rw [hdet0, max_eq_right zero_le_one, mul_one]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ]
  have hJ_zero_pos : 0 < J 0 := by rw [hJ_zero_eq]; positivity
  -- Prove `Measure.map φ (μ.restrict U₀) = (volume.restrict (Metric.ball 0 r₀)).withDensity (ENNReal.ofReal ∘ J)`.
  have hmap_prod : Measure.map φ (μ.restrict U₀) =
      (volume.restrict (Metric.ball (0 : Fin k → ℝ) r₀)).withDensity
        (fun y => ENNReal.ofReal (J y)) := by
    let flat : (Free → Fin M.dim → ℝ) → (Fin k → ℝ) :=
      fun W i => W (eIdx.symm i).1 (eIdx.symm i).2
    let ψProd : X → (Free → Fin M.dim → ℝ) := fun V x => ψ (V x)
    have hflat_meas : Measurable flat :=
      Measurable.of_eval fun i =>
        (measurable_pi_apply (eIdx.symm i).2).comp (measurable_pi_apply (eIdx.symm i).1)
    have hψProd_meas : Measurable ψProd :=
      Measurable.of_eval fun x => hψ_meas.comp (measurable_pi_apply x)
    have hφ_comp : φ = flat ∘ ψProd := rfl
    rw [hφ_comp, ← Measure.map_map hflat_meas hψProd_meas]
    have hrest : μ.restrict U₀ = Measure.pi (fun _ : Free => M.haarProb.restrict W₀) := by
      dsimp only [μ, PCMGroupRep.productHaar, U₀]
      exact Measure.restrict_pi_pi (μ := fun _ : Free => M.haarProb) (fun _ : Free => W₀)
    rw [hrest]
    have : ∀ _ : Free, SigmaFinite ((M.haarProb.restrict W₀).map ψ) := fun _ => by
      have : IsFiniteMeasure ((M.haarProb.restrict W₀).map ψ) := Measure.isFiniteMeasure_map _ ψ
      infer_instance
    have hmap1 : Measure.map ψProd (Measure.pi (fun _ : Free => M.haarProb.restrict W₀)) =
        Measure.pi (fun _ : Free => Measure.map ψ (M.haarProb.restrict W₀)) :=
      Measure.pi_map_pi (fun _ : Free => hψ_meas.aemeasurable)
    rw [hmap1]
    simp_rw [hmap_haar]
    let g_site : (Fin M.dim → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (c₀ * ρ_site w)
    have hg_meas : Measurable g_site :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul hρ_site_meas)
    have : SigmaFinite ((volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₀)).withDensity g_site) := by
      rw [← hmap_haar]
      have : IsFiniteMeasure (Measure.map ψ (M.haarProb.restrict W₀)) :=
        Measure.isFiniteMeasure_map _ ψ
      infer_instance
    rw [pi_withDensity_eq (volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₀)) g_site hg_meas]
    have hrest_vol : Measure.pi (fun _ : Free => (volume : Measure (Fin M.dim → ℝ)).restrict (Metric.ball 0 r₀)) =
        (volume : Measure (Free → Fin M.dim → ℝ)).restrict (Set.univ.pi (fun _ : Free => Metric.ball 0 r₀)) :=
      (Measure.restrict_pi_pi (μ := fun _ : Free => (volume : Measure (Fin M.dim → ℝ)))
        (fun _ => Metric.ball 0 r₀)).symm
    rw [hrest_vol]
    have hball_pre : flat ⁻¹' Metric.ball (0 : Fin k → ℝ) r₀ =
        Set.univ.pi (fun _ : Free => Metric.ball (0 : Fin M.dim → ℝ) r₀) := by
      ext W
      simp only [Set.mem_preimage, Set.mem_univ_pi, hball_iff_k, hball_iff_d, flat]
      constructor
      · intro h x a; simpa using h (eIdx (x, a))
      · intro h i; exact h (eIdx.symm i).1 (eIdx.symm i).2
    have hJ_comp : ∀ W : Free → Fin M.dim → ℝ,
        (∏ x : Free, g_site (W x)) = ENNReal.ofReal (J (flat W)) := by
      intro W
      dsimp only [g_site, J, flat]
      rw [ENNReal.ofReal_prod_of_nonneg (fun x _ => mul_nonneg hc₀_pos.le (le_max_left _ _))]
      refine Finset.prod_congr rfl fun x _ => ?_
      have harg : (fun a : Fin M.dim => W (eIdx.symm (eIdx (x, a))).1 (eIdx.symm (eIdx (x, a))).2) = W x := by
        funext a; simp
      rw [harg]
    simp_rw [hJ_comp]
    ext E hE
    rw [Measure.map_apply hflat_meas hE, withDensity_apply _ (hflat_meas hE),
      withDensity_apply _ hE, Measure.restrict_restrict (hflat_meas hE),
      Measure.restrict_restrict hE, ← hball_pre, ← Set.preimage_inter]
    have hmp_flat : Measure.map flat (volume : Measure (Free → Fin M.dim → ℝ)) =
        (volume : Measure (Fin k → ℝ)) := map_flatten_volume eIdx
    rw [← lintegral_indicator (hflat_meas (hE.inter Metric.isOpen_ball.measurableSet)),
      ← lintegral_indicator (hE.inter Metric.isOpen_ball.measurableSet), ← hmp_flat,
      lintegral_map (f := (E ∩ Metric.ball 0 r₀).indicator (fun y => ENNReal.ofReal (J y)))
        ((ENNReal.continuous_ofReal.measurable.comp hJ_meas).indicator
          (hE.inter Metric.isOpen_ball.measurableSet)) hflat_meas]
    refine lintegral_congr fun W => ?_
    by_cases hW : flat W ∈ E ∩ Metric.ball 0 r₀
    · rw [Set.indicator_of_mem hW,
        Set.indicator_of_mem (show W ∈ flat ⁻¹' (E ∩ Metric.ball 0 r₀) from hW)]
    · rw [Set.indicator_of_notMem hW,
        Set.indicator_of_notMem (show W ∉ flat ⁻¹' (E ∩ Metric.ball 0 r₀) from hW)]
  -- Exterior action gap `δ > 0`.
  have hex_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ V : X, V ∉ U₀ → δ ≤ S V := by
    by_cases hne : U₀ᶜ.Nonempty
    · have hcomp : IsCompact U₀ᶜ := hU₀_open.isClosed_compl.isCompact
      obtain ⟨Vmin, hVmin_mem, hVmin_le⟩ := hcomp.exists_isMinOn hne hS_cont.continuousOn
      have hVmin_ne : Vmin ≠ x₀ := fun h => hVmin_mem (h ▸ hx₀_U₀)
      exact ⟨S Vmin, hS_pos Vmin hVmin_ne, fun V hV => hVmin_le hV⟩
    · refine ⟨1, zero_lt_one, fun V hV => (hne ⟨V, hV⟩).elim⟩
  rcases hex_gap with ⟨δ, hδ_pos, hδ_gap⟩
  -- Hessian `Q` and inverse covariance `Cov`.
  let lapMat : Free → Free → ℝ := fun x w =>
    (if w = x then (4 : ℝ) else 0) -
    (if w.1 = x.1 + stepX n then 1 else 0) -
    (if w.1 = x.1 - stepX n then 1 else 0) -
    (if w.1 = x.1 + stepY n then 1 else 0) -
    (if w.1 = x.1 - stepY n then 1 else 0)
  let Q : Matrix (Fin k) (Fin k) ℝ := fun i j =>
    if (eIdx.symm i).2 = (eIdx.symm j).2 then lapMat (eIdx.symm i).1 (eIdx.symm j).1 else 0
  let Cov : Matrix (Fin k) (Fin k) ℝ := fun i j =>
    if (eIdx.symm i).2 = (eIdx.symm j).2 then T_g.cov (eIdx.symm i).1.1 (eIdx.symm j).1.1 else 0
  have hlapMat_symm : ∀ x w : Free, lapMat x w = lapMat w x := by
    intro x w
    dsimp only [lapMat]
    have h0 : (w = x) ↔ (x = w) := eq_comm
    have h1 : (w.1 = x.1 + stepX n) ↔ (x.1 = w.1 - stepX n) := by
      constructor <;> intro h <;> rw [h] <;> abel
    have h2 : (w.1 = x.1 - stepX n) ↔ (x.1 = w.1 + stepX n) := by
      constructor <;> intro h <;> rw [h] <;> abel
    have h3 : (w.1 = x.1 + stepY n) ↔ (x.1 = w.1 - stepY n) := by
      constructor <;> intro h <;> rw [h] <;> abel
    have h4 : (w.1 = x.1 - stepY n) ↔ (x.1 = w.1 + stepY n) := by
      constructor <;> intro h <;> rw [h] <;> abel
    simp only [h0, h1, h2, h3, h4]; ring
  have hQ_herm : Q.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    dsimp only [Q]
    by_cases h : (eIdx.symm j).2 = (eIdx.symm i).2
    · rw [ite_eq_left_iff.mpr (fun hc => (hc h).elim),
        ite_eq_left_iff.mpr (fun hc => (hc h.symm).elim), hlapMat_symm]
    · rw [ite_eq_right_iff.mpr (fun hc => (h hc).elim),
        ite_eq_right_iff.mpr (fun hc => (h hc.symm).elim)]
  have hlapMat_apply : ∀ (f : TorusSite n → ℝ), f 0 = 0 → ∀ x : Free,
      ∑ w : Free, lapMat x w * f w.1 = discreteLaplacian f x.1 := by
    intro f hf0 x
    have hsingle : ∀ z : TorusSite n,
        ∑ w : Free, (if w.1 = z then (1 : ℝ) else 0) * f w.1 = f z := by
      intro z
      by_cases hz : z = 0
      · subst hz
        rw [hf0]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [ite_eq_right_iff.mpr (fun h => (w.2 h).elim), zero_mul]
      · rw [Finset.sum_eq_single ⟨z, hz⟩]
        · simp
        · intro w _ hne
          have h1 : w.1 ≠ z := fun h => hne (Subtype.ext h)
          rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hdiag : ∑ w : Free, (if w = x then (4 : ℝ) else 0) * f w.1 = 4 * f x.1 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hne; rw [ite_eq_right_iff.mpr (fun h => (hne h).elim), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    dsimp only [lapMat]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hdiag, hsingle (x.1 + stepX n), hsingle (x.1 - stepX n),
      hsingle (x.1 + stepY n), hsingle (x.1 - stepY n)]
    rfl
  let uOf : (Fin k → ℝ) → TorusSite n → Fin M.dim → ℝ :=
    fun y x a => if hx : x = 0 then 0 else y (eIdx (⟨x, hx⟩, a))
  let XOf : (Fin k → ℝ) → TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y x => Xcoord (uOf y x)
  have hQ_quad : ∀ y : Fin k → ℝ,
      dotProduct y (Q.mulVec y) =
        ∑ x : TorusSite n,
          (frobNormSq (XOf y (x + stepX n) - XOf y x) +
           frobNormSq (XOf y (x + stepY n) - XOf y x)) := by
    intro y
    have hdiff_frob : ∀ x s : TorusSite n,
        frobNormSq (XOf y (x + s) - XOf y x) =
          ∑ a : Fin M.dim, (uOf y (x + s) a - uOf y x a) ^ 2 := by
      intro x s
      have hsub : XOf y (x + s) - XOf y x =
          ∑ a : Fin M.dim, ((uOf y (x + s) a - uOf y x a : ℝ) : ℂ) • T a := by
        dsimp only [XOf, Xcoord]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
      rw [hsub]
      exact frobInner_coord_sum T horth (fun a => uOf y (x + s) a - uOf y x a)
    simp_rw [hdiff_frob, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have hper_a : ∀ a : Fin M.dim,
        ∑ x : TorusSite n, ((uOf y (x + stepX n) a - uOf y x a) ^ 2 +
          (uOf y (x + stepY n) a - uOf y x a) ^ 2) =
        ∑ x : Free, y (eIdx (x, a)) * ∑ w : Free, lapMat x w * y (eIdx (w, a)) := by
      intro a
      rw [torus_energy_eq_laplacian_quad (fun x => uOf y x a)]
      have h0 : uOf y 0 a = 0 := by simp [uOf]
      have hdrop : ∑ x : TorusSite n, uOf y x a * discreteLaplacian (fun w => uOf y w a) x =
          ∑ x : Free, uOf y x.1 a * discreteLaplacian (fun w => uOf y w a) x.1 := by
        symm
        rw [← Finset.sum_subtype (Finset.univ.filter (fun x : TorusSite n => x ≠ 0))
          (fun x => by simp) (fun x => uOf y x a * discreteLaplacian (fun w => uOf y w a) x)]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        rw [hx, h0, zero_mul]
      rw [hdrop]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hlapMat_apply (fun w => uOf y w a) h0 x]
      have hux : uOf y x.1 a = y (eIdx (x, a)) := by simp [uOf, x.2]
      rw [hux]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      have huw : uOf y w.1 a = y (eIdx (w, a)) := by simp [uOf, w.2]
      rw [huw]
    simp_rw [hper_a]
    rw [dotProduct]
    rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [Q]
    · intro b _ hba; simp [Q, Ne.symm hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hQ_pd : ∀ y : Fin k → ℝ, y ≠ 0 → 0 < dotProduct y (Q.mulVec y) := by
    intro y hy
    rw [hQ_quad y]
    have hdiff_frob : ∀ x s : TorusSite n,
        frobNormSq (XOf y (x + s) - XOf y x) =
          ∑ a : Fin M.dim, (uOf y (x + s) a - uOf y x a) ^ 2 := by
      intro x s
      have hsub : XOf y (x + s) - XOf y x =
          ∑ a : Fin M.dim, ((uOf y (x + s) a - uOf y x a : ℝ) : ℂ) • T a := by
        dsimp only [XOf, Xcoord]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
      rw [hsub]
      exact frobInner_coord_sum T horth (fun a => uOf y (x + s) a - uOf y x a)
    simp_rw [hdiff_frob, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have hnn : 0 ≤ ∑ a : Fin M.dim, ∑ x : TorusSite n,
        ((uOf y (x + stepX n) a - uOf y x a) ^ 2 + (uOf y (x + stepY n) a - uOf y x a) ^ 2) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    refine lt_of_le_of_ne hnn fun hz => hy ?_
    funext i
    let p := eIdx.symm i
    have hza := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun x _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hz.symm p.2
      (Finset.mem_univ p.2)
    have h0 := torus_laplacian_zero_imp_const (fun x => uOf y x p.2) (by simp [uOf]) hza p.1.1
    have hp : uOf y p.1.1 p.2 = y i := by
      simp [uOf, p.1.2, p]
    rwa [hp] at h0
  have hQ_Cov : Q * Cov = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
    by_cases hab : (eIdx.symm i).2 = (eIdx.symm j).2
    · have hinner : ∀ w : Free,
          ∑ c : Fin M.dim, Q i (eIdx (w, c)) * Cov (eIdx (w, c)) j =
            lapMat (eIdx.symm i).1 w * T_g.cov w.1 (eIdx.symm j).1.1 := by
        intro w
        rw [Finset.sum_eq_single (eIdx.symm i).2]
        · simp [Q, Cov, hab]
        · intro c _ hc; simp [Q, Ne.symm hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner]
      rw [hlapMat_apply (fun w => T_g.cov w (eIdx.symm j).1.1)
        (torusGreen_cov_zero_left T_g _) (eIdx.symm i).1,
        torusGreen_laplacian_cov T_g (eIdx.symm i).1.1 (eIdx.symm j).1.1 (eIdx.symm i).1.2]
      by_cases hij : i = j
      · subst hij; simp
      · have hxne : (eIdx.symm i).1.1 ≠ (eIdx.symm j).1.1 := by
          intro h1
          apply hij
          apply eIdx.symm.injective
          exact Prod.ext (Subtype.ext h1) hab
        simp [hxne, hij]
    · have hzero : ∀ w : Free, ∑ c : Fin M.dim, Q i (eIdx (w, c)) * Cov (eIdx (w, c)) j = 0 := by
        intro w
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : (eIdx.symm i).2 = c
        · have hne2 : c ≠ (eIdx.symm j).2 := by rw [← hc]; exact hab
          simp [Cov, hne2]
        · simp [Q, hc]
      simp_rw [hzero, Finset.sum_const_zero]
      have hij : i ≠ j := fun h => hab (by rw [h])
      simp [hij]
  -- Define `P4` and `J2` and verify continuity, homogeneity, and uniform-ball remainders.
  let P4 : (Fin k → ℝ) → ℝ := fun y =>
    -(1 / 24 : ℝ) * ∑ x : TorusSite n,
      ((frobNormSq (matAd (XOf y x) (XOf y (x + stepX n))) +
        (((XOf y (x + stepX n) - XOf y x) ^ 4).trace).re) +
       (frobNormSq (matAd (XOf y x) (XOf y (x + stepY n))) +
        (((XOf y (x + stepY n) - XOf y x) ^ 4).trace).re))
  let J2 : (Fin k → ℝ) → ℝ := fun y =>
    -(M.cG / 24) * ∑ x : Free, frobNormSq (XOf y x.1)
  have hP4_cont : Continuous P4 := by
    have hu_cont : ∀ (x : TorusSite n) (a : Fin M.dim), Continuous (fun y : Fin k → ℝ => uOf y x a) := by
      intro x a
      by_cases hx : x = 0
      · simp [uOf, hx]; exact continuous_const
      · simp [uOf, hx]; exact continuous_apply (eIdx (⟨x, hx⟩, a))
    have hbond_cont : ∀ x s : TorusSite n,
        Continuous (fun y : Fin k → ℝ =>
          frobNormSq (matAd (XOf y x) (XOf y (x + s))) +
            (((XOf y (x + s) - XOf y x) ^ 4).trace).re) := by
      intro x s
      have h1 : Continuous (fun y : Fin k → ℝ => frobNormSq (matAd (XOf y x) (XOf y (x + s)))) := by
        simp_rw [XOf, Xcoord, comm_normSq_expand T]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
            ((((hu_cont x a).mul (hu_cont (x + s) b)).mul (hu_cont x c)).mul
              (hu_cont (x + s) d)).mul continuous_const
      have h2 : Continuous (fun y : Fin k → ℝ => (((XOf y (x + s) - XOf y x) ^ 4).trace).re) := by
        have hsub : ∀ y, XOf y (x + s) - XOf y x =
            ∑ a : Fin M.dim, ((uOf y (x + s) a - uOf y x a : ℝ) : ℂ) • T a := by
          intro y; dsimp only [XOf, Xcoord]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
        simp_rw [hsub, quartic_trace_expand T]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
            (((((hu_cont (x + s) a).sub (hu_cont x a)).mul
              ((hu_cont (x + s) b).sub (hu_cont x b))).mul
              ((hu_cont (x + s) c).sub (hu_cont x c))).mul
              ((hu_cont (x + s) d).sub (hu_cont x d))).mul continuous_const
      exact h1.add h2
    exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
      (hbond_cont x (stepX n)).add (hbond_cont x (stepY n)))
  have hJ2_cont : Continuous J2 := by
    have heq : J2 = fun y => -(M.cG / 24) * ∑ x : Free, ∑ a : Fin M.dim, (y (eIdx (x, a))) ^ 2 := by
      funext y; dsimp only [J2, XOf, Xcoord]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [frobInner_coord_sum T horth]
      refine Finset.sum_congr rfl fun a _ => by simp [uOf, x.2]
    rw [heq]
    exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun a _ => (continuous_apply (eIdx (x, a))).pow 2)
  have hXOf_smul : ∀ (t : ℝ) (y : Fin k → ℝ) (x : TorusSite n),
      XOf (t • y) x = (t : ℂ) • XOf y x := by
    intro t y x
    dsimp only [XOf, Xcoord, uOf]
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
        ← Finset.smul_sum]
  have hP4_hom : ∀ (t : ℝ) (y : Fin k → ℝ), P4 (t • y) = t ^ 4 * P4 y := by
    intro t y
    have hbond : ∀ x s : TorusSite n,
        frobNormSq (matAd (XOf (t • y) x) (XOf (t • y) (x + s))) +
          (((XOf (t • y) (x + s) - XOf (t • y) x) ^ 4).trace).re =
        t ^ 4 * (frobNormSq (matAd (XOf y x) (XOf y (x + s))) +
          (((XOf y (x + s) - XOf y x) ^ 4).trace).re) := by
      intro x s
      rw [hXOf_smul, hXOf_smul]
      have h1 : matAd ((t : ℂ) • XOf y x) ((t : ℂ) • XOf y (x + s)) =
          ((t ^ 2 : ℝ) : ℂ) • matAd (XOf y x) (XOf y (x + s)) := by
        unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_smul, ← smul_sub, Complex.ofReal_pow, sq]
      have hf1 : frobNormSq (matAd ((t : ℂ) • XOf y x) ((t : ℂ) • XOf y (x + s))) =
          t ^ 4 * frobNormSq (matAd (XOf y x) (XOf y (x + s))) := by
        rw [h1]; unfold frobNormSq frobInner
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
          ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hf2 : ((((t : ℂ) • XOf y (x + s) - (t : ℂ) • XOf y x) ^ 4).trace).re =
          t ^ 4 * (((XOf y (x + s) - XOf y x) ^ 4).trace).re := by
        rw [← smul_sub, smul_pow, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hf1, hf2]; ring
    dsimp only [P4]
    simp_rw [hbond, ← mul_add, ← Finset.mul_sum]; ring
  have hJ2_hom : ∀ (t : ℝ) (y : Fin k → ℝ), J2 (t • y) = t ^ 2 * J2 y := by
    intro t y
    dsimp only [J2]
    have hterm : ∀ x : Free, frobNormSq (XOf (t • y) x.1) = t ^ 2 * frobNormSq (XOf y x.1) := by
      intro x
      rw [hXOf_smul]; unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp_rw [hterm, ← Finset.mul_sum]; ring
  -- Uniform-ball remainder for `S (φInv y)`.
  have hS_rem : ∃ CS ≥ 0, ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r₀,
      |S (φInv y) - ((1 / 2 : ℝ) * dotProduct y (Q.mulVec y) + P4 y)| ≤ CS * ‖y‖ ^ 5 := by
    let R : ℝ := Real.sqrt (M.dim : ℝ) * r₀
    have hR : 0 ≤ R := by positivity
    rcases exp_chord_fourth_order_uniform_ball (N := M.repDim) R hR with ⟨C0, hC0, hball⟩
    let CS : ℝ := (n : ℝ) ^ 2 * C0 * (2 * Real.sqrt (M.dim : ℝ)) ^ 6 * r₀
    refine ⟨CS, by positivity, fun y hy => ?_⟩
    have hy_norm : ‖y‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hX_skew : ∀ x : TorusSite n, (XOf y x)ᴴ = -XOf y x := by
      intro x; dsimp only [XOf, Xcoord]
      rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew a, smul_neg]
    have hX_frob_le : ∀ x : TorusSite n, frobNormSq (XOf y x) ≤ (M.dim : ℝ) * ‖y‖ ^ 2 := by
      intro x; dsimp only [XOf, Xcoord]
      rw [frobInner_coord_sum T horth]
      calc ∑ a : Fin M.dim, (uOf y x a) ^ 2
          ≤ ∑ _a : Fin M.dim, ‖y‖ ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            have habs : |uOf y x a| ≤ ‖y‖ := by
              dsimp only [uOf]
              by_cases hx : x = 0
              · simp [hx]
              · simp only [hx, ↓reduceDIte]
                exact norm_le_pi_norm y (eIdx (⟨x, hx⟩, a))
            have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rwa [sq_abs] at hsq
        _ = (M.dim : ℝ) * ‖y‖ ^ 2 := by simp
    have hX_R : ∀ x : TorusSite n, frobNormSq (XOf y x) ≤ R ^ 2 := fun x => by
      dsimp only [R]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact (hX_frob_le x).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg y) hy_norm.le 2) (Nat.cast_nonneg _))
    have hρ_ext : ∀ x : TorusSite n, M.ρ (extendPin (φInv y) x) = NormedSpace.exp (XOf y x) := by
      intro x
      by_cases hx : x = 0
      · subst hx
        have h0 : XOf y 0 = 0 := by dsimp only [XOf, Xcoord, uOf]; simp
        simp [extendPin, h0, NormedSpace.exp_zero]
      · simp only [extendPin, hx, ↓reduceDIte, φInv, hexpMap_spec]
        dsimp only [XOf, Xcoord, uOf]
        simp [hx]
    have hbond_err : ∀ x s : TorusSite n,
        |torusEdgeChord M (extendPin (φInv y)) x s ^ 2 -
          (frobNormSq (XOf y (x + s) - XOf y x) -
            (1 / 12 : ℝ) * (frobNormSq (matAd (XOf y x) (XOf y (x + s))) +
              (((XOf y (x + s) - XOf y x) ^ 4).trace).re))| ≤
          C0 * (2 * Real.sqrt (M.dim : ℝ)) ^ 6 * r₀ * ‖y‖ ^ 5 := by
      intro x s
      have hchord : torusEdgeChord M (extendPin (φInv y)) x s ^ 2 =
          frobNormSq (NormedSpace.exp (XOf y x) - NormedSpace.exp (XOf y (x + s))) := by
        unfold torusEdgeChord PCMGroupRep.chordDist
        rw [hρ_ext x, hρ_ext (x + s)]
        exact Real.sq_sqrt (by
          unfold frobNormSq frobInner; rw [Matrix.trace, Complex.re_sum]
          refine Finset.sum_nonneg fun i _ => ?_
          rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_nonneg fun j _ => ?_
          simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          nlinarith [sq_nonneg ((NormedSpace.exp (XOf y x) - NormedSpace.exp (XOf y (x + s))) j i).re,
            sq_nonneg ((NormedSpace.exp (XOf y x) - NormedSpace.exp (XOf y (x + s))) j i).im])
      rw [hchord]
      have hb := hball (XOf y x) (XOf y (x + s)) (hX_skew x) (hX_skew (x + s))
        (hX_R x) (hX_R (x + s))
      have hsq_le : ∀ z : TorusSite n, Real.sqrt (frobNormSq (XOf y z)) ≤ Real.sqrt (M.dim : ℝ) * ‖y‖ := by
        intro z
        calc Real.sqrt (frobNormSq (XOf y z))
            ≤ Real.sqrt ((M.dim : ℝ) * ‖y‖ ^ 2) := Real.sqrt_le_sqrt (hX_frob_le z)
          _ = Real.sqrt (M.dim : ℝ) * ‖y‖ := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg y)]
      have hsum_le : Real.sqrt (frobNormSq (XOf y x)) + Real.sqrt (frobNormSq (XOf y (x + s))) ≤
          (2 * Real.sqrt (M.dim : ℝ)) * ‖y‖ := by
        linarith [hsq_le x, hsq_le (x + s)]
      have hpow6 : (Real.sqrt (frobNormSq (XOf y x)) + Real.sqrt (frobNormSq (XOf y (x + s)))) ^ 6 ≤
          (2 * Real.sqrt (M.dim : ℝ)) ^ 6 * ‖y‖ ^ 6 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hsum_le 6
      have h6to5 : ‖y‖ ^ 6 ≤ r₀ * ‖y‖ ^ 5 := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_right hy_norm.le (pow_nonneg (norm_nonneg y) 5)
      calc _ ≤ C0 * (Real.sqrt (frobNormSq (XOf y x)) + Real.sqrt (frobNormSq (XOf y (x + s)))) ^ 6 := hb
        _ ≤ C0 * ((2 * Real.sqrt (M.dim : ℝ)) ^ 6 * ‖y‖ ^ 6) := mul_le_mul_of_nonneg_left hpow6 hC0
        _ ≤ C0 * ((2 * Real.sqrt (M.dim : ℝ)) ^ 6 * (r₀ * ‖y‖ ^ 5)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6to5 (by positivity)) hC0
        _ = C0 * (2 * Real.sqrt (M.dim : ℝ)) ^ 6 * r₀ * ‖y‖ ^ 5 := by ring
    have hdiff_rew : S (φInv y) - ((1 / 2 : ℝ) * dotProduct y (Q.mulVec y) + P4 y) =
        (1 / 2 : ℝ) * ∑ x : TorusSite n,
          ((torusEdgeChord M (extendPin (φInv y)) x (stepX n) ^ 2 -
            (frobNormSq (XOf y (x + stepX n) - XOf y x) -
              (1 / 12 : ℝ) * (frobNormSq (matAd (XOf y x) (XOf y (x + stepX n))) +
                (((XOf y (x + stepX n) - XOf y x) ^ 4).trace).re))) +
           (torusEdgeChord M (extendPin (φInv y)) x (stepY n) ^ 2 -
            (frobNormSq (XOf y (x + stepY n) - XOf y x) -
              (1 / 12 : ℝ) * (frobNormSq (matAd (XOf y x) (XOf y (x + stepY n))) +
                (((XOf y (x + stepY n) - XOf y x) ^ 4).trace).re)))) := by
      dsimp only [S, P4, torusSqChordEnergy]
      rw [hQ_quad y]
      rw [show -(1 / 24 : ℝ) = (1 / 2 : ℝ) * (-(1 / 12 : ℝ)) by ring, mul_assoc, ← mul_add,
        ← mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hdiff_rew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ x : TorusSite n, _|
        ≤ (1 / 2 : ℝ) * ∑ x : TorusSite n,
            (|torusEdgeChord M (extendPin (φInv y)) x (stepX n) ^ 2 - _| +
             |torusEdgeChord M (extendPin (φInv y)) x (stepY n) ^ 2 - _|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun x _ => abs_add_le _ _)
      _ ≤ (1 / 2 : ℝ) * ∑ _x : TorusSite n,
            (2 * (C0 * (2 * Real.sqrt (M.dim : ℝ)) ^ 6 * r₀ * ‖y‖ ^ 5)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
          linarith [hbond_err x (stepX n), hbond_err x (stepY n)]
      _ = CS * ‖y‖ ^ 5 := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_torus, nsmul_eq_mul, Nat.cast_pow]
          dsimp only [CS]; ring
  -- Uniform-ball remainder for `J y / J 0 - (1 + J2 y)`.
  have hJ_rem : ∃ CJ ≥ 0, ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r₀,
      |J y / J 0 - (1 + J2 y)| ≤ CJ * ‖y‖ ^ 4 := by
    let R : ℝ := Real.sqrt (M.dim : ℝ) * r₀
    have hR : 0 ≤ R := by positivity
    rcases haar_jacobian_fourth_order_uniform_ball M hM T hskew horth hexp hspan hclosed R hR with
      ⟨C1, hC1, hjac_ball⟩
    let Cq : ℝ := (M.cG / 24) * (M.dim : ℝ) * r₀ ^ 2
    let Ce : ℝ := C1 * (M.dim : ℝ) ^ 2 * r₀ ^ 4
    have hCq_nn : 0 ≤ Cq := by dsimp only [Cq]; have := M.cG_pos; positivity
    have hCe_nn : 0 ≤ Ce := by dsimp only [Ce]; positivity
    let Mbd : ℝ := 1 + Cq + Ce
    have hMbd : 1 ≤ Mbd := by dsimp only [Mbd]; linarith
    let N_f : ℕ := Fintype.card Free
    let CJ : ℝ := ((N_f : ℝ) * Mbd ^ N_f *
      (Ce + (N_f : ℝ) * Cq ^ 2 + (N_f : ℝ) * Cq * Ce)) / r₀ ^ 4
    have hCJ_nn : 0 ≤ CJ := by
      dsimp only [CJ]
      have hMbd_nn : 0 ≤ Mbd := by linarith
      positivity
    refine ⟨CJ, hCJ_nn, fun y hy => ?_⟩
    have hy_norm : ‖y‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hdiv_eq : J y / J 0 =
        ∏ x : Free, (dexpBasisMat T (XOf y x.1) 1).det := by
      rw [hJ_zero_eq]
      dsimp only [J]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        mul_div_cancel_left₀ _ (pow_ne_zero _ hc₀_pos.ne')]
      refine Finset.prod_congr rfl fun x _ => ?_
      have hball_x : (fun a : Fin M.dim => y (eIdx (x, a))) ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀ :=
        (hball_iff_d _).mpr fun a => (hball_iff_k y).mp hy _
      have hpos_x : 0 < (dexpBasisMat T (Xcoord (fun a => y (eIdx (x, a)))) 1).det :=
        hρ_pos _ hball_x
      have hX_eq : XOf y x.1 = Xcoord (fun a => y (eIdx (x, a))) := by
        dsimp only [XOf, Xcoord, uOf]; simp [x.2]
      dsimp only [ρ_site]
      rw [max_eq_right hpos_x.le, hX_eq]
    rw [hdiv_eq]
    let q : Free → ℝ := fun x => -(M.cG / 24) * frobNormSq (XOf y x.1)
    let e : Free → ℝ := fun x => (dexpBasisMat T (XOf y x.1) 1).det - (1 + q x)
    have hprod_eq : (∏ x : Free, (dexpBasisMat T (XOf y x.1) 1).det) =
        ∏ x : Free, (1 + q x + e x) := by
      refine Finset.prod_congr rfl fun x _ => by dsimp only [e]; ring
    have hsum_eq : J2 y = ∑ x : Free, q x := by
      dsimp only [J2, q]; rw [← Finset.mul_sum]
    rw [hprod_eq, hsum_eq]
    let t : ℝ := ‖y‖ / r₀
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg y) hr₀_pos.le
    have ht1 : t ≤ 1 := (div_le_one hr₀_pos).mpr hy_norm.le
    have hX_frob_le : ∀ x : Free, frobNormSq (XOf y x.1) ≤ (M.dim : ℝ) * ‖y‖ ^ 2 := by
      intro x; dsimp only [XOf, Xcoord]
      rw [frobInner_coord_sum T horth]
      calc ∑ a : Fin M.dim, (uOf y x.1 a) ^ 2
          ≤ ∑ _a : Fin M.dim, ‖y‖ ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            have habs : |uOf y x.1 a| ≤ ‖y‖ := by
              simp only [uOf, x.2, ↓reduceDIte]; exact norm_le_pi_norm y (eIdx (x, a))
            have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rwa [sq_abs] at hsq
        _ = (M.dim : ℝ) * ‖y‖ ^ 2 := by simp
    have hq_bd : ∀ x ∈ (Finset.univ : Finset Free), |q x| ≤ Cq * t ^ 2 := by
      intro x _
      dsimp only [q, Cq, t]
      have hfn : 0 ≤ frobNormSq (XOf y x.1) := by
        dsimp only [XOf, Xcoord]; rw [frobInner_coord_sum T horth]
        exact Finset.sum_nonneg fun a _ => sq_nonneg _
      rw [abs_mul, abs_neg, abs_of_pos (div_pos M.cG_pos (by norm_num : (0 : ℝ) < 24)),
        abs_of_nonneg hfn]
      have hrew : M.cG / 24 * (M.dim : ℝ) * r₀ ^ 2 * (‖y‖ / r₀) ^ 2 =
          M.cG / 24 * ((M.dim : ℝ) * ‖y‖ ^ 2) := by
        field_simp [hr₀_pos.ne']
      rw [hrew]
      have hcG24 : 0 ≤ M.cG / 24 := by linarith [M.cG_pos]
      exact mul_le_mul_of_nonneg_left (hX_frob_le x) hcG24
    have he_bd : ∀ x ∈ (Finset.univ : Finset Free), |e x| ≤ Ce * t ^ 4 := by
      intro x _
      have hX_mem : XOf y x.1 ∈ Submodule.span ℝ (Set.range T) :=
        Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      have hX_R : frobNormSq (XOf y x.1) ≤ R ^ 2 := by
        dsimp only [R]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact (hX_frob_le x).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg y) hy_norm.le 2) (Nat.cast_nonneg _))
      have hj := hjac_ball (XOf y x.1) hX_mem hX_R
      have heq_e : e x = (dexpBasisMat T (XOf y x.1) 1).det -
          (1 - (M.cG / 24) * frobNormSq (XOf y x.1)) := by dsimp only [e, q]; ring
      rw [heq_e]
      have hfn : 0 ≤ frobNormSq (XOf y x.1) := by
        dsimp only [XOf, Xcoord]; rw [frobInner_coord_sum T horth]
        exact Finset.sum_nonneg fun a _ => sq_nonneg _
      have hsq : frobNormSq (XOf y x.1) ^ 2 ≤ ((M.dim : ℝ) * ‖y‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ hfn (hX_frob_le x) 2
      have hrew : Ce * t ^ 4 = C1 * ((M.dim : ℝ) * ‖y‖ ^ 2) ^ 2 := by
        dsimp only [Ce, t]; field_simp [hr₀_pos.ne']
      rw [hrew]
      exact hj.trans (mul_le_mul_of_nonneg_left hsq hC1)
    have hM_bd : ∀ x ∈ (Finset.univ : Finset Free), |1 + q x + e x| ≤ Mbd := by
      intro x hx
      have h1 := hq_bd x hx
      have h2 := he_bd x hx
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have ht4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
      have htri : |1 + q x + e x| ≤ 1 + |q x| + |e x| := by
        have ha := abs_add_le (1 + q x) (e x)
        have hb := abs_add_le (1 : ℝ) (q x)
        rw [abs_one] at hb
        linarith
      dsimp only [Mbd]
      nlinarith [hCq_nn, hCe_nn]
    have hfin := finset_prod_perturbation_bound (Finset.univ : Finset Free) q e Mbd Cq Ce t
      hMbd hCq_nn hCe_nn ht0 ht1 hq_bd he_bd hM_bd
    have hrew_rhs : ((Finset.univ : Finset Free).card : ℝ) * Mbd ^ (Finset.univ : Finset Free).card *
        (Ce + ((Finset.univ : Finset Free).card : ℝ) * Cq ^ 2 +
          ((Finset.univ : Finset Free).card : ℝ) * Cq * Ce) * t ^ 4 = CJ * ‖y‖ ^ 4 := by
      simp only [Finset.card_univ]
      dsimp only [CJ, N_f, t]
      field_simp [hr₀_pos.ne']
    rwa [hrew_rhs] at hfin
  -- Invoke `G_lap.laplace_unique_min_first_correction`!
  rcases G_lap.laplace_unique_min_first_correction X μ k hk_pos S hS_cont x₀ hS_zero hS_pos
      U₀ hU₀_open hx₀_U₀ r₀ hr₀_pos φ φInv hφ_meas hφ_contOn hφInv_contOn hφ_x₀
      hmaps_φ hmaps_φInv hφInv_φ hφ_φInv J hJ_meas hJ_nonneg hJ_zero_pos hmap_prod
      δ hδ_pos hδ_gap Q Cov hQ_herm hQ_pd hQ_Cov P4 J2 hP4_cont hJ2_cont hP4_hom hJ2_hom
      hS_rem hJ_rem with
    ⟨Ω, hΩ_meas, P, hP_prob, Z, c_g, hZ_meas, hZ_int1, hZ_int2, hZ_int4,
      hZ_m1, hZ_m2, hZ_m4, hAsymp⟩
  -- Evaluate `A_n = ∫ (J2(Z) - P4(Z)) ∂P` via `pinnedTorus_wick_eval`!
  let A_n : ℝ := ∫ ω, (J2 (fun i => Z i ω) - P4 (fun i => Z i ω)) ∂P
  rcases pinnedTorus_wick_eval T horth n T_g k eIdx Ω P Z hZ_int2 hZ_int4 hZ_m2 hZ_m4 with
    ⟨Eq_n, Ec_n, Ed_n, hLap, hEd, hEq, hEc⟩
  -- Match `pinnedTorusZ M n β = ∫ V, Real.exp (-β * S V) ∂μ` in `hAsymp`.
  have hZ_eq : ∀ β : ℝ, pinnedTorusZ M n β = ∫ V : X, Real.exp (-β * S V) ∂μ := by
    intro β
    unfold pinnedTorusZ torusBoltzmannWeight
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only [S, extendPin]
    congr 1; ring
  have hAsymp' : ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (pinnedTorusZ M n β) -
          (c_g - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - A_n| < ε := by
    intro ε hε
    rcases hAsymp ε hε with ⟨β₀, hβ₀, hbound⟩
    refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
    rw [hZ_eq β, ← hk_cast]
    exact hbound β hβ
  exact ⟨c_g, A_n, Eq_n, Ec_n, Ed_n, hAsymp', hLap, hEd, hEq, hEc⟩

/-- Complete deduction with explicit three-pairing quartic trace identification:
for EVERY eligible simple non-Abelian compact Lie group model `M : PCMGroupRep`
(`IsSimpleNonAbelianModel M`), `GeneralLaplaceWickGreenFacts` produces a concrete
`PinnedTorusSystem M` together with the uniform logarithmic Green-function bound
`|(PT.T_green n hn).G 0 - Real.log n / (2π)| ≤ CG` AND the exact equality
`PT.quarticTraceExpect = threePairingQuarticTrace M T'` for EVERY orthonormal real basis `T'`
of the Lie algebra `𝔤 = {X | IsInLieAlg M X}`. -/
public theorem exists_pinnedTorusSystem_with_green_asymp_and_quartic (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (G_lap : GeneralLaplaceWickGreenFacts) :
    ∃ (PT : PinnedTorusSystem M) (CG : ℝ),
      0 ≤ CG ∧
      (∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
        |(PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG) ∧
      (∀ (T' : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ a, IsInLieAlg M (T' a)) →
        (∀ a b, frobInner (T' a) (T' b) = if a = b then 1 else 0) →
        PT.quarticTraceExpect = threePairingQuarticTrace M T') := by
  rcases hM.has_orthonormal_lie_basis with ⟨T, hskew, horth, hexp, hspan, hclosed, _, hcas⟩
  rcases G_lap.torus_green_existence_and_asymp with ⟨CG, hCG, hGreen⟩
  let T_green : ∀ (n : ℕ) [NeZero n], 4 ≤ n → TorusGreenData n :=
    fun n _ hn => Classical.choose (hGreen n hn)
  have hT_green_bd : ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
      |(T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG :=
    fun n _ hn => Classical.choose_spec (hGreen n hn)
  let pack : ∀ (n : ℕ) (hn : 4 ≤ n),
      Σ' (c_g A_n : ℝ) (Eq_n Ec_n : TorusSite n → TorusSite n → ℝ) (Ed_n : TorusSite n → ℝ),
        haveI : NeZero n := ⟨by omega⟩
        (∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
          |β * (Real.log (pinnedTorusZ M n β) -
              (c_g - ((M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2) * Real.log β)) - A_n| < ε) ∧
        A_n =
          (1 / 24 : ℝ) * (∑ x : TorusSite n, (Eq_n x (x + stepX n) + Eq_n x (x + stepY n))) +
          (1 / 24 : ℝ) * (∑ x : TorusSite n, (Ec_n x (x + stepX n) + Ec_n x (x + stepY n))) -
          (M.cG / 24) * (∑ x : TorusSite n, Ed_n x) ∧
        (∀ x : TorusSite n, Ed_n x = (M.dim : ℝ) * (T_green n hn).cov x x) ∧
        (∀ x y : TorusSite n,
          Eq_n x y = ((T_green n hn).cov x x + (T_green n hn).cov y y - 2 * (T_green n hn).cov x y) ^ 2 *
            (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
              ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
               (if a = c then 1 else 0) * (if b = d then 1 else 0) +
               (if a = d then 1 else 0) * (if b = c then 1 else 0)) *
                ((T a * T b * T c * T d).trace).re)) ∧
        (∀ x y : TorusSite n,
          Ec_n x y = (∑ a : Fin M.dim, ∑ b : Fin M.dim, frobNormSq (matAd (T a) (T b))) *
            ((T_green n hn).cov x x * (T_green n hn).cov y y - (T_green n hn).cov x y ^ 2)) := by
    intro n hn
    haveI : NeZero n := ⟨by omega⟩
    have h := pinnedTorus_fixed_n M hM G_lap T hskew horth hexp hspan hclosed n hn (T_green n hn)
    exact ⟨Classical.choose h,
      Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))),
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))),
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))))⟩
  let PT : PinnedTorusSystem M :=
    { c_gauss := fun n => if hn : 4 ≤ n then (pack n hn).1 else 0
      A_val := fun n => if hn : 4 ≤ n then (pack n hn).2.1 else 0
      A_is_inv_beta_coeff := fun n _ hn => by
        simp only [hn, ↓reduceDIte]
        convert (pack n hn).2.2.2.2.2.1
      quarticTraceExpect := threePairingQuarticTrace M T
      T_green := T_green
      commSqNorm := fun a b => frobNormSq (matAd (T a) (T b))
      commSqNorm_row_sum := hcas
      E_quartic := fun n _ hn => (pack n hn).2.2.1
      E_comm := fun n _ hn => (pack n hn).2.2.2.1
      E_diag := fun n _ hn => (pack n hn).2.2.2.2.1
      laplace_perturbation := fun n _ hn => by
        simp only [hn, ↓reduceDIte]
        convert (pack n hn).2.2.2.2.2.2.1
      wick_diag := fun n _ hn => by
        convert (pack n hn).2.2.2.2.2.2.2.1
      wick_quartic := fun n _ hn => by
        intro x y
        simpa [threePairingQuarticTrace] using (pack n hn).2.2.2.2.2.2.2.2.1 x y
      wick_comm := fun n _ hn => by
        convert (pack n hn).2.2.2.2.2.2.2.2.2 }
  refine ⟨PT, CG, hCG, hT_green_bd, fun T' hT'_lie horth' => ?_⟩
  -- Every `T' i` lies in `span ℝ (range T)` via `hspan`, so `O = ⟨T_a, T'_i⟩` is orthogonal
  have hT'_in : ∀ i, T' i ∈ Submodule.span ℝ (Set.range T) :=
    fun i => hspan (T' i) (hT'_lie i).1 (hT'_lie i).2
  let O : Matrix (Fin M.dim) (Fin M.dim) ℝ := Matrix.of fun a i => frobInner (T a) (T' i)
  have hspan_exp : ∀ X ∈ Submodule.span ℝ (Set.range T),
      X = ∑ a : Fin M.dim, (frobInner (T a) X : ℂ) • T a := by
    intro X hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩
      symm
      rw [Finset.sum_eq_single a]
      · simp [horth a a]
      · intro b _ hba; simp [horth b a, hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · symm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hz : frobInner (T a) 0 = 0 := by unfold frobInner; simp
      simp [hz]
    · intro x y _ _ ihx ihy
      conv_lhs => rw [ihx, ihy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hadd : frobInner (T a) (x + y) = frobInner (T a) x + frobInner (T a) y := by
        unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      rw [hadd, Complex.ofReal_add, add_smul]
    · intro r x _ ihx
      conv_lhs => rw [ihx]
      change (r : ℂ) • ∑ a : Fin M.dim, (frobInner (T a) x : ℂ) • T a =
        ∑ a : Fin M.dim, (frobInner (T a) ((r : ℂ) • x) : ℂ) • T a
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsm : frobInner (T a) ((r : ℂ) • x) = r * frobInner (T a) x := by
        unfold frobInner
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hsm, Complex.ofReal_mul, smul_smul]
  have hT'_exp : ∀ i, T' i = ∑ a : Fin M.dim, (O a i : ℂ) • T a :=
    fun i => hspan_exp (T' i) (hT'_in i)
  have hOtO : Oᵀ * O = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : frobInner (T' i) (T' j) = ∑ a : Fin M.dim, O a i * O a j := by
      conv_lhs => rw [hT'_exp i, hT'_exp j]
      unfold frobInner
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [Finset.sum_eq_single a]
      · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        have h1 : (((T a)ᴴ * T a).trace).re = 1 := by simpa [frobInner] using horth a a
        have h2 : (((T a)ᴴ * T a).trace).im = 0 := by
          have hskew_a := hskew a
          have hct : ((T a)ᴴ * T a)ᴴ = (T a)ᴴ * T a := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          have htr := Matrix.trace_conjTranspose ((T a)ᴴ * T a)
          rw [hct] at htr
          have him := congrArg Complex.im htr
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, h1, h2]
        ring
      · intro b _ hba
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        have h1 : (((T a)ᴴ * T b).trace).re = 0 := by
          have := horth a b; simp [frobInner, Ne.symm hba] at this; exact this
        have h2 : (((T a)ᴴ * T b).trace).im = 0 := by
          have h1' : (((T a)ᴴ * T b).trace).im = -(((T b)ᴴ * T a).trace).im := by
            have hct := Matrix.trace_conjTranspose ((T a)ᴴ * T b)
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
            have him := congrArg Complex.im hct
            simp only [Complex.star_def, Complex.conj_im] at him
            linarith
          have htr_comm : ((T a)ᴴ * T b).trace = ((T b)ᴴ * T a).trace := by
            rw [hskew a, hskew b, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
              Matrix.trace_neg, Matrix.trace_mul_comm]
          have him2 := congrArg Complex.im htr_comm
          linarith
        rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, h1, h2]
        ring
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simpa [Matrix.transpose_apply] using hinner.symm.trans (horth' i j)
  have hOOt : O * Oᵀ = 1 := by
    have hdet_mul : Oᵀ.det * O.det = 1 := by
      rw [← Matrix.det_mul, hOtO, Matrix.det_one]
    have hdet_ne : O.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet_mul
    have hO_inv : O * O⁻¹ = 1 := Matrix.mul_nonsing_inv O (isUnit_iff_ne_zero.mpr hdet_ne)
    have hOt_eq : Oᵀ = O⁻¹ := by
      calc Oᵀ = Oᵀ * 1 := (Matrix.mul_one _).symm
        _ = Oᵀ * (O * O⁻¹) := by rw [hO_inv]
        _ = (Oᵀ * O) * O⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * O⁻¹ := by rw [hOtO]
        _ = O⁻¹ := Matrix.one_mul _
    rw [hOt_eq, hO_inv]
  have hspan_eq : Submodule.span ℝ (Set.range T) = Submodule.span ℝ (Set.range T') := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hT'_in i))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    have hrec : T a = ∑ i : Fin M.dim, (O a i : ℂ) • T' i := by
      simp_rw [hT'_exp, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single a]
      · have hsum : (∑ i : Fin M.dim, (O a i : ℂ) * (O a i : ℂ)) = 1 := by
          have h1 := congrFun (congrFun hOOt a) a
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
          simp only [Matrix.transpose_apply] at h1
          exact_mod_cast h1
        rw [← Finset.sum_smul, hsum, one_smul]
      · intro b _ hba
        have hsum : (∑ i : Fin M.dim, (O a i : ℂ) * (O b i : ℂ)) = 0 := by
          have h1 := congrFun (congrFun hOOt a) b
          rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hba)] at h1
          simp only [Matrix.transpose_apply] at h1
          exact_mod_cast h1
        rw [← Finset.sum_smul, hsum, zero_smul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hrec]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (O a i) (Submodule.subset_span ⟨i, rfl⟩)
  exact (threePairingQuarticTrace_basis_invariant M T T' horth horth' hspan_eq).symm

/-- Complete deduction: for EVERY eligible simple non-Abelian compact Lie group model
`M : PCMGroupRep` (`IsSimpleNonAbelianModel M`), `GeneralLaplaceWickGreenFacts` produces a
concrete `PinnedTorusSystem M` together with the uniform logarithmic Green-function bound
`|(PT.T_green n hn).G 0 - Real.log n / (2π)| ≤ CG`. -/
public theorem exists_pinnedTorusSystem_with_green_asymp (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (G_lap : GeneralLaplaceWickGreenFacts) :
    ∃ (PT : PinnedTorusSystem M) (CG : ℝ),
      0 ≤ CG ∧
      ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
        |(PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG :=
  let ⟨PT, CG, hCG, hGreen, _⟩ := exists_pinnedTorusSystem_with_green_asymp_and_quartic M hM G_lap
  ⟨PT, CG, hCG, hGreen⟩

/-- Universal Lemma 4.1 quartic trace identification: for EVERY `PT : PinnedTorusSystem M` on an
eligible model `M` (under `GeneralLaplaceWickGreenFacts`) and EVERY orthonormal real basis `T'`
of `𝔤`, `PT.quarticTraceExpect = threePairingQuarticTrace M T'`. -/
public theorem pinnedTorusSystem_quarticTraceExpect_eq_threePairing (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (G_lap : GeneralLaplaceWickGreenFacts)
    (PT : PinnedTorusSystem M)
    (T' : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hT'_lie : ∀ a, IsInLieAlg M (T' a))
    (horth' : ∀ a b, frobInner (T' a) (T' b) = if a = b then 1 else 0) :
    PT.quarticTraceExpect = threePairingQuarticTrace M T' := by
  rcases exists_pinnedTorusSystem_with_green_asymp_and_quartic M hM G_lap with
    ⟨PT₀, _, _, _, hq₀⟩
  rw [(pinnedTorusSystem_quarticTraceExpect_unique M PT PT₀).1]
  exact hq₀ T' hT'_lie horth'

/-- Direct corollary: `Nonempty (PinnedTorusSystem M)` for every eligible simple
non-Abelian compact Lie group model `M`. -/
public theorem nonempty_pinnedTorusSystem (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (G_lap : GeneralLaplaceWickGreenFacts) :
    Nonempty (PinnedTorusSystem M) :=
  let ⟨PT, _, _, _⟩ := exists_pinnedTorusSystem_with_green_asymp M hM G_lap
  ⟨PT⟩

end PCMMassGap
