-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLowCumTerm30B
import Mathlib

/-!
# Section 3, the vacuum part: eight derivatives of the rest of order five

* `vacl_coef_zero`: a polynomial that is small of order `N` has no coefficients below `N`.
* `vacl_jets`: marked connected sums plus a correction that cancels their orders one to four, for every field. The sum
  has eight derivatives of size `κ^5`. Nothing is needed about derivatives of the correction.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Classical Filter

set_option linter.unusedSectionVars false

/-! ### 1. Coefficients -/

lemma vacl_eq_zero_of_le {x A δ : ℝ} (hδ : 0 < δ) (h : ∀ lam : ℝ, 0 < lam → lam ≤ δ → |x| ≤ A * lam) : x = 0 := by
  by_contra hx
  have hx0 : 0 < |x| := abs_pos.mpr hx
  have hA : 0 < |A| + 1 := by positivity
  have h1 := h (min δ (|x| / (2 * (|A| + 1)))) (lt_min hδ (by positivity)) (min_le_left _ _)
  have h2 : A * min δ (|x| / (2 * (|A| + 1))) ≤ (|A| + 1) * (|x| / (2 * (|A| + 1))) := by
    refine mul_le_mul (by linarith [le_abs_self A]) (min_le_right _ _) (lt_min hδ (by positivity)).le hA.le
  have h3 : (|A| + 1) * (|x| / (2 * (|A| + 1))) = |x| / 2 := by field_simp
  linarith

lemma vacl_coef_zero (N : ℕ) : ∀ (q : ℕ → ℝ) (C δ : ℝ), 0 < δ →
    (∀ lam : ℝ, 0 < lam → lam ≤ δ → |∑ k ∈ Finset.range N, lam ^ k * q k| ≤ C * lam ^ N) →
      ∀ k < N, q k = 0 := by
  induction N with
  | zero => intro q C δ _ _ k hk; omega
  | succ N ih =>
    intro q C δ hδ h
    have hsplit : ∀ lam : ℝ, ∑ k ∈ Finset.range (N + 1), lam ^ k * q k =
        lam * ∑ k ∈ Finset.range N, lam ^ k * q (k + 1) + q 0 := fun lam => by
      rw [Finset.sum_range_succ', pow_zero, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    have h0 : q 0 = 0 := by
      refine vacl_eq_zero_of_le (A := |C| + ∑ k ∈ Finset.range N, |q (k + 1)|) (δ := min δ 1) (lt_min hδ one_pos)
        fun lam hl hl' => ?_
      have hl1 : lam ≤ 1 := hl'.trans (min_le_right _ _)
      have h1 := h lam hl (hl'.trans (min_le_left _ _))
      rw [hsplit] at h1
      have h2 : |lam * ∑ k ∈ Finset.range N, lam ^ k * q (k + 1)| ≤ lam * ∑ k ∈ Finset.range N, |q (k + 1)| := by
        rw [abs_mul, abs_of_pos hl]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)) hl.le
        rw [abs_mul, abs_pow, abs_of_pos hl]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hl.le hl1)
      have h3 : C * lam ^ (N + 1) ≤ |C| * lam := by
        refine mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg _)
        calc lam ^ (N + 1) ≤ lam ^ 1 := pow_le_pow_of_le_one hl.le hl1 (by omega)
          _ = lam := pow_one lam
      have h4 : |q 0| ≤ |lam * ∑ k ∈ Finset.range N, lam ^ k * q (k + 1) + q 0| +
          |lam * ∑ k ∈ Finset.range N, lam ^ k * q (k + 1)| := by
        have h5 := abs_sub (lam * ∑ k ∈ Finset.range N, lam ^ k * q (k + 1) + q 0)
          (lam * ∑ k ∈ Finset.range N, lam ^ k * q (k + 1))
        rwa [add_sub_cancel_left] at h5
      linarith
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact h0
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ih (fun k => q (k + 1)) C δ hδ (fun lam hl hl' => ?_) j (by omega)
      have h1 := h lam hl hl'
      rw [hsplit, h0, add_zero, abs_mul, abs_of_pos hl, pow_succ] at h1
      refine le_of_mul_le_mul_left ?_ hl
      calc _ ≤ C * (lam ^ N * lam) := h1
        _ = _ := by ring

/-! ### 2. Taylor polynomials with a parameter -/

lemma vacl_tayl_cont {s : ℕ} {F : ℝ × (Fin s → ℝ) → ℝ} (hF : ContDiff ℝ ⊤ F) (k : ℕ) :
    Continuous fun q : ℝ × (Fin s → ℝ) => tayl k (fun x => F (q.1, x)) q.2 := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin s → ℝ) →L[ℝ] ℝ × (Fin s → ℝ), L = ContinuousLinearMap.inr ℝ ℝ (Fin s → ℝ) := ⟨_, rfl⟩
  have hLz : ∀ r x, ((r, 0) : ℝ × (Fin s → ℝ)) + L x = (r, x) := fun r x => by rw [hL]; simp
  have h1 : ∀ q : ℝ × (Fin s → ℝ), tayl k (fun x => F (q.1, x)) q.2 =
      ((k.factorial : ℝ))⁻¹ * (iteratedFDeriv ℝ k F (q.1, 0)) fun _ => L q.2 := fun q => by
    have h2 : (fun x => F (q.1, x)) = (fun p => F ((q.1, 0) + p)) ∘ L := by
      funext x; rw [Function.comp, hLz]
    have h3 : ContDiff ℝ ⊤ fun p => F ((q.1, 0) + p) := hF.comp (contDiff_const.add contDiff_id)
    have h4 := L.iteratedFDeriv_comp_right (h3.of_le (le_top : ((k : ℕ) : WithTop ℕ∞) ≤ ⊤)) 0 le_rfl
    have h5 := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := F) k ((q.1, 0) : ℝ × (Fin s → ℝ)) (L 0)
    unfold tayl
    rw [h2, h4, h5, hLz]; rfl
  rw [funext h1]
  have h6 : Continuous fun q : ℝ × (Fin s → ℝ) => iteratedFDeriv ℝ k F (q.1, 0) :=
    (hF.continuous_iteratedFDeriv (m := k) le_top).comp (continuous_fst.prodMk continuous_const)
  have h7 : Continuous fun q : ℝ × (Fin s → ℝ) => (fun _ : Fin k => L q.2) :=
    continuous_pi fun _ => L.continuous.comp continuous_snd
  exact continuous_const.mul (h6.eval h7)

section Jets

variable {ι S Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq S] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {supp : ι → Finset S}

/-- Bounded continuous functions of the coupling and of the variables are integrable. -/
lemma vacl_law_int {n s : ℕ} {G : ℝ × (Fin s → ℝ) → ℝ} (hG : Continuous G) {x : (ℝ × (Fin n → Ω)) → Fin s → ℝ}
    (hx : Measurable x) (hx1 : ∀ q, ‖x q‖ ≤ 1) : Integrable (fun q => G (vaclClamp q.1, x q)) (vaclLaw μ n) := by
  have hmap : Measurable fun q : ℝ × (Fin n → Ω) => ((vaclClamp q.1, x q) : ℝ × (Fin s → ℝ)) :=
    (vacl_clamp_meas.comp measurable_fst).prodMk hx
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × (Fin s → ℝ)) 1).exists_bound_of_continuousOn hG.continuousOn
  refine Integrable.of_bound (hG.measurable.comp hmap).aestronglyMeasurable C (Eventually.of_forall fun q => ?_)
  refine hC (vaclClamp q.1, x q) ?_
  rw [mem_closedBall_zero_iff]
  exact max_le (by rw [Real.norm_eq_abs]; exact vacl_clamp_abs _) (hx1 q)

/-- The values determine the derivatives on an open set. -/
lemma vacl_jet_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} (hD : IsOpen D) {f f' : E → ℝ}
    {K : ℝ} (h : JetLe D K f) (hf : ∀ y ∈ D, f' y = f y) : JetLe D K f' := by
  intro y hy
  have h1 : f' =ᶠ[𝓝 y] f := by filter_upwards [hD.mem_nhds hy] with z hz using hf z hz
  refine ⟨(h y hy).1.congr_of_eventuallyEq h1, fun k hk => ?_⟩
  rw [(h1.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (h y hy).2 k hk

/-- **The rest of order five.** `K` is the bound of the symbols. -/
theorem vacl_jets {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ s : ℕ, s ≤ 4 → ∀ (P : Fin s → Prop) (r : ℝ), |r| ≤ 1 →
      JetCap K (vaclSym P r)) {X : Type} [Fintype X] {d : ℕ} {D : Set (X → Fin d → ℝ)} (hD : IsOpen D)
    {w : (X → Fin d → ℝ) → ι → Ω → ℝ} (hm : ∀ y ∈ D, ∀ i, Measurable (w y i))
    (hb : ∀ y ∈ D, ∀ i, ∃ B : ℝ, ∀ ω, |w y i ω| ≤ B) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (p : ι → Prop)
    {𝒯 : Type*} (T : Finset 𝒯) (a : 𝒯 → ℝ) (num : 𝒯 → ℕ) (B : ∀ τ, Fin (num τ) → Finset ι)
    (hB : ∀ τ ∈ T, ∑ k, (B τ k).card ≤ 4)
    (hjet : ∀ τ ∈ T, ∀ k, ∀ i ∈ B τ k, ∀ ω, JetLe D κ fun y => w y i ω)
    (c : (X → Fin d → ℝ) → ℕ → ℝ) (hord : ∀ y ∈ D, ∃ C δ : ℝ, 0 < δ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ δ →
      |∑ τ ∈ T, a τ * vaclTerm μ (fun i ω => lam * w y i ω) p (B τ) + ∑ n ∈ Finset.range 4, lam ^ (n + 1) * c y n| ≤
        C * lam ^ 5) :
    JetLe D ((∑ τ ∈ T, |a τ|) * (362880 * K * κ ^ 5)) fun y =>
      ∑ τ ∈ T, a τ * vaclTerm μ (w y) p (B τ) + ∑ n ∈ Finset.range 4, c y n := by
  choose kk ii hmem hval using fun τ => vacl_term μ p (B τ) rfl
  -- the variables of a tuple
  let x : ∀ τ, (X → Fin d → ℝ) → ℝ × (Fin (num τ) → Ω) → Fin (∑ k, (B τ k).card) → ℝ :=
    fun τ y q l => w y (ii τ l) (q.2 (kk τ l))
  let P : ∀ τ, Fin (∑ k, (B τ k).card) → Prop := fun τ l => p (ii τ l)
  let F : ∀ τ, ℝ × (Fin (∑ k, (B τ k).card) → ℝ) → ℝ := fun τ q => vaclSym (P τ) q.1 q.2
  have hF : ∀ τ, ContDiff ℝ ⊤ (F τ) := fun τ => vacl_sym_contDiff (P τ)
  have hcap : ∀ τ ∈ T, ∀ r, JetCap K (vaclSym (P τ) (vaclClamp r)) := fun τ hτ r =>
    hK _ (hB τ hτ) (P τ) _ (vacl_clamp_abs r)
  have hxj : ∀ τ ∈ T, ∀ q l, JetLe D κ fun y => x τ y q l := fun τ hτ q l => hjet τ hτ (kk τ l) _ (hmem τ l) _
  have hxm : ∀ τ, ∀ y ∈ D, Measurable (x τ y) := fun τ y hy => measurable_pi_iff.mpr fun l =>
    (hm y hy _).comp ((measurable_pi_apply _).comp measurable_snd)
  have hx1 : ∀ τ ∈ T, ∀ y ∈ D, ∀ q, ‖x τ y q‖ ≤ 1 := fun τ hτ y hy q => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
    have h1 := (hxj τ hτ q l y hy).2 0 (Nat.zero_le 8)
    rw [norm_iteratedFDeriv_zero] at h1
    exact h1.trans hκ1
  -- the remainder as a function of the coupling and of the variables
  let Rm : ∀ τ, ℝ × (Fin (∑ k, (B τ k).card) → ℝ) → ℝ := fun τ q => taylR 5 (vaclSym (P τ) q.1) q.2
  have hRm : ∀ τ, Continuous (Rm τ) := fun τ => by
    refine (hF τ).continuous.sub (continuous_finsetSum _ fun k _ => ?_)
    exact vacl_tayl_cont (hF τ) k
  let t : ∀ _ : 𝒯, (X → Fin d → ℝ) → ℕ → ℝ := fun τ y k =>
    ∫ q, tayl k (vaclSym (P τ) (vaclClamp q.1)) (x τ y q) ∂(vaclLaw μ (num τ))
  let ρ : ∀ _ : 𝒯, (X → Fin d → ℝ) → ℝ → ℝ := fun τ y lam =>
    ∫ q, taylR 5 (vaclSym (P τ) (vaclClamp q.1)) (lam • x τ y q) ∂(vaclLaw μ (num τ))
  have hdec : ∀ τ ∈ T, ∀ y ∈ D, ∀ lam : ℝ, 0 < lam → lam ≤ 1 → vaclTerm μ (fun i ω => lam * w y i ω) p (B τ) =
      ∑ k ∈ Finset.range 5, lam ^ k * t τ y k + ρ τ y lam := by
    intro τ hτ y hy lam hl hl1
    have hlx : ∀ q, ‖lam • x τ y q‖ ≤ 1 := fun q => by
      rw [norm_smul, Real.norm_of_nonneg hl.le]
      exact (mul_le_of_le_one_right hl.le (hx1 τ hτ y hy q)).trans hl1
    rw [hval τ (fun i ω => lam * w y i ω) (fun i => (hm y hy i).const_mul lam) (fun i => by
      obtain ⟨b, hb⟩ := hb y hy i
      exact ⟨|lam| * b, fun ω => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg _)⟩)]
    have hi1 : ∀ k, Integrable (fun q => tayl k (vaclSym (P τ) (vaclClamp q.1)) (x τ y q)) (vaclLaw μ (num τ)) :=
      fun k => vacl_law_int (vacl_tayl_cont (hF τ) k) (hxm τ y hy) (hx1 τ hτ y hy)
    have hi2 : Integrable (fun q => taylR 5 (vaclSym (P τ) (vaclClamp q.1)) (lam • x τ y q)) (vaclLaw μ (num τ)) :=
      vacl_law_int (x := fun q => lam • x τ y q) (hRm τ) ((hxm τ y hy).const_smul lam) hlx
    have h1 : ∑ k ∈ Finset.range 5, lam ^ k * t τ y k =
        ∫ q, ∑ k ∈ Finset.range 5, lam ^ k * tayl k (vaclSym (P τ) (vaclClamp q.1)) (x τ y q) ∂(vaclLaw μ (num τ)) := by
      rw [integral_finsetSum _ fun k _ => (hi1 k).const_mul _]
      exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
    rw [h1, ← integral_add (integrable_finsetSum _ fun k _ => (hi1 k).const_mul _) hi2]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change vaclSym (P τ) (vaclClamp q.1) (lam • x τ y q) = _
    unfold taylR
    simp only [tayl_smul]
    ring
  have hρ : ∀ τ ∈ T, ∀ y ∈ D, ∀ lam : ℝ, 0 < lam → lam ≤ 1 → |ρ τ y lam| ≤ 9 * K * lam ^ 5 := by
    intro τ hτ y hy lam hl hl1
    have h1 := norm_integral_le_of_norm_le_const (μ := vaclLaw μ (num τ)) (C := 9 * K * lam ^ 5)
      (f := fun q => taylR 5 (vaclSym (P τ) (vaclClamp q.1)) (lam • x τ y q)) (Eventually.of_forall fun q => ?_)
    · rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
    · have h2 : ‖lam • x τ y q‖ ≤ lam := by
        rw [norm_smul, Real.norm_of_nonneg hl.le]
        exact mul_le_of_le_one_right hl.le (hx1 τ hτ y hy q)
      have h3 := taylR_deriv_gain (hcap τ hτ q.1) (N := 5) (by norm_num) 5 0 (by norm_num) (lam • x τ y q) (h2.trans hl1)
      rw [norm_iteratedFDeriv_zero] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 5) (by positivity))
  -- the orders below five cancel
  have hzero : ∀ y ∈ D, ∑ τ ∈ T, a τ * vaclTerm μ (w y) p (B τ) + ∑ n ∈ Finset.range 4, c y n =
      ∑ τ ∈ T, a τ * ρ τ y 1 := by
    intro y hy
    obtain ⟨C, δ, hδ, hC⟩ := hord y hy
    let q : ℕ → ℝ := fun k => ∑ τ ∈ T, a τ * t τ y k + if k = 0 then 0 else c y (k - 1)
    have hq : ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∑ τ ∈ T, a τ * vaclTerm μ (fun i ω => lam * w y i ω) p (B τ) +
        ∑ n ∈ Finset.range 4, lam ^ (n + 1) * c y n =
        ∑ k ∈ Finset.range 5, lam ^ k * q k + ∑ τ ∈ T, a τ * ρ τ y lam := by
      intro lam hl hl1
      have h1 : ∑ k ∈ Finset.range 5, lam ^ k * q k =
          ∑ τ ∈ T, a τ * ∑ k ∈ Finset.range 5, lam ^ k * t τ y k + ∑ n ∈ Finset.range 4, lam ^ (n + 1) * c y n := by
        simp only [q, mul_add, Finset.sum_add_distrib]
        congr 1
        · simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.sum_range_succ']
          simp
      rw [h1, Finset.sum_congr rfl fun τ hτ => by rw [hdec τ hτ y hy lam hl hl1, mul_add], Finset.sum_add_distrib]
      ring
    have hq0 := vacl_coef_zero 5 q (C + ∑ τ ∈ T, |a τ| * (9 * K)) (min δ 1) (lt_min hδ one_pos) fun lam hl hl' => by
      have h1 := hC lam hl (hl'.trans (min_le_left _ _))
      have hl1 := hl'.trans (min_le_right _ _)
      rw [hq lam hl hl1] at h1
      have h2 : |∑ τ ∈ T, a τ * ρ τ y lam| ≤ (∑ τ ∈ T, |a τ| * (9 * K)) * lam ^ 5 := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ hτ => ?_)
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hρ τ hτ y hy lam hl hl1) (abs_nonneg _)
      have h3 := abs_sub (∑ k ∈ Finset.range 5, lam ^ k * q k + ∑ τ ∈ T, a τ * ρ τ y lam) (∑ τ ∈ T, a τ * ρ τ y lam)
      rw [add_sub_cancel_right] at h3
      rw [add_mul]
      linarith
    have h1 := hq 1 one_pos le_rfl
    simp only [one_mul, one_pow] at h1
    rw [h1, Finset.sum_eq_zero fun k hk => hq0 k (Finset.mem_range.mp hk), zero_add]
  refine vacl_jet_congr hD ?_ hzero
  rw [Finset.sum_mul]
  refine JetLe.sum T fun τ hτ => JetLe.const_mul ?_ (a τ)
  refine vacl_integral_jet hD (f := fun q y => taylR 5 (vaclSym (P τ) (vaclClamp q.1)) ((1 : ℝ) • x τ y q))
    (fun y hy => ?_) fun q => ?_
  · simp only [one_smul]
    exact (vacl_law_int (μ := μ) (hRm τ) (hxm τ y hy) (hx1 τ hτ y hy)).aestronglyMeasurable
  · simp only [one_smul]
    intro y hy
    exact vacl_rem_jet (hcap τ hτ q.1) (x := fun y => x τ y q) hκ hκ1
      (contDiffAt_pi.mpr fun l => (hxj τ hτ q l y hy).1) fun k hk =>
        norm_iteratedFDeriv_pi_le (contDiffAt_pi.mpr fun l => (hxj τ hτ q l y hy).1) hk hκ.le fun l =>
          (hxj τ hτ q l y hy).2 k hk

/-! ### 3. The tuples of one union -/

/-- The tuples with union `Y`, their coefficients, and the sum of the absolute values of the coefficients. -/
theorem vacl_tuples_fin (supp : ι → Finset S) (𝒴 : Finset (Finset S)) :
    ∃ T : Finset ((_ : Finset S) × (_ : ℕ) × (n : ℕ) × (_ : Fin n → Finset S × ℕ) × (Fin n → Finset ι)),
      (∀ τ ∈ T, ∑ k, (τ.2.2.2.2 k).card ≤ 4 ∧ τ.1 ∈ 𝒴 ∧ ∀ k, ∀ i ∈ τ.2.2.2.2 k, supp i ⊆ τ.1) ∧
      ∑ τ ∈ T, |logCoef τ.2.2.1 (meetRel fun i => (τ.2.2.2.1 i).1)| =
        ∑ Y ∈ 𝒴, ∑ s ∈ Finset.range 5, clusG 1 absCoef (famMaj supp 1) Y s ∧
      ∀ w : ι → Ω → ℝ, (∀ i, Measurable (w i)) → (∀ i, ∃ B : ℝ, ∀ ω, |w i ω| ≤ B) → ∀ p : ι → Prop,
        ∑ Y ∈ 𝒴, markLow supp μ w p Y =
          ∑ τ ∈ T, logCoef τ.2.2.1 (meetRel fun i => (τ.2.2.2.1 i).1) * vaclTerm μ w p τ.2.2.2.2 := by
  refine ⟨𝒴.sigma fun Y => (Finset.range 5).sigma fun s => (Finset.Icc 1 s).sigma fun n => (clusIdx Y s n).sigma fun γ =>
    vaclTuples supp γ, ?_, ?_, ?_⟩
  · rintro ⟨Y, s, n, γ, B⟩ hτ
    simp only [Finset.mem_sigma] at hτ
    obtain ⟨hY, hs, -, hγ, hB⟩ := hτ
    have h1 : ∀ k, B k ∈ famsOf supp (γ k).2 (γ k).1 := fun k => Fintype.mem_piFinset.mp hB k
    refine ⟨?_, hY, fun k i hi => ?_⟩
    · dsimp only
      rw [Finset.sum_congr rfl fun k _ => (mem_famsOf.mp (h1 k)).1, (mem_clusIdx.mp hγ).2]
      have := Finset.mem_range.mp hs; omega
    · exact ((Finset.subset_biUnion_of_mem supp hi).trans (mem_famsOf.mp (h1 k)).2.2.2.le).trans (clusIdx_sub hγ k).1
  · simp only [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun s _ => ?_
    unfold clusG
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold vaclTuples absCoef famMaj
    rw [Fintype.card_piFinset]
    simp
  · intro w hm hb p
    simp only [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun Y _ => vacl_mark_repr hm hb p Y

end Jets

end PCMMassGap
