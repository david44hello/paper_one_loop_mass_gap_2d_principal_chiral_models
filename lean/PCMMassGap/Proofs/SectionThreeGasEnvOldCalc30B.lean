-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeC8Curve30B
import Mathlib

/-!
# Section 3, the gas of one step: calculus of derivatives at one point

`EnvoD f x₀ K D`: the function `f` is eight times differentiable at `x₀`, and its derivatives of order `j ≤ 8` are at
most `K * D ^ j` there. Rules for sums, products, compositions and for `exp(-f) - 1`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators ContDiff Topology
open Classical Filter

/-- Derivatives through order eight at `x₀`: those of order `j` are at most `K * D ^ j`. -/
def EnvoD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x₀ : E) (K D : ℝ) : Prop :=
  ContDiffAt ℝ 8 f x₀ ∧ ∀ j : ℕ, j ≤ 8 → ‖iteratedFDeriv ℝ j f x₀‖ ≤ K * D ^ j

section Calc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x₀ : E} {K K' D D' : ℝ}

lemma EnvoD.nonneg (h : EnvoD f x₀ K D) : 0 ≤ K := by
  have := (norm_nonneg _).trans (h.2 0 (Nat.zero_le _))
  simpa using this

lemma EnvoD.abs_le (h : EnvoD f x₀ K D) : |f x₀| ≤ K := by
  have := h.2 0 (Nat.zero_le _)
  simpa [norm_iteratedFDeriv_zero] using this

lemma EnvoD.mono (h : EnvoD f x₀ K D) (hD : 0 ≤ D) (hK' : K ≤ K') (hD' : D ≤ D') : EnvoD f x₀ K' D' :=
  ⟨h.1, fun j hj => (h.2 j hj).trans (mul_le_mul hK' (pow_le_pow_left₀ hD hD' j) (pow_nonneg hD j)
    (h.nonneg.trans hK'))⟩

lemma EnvoD.congr (h : EnvoD f x₀ K D) (hg : g =ᶠ[𝓝 x₀] f) : EnvoD g x₀ K D :=
  ⟨h.1.congr_of_eventuallyEq hg, fun j hj => by
    rw [(hg.iteratedFDeriv ℝ j).eq_of_nhds]; exact h.2 j hj⟩

lemma envo_D_const (c : ℝ) (hK : |c| ≤ K) (hD : 0 ≤ D) : EnvoD (fun _ : E => c) x₀ K D := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  have hK0 := (abs_nonneg c).trans hK
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]; exact hK
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- A function that vanishes near the point. -/
lemma envo_D_zero (h : f =ᶠ[𝓝 x₀] fun _ => 0) (hK : 0 ≤ K) (hD : 0 ≤ D) : EnvoD f x₀ K D :=
  (envo_D_const (E := E) (x₀ := x₀) 0 (by simpa using hK) hD).congr h

lemma EnvoD.add (hf : EnvoD f x₀ K D) (hg : EnvoD g x₀ K' D) : EnvoD (fun x => f x + g x) x₀ (K + K') D := by
  refine ⟨hf.1.add hg.1, fun j hj => ?_⟩
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (hf.1.of_le hj') (hg.1.of_le hj')
  change ‖iteratedFDeriv ℝ j (f + g) x₀‖ ≤ _
  rw [h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj) (hg.2 j hj))

lemma envo_D_sum {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} {k : ι → ℝ} (hD : 0 ≤ D)
    (h : ∀ i ∈ s, EnvoD (F i) x₀ (k i) D) : EnvoD (fun x => ∑ i ∈ s, F i x) x₀ (∑ i ∈ s, k i) D := by
  induction s using Finset.induction_on with
  | empty => simpa using envo_D_const (E := E) (x₀ := x₀) (K := 0) (D := D) 0 (by simp) hD
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma EnvoD.const_mul (hf : EnvoD f x₀ K D) (c : ℝ) : EnvoD (fun x => c * f x) x₀ (|c| * K) D := by
  refine ⟨contDiffAt_const.mul hf.1, fun j hj => ?_⟩
  have h := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := j) (a := c) (x := x₀)
    (hf.1.of_le (by exact_mod_cast hj))
  change ‖iteratedFDeriv ℝ j (c • f) x₀‖ ≤ _
  rw [h, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 j hj) (abs_nonneg c)

/-- Leibniz rule. -/
lemma EnvoD.mul (hf : EnvoD f x₀ K D) (hg : EnvoD g x₀ K' D') (hD : 0 ≤ D) (_hD' : 0 ≤ D') :
    EnvoD (fun x => f x * g x) x₀ (K * K') (D + D') := by
  refine ⟨hf.1.mul hg.1, fun j hj => ?_⟩
  obtain ⟨U, hUo, hU0, hU⟩ := exists_isOpen_contDiffOn hf.1
  obtain ⟨W, hWo, hW0, hW⟩ := exists_isOpen_contDiffOn hg.1
  have ho := hUo.inter hWo
  have h0 : x₀ ∈ U ∩ W := ⟨hU0, hW0⟩
  have h := norm_iteratedFDerivWithin_mul_le (n := j) (N := 8) (hU.mono Set.inter_subset_left)
    (hW.mono Set.inter_subset_right) ho.uniqueDiffOn h0 (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j ho h0] at h
  refine h.trans ?_
  have hK := hf.nonneg
  have hK' := hg.nonneg
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (K * D ^ i) * (K' * D' ^ (j - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := by rw [Finset.mem_range] at hi; omega
        rw [iteratedFDerivWithin_of_isOpen i ho h0, iteratedFDerivWithin_of_isOpen (j - i) ho h0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 i (hi'.trans hj)) (Nat.cast_nonneg _))
          (hg.2 (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)
    _ = K * K' * (D + D') ^ j := by
        rw [add_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- Product of functions of size one. -/
lemma envo_D_prod {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} (hD : 0 ≤ D)
    (h : ∀ i ∈ s, EnvoD (F i) x₀ 1 D) : EnvoD (fun x => ∏ i ∈ s, F i x) x₀ 1 (s.card * D) := by
  induction s using Finset.induction_on with
  | empty => simpa using envo_D_const (E := E) (x₀ := x₀) (K := 1) (D := 0) 1 (by simp) le_rfl
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hD
      (by positivity)
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine h1.mono (by positivity) (by simp) (le_of_eq ?_)
    push_cast; ring

/-- A function of size one with a large constant for its derivatives. -/
lemma EnvoD.to_one (h : EnvoD f x₀ K D) (h0 : |f x₀| ≤ 1) (hK : 1 ≤ K) (hD : 0 ≤ D) : EnvoD f x₀ 1 (K * D) := by
  refine ⟨h.1, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]; exact h0
  · rw [one_mul, mul_pow]
    exact (h.2 j hj).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hK hj0.ne') (pow_nonneg hD j))

/-- Composition with a smooth function of one real variable. Only the derivatives of positive order of the inner
function matter. -/
lemma envo_D_comp {φ : ℝ → ℝ} {C : ℝ} (hφ : ContDiffAt ℝ 8 φ (f x₀)) (hC : ∀ j ≤ 8, ‖iteratedFDeriv ℝ j φ (f x₀)‖ ≤ C)
    (hf : ContDiffAt ℝ 8 f x₀) (hD : 0 ≤ D) (hfD : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j f x₀‖ ≤ D ^ j) :
    EnvoD (fun x => φ (f x)) x₀ ((8 : ℕ).factorial * C) D := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  refine ⟨hφ.comp x₀ hf, fun j hj => ?_⟩
  have h := norm_iteratedFDeriv_comp_le_at hφ hf hj (C := C) (D := D) (fun i hi => hC i (hi.trans hj))
    fun i h1 hi => hfD i h1 (hi.trans hj)
  refine h.trans ?_
  have h8 : (j.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hj
  gcongr

/-- The same with a bound `K * D ^ j` of the inner function. -/
lemma envo_D_comp' {φ : ℝ → ℝ} {C : ℝ} (hφ : ContDiffAt ℝ 8 φ (f x₀)) (hC : ∀ j ≤ 8, ‖iteratedFDeriv ℝ j φ (f x₀)‖ ≤ C)
    (hf : EnvoD f x₀ K D) (hD : 0 ≤ D) :
    EnvoD (fun x => φ (f x)) x₀ ((8 : ℕ).factorial * C) ((1 + K) * D) := by
  have hK := hf.nonneg
  refine envo_D_comp hφ hC hf.1 (by positivity) fun j hj1 hj => (hf.2 j hj).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD j)
  exact (by linarith : K ≤ 1 + K).trans (le_self_pow₀ (by linarith) (by omega))

/-- Constant of `envo_D_exp`. -/
noncomputable def envoE : ℝ := (8 : ℕ).factorial * Real.exp 1

lemma envo_one_le_E : 1 ≤ envoE := by
  unfold envoE
  have h1 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  nlinarith

/-- Derivatives of `w ↦ exp(-(a w)) - 1` for `|w| ≤ 1`. -/
lemma envo_exp_aux {a w : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hw : |w| ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun w : ℝ => Real.exp (-(a * w)) - 1) w‖ ≤ Real.exp 1 * a := by
  have hE : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have haw : |a * w| ≤ a := by rw [abs_mul, abs_of_pos ha]; exact mul_le_of_le_one_right ha.le hw
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h1 : |-(a * w)| ≤ 1 := by rw [abs_neg]; exact haw.trans ha1
    refine (Real.abs_exp_sub_one_le h1).trans ?_
    rw [abs_neg]
    nlinarith [abs_nonneg (a * w)]
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have h2 : iteratedDeriv j (fun w : ℝ => Real.exp (-(a * w)) - 1) w = (-a) ^ j * Real.exp (-(a * w)) := by
      have h3 : (fun w : ℝ => Real.exp (-(a * w)) - 1) = fun w : ℝ => Real.exp (-a * w) - 1 := by
        funext w; rw [neg_mul]
      rw [h3, iteratedDeriv_fun_sub (by fun_prop) contDiffAt_const, iteratedDeriv_const, iteratedDeriv_exp_const_mul]
      simp [hj.ne']
    rw [h2, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos ha, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (by positivity) (Real.exp_pos _).le
    · have := (abs_le.mp haw).1; linarith
    · calc a ^ j ≤ a ^ 1 := pow_le_pow_of_le_one ha.le ha1 hj
        _ = a := pow_one a

/-- **`exp(-f) - 1` is linear in the size of `f`**, if this size is at most one. -/
lemma envo_D_exp (hf : EnvoD f x₀ K D) (hK : K ≤ 1) (hD : 0 ≤ D) :
    EnvoD (fun x => Real.exp (-f x) - 1) x₀ (envoE * K) D := by
  have key : ∀ a : ℝ, 0 < a → a ≤ 1 → K ≤ a → EnvoD (fun x => Real.exp (-f x) - 1) x₀ (envoE * a) D := by
    intro a ha ha1 hKa
    have h1 := (hf.const_mul a⁻¹).mono hD (K' := 1) (by
      rw [abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, mul_one]; exact hKa) le_rfl
    have hw : |a⁻¹ * f x₀| ≤ 1 := h1.abs_le
    have h2 := envo_D_comp (φ := fun w : ℝ => Real.exp (-(a * w)) - 1) (f := fun x => a⁻¹ * f x) (x₀ := x₀)
      (C := Real.exp 1 * a) (by fun_prop) (fun j _ => envo_exp_aux ha ha1 hw j) h1.1 hD
      fun j _ hj => by simpa using h1.2 j hj
    have h3 : (fun x => Real.exp (-(a * (a⁻¹ * f x))) - 1) = fun x => Real.exp (-f x) - 1 := by
      funext x; rw [mul_inv_cancel_left₀ ha.ne']
    rw [← h3]
    refine h2.mono hD (le_of_eq ?_) le_rfl
    unfold envoE; ring
  rcases hf.nonneg.eq_or_lt with h0 | h0
  · refine ⟨(key 1 one_pos le_rfl (by rw [← h0]; exact zero_le_one)).1, fun j hj => ?_⟩
    have hE : 0 ≤ envoE * D ^ j := mul_nonneg (zero_le_one.trans envo_one_le_E) (pow_nonneg hD j)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set a := min 1 (δ / (envoE * D ^ j + 1)) with ha
    have hapos : 0 < a := lt_min one_pos (by positivity)
    have h1 := (key a hapos (min_le_left _ _) (by rw [← h0]; exact hapos.le)).2 j hj
    refine h1.trans ?_
    rw [← h0]
    have h2 : a * (envoE * D ^ j + 1) ≤ δ := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  · exact key K h0 hK le_rfl

end Calc

/-- From a bound of all derivatives to the mixed derivative of the envelopes. -/
lemma envo_finish {r : ℕ} {f : (Fin r → ℝ) → ℝ} {target : ℝ} (h1 : ∃ K D, EnvoD f 0 K D)
    (h2 : r ≤ 8 → ∃ K D, EnvoD f 0 K D ∧ K * D ^ r ≤ target) :
    ContDiffAt ℝ 8 f 0 ∧ (r ≤ 8 → |iteratedFDeriv ℝ r f 0 (fun i => Pi.single i 1)| ≤ target) := by
  obtain ⟨K, D, h⟩ := h1
  refine ⟨h.1, fun hr => ?_⟩
  obtain ⟨K, D, h, hle⟩ := h2 hr
  have hop := (iteratedFDeriv ℝ r f 0).le_opNorm (fun i => Pi.single i 1)
  have hone : ∏ i : Fin r, ‖(Pi.single i (1 : ℝ) : Fin r → ℝ)‖ = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Pi.norm_single]; simp
  rw [hone, mul_one, Real.norm_eq_abs] at hop
  exact hop.trans ((h.2 r hr).trans hle)

end PCMMassGap
