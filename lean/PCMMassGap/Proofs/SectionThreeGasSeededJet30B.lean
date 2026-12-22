-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeC8Curve30B
import Mathlib

/-!
# Section 3, families with seeds: derivatives through order eight at one point

`SeeJet f a D`: the function `f` of finitely many real parameters is eight times differentiable at `0`, and its
derivative of order `j ≤ 8` is at most `a D ^ j`. The bound concerns at most eight parameters, as in `C8Bound`.
The sizes `a` multiply and the rates `D` add under products. So in a product of many letters only the rates grow with
the number of letters, and at most eight powers of the total rate are lost.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators ContDiff Topology
open Classical

/-- Derivatives through order eight at `0` with size `a` and rate `D`. -/
def SeeJet {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (Fin r → ℝ) → F) (a D : ℝ) : Prop :=
  ContDiffAt ℝ 8 f 0 ∧ (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j f 0‖ ≤ a * D ^ j)

namespace SeeJet

variable {r : ℕ} {F F₁ F₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {a b D D' : ℝ}

lemma norm_le {f : (Fin r → ℝ) → F} (h : SeeJet f a D) (hr : r ≤ 8) : ‖f 0‖ ≤ a := by
  simpa using h.2 hr 0 (by norm_num)

lemma mono {f : (Fin r → ℝ) → F} (h : SeeJet f a D) (ha : 0 ≤ a) (hab : a ≤ b) (hD : 0 ≤ D) (hDD : D ≤ D') :
    SeeJet f b D' :=
  ⟨h.1, fun hr j hj => (h.2 hr j hj).trans
    (mul_le_mul hab (pow_le_pow_left₀ hD hDD j) (pow_nonneg hD j) (ha.trans hab))⟩

lemma congr {f g : (Fin r → ℝ) → F} (h : SeeJet f a D) (hfg : g =ᶠ[𝓝 0] f) : SeeJet g a D :=
  ⟨h.1.congr_of_eventuallyEq hfg, fun hr j hj => by
    rw [(hfg.iteratedFDeriv ℝ j).eq_of_nhds]; exact h.2 hr j hj⟩

lemma const (c : F) (hD : 0 ≤ D) (hc : ‖c‖ ≤ a) : SeeJet (fun _ : Fin r → ℝ => c) a D := by
  refine ⟨contDiffAt_const, fun _ j _ => ?_⟩
  have ha : 0 ≤ a := (norm_nonneg c).trans hc
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hc
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simpa using mul_nonneg ha (pow_nonneg hD j)

/-- A function that vanishes near `0`. -/
lemma of_zero {f : (Fin r → ℝ) → F} (hf : f =ᶠ[𝓝 0] fun _ => 0) (ha : 0 ≤ a) (hD : 0 ≤ D) : SeeJet f a D :=
  (const 0 hD (by simpa using ha)).congr hf

lemma sum {ι : Type*} (s : Finset ι) {f : ι → (Fin r → ℝ) → F} {k : ι → ℝ}
    (h : ∀ i ∈ s, SeeJet (f i) (k i) D) : SeeJet (fun θ => ∑ i ∈ s, f i θ) (∑ i ∈ s, k i) D := by
  refine ⟨ContDiffAt.sum fun i hi => (h i hi).1, fun hr j hj => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun i hi => ((h i hi).1).of_le (by exact_mod_cast hj), Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).2 hr j hj)

lemma add {f g : (Fin r → ℝ) → F} (hf : SeeJet f a D) (hg : SeeJet g b D) :
    SeeJet (fun θ => f θ + g θ) (a + b) D := by
  have h := sum (Finset.univ : Finset Bool) (f := fun i => if i then f else g) (k := fun i => if i then a else b)
    (D := D) (fun i _ => by cases i <;> simpa)
  simpa using h

/-- Continuous linear images. -/
lemma clm (L : F →L[ℝ] F₁) {f : (Fin r → ℝ) → F} (h : SeeJet f a D) {c : ℝ} (hc : ‖L‖ ≤ c) :
    SeeJet (fun θ => L (f θ)) (c * a) D := by
  refine ⟨L.contDiff.contDiffAt.comp 0 h.1, fun hr j hj => ?_⟩
  have h1 := L.norm_iteratedFDeriv_comp_left h.1 (n := j) (by exact_mod_cast hj)
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul hc (h.2 hr j hj) (norm_nonneg _) ((norm_nonneg _).trans hc)

lemma neg {f : (Fin r → ℝ) → F} (h : SeeJet f a D) : SeeJet (fun θ => -f θ) a D := by
  have h1 := h.clm (-ContinuousLinearMap.id ℝ F) (c := 1) (by
    rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
  simpa using h1

lemma sub {f g : (Fin r → ℝ) → F} (hf : SeeJet f a D) (hg : SeeJet g b D) :
    SeeJet (fun θ => f θ - g θ) (a + b) D := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Leibniz rule for a bilinear map: sizes multiply, rates add. -/
lemma bilin (B : F₁ →L[ℝ] F₂ →L[ℝ] F) {f : (Fin r → ℝ) → F₁} {g : (Fin r → ℝ) → F₂} (hf : SeeJet f a D)
    (hg : SeeJet g b D') (ha : 0 ≤ a) (hD : 0 ≤ D) {c : ℝ} (hc : ‖B‖ ≤ c) :
    SeeJet (fun θ => B (f θ) (g θ)) (c * (a * b)) (D + D') := by
  refine ⟨B.isBoundedBilinearMap.contDiff.contDiffAt.comp (0 : Fin r → ℝ) (hf.1.prodMk hg.1), fun hr j hj => ?_⟩
  obtain ⟨u, huo, hu0, hfu⟩ := exists_isOpen_contDiffOn hf.1
  obtain ⟨w, hwo, hw0, hgw⟩ := exists_isOpen_contDiffOn hg.1
  have ho := huo.inter hwo
  have h0 : (0 : Fin r → ℝ) ∈ u ∩ w := ⟨hu0, hw0⟩
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear (N := 8) (hfu.mono Set.inter_subset_left)
    (hgw.mono Set.inter_subset_right) ho.uniqueDiffOn h0 (n := j) (by exact_mod_cast hj)
  simp only [iteratedFDerivWithin_of_isOpen _ ho h0] at h1
  refine h1.trans ?_
  have hc0 : 0 ≤ c := le_trans (norm_nonneg B) hc
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f 0‖ *
      ‖iteratedFDeriv ℝ (j - i) g 0‖ ≤ a * b * (D + D') ^ j := by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h2 := hf.2 hr i (hi'.trans hj)
    have h3 := hg.2 hr (j - i) ((Nat.sub_le _ _).trans hj)
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f 0‖ * ‖iteratedFDeriv ℝ (j - i) g 0‖
        ≤ (j.choose i : ℝ) * (a * D ^ i) * (b * D' ^ (j - i)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h3 (norm_nonneg _) ?_
          exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha (pow_nonneg hD i))
      _ = a * b * (D ^ i * D' ^ (j - i) * (j.choose i : ℝ)) := by ring
  calc ‖B‖ * _ ≤ c * (a * b * (D + D') ^ j) := by
        refine mul_le_mul hc hsum (Finset.sum_nonneg fun i _ => ?_) hc0
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

lemma smul {f : (Fin r → ℝ) → ℝ} {g : (Fin r → ℝ) → F} (hf : SeeJet f a D) (hg : SeeJet g b D')
    (ha : 0 ≤ a) (hD : 0 ≤ D) : SeeJet (fun θ => f θ • g θ) (a * b) (D + D') := by
  have h := hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hg ha hD (c := 1)
    ContinuousLinearMap.opNorm_lsmul_le
  simpa using h

lemma mul {f g : (Fin r → ℝ) → ℝ} (hf : SeeJet f a D) (hg : SeeJet g b D') (ha : 0 ≤ a) (hD : 0 ≤ D) :
    SeeJet (fun θ => f θ * g θ) (a * b) (D + D') := by simpa using hf.smul hg ha hD

lemma const_mul {f : (Fin r → ℝ) → ℝ} (c : ℝ) (hf : SeeJet f a D) : SeeJet (fun θ => c * f θ) (|c| * a) D := by
  have h := hf.clm (c • ContinuousLinearMap.id ℝ ℝ) (c := |c|) (by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le)
  simpa using h

/-- **Products of many factors.** -/
lemma prod {ι : Type*} (s : Finset ι) {f : ι → (Fin r → ℝ) → ℝ} {k d : ι → ℝ}
    (h : ∀ i ∈ s, SeeJet (f i) (k i) (d i)) (hk : ∀ i ∈ s, 0 ≤ k i) (hd : ∀ i ∈ s, 0 ≤ d i) :
    SeeJet (fun θ => ∏ i ∈ s, f i θ) (∏ i ∈ s, k i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (r := r) (1 : ℝ) le_rfl (by simp)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) (fun j hj => hk j (Finset.mem_insert_of_mem hj))
        fun j hj => hd j (Finset.mem_insert_of_mem hj))
      (hk i (Finset.mem_insert_self i s)) (hd i (Finset.mem_insert_self i s))

lemma pow_size_le {j : ℕ} (hj1 : 1 ≤ j) (ha : 0 ≤ a) (hD : 0 ≤ D) : a * D ^ j ≤ ((1 + a) * D) ^ j := by
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD j)
  calc a ≤ (1 + a) ^ 1 := by linarith
    _ ≤ (1 + a) ^ j := pow_le_pow_right₀ (by linarith) hj1

/-- Chain rule: the outer function has derivatives at most `C` at the value of `f`. -/
lemma comp_at {G : F → F₁} {f : (Fin r → ℝ) → F} (hf : SeeJet f a D) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hG : ContDiffAt ℝ 8 G (f 0)) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ j ≤ 8, ‖iteratedFDeriv ℝ j G (f 0)‖ ≤ C) :
    SeeJet (fun θ => G (f θ)) C (40320 * (1 + a) * D) := by
  refine ⟨hG.comp 0 hf.1, fun hr j hj => ?_⟩
  have h := norm_iteratedFDeriv_comp_le_at hG hf.1 hj (C := C) (D := (1 + a) * D) (fun i hi => hC i (hi.trans hj))
    fun i hi1 hi => (hf.2 hr i (hi.trans hj)).trans (pow_size_le hi1 ha hD)
  have hbase : 0 ≤ (1 + a) * D := mul_nonneg (by linarith) hD
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · have h2 : (j.factorial : ℝ) ≤ 40320 ^ j := by
      have h3 : j.factorial ≤ Nat.factorial 8 := Nat.factorial_le hj
      have h4 : (j.factorial : ℝ) ≤ 40320 := by exact_mod_cast h3
      exact h4.trans (le_self_pow₀ (by norm_num) (by omega))
    calc (j.factorial : ℝ) * C * ((1 + a) * D) ^ j ≤ 40320 ^ j * C * ((1 + a) * D) ^ j := by gcongr
      _ = C * (40320 * (1 + a) * D) ^ j := by rw [mul_assoc 40320, mul_pow 40320]; ring

/-- All derivatives of the exponential are the exponential. -/
lemma norm_iter_exp (j : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ j Real.exp x‖ = Real.exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_of_nonneg (Real.exp_pos x).le]

lemma exp {f : (Fin r → ℝ) → ℝ} (hf : SeeJet f a D) (ha : 0 ≤ a) (hD : 0 ≤ D) :
    SeeJet (fun θ => Real.exp (f θ)) (Real.exp (f 0)) (40320 * (1 + a) * D) :=
  hf.comp_at ha hD Real.contDiff_exp.contDiffAt (Real.exp_pos _).le fun j _ => (norm_iter_exp j _).le

/-- The function `exp (ε g) - 1` with a small number `ε`: every derivative keeps one factor `ε`. -/
lemma exp_sub_one {g : (Fin r → ℝ) → ℝ} {ε A : ℝ} (hg : SeeJet g a D) (ha : 0 ≤ a) (hD : 0 ≤ D) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (h0 : |Real.exp (ε * g 0) - 1| ≤ A) (h1 : ε * Real.exp (ε * g 0) ≤ A) :
    SeeJet (fun θ => Real.exp (ε * g θ) - 1) A (40320 * (1 + a) * D) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans h0
  let G : ℝ → ℝ := fun s => Real.exp (ε * s) - 1
  have hG : ContDiff ℝ 8 G := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  refine hg.comp_at (G := G) ha hD hG.contDiffAt hA fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simpa [G] using h0
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have h2 : iteratedDeriv j G (g 0) = ε ^ j * Real.exp (ε * g 0) := by
      have h3 : G = fun s => Real.exp (ε * s) + (-1) := by funext s; simp [G, sub_eq_add_neg]
      rw [h3, iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const,
        ite_eq_right hj1.ne', add_zero]
      exact congrFun (iteratedDeriv_exp_const_mul j ε) _
    rw [h2, Real.norm_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h1
    calc ε ^ j ≤ ε ^ 1 := pow_le_pow_of_le_one hε0 hε1 hj1
      _ = ε := pow_one ε

/-- The mixed derivative that enters `C8Bound`. -/
lemma abs_mixed_le {f : (Fin r → ℝ) → ℝ} (h : SeeJet f a D) (hr : r ≤ 8) :
    |iteratedFDeriv ℝ r f 0 (fun i => Pi.single i 1)| ≤ a * D ^ r := by
  have h1 := (iteratedFDeriv ℝ r f 0).le_opNorm (fun i => Pi.single i 1)
  have h2 : ∏ i : Fin r, ‖(Pi.single i (1 : ℝ) : Fin r → ℝ)‖ = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Pi.norm_single]; simp
  rw [h2, mul_one, Real.norm_eq_abs] at h1
  exact h1.trans (h.2 hr r hr)

end SeeJet

/-- A function that is smooth on an open set has bounded derivatives on a compact part of it. -/
lemma see_compact_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : E → F} {U Kc : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 8 G U) (hK : IsCompact Kc)
    (hKU : Kc ⊆ U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kc, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j G x‖ ≤ C := by
  have h1 : ∀ j ∈ Finset.range 9, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Kc, ‖iteratedFDeriv ℝ j G x‖ ≤ C := by
    intro j hj
    have hj8 : j ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc : ContinuousOn (iteratedFDeriv ℝ j G) Kc := fun x hx =>
      (((hG.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
        (by exact_mod_cast hj8))).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  choose! C hC0 hC using h1
  refine ⟨∑ j ∈ Finset.range 9, C j, Finset.sum_nonneg hC0, fun x hx j hj => ?_⟩
  have hj' : j ∈ Finset.range 9 := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (hC j hj' x hx).trans (Finset.single_le_sum hC0 hj')

/-- Composition with a fixed function on a fixed compact set. -/
lemma see_comp_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : E → F} {U Kc : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 8 G U) (hK : IsCompact Kc)
    (hKU : Kc ⊆ U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℕ} {f : (Fin r → ℝ) → E} {a D : ℝ}, SeeJet f a D → 0 ≤ a → 0 ≤ D →
      f 0 ∈ Kc → SeeJet (fun θ => G (f θ)) C (40320 * (1 + a) * D) := by
  obtain ⟨C, hC0, hC⟩ := see_compact_bound hU hG hK hKU
  exact ⟨C, hC0, fun hf ha hD h0 =>
    hf.comp_at ha hD (hG.contDiffAt (hU.mem_nhds (hKU h0))) hC0 fun j hj => hC _ h0 j hj⟩

end PCMMassGap
