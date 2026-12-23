-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsSym

/-!
# Block operators, tool 2: holomorphic functions on a strip

A doubly periodic holomorphic function on `|Im z_i| < δ` is the symbol of a kernel. Shifting the two contours by `η` gives
`|f x| ≤ exp (η · x)` times the mean of the function over the shifted torus, for all `|η_i| < δ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter MeasureTheory

namespace BKer

/-- The complex neighborhood of width `δ` of the real momenta. -/
def strip (δ : ℝ) : Set (ℂ × ℂ) := {z | |z.1.im| < δ ∧ |z.2.im| < δ}

/-- The real momentum `p` shifted by `i η`. -/
noncomputable def shiftZ (p η : ℝ × ℝ) : ℂ × ℂ := ((p.1 : ℂ) + η.1 * Complex.I, (p.2 : ℂ) + η.2 * Complex.I)

/-- The mean of a function over one period. -/
noncomputable def meanP (g : ℝ → ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, g t

/-! ### One variable -/

lemma integral_perM_eq (g : ℝ → ℂ) : ∫ t, g t ∂perM = ∫ t in (-Real.pi)..Real.pi, g t := by
  rw [perM, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

/-- A continuous periodic function without Fourier coefficients vanishes. -/
lemma eq_zero_of_coef {g : ℝ → ℂ} (hg : Continuous g) (hp : ∀ t, g (t + 2 * Real.pi) = g t)
    (h : ∀ n : ℤ, ∫ t, g t * Complex.exp (Complex.I * ((t * n : ℝ) : ℂ)) ∂perM = 0) (t : ℝ) : g t = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hper : Function.Periodic g (2 * Real.pi) := hp
  have hc : Continuous (hper.lift : AddCircle (2 * Real.pi) → ℂ) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hg
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, hc⟩
  have hF : ∀ x : ℝ, F (x : AddCircle (2 * Real.pi)) = g x := fun x => hper.lift_coe x
  have h0 : fourierCoeff F = 0 := by
    funext n
    rw [fourierCoeff_eq_intervalIntegral F n (-Real.pi), show -Real.pi + 2 * Real.pi = Real.pi by ring, Pi.zero_apply]
    have h1 := h (-n)
    rw [integral_perM_eq] at h1
    have h2 : (fun x : ℝ => fourier (-n) (x : AddCircle (2 * Real.pi)) • F (x : AddCircle (2 * Real.pi))) =
        fun t : ℝ => g t * Complex.exp (Complex.I * ((t * ((-n : ℤ) : ℝ) : ℝ) : ℂ)) := by
      funext x
      rw [hF, fourier_coe_apply, smul_eq_mul, mul_comm]
      congr 2
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      push_cast; field_simp
    rw [h2, h1, smul_zero]
  have h1 := has_pointwise_sum_fourier_series_of_summable (f := F) (by rw [h0]; exact summable_zero) (t : AddCircle (2 * Real.pi))
  rw [h0, hF] at h1
  simp only [Pi.zero_apply, zero_smul] at h1
  exact h1.unique hasSum_zero

/-- Shift of the contour of a periodic holomorphic function. -/
lemma shift_contour {δ η : ℝ} (hη : |η| < δ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z | |z.im| < δ})
    (hp : ∀ z, g (z + 2 * Real.pi) = g z) : ∫ t, g ((t : ℂ) + η * Complex.I) ∂perM = ∫ t, g (t : ℂ) ∂perM := by
  have h1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ⟨-Real.pi, 0⟩ ⟨Real.pi, η⟩
    (hg.mono fun z hz => by
      have h2 : z.im ∈ Set.uIcc 0 η := hz.2
      have h3 : |z.im| ≤ |η| := by simpa using Set.abs_sub_left_of_mem_uIcc h2
      exact h3.trans_lt hη)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_neg] at h1
  have h2 : ∀ y : ℝ, g ((Real.pi : ℂ) + y * Complex.I) = g (-(Real.pi : ℂ) + y * Complex.I) := fun y => by
    rw [← hp (-(Real.pi : ℂ) + y * Complex.I)]; congr 1; ring
  simp only [h2] at h1
  rw [integral_perM_eq, integral_perM_eq]
  linear_combination -h1

/-! ### Two variables -/

lemma perM_prod : perM.prod perM = (volume : Measure (ℝ × ℝ)).restrict (Set.Ioc (-Real.pi) Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
  rw [perM, Measure.prod_restrict]; rfl

lemma integrable_perM {E : Type*} [NormedAddCommGroup E] {g : ℝ × ℝ → E} (hg : Continuous g) : Integrable g (perM.prod perM) := by
  rw [perM_prod]
  exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma eq_zero_of_coef2 {H : ℝ × ℝ → ℂ} (hH : Continuous H) (h1 : ∀ p, H (p.1 + 2 * Real.pi, p.2) = H p)
    (h2 : ∀ p, H (p.1, p.2 + 2 * Real.pi) = H p) (h : ∀ y, ∫ p, H p * chr p y ∂(perM.prod perM) = 0) (p : ℝ × ℝ) : H p = 0 := by
  have key : ∀ (n : ℤ) (t : ℝ), ∫ s, H (s, t) * Complex.exp (Complex.I * ((s * n : ℝ) : ℂ)) ∂perM = 0 := fun n => by
    refine eq_zero_of_coef (g := fun t => ∫ s, H (s, t) * Complex.exp (Complex.I * ((s * n : ℝ) : ℂ)) ∂perM) ?_ (fun t => ?_) fun k => ?_
    · simp only [integral_perM_eq]
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t s => H (s, t) * Complex.exp (Complex.I * ((s * n : ℝ) : ℂ))) ?_ _ _
      simp only [Function.uncurry_def]; fun_prop
    · exact integral_congr_ae (Eventually.of_forall fun s => by simp only [h2 (s, t)])
    · have h3 := h (n, k)
      have h4 : (fun p : ℝ × ℝ => H p * chr p (n, k)) = fun p : ℝ × ℝ =>
          H p * Complex.exp (Complex.I * ((p.1 * n : ℝ) : ℂ)) * Complex.exp (Complex.I * ((p.2 * k : ℝ) : ℂ)) := by
        funext p; rw [mul_assoc, ← Complex.exp_add, chr]; congr 2; push_cast; ring
      rw [h4, integral_prod_symm _ (integrable_perM (by fun_prop))] at h3
      rw [← h3]
      exact integral_congr_ae (Eventually.of_forall fun t => by simp only [integral_mul_const])
  exact eq_zero_of_coef (g := fun s => H (s, p.2)) (by fun_prop) (fun t => h1 (t, p.2)) (fun n => key n p.2) p.1

section Kernel

variable {δ : ℝ} {F : ℂ × ℂ → ℂ}

lemma shiftZ_mem {η : ℝ × ℝ} (h1 : |η.1| < δ) (h2 : |η.2| < δ) (p : ℝ × ℝ) : shiftZ p η ∈ strip δ := by
  constructor <;> simpa [shiftZ]

lemma continuous_shift (hF : DifferentiableOn ℂ F (strip δ)) {η : ℝ × ℝ} (h1 : |η.1| < δ) (h2 : |η.2| < δ) :
    Continuous fun p : ℝ × ℝ => F (shiftZ p η) :=
  hF.continuousOn.comp_continuous (by unfold shiftZ; fun_prop) fun p => shiftZ_mem h1 h2 p

/-- Shift of both contours. -/
lemma shift_contour2 (hF : DifferentiableOn ℂ F (strip δ))
    (h1 : ∀ z, F (z.1 + 2 * Real.pi, z.2) = F z) (h2 : ∀ z, F (z.1, z.2 + 2 * Real.pi) = F z)
    {η : ℝ × ℝ} (hη1 : |η.1| < δ) (hη2 : |η.2| < δ) :
    ∫ p, F (shiftZ p η) ∂(perM.prod perM) = ∫ p : ℝ × ℝ, F (p.1, p.2) ∂(perM.prod perM) := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hη1
  have hs2 : ∀ z1 : ℂ, |z1.im| < δ → DifferentiableOn ℂ (fun t => F (z1, t)) {z | |z.im| < δ} := fun z1 hz1 =>
    hF.comp (by fun_prop) fun t ht => ⟨hz1, ht⟩
  have hs1 : ∀ z2 : ℂ, |z2.im| < δ → DifferentiableOn ℂ (fun t => F (t, z2)) {z | |z.im| < δ} := fun z2 hz2 =>
    hF.comp (by fun_prop) fun t ht => ⟨ht, hz2⟩
  have c0 : Continuous fun p : ℝ × ℝ => F (p.1, p.2) := by
    have := continuous_shift hF (η := (0, 0)) (by simpa using hδ) (by simpa using hδ)
    simpa [shiftZ] using this
  have c1 : Continuous fun p : ℝ × ℝ => F (p.1, (p.2 : ℂ) + η.2 * Complex.I) := by
    have := continuous_shift hF (η := (0, η.2)) (by simpa using hδ) hη2
    simpa [shiftZ] using this
  have c2 := continuous_shift hF hη1 hη2
  calc ∫ p, F (shiftZ p η) ∂(perM.prod perM)
      = ∫ t, ∫ s, F ((s : ℂ) + η.1 * Complex.I, (t : ℂ) + η.2 * Complex.I) ∂perM ∂perM := integral_prod_symm _ (integrable_perM c2)
    _ = ∫ t, ∫ s, F ((s : ℂ), (t : ℂ) + η.2 * Complex.I) ∂perM ∂perM := integral_congr_ae (Eventually.of_forall fun t =>
        shift_contour hη1 (hs1 _ (by simpa using hη2)) fun z => h1 (z, _))
    _ = ∫ p : ℝ × ℝ, F (p.1, (p.2 : ℂ) + η.2 * Complex.I) ∂(perM.prod perM) := (integral_prod_symm _ (integrable_perM c1)).symm
    _ = ∫ s, ∫ t, F ((s : ℂ), (t : ℂ) + η.2 * Complex.I) ∂perM ∂perM := integral_prod _ (integrable_perM c1)
    _ = ∫ s, ∫ t, F ((s : ℂ), (t : ℂ)) ∂perM ∂perM := integral_congr_ae (Eventually.of_forall fun s =>
        shift_contour hη2 (hs2 _ (by simpa using hδ)) fun z => h2 (_, z))
    _ = _ := (integral_prod _ (integrable_perM c0)).symm

/-- The complex Fourier coefficient. -/
noncomputable def coefZ (F : ℂ × ℂ → ℂ) (x : LatticeSite) : ℂ :=
  (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * ∫ p : ℝ × ℝ, F (p.1, p.2) * chr p (-x) ∂(perM.prod perM)

lemma coefZ_bound (hF : DifferentiableOn ℂ F (strip δ))
    (h1 : ∀ z, F (z.1 + 2 * Real.pi, z.2) = F z) (h2 : ∀ z, F (z.1, z.2 + 2 * Real.pi) = F z)
    {η : ℝ × ℝ} (hη1 : |η.1| < δ) (hη2 : |η.2| < δ) {g : ℝ × ℝ → ℝ} (hg : Integrable g (perM.prod perM))
    (hb : ∀ᵐ p ∂(perM.prod perM), ‖F (shiftZ p η)‖ ≤ g p) (x : LatticeSite) :
    ‖coefZ F x‖ ≤ Real.exp (η.1 * x.1 + η.2 * x.2) * (((2 * Real.pi) ^ 2)⁻¹ * ∫ p, g p ∂(perM.prod perM)) := by
  let G : ℂ × ℂ → ℂ := fun z => F z * Complex.exp (-(Complex.I * (z.1 * x.1 + z.2 * x.2)))
  have hG : DifferentiableOn ℂ G (strip δ) := hF.mul (by fun_prop)
  have e1 : ∀ n : ℤ, Complex.exp (-(Complex.I * (2 * Real.pi * n))) = 1 := fun n => by
    rw [Complex.exp_eq_one_iff]; exact ⟨-n, by push_cast; ring⟩
  have g1 : ∀ z, G (z.1 + 2 * Real.pi, z.2) = G z := fun z => by
    simp only [G, h1 z]
    rw [show -(Complex.I * ((z.1 + 2 * Real.pi) * x.1 + z.2 * x.2)) =
      -(Complex.I * (z.1 * x.1 + z.2 * x.2)) + -(Complex.I * (2 * Real.pi * x.1)) by ring, Complex.exp_add, e1, mul_one]
  have g2 : ∀ z, G (z.1, z.2 + 2 * Real.pi) = G z := fun z => by
    simp only [G, h2 z]
    rw [show -(Complex.I * (z.1 * x.1 + (z.2 + 2 * Real.pi) * x.2)) =
      -(Complex.I * (z.1 * x.1 + z.2 * x.2)) + -(Complex.I * (2 * Real.pi * x.2)) by ring, Complex.exp_add, e1, mul_one]
  have h3 := shift_contour2 hG g1 g2 hη1 hη2
  have h4 : (fun p : ℝ × ℝ => F (p.1, p.2) * chr p (-x)) = fun p : ℝ × ℝ => G (p.1, p.2) := by
    funext p; simp only [G, chr]; congr 2; push_cast [Prod.fst_neg, Prod.snd_neg]; ring
  have h5 : ∀ p, ‖G (shiftZ p η)‖ = Real.exp (η.1 * x.1 + η.2 * x.2) * ‖F (shiftZ p η)‖ := fun p => by
    simp only [G, norm_mul, Complex.norm_exp, shiftZ]
    rw [mul_comm]; congr 2
    simp
  rw [coefZ, h4, ← h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.const_mul _) (hb.mono fun p hp => ?_)
  rw [h5]; exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

lemma coefZ_real (hδ : 0 < δ)
    (hr : ∀ z ∈ strip δ, F (-(starRingEnd ℂ) z.1, -(starRingEnd ℂ) z.2) = (starRingEnd ℂ) (F z)) (hF : DifferentiableOn ℂ F (strip δ))
    (x : LatticeSite) : (coefZ F x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, coefZ, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  have c0 : Continuous fun p : ℝ × ℝ => F (p.1, p.2) := by
    have := continuous_shift hF (η := (0, 0)) (by simpa using hδ) (by simpa using hδ)
    simpa [shiftZ] using this
  let g : ℝ × ℝ → ℂ := fun p => F (p.1, p.2) * chr p (-x)
  have hg : Continuous g := c0.mul (continuous_chr _)
  have h1 : ∀ p : ℝ × ℝ, (starRingEnd ℂ) (F (p.1, p.2) * chr p (-x)) = g (-p.1, -p.2) := fun p => by
    have h2 := hr (p.1, p.2) (by constructor <;> simpa)
    simp only [Complex.conj_ofReal] at h2
    simp only [g]
    rw [map_mul, ← chr_neg, neg_neg, ← h2]
    congr 1
    · push_cast; rfl
    · simp only [chr]; congr 2; push_cast [Prod.fst_neg, Prod.snd_neg]; ring
  have hneg : ∀ u : ℝ → ℂ, ∫ t, u (-t) ∂perM = ∫ t, u t ∂perM := fun u => by
    rw [integral_perM_eq, integral_perM_eq, intervalIntegral.integral_comp_neg, neg_neg]
  simp only [h1]
  have hg' : Continuous fun p : ℝ × ℝ => g (-p.1, -p.2) := by fun_prop
  rw [integral_prod _ (integrable_perM hg'), hneg fun s => ∫ t, g (s, -t) ∂perM]
  refine (integral_congr_ae (Eventually.of_forall fun s => hneg fun t => g (s, t))).trans ?_
  exact (integral_prod _ (integrable_perM hg)).symm

end Kernel

/-- **Kernel of a holomorphic function on a strip.** -/
theorem exists_kernel_of_strip {δ : ℝ} (hδ : 0 < δ) {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (strip δ))
    (h1 : ∀ z, F (z.1 + 2 * Real.pi, z.2) = F z) (h2 : ∀ z, F (z.1, z.2 + 2 * Real.pi) = F z)
    (hr : ∀ z ∈ strip δ, F (-(starRingEnd ℂ) z.1, -(starRingEnd ℂ) z.2) = (starRingEnd ℂ) (F z)) :
    ∃ f : BKer, (∀ p : ℝ × ℝ, sym f p = F (p.1, p.2)) ∧
      ∀ (η : ℝ × ℝ), |η.1| < δ → |η.2| < δ → ∀ g1 g2 : ℝ → ℝ, Continuous g1 → Continuous g2 →
        (∀ p : ℝ × ℝ, ‖F (shiftZ p η)‖ ≤ g1 p.1 * g2 p.2) →
        ∀ x : LatticeSite, |f x| ≤ Real.exp (η.1 * x.1 + η.2 * x.2) * (meanP g1 * meanP g2) := by
  have hre : ∀ x, (((coefZ F x).re : ℝ) : ℂ) = coefZ F x := fun x =>
    Complex.ext (by simp) (by simp [coefZ_real hδ hr hF x])
  have hnorm : ∀ x, |(coefZ F x).re| = ‖coefZ F x‖ := fun x => by
    rw [← hre x, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  -- a common bound on the four shifted tori
  obtain ⟨B, hB⟩ : ∃ B, ∀ e1 e2 : ℝ, |e1| ≤ δ / 2 → |e2| ≤ δ / 2 → ∀ᵐ p ∂(perM.prod perM), ‖F (shiftZ p (e1, e2))‖ ≤ B := by
    have hK : IsCompact ((Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) ×ˢ (Set.Icc (-(δ / 2)) (δ / 2) ×ˢ Set.Icc (-(δ / 2)) (δ / 2))) :=
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
    have hcont : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => F (shiftZ q.1 q.2))
        ((Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) ×ˢ (Set.Icc (-(δ / 2)) (δ / 2) ×ˢ Set.Icc (-(δ / 2)) (δ / 2))) := by
      refine hF.continuousOn.comp (by unfold shiftZ; fun_prop) fun q hq => ?_
      exact shiftZ_mem ((abs_le.2 hq.2.1).trans_lt (by linarith)) ((abs_le.2 hq.2.2).trans_lt (by linarith)) _
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨B, fun e1 e2 he1 he2 => ?_⟩
    rw [perM_prod]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
    exact hB (p, (e1, e2)) ⟨⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩, abs_le.1 he1, abs_le.1 he2⟩
  have hdecay : ∀ x, |(coefZ F x).re| ≤ B * Real.exp (-(δ / 2 * nrm x)) := fun x => by
    have hs : ∀ n : ℤ, ∃ e : ℝ, |e| ≤ δ / 2 ∧ e * n = -(δ / 2 * |(n : ℝ)|) := fun n => by
      rcases abs_cases (n : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨-(δ / 2), by rw [abs_neg, abs_of_pos (by positivity)], by rw [h]; ring⟩
      · exact ⟨δ / 2, by rw [abs_of_pos (by positivity)], by rw [h]; ring⟩
    obtain ⟨e1, he1, h3⟩ := hs x.1
    obtain ⟨e2, he2, h4⟩ := hs x.2
    have h5 := coefZ_bound hF h1 h2 (η := (e1, e2)) (he1.trans_lt (by linarith)) (he2.trans_lt (by linarith)) (integrable_const B) (hB e1 e2 he1 he2) x
    rw [hnorm]
    refine h5.trans (le_of_eq ?_)
    rw [integral_const, perM_univ, smul_eq_mul]
    simp only [h3, h4]
    rw [show -(δ / 2 * |(x.1 : ℝ)|) + -(δ / 2 * |(x.2 : ℝ)|) = -(δ / 2 * nrm x) by simp only [nrm]; ring]
    have : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp
  let f : BKer := ⟨fun x => (coefZ F x).re, Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdecay
    ((summable_exp (half_pos hδ)).1.mul_left B)⟩
  have hf : ∀ x, ((f x : ℝ) : ℂ) = coefZ F x := hre
  refine ⟨f, fun p => ?_, fun η hη1 hη2 g1 g2 hg1 hg2 hb x => ?_⟩
  · have c0 : Continuous fun p : ℝ × ℝ => F (p.1, p.2) := by
      have := continuous_shift hF (η := (0, 0)) (by simpa using hδ) (by simpa using hδ)
      simpa [shiftZ] using this
    have c1 : Continuous fun p => sym f p :=
      continuous_tsum (fun x => continuous_const.mul (continuous_chr x)) f.summ fun x p => (norm_term f p x).le
    have e1 : ∀ (n : ℤ), Complex.exp (Complex.I * (2 * Real.pi * n)) = 1 := fun n => by
      rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩
    have s1 : ∀ p : ℝ × ℝ, sym f (p.1 + 2 * Real.pi, p.2) = sym f p := fun p => tsum_congr fun x => by
      congr 1
      rw [show Complex.I * (((p.1 + 2 * Real.pi, p.2).1 * x.1 + (p.1 + 2 * Real.pi, p.2).2 * x.2 : ℝ) : ℂ) =
        Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ) + Complex.I * (2 * Real.pi * x.1) by push_cast; ring, Complex.exp_add, e1, mul_one]
    have s2 : ∀ p : ℝ × ℝ, sym f (p.1, p.2 + 2 * Real.pi) = sym f p := fun p => tsum_congr fun x => by
      congr 1
      rw [show Complex.I * (((p.1, p.2 + 2 * Real.pi).1 * x.1 + (p.1, p.2 + 2 * Real.pi).2 * x.2 : ℝ) : ℂ) =
        Complex.I * ((p.1 * x.1 + p.2 * x.2 : ℝ) : ℂ) + Complex.I * (2 * Real.pi * x.2) by push_cast; ring, Complex.exp_add, e1, mul_one]
    have h3 := eq_zero_of_coef2 (H := fun p => sym f p - F (p.1, p.2)) (c1.sub c0)
      (fun p => by
        have := h1 (p.1, p.2)
        simp only [s1]; push_cast; rw [this])
      (fun p => by
        have := h2 (p.1, p.2)
        simp only [s2]; push_cast; rw [this])
      (fun y => by
        simp only [sub_mul]
        have i1 : Integrable (fun p : ℝ × ℝ => sym f p * chr p y) (perM.prod perM) := integrable_perM (c1.mul (continuous_chr y))
        have i2 : Integrable (fun p : ℝ × ℝ => F (p.1, p.2) * chr p y) (perM.prod perM) := integrable_perM (c0.mul (continuous_chr y))
        rw [integral_sub i1 i2]
        have h4 := integral_sym f (-y)
        have h5 : ∫ p : ℝ × ℝ, F (p.1, p.2) * chr p (- -y) ∂(perM.prod perM) = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * coefZ F (-y) := by
          rw [coefZ, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
        rw [neg_neg] at h4 h5
        rw [h4, h5, ← hf]; push_cast; ring) p
    exact sub_eq_zero.1 h3
  · have h3 := coefZ_bound hF h1 h2 hη1 hη2 (g := fun p => g1 p.1 * g2 p.2) (integrable_perM (by fun_prop)) (Eventually.of_forall hb) x
    change |(coefZ F x).re| ≤ _
    rw [hnorm]
    refine h3.trans (le_of_eq ?_)
    rw [integral_prod_mul g1 g2, meanP, meanP, perM, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    ring

lemma meanP_const (c : ℝ) : meanP (fun _ => c) = c := by
  have := Real.pi_pos.ne'
  rw [meanP, intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring

/-- The bounded case: pointwise decay at every rate below the width. -/
theorem exists_kernel_of_bound {δ a C : ℝ} (ha : 0 ≤ a) (haδ : a < δ) {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F (strip δ))
    (h1 : ∀ z, F (z.1 + 2 * Real.pi, z.2) = F z) (h2 : ∀ z, F (z.1, z.2 + 2 * Real.pi) = F z)
    (hr : ∀ z ∈ strip δ, F (-(starRingEnd ℂ) z.1, -(starRingEnd ℂ) z.2) = (starRingEnd ℂ) (F z))
    (hC : ∀ z ∈ strip δ, ‖F z‖ ≤ C) :
    ∃ f : BKer, (∀ p : ℝ × ℝ, sym f p = F (p.1, p.2)) ∧ Pt a C f := by
  obtain ⟨f, hf, hb⟩ := exists_kernel_of_strip (ha.trans_lt haδ) hF h1 h2 hr
  refine ⟨f, hf, fun x => ?_⟩
  have hs : ∀ n : ℤ, ∃ e : ℝ, |e| < δ ∧ e * n = -(a * |(n : ℝ)|) := fun n => by
    rcases abs_cases (n : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨-a, by rwa [abs_neg, abs_of_nonneg ha], by rw [h]; ring⟩
    · exact ⟨a, by rwa [abs_of_nonneg ha], by rw [h]; ring⟩
  obtain ⟨e1, he1, h3⟩ := hs x.1
  obtain ⟨e2, he2, h4⟩ := hs x.2
  have h5 := hb (e1, e2) he1 he2 (fun _ => C) (fun _ => 1) continuous_const continuous_const
    (fun p => by rw [mul_one]; exact hC _ (shiftZ_mem (η := (e1, e2)) he1 he2 p)) x
  rw [meanP_const, meanP_const, mul_one] at h5
  simp only [h3, h4] at h5
  refine h5.trans (le_of_eq ?_)
  rw [mul_comm]; congr 2; simp only [nrm]; ring

end BKer

end PCMMassGap
