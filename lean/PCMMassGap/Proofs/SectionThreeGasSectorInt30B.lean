-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBddLet30B
public import PCMMassGap.Proofs.SectionThreeGasSectorAtoms30B
public import PCMMassGap.Proofs.SectionThreeGasSectorChange30B
public import PCMMassGap.Proofs.SectionThreeGasSectorDens30B
import Mathlib

/-!
# Sector identity: integrability

Every family of letters is integrable for fixed output spins. All factors are bounded, except the linear letters and
the quadratic letters. The linear letters grow at most like the exponential of the field. The exponents of all
quadratic letters together are at most a quarter of the Gaussian weight.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### A positive matrix has a positive lower bound -/

lemma sec_posDef_lower {A : Type*} [Fintype A] {Q : Matrix A A ℝ} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : A → ℝ, c * ∑ x, v x ^ 2 ≤ ∑ x, ∑ y, Q x y * (v x * v y) := by
  have hform : ∀ v : A → ℝ, ∑ x, ∑ y, Q x y * (v x * v y) = v ⬝ᵥ (Q *ᵥ v) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hpos : ∀ v : A → ℝ, v ≠ 0 → 0 < ∑ x, ∑ y, Q x y * (v x * v y) := by
    intro v hv
    rw [hform]
    simpa using hQ.dotProduct_mulVec_pos hv
  let K : Set (A → ℝ) := {v | ∑ x, v x ^ 2 = 1}
  have hcont : Continuous fun v : A → ℝ => ∑ x, ∑ y, Q x y * (v x * v y) := by fun_prop
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : A → ℝ)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    have h1 : v x ^ 2 ≤ ∑ y, v y ^ 2 := Finset.single_le_sum (fun y _ => sq_nonneg (v y)) (Finset.mem_univ x)
    have h2 : ∑ y, v y ^ 2 = 1 := hv
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (by linarith) zero_le_one
  by_cases hne : K.Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
    have hv0 : v₀ ≠ 0 := by
      rintro rfl
      have h1 : ∑ x : A, (0 : A → ℝ) x ^ 2 = 1 := hv₀
      simp at h1
    refine ⟨_, hpos v₀ hv0, fun v => ?_⟩
    set s := ∑ x, v x ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => sq_nonneg _
    rcases hs0.eq_or_lt with h0 | h0
    · have hv : v = 0 := by
        funext x
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (v x)).1 h0.symm x (Finset.mem_univ x)
        exact pow_eq_zero_iff two_ne_zero |>.1 h1
      rw [← h0, hv]; simp
    · have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 h0
      have hr2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
      let w : A → ℝ := fun x => (Real.sqrt s)⁻¹ * v x
      have hw : w ∈ K := by
        change ∑ x, ((Real.sqrt s)⁻¹ * v x) ^ 2 = 1
        simp_rw [mul_pow]
        rw [← Finset.mul_sum, ← hs, inv_pow, hr2, inv_mul_cancel₀ h0.ne']
      have h1 : ∑ x, ∑ y, Q x y * (v₀ x * v₀ y) ≤ ∑ x, ∑ y, Q x y * (w x * w y) := hmin hw
      have h2 : ∑ x, ∑ y, Q x y * (w x * w y) = s⁻¹ * ∑ x, ∑ y, Q x y * (v x * v y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h3 : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ = s⁻¹ := by rw [← mul_inv, ← sq, hr2]
        simp only [w]
        rw [← h3]; ring
      rw [h2] at h1
      calc (∑ x, ∑ y, Q x y * (v₀ x * v₀ y)) * s ≤ (s⁻¹ * ∑ x, ∑ y, Q x y * (v x * v y)) * s :=
            mul_le_mul_of_nonneg_right h1 hs0
        _ = _ := by field_simp
  · refine ⟨1, one_pos, fun v => ?_⟩
    have hv : v = 0 := by
      by_contra hv
      have hs : 0 < ∑ x, v x ^ 2 := by
        obtain ⟨x, hx⟩ := Function.ne_iff.1 hv
        exact Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨x, Finset.mem_univ x, sq_pos_of_ne_zero hx⟩
      refine hne ⟨fun x => (Real.sqrt (∑ x, v x ^ 2))⁻¹ * v x, ?_⟩
      change ∑ x, ((Real.sqrt (∑ x, v x ^ 2))⁻¹ * v x) ^ 2 = 1
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
    rw [hv]; simp

/-! ### Gaussian integrability on the exterior -/

/-- One variable. -/
lemma sec_int_one (C : ℝ) {c : ℝ} (hc : 0 < c) : Integrable fun x : ℝ => Real.exp (C * |x| - c * x ^ 2) := by
  have h1 : Integrable fun x : ℝ => Real.exp (C ^ 2 / (2 * c)) * Real.exp (-(c / 2) * x ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine h1.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : 0 ≤ c / 2 * (|x| - C / c) ^ 2 := by positivity
  have h3 : c / 2 * (|x| - C / c) ^ 2 = c / 2 * x ^ 2 - C * |x| + C ^ 2 / (2 * c) := by
    rw [sub_sq, sq_abs]; field_simp
  linarith

/-- Finitely many variables with colors. -/
lemma sec_int_pi (S : Type*) [Fintype S] (d : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable fun y : S → Fin d → ℝ => Real.exp (∑ x, ∑ a, (C * |y x a| - c * y x a ^ 2)) := by
  have h1 : Integrable (fun v : Fin d → ℝ => ∏ a, Real.exp (C * |v a| - c * v a ^ 2))
      (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (ι := Fin d) (𝕜 := ℝ) (E := ℝ) (f := fun _ x => Real.exp (C * |x| - c * x ^ 2))
      (μ := fun _ => volume) fun _ => sec_int_one C hc
  have h2 : Integrable (fun y : S → Fin d → ℝ => ∏ x, ∏ a, Real.exp (C * |y x a| - c * y x a ^ 2))
      (Measure.pi fun _ : S => (Measure.pi fun _ : Fin d => (volume : Measure ℝ))) :=
    Integrable.fintype_prod (ι := S) (𝕜 := ℝ) (E := Fin d → ℝ)
      (f := fun _ v => ∏ a : Fin d, Real.exp (C * |v a| - c * v a ^ 2))
      (μ := fun _ => Measure.pi fun _ : Fin d => (volume : Measure ℝ)) fun _ => h1
  refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Real.exp_sum]

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- Sum of the absolute values of the field. -/
noncomputable def secAbs (Z : Field M m 𝒟.L) : ℝ := ∑ p, |Z p|

lemma sec_meas_exSq (Pt : Finset (Seed m 𝒟.L)) : Measurable (𝒟.exSq m Pt) := by
  unfold exSq
  exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun a _ => (sec_meas_field _).pow_const 2

lemma sec_meas_exQuad (Pt : Finset (Seed m 𝒟.L)) : Measurable (𝒟.exQuad m Pt) := by
  unfold exQuad
  exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => measurable_const.mul
    (Finset.measurable_sum _ fun a _ => (sec_meas_field _).mul (sec_meas_field _))

lemma sec_meas_abs : Measurable (𝒟.secAbs (m := m)) := by
  unfold secAbs
  exact Finset.measurable_sum _ fun p _ => (sec_meas_field p).abs

/-- **The dominating function is integrable.** -/
theorem sec_int_dom (w : 𝒟.SecWin m) (Pt : Finset (Seed m 𝒟.L)) (C : ℝ) {κ : ℝ}
    (hκ : ∀ Z : Field M m 𝒟.L, 4 * κ * 𝒟.exSq m Pt Z ≤ 𝒟.exQuad m Pt Z) :
    Integrable (fun ω : 𝒟.SecPt m => Real.exp (C * (1 + 𝒟.secAbs (m := m) ω.2) + κ * 𝒟.exSq m Pt ω.2))
      ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) := by
  have hC := w.pos Pt
  obtain ⟨c, hc, hlo⟩ := sec_posDef_lower hC.inv
  set S := holeExteriorSites m 𝒟.L (𝒟.hole m Pt) with hS
  -- the weight of the exterior field
  have hquad : ∀ Z : Field M m 𝒟.L, c * 𝒟.exSq m Pt Z ≤ 𝒟.exQuad m Pt Z := by
    intro Z
    have h1 : 𝒟.exQuad m Pt Z = ∑ a, ∑ x : 𝒟.SecExt m Pt, ∑ y : 𝒟.SecExt m Pt,
        (𝒟.exCov m Pt)⁻¹ x y * (Z (x.1, a) * Z (y.1, a)) := by
      unfold exQuad
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    have h2 : 𝒟.exSq m Pt Z = ∑ a, ∑ x : 𝒟.SecExt m Pt, Z (x.1, a) ^ 2 := by
      unfold exSq; exact Finset.sum_comm
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hlo fun x => Z (x.1, a)
  let F : 𝒟.SecPt m → ℝ := fun ω => Real.exp (C * (1 + 𝒟.secAbs (m := m) ω.2) + κ * 𝒟.exSq m Pt ω.2 -
    1 / 2 * 𝒟.exQuad m Pt ω.2)
  have hF : Measurable F := by
    refine Measurable.exp (((measurable_const.mul (measurable_const.add ?_)).add (measurable_const.mul ?_)).sub
      (measurable_const.mul ?_))
    · exact sec_meas_abs.comp measurable_snd
    · exact (sec_meas_exSq Pt).comp measurable_snd
    · exact (sec_meas_exQuad Pt).comp measurable_snd
  have hchange := sech_gauss_change S M.dim hC (M.productHaar (TorusSite (m * 𝒟.L))) F hF
  rw [← sech_law Pt] at hchange
  have hleft : ∀ ω : 𝒟.SecPt m, F ω * Real.exp (1 / 2 * ∑ x : {z // z ∈ S}, ∑ y : {z // z ∈ S},
      (𝒟.exCov m Pt)⁻¹ x y * ∑ a, ω.2 (x.1, a) * ω.2 (y.1, a)) =
      Real.exp (C * (1 + 𝒟.secAbs (m := m) ω.2) + κ * 𝒟.exSq m Pt ω.2) := by
    intro ω
    change F ω * Real.exp (1 / 2 * 𝒟.exQuad m Pt ω.2) = _
    rw [← Real.exp_add]
    congr 1; ring
  simp_rw [hleft] at hchange
  -- the right-hand side is positive
  have hext : ∀ (y : {z // z ∈ S} → Fin M.dim → ℝ), 𝒟.secAbs (m := m) (sechExt S y) = ∑ x, ∑ a, |y x a| := by
    intro y
    unfold secAbs sechExt
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : TorusSite (m * 𝒟.L), ∑ a, |(WithLp.toLp 2 fun p : TorusSite (m * 𝒟.L) × Fin M.dim =>
        if h : p.1 ∈ S then y ⟨p.1, h⟩ p.2 else 0 : Field M m 𝒟.L) (x, a)| =
        if h : x ∈ S then ∑ a, |y ⟨x, h⟩ a| else 0 := by
      intro x
      by_cases h : x ∈ S <;> simp [h]
    rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => dite_eq_right hx,
      ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun x _ => dite_eq_left x.2
  have hint : Integrable (fun ω : TorusConfig M (m * 𝒟.L) × ({z // z ∈ S} → Fin M.dim → ℝ) =>
      F (ω.1, sechExt S ω.2)) ((M.productHaar (TorusSite (m * 𝒟.L))).prod volume) := by
    have h1 : Integrable fun y : {z // z ∈ S} → Fin M.dim → ℝ => Real.exp |C| *
        Real.exp (∑ x, ∑ a, (|C| * |y x a| - c / 4 * y x a ^ 2)) :=
      (sec_int_pi {z // z ∈ S} M.dim |C| (by positivity : 0 < c / 4)).const_mul _
    have h2 : Integrable (fun ω : TorusConfig M (m * 𝒟.L) × ({z // z ∈ S} → Fin M.dim → ℝ) => Real.exp |C| *
        Real.exp (∑ x, ∑ a, (|C| * |ω.2 x a| - c / 4 * ω.2 x a ^ 2)))
        ((M.productHaar (TorusSite (m * 𝒟.L))).prod volume) := h1.comp_snd _
    refine h2.mono' (hF.comp (measurable_fst.prodMk ((sech_meas_ext S).comp measurable_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsq : 𝒟.exSq m Pt (sechExt S ω.2) = ∑ x, ∑ a, ω.2 x a ^ 2 := by
      unfold exSq sechExt
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
      change (if h : x.1 ∈ S then ω.2 ⟨x.1, h⟩ a else 0) ^ 2 = _
      rw [dite_eq_left x.2]
    have h3 := hquad (sechExt S ω.2)
    have h4 := hκ (sechExt S ω.2)
    have h5 : ∑ x, ∑ a, (|C| * |ω.2 x a| - c / 4 * ω.2 x a ^ 2) =
        |C| * 𝒟.secAbs (m := m) (sechExt S ω.2) - c / 4 * 𝒟.exSq m Pt (sechExt S ω.2) := by
      rw [hext, hsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [h5]
    have h6 : 0 ≤ 𝒟.secAbs (m := m) (sechExt S ω.2) := Finset.sum_nonneg fun p _ => abs_nonneg _
    have h7 : C * (1 + 𝒟.secAbs (m := m) (sechExt S ω.2)) ≤ |C| * (1 + 𝒟.secAbs (m := m) (sechExt S ω.2)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    change C * (1 + 𝒟.secAbs (m := m) (sechExt S ω.2)) + κ * 𝒟.exSq m Pt (sechExt S ω.2) -
      1 / 2 * 𝒟.exQuad m Pt (sechExt S ω.2) ≤ _
    nlinarith
  have hne : NeZero ((M.productHaar (TorusSite (m * 𝒟.L))).prod
      (volume : Measure ({z // z ∈ S} → Fin M.dim → ℝ))) := by
    refine ⟨fun h0 => ?_⟩
    have h1 := congrArg (fun ν : Measure _ => ν (Set.univ ×ˢ Set.univ)) h0
    simp only [Measure.prod_prod, measure_univ, one_mul, Measure.coe_zero, Pi.zero_apply] at h1
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h1
  have hpos : 0 < ∫ ω : TorusConfig M (m * 𝒟.L) × ({z // z ∈ S} → Fin M.dim → ℝ), F (ω.1, sechExt S ω.2)
      ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod volume) := integral_exp_pos hint
  by_contra hni
  rw [integral_undef hni] at hchange
  have h2π : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hdet : 0 < (Real.sqrt (𝒟.exCov m Pt).det)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hC.det_pos)
  exact absurd hchange (mul_pos (mul_pos (pow_pos h2π _) (pow_pos hdet _)) hpos).ne

/-! ### The letters with growth -/

lemma sec_exp_sub_one (y : ℝ) : |Real.exp y - 1| ≤ Real.exp |y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg (by linarith [Real.one_le_exp hy]), abs_of_nonneg hy]; linarith
  · rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hy])]
    linarith [Real.exp_pos y, Real.one_le_exp (abs_nonneg y)]

lemma sec_lin_bound (h : 𝒟.SecOK) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (x : TorusSite (m * 𝒟.L)) :
    Measurable (fun ω : 𝒟.SecPt m => 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 (.lin x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : 𝒟.SecPt m, |𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 (.lin x)| ≤
        Real.exp (C * (1 + 𝒟.secAbs (m := m) ω.2)) := by
  have hg : ∀ a, SecBdd fun u : TorusConfig M (m * 𝒟.L) =>
      if x ∈ 𝒟.hole m Pt then (0 : ℝ) else 𝒟.gradRow m (𝒟.statRow m Pt V u) x a := by
    intro a
    refine SecBdd.ite_const (fun _ => SecBdd.const 0) fun _ => ?_
    unfold gradRow
    exact SecBdd.sum _ fun i _ => (sec_bdd_stat h Pt V i a).const_mul _
  choose K hK0 hK using fun a => (hg a).exists_nonneg
  constructor
  · refine Measurable.sub (Measurable.exp (Measurable.neg (measurable_const.mul
      (Finset.measurable_sum _ fun a _ => ?_)))) measurable_const
    exact ((sec_meas_field (x, a)).comp measurable_snd).mul ((hg a).1.comp measurable_fst)
  · refine ⟨Real.sqrt 𝒟.b * ∑ a, K a, mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun a _ => hK0 a),
      fun ω => ?_⟩
    refine (sec_exp_sub_one _).trans (Real.exp_le_exp.2 ?_)
    rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Real.sqrt_nonneg _)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, mul_comm]
    refine mul_le_mul (hK a ω.1) ?_ (abs_nonneg _) (hK0 a)
    have h1 : |ω.2 (x, a)| ≤ 𝒟.secAbs (m := m) ω.2 :=
      Finset.single_le_sum (f := fun p => |ω.2 p|) (fun p _ => abs_nonneg _) (Finset.mem_univ (x, a))
    linarith

lemma sec_quad_bound (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (J : Finset (TorusSite (m * 𝒟.L))) :
    Measurable (fun ω : 𝒟.SecPt m => 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 (.quad J)) ∧
      ∀ ω : 𝒟.SecPt m, |𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 (.quad J)| ≤ Real.exp |𝒟.quadAt m Pt ω.2 J| := by
  constructor
  · refine Measurable.sub (Measurable.exp ?_) measurable_const
    unfold quadAt
    refine measurable_const.mul (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
      measurable_const.mul (Finset.measurable_sum _ fun a _ => ?_))
    exact ((sec_meas_field _).comp measurable_snd).mul ((sec_meas_field _).comp measurable_snd)
  · exact fun ω => sec_exp_sub_one _

/-- The growth of the quadratic letters. -/
noncomputable def secGrow (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L) :
    Atom m 𝒟.L → ℝ
  | .quad J => |𝒟.quadAt m Pt Z J|
  | _ => 0

lemma sec_grow_nonneg (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L) (α : Atom m 𝒟.L) :
    0 ≤ 𝒟.secGrow m Pt Z α := by
  cases α with
  | quad J => exact abs_nonneg _
  | _ => exact le_rfl

/-- The growth of all quadratic letters together. -/
lemma sec_grow_sum (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L) (A : Finset (Atom m 𝒟.L)) :
    ∑ α ∈ A, 𝒟.secGrow m Pt Z α ≤ ∑ J, |𝒟.quadAt m Pt Z J| := by
  refine (Finset.sum_le_univ_sum_of_nonneg fun α => sec_grow_nonneg Pt Z α).trans (le_of_eq ?_)
  have hinj : Function.Injective (Atom.quad (m := m) (L := 𝒟.L)) := fun J J' hJ => by injection hJ
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨Atom.quad, hinj⟩)), Finset.sum_map]
  · rfl
  · intro α _ hα
    cases α with
    | quad J => exact absurd (Finset.mem_map_of_mem ⟨Atom.quad, hinj⟩ (Finset.mem_univ J)) hα
    | _ => rfl

/-- Every atom is measurable and has at most exponential growth, up to the quadratic letters. -/
lemma sec_atom_growth (h : 𝒟.SecOK) (hm : 𝒟.Period m) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (α : Atom m 𝒟.L) :
    Measurable (fun ω : 𝒟.SecPt m => 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : 𝒟.SecPt m, |𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α| ≤
        Real.exp (C * (1 + 𝒟.secAbs (m := m) ω.2) + 𝒟.secGrow m Pt ω.2 α) := by
  have habs : ∀ ω : 𝒟.SecPt m, 0 ≤ 𝒟.secAbs (m := m) ω.2 := fun ω => Finset.sum_nonneg fun p _ => abs_nonneg _
  by_cases hl : ∃ x, α = .lin x
  · obtain ⟨x, rfl⟩ := hl
    obtain ⟨h1, C, hC0, hC⟩ := sec_lin_bound h Pt V tag x
    exact ⟨h1, C, hC0, fun ω => (hC ω).trans (le_of_eq (by rw [show 𝒟.secGrow m Pt ω.2 (.lin x) = 0 from rfl,
      add_zero]))⟩
  · by_cases hqd : ∃ J, α = .quad J
    · obtain ⟨J, rfl⟩ := hqd
      obtain ⟨h1, h2⟩ := sec_quad_bound Pt V tag J
      exact ⟨h1, 0, le_rfl, fun ω => (h2 ω).trans (le_of_eq (by rw [zero_mul, zero_add]; rfl))⟩
    · push Not at hl hqd
      have hb := sec_bdd_atom h Pt V tag hm α hl hqd
      obtain ⟨C, hC0, hC⟩ := hb.exists_nonneg
      refine ⟨hb.1, C, hC0, fun ω => (hC ω).trans ?_⟩
      have h1 := sec_grow_nonneg (𝒟 := 𝒟) Pt ω.2 α
      have h2 := mul_nonneg hC0 (habs ω)
      calc C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- A product of atoms. -/
lemma sec_prod_growth (h : 𝒟.SecOK) (hm : 𝒟.Period m) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (A : Finset (Atom m 𝒟.L)) :
    Measurable (fun ω : 𝒟.SecPt m => ∏ α ∈ A, 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : 𝒟.SecPt m, |∏ α ∈ A, 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α| ≤
        Real.exp (C * (1 + 𝒟.secAbs (m := m) ω.2) + ∑ α ∈ A, 𝒟.secGrow m Pt ω.2 α) := by
  choose hmeas K hK0 hK using sec_atom_growth h hm Pt V tag
  refine ⟨Finset.measurable_prod _ fun α _ => hmeas α, ∑ α ∈ A, K α, Finset.sum_nonneg fun α _ => hK0 α,
    fun ω => ?_⟩
  rw [Finset.abs_prod, Finset.sum_mul, ← Finset.sum_add_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun α _ => abs_nonneg _) fun α _ => hK α ω

/-- **Integrability of a family.** -/
theorem sec_integrable (h : 𝒟.SecOK) (w : 𝒟.SecWin m) (hm : 𝒟.Period m) (Pt : Finset (Seed m 𝒟.L))
    (C A : Finset (Atom m 𝒟.L)) (hC : ∀ α ∈ C, α.IsCov) (_hA : ∀ α ∈ A, 𝒟.SecLetter m Pt α) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    Integrable (𝒟.secInt m Pt C A V tag) ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) := by
  have hcore := sec_bdd_core h Pt V tag (covBonds C)
  obtain ⟨K₁, hK₁0, hK₁⟩ := hcore.exists_nonneg
  obtain ⟨hm₂, K₂, hK₂0, hK₂⟩ := sec_prod_growth h hm Pt V tag C
  obtain ⟨hm₃, K₃, hK₃0, hK₃⟩ := sec_prod_growth h hm Pt V tag A
  obtain ⟨κ, -, hκ1, hκ2⟩ := w.small Pt
  have hdom := (sec_int_dom w Pt (K₂ + K₃) hκ2).const_mul K₁
  refine hdom.mono' ((hcore.1.mul hm₂).mul hm₃).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have hC0 : ∑ α ∈ C, 𝒟.secGrow m Pt ω.2 α = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    have hc := hC α hα
    cases α with
    | covB x X D s g => rfl
    | covW X D => rfl
    | _ => exact absurd hc not_false
  have h2 := hK₂ ω
  have h3 := hK₃ ω
  rw [hC0, add_zero] at h2
  have h4 : ∑ α ∈ A, 𝒟.secGrow m Pt ω.2 α ≤ κ * 𝒟.exSq m Pt ω.2 := (sec_grow_sum Pt ω.2 A).trans (hκ1 ω.2)
  rw [Real.norm_eq_abs]
  unfold secInt
  rw [abs_mul, abs_mul, mul_assoc]
  refine mul_le_mul (hK₁ ω) ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK₁0
  refine (mul_le_mul h2 h3 (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end GasData

end PCMMassGap
