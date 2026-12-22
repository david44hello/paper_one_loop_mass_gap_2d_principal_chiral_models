-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededKer30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGaps30B
import Mathlib

/-!
# Section 3, families with seeds: the derivative bound

`v1.tex` lines 1079-1098, 1115-1130, `[SharpO4, (5.28), Corollary D.2]`. The change of variables turns the weight of a family into
an integral over a fixed measure, whose integrand is smooth in the output spins. Then one differentiates under the integral,
changes the variables back, and takes the Gaussian mean.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-- Two functions that agree near a point have the same normalized derivatives there. -/
lemma see_c8_congr {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {S : Type*}
    {dist : S → ℝ} {t C : ℝ} {dom : Set (S → M.G)} {V₀ : S → M.G} {f f' : (S → M.G) → ℝ}
    (hdom : ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ V₀ ∈ dom)
    (hff : ∀ V ∈ dom, f V = f' V) (h : C8Bound M T dist t {V₀} f' C) : C8Bound M T dist t {V₀} f C := by
  intro r v hv q hq
  obtain rfl : q = V₀ := hq
  obtain ⟨h1, h2⟩ := h r v hv q rfl
  have he : (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) =ᶠ[𝓝 0] fun θ => f' (moveCfg M T v θ q) := by
    filter_upwards [hdom r v] with θ hθ using hff _ hθ
  refine ⟨h1.congr_of_eventuallyEq he, fun hr => ?_⟩
  rw [(he.iteratedFDeriv ℝ r).eq_of_nhds]
  exact h2 hr

/-- **Differentiation under the integral with a pointwise bound at every configuration.** -/
lemma see_c8_skeleton {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    {S : Type*} [Fintype S] {dist : S → ℝ} (hdist : ∀ x, 0 ≤ dist x) {t C C₁ cst : ℝ} (ht : 0 < t) (hcst : 0 < cst)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {dom : Set (S → M.G)} {V₀ : S → M.G}
    (hdom : ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ V₀ ∈ dom)
    (hV₀ : V₀ ∈ dom) {I : (S → M.G) → ℝ} {f G : (S → M.G) → Ω → ℝ} (hI : ∀ V ∈ dom, I V = cst * ∫ ω, f V ω ∂ν)
    (hm : ∀ V, Measurable (f V)) (hjet : ∀ V ∈ dom, ∀ ω, C8Bound M T dist t {V} (fun V => f V ω) (G V ω))
    (hG : ∀ V ω, G V ω ≤ C₁) (hGi : Integrable (G V₀) ν) (hC : cst * ∫ ω, G V₀ ω ∂ν ≤ C) :
    C8Bound M T dist t {V₀} I C := by
  have hmain : C8Bound M T dist t {V₀} (fun V => ∫ ω, f V ω ∂ν) (∫ ω, G V₀ ω ∂ν) := by
    refine see_c8_integral hT ht hdist (dom := dom) hdom (fun V _ => (hm V).aestronglyMeasurable)
      (g₁ := fun _ => C₁) (fun ω => ?_) (integrable_const _) (fun ω => hjet V₀ hV₀ ω) hGi
    intro r v hv q hq
    obtain ⟨h19, h20⟩ := hjet q hq ω r v hv q rfl
    exact ⟨h19, fun hr => (h20 hr).trans (hG q ω)⟩
  refine see_c8_congr (dom := dom) hdom hI ?_
  refine (hmain.const_mul cst).weaken subset_rfl ?_
  rw [abs_of_pos hcst]
  exact hC

section

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- The new field vanishes on the frozen sites. -/
lemma see_ext_fld (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L) :
    𝒟.seeExt m Pt (𝒟.seeFld m Pt A V u Z) = 𝒟.seeFld m Pt A V u Z := by
  ext xa
  show (if xa.1 ∈ 𝒟.hole m Pt then (0 : ℝ) else 𝒟.seeFld m Pt A V u Z xa) = 𝒟.seeFld m Pt A V u Z xa
  split_ifs with h
  · show 0 = if xa.1 ∈ 𝒟.hole m Pt then (0 : ℝ) else _
    rw [ite_eq_left h]
  · rfl

lemma see_ext_meas (Pt : Finset (Seed m 𝒟.L)) : Measurable (𝒟.seeExt m Pt) := by
  unfold GasData.seeExt
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun xa => ?_)
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply xa).comp (WithLp.measurable_ofLp 2 _)

lemma see_ref_prob : IsProbabilityMeasure (𝒟.seeRefLaw m) := by
  unfold GasData.seeRefLaw
  exact (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).mpr inferInstance

end

section

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- The conclusion of `see_swap` for one constant. -/
def GasData.SeeSwapAt (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
    (A : Finset (TorusSite (m * 𝒟.L))) (cst : ℝ) : Prop :=
  ∀ (V : TorusConfig M m) (F : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L → ℝ), Measurable F →
    (∀ (u u' : TorusConfig M (m * 𝒟.L)) (Z Z' : GasData.Field M m 𝒟.L), (∀ x ∈ 𝒟.hole m Pt, u x = u' x) →
      (∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) → F (u, Z) = F (u', Z')) →
    (∀ ω, F ω ≠ 0 → ∀ x ∈ A, ‖𝒟.ang m Pt V ω.1 ω.2 x‖ < 𝒟.chart.r₀) →
    Integrable F ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) →
      Integrable (fun ω => 𝒟.seeWgt m Pt A V ω.1 ω.2 * F (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2))
        ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) ∧
      ∫ ω, F ω ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) =
        cst * ∫ ω, 𝒟.seeWgt m Pt A V ω.1 ω.2 * F (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2)
          ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m))

/-- The integrand of a family, before the change of variables. -/
noncomputable def GasData.seeInt (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Γ : Finset (Atom m 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (V : TorusConfig M m)
    (ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) : ℝ :=
  𝒟.coreVal m (4 * 𝒟.t') (patOf Γ) (covBonds Γ) V ω.1 tag ω.2 *
    ∏ α ∈ Γ, 𝒟.atomVal m (4 * 𝒟.t') (patOf Γ) V ω.1 tag ω.2 α

lemma see_int_meas (h : SeeReg K 𝒟) (hm : 𝒟.Period m) (Γ : Finset (Atom m 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (V : TorusConfig M m) : Measurable (𝒟.seeInt m Γ tag V) :=
  (see_meas_core h m _ _ _ V tag).mul (Finset.measurable_fun_prod _ fun α _ => see_meas_atom h m hm _ _ V tag α)

lemma see_ker_eq (Γ : Finset (Atom m 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (V : TorusConfig M m) :
    𝒟.seeKer m Γ tag V = fun ω => 𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2 *
      𝒟.seeInt m Γ tag V (ω.1, 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2) := rfl

lemma see_ker_meas (h : SeeReg K 𝒟) (hm : 𝒟.Period m) (Γ : Finset (Atom m 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (V : TorusConfig M m) : Measurable (𝒟.seeKer m Γ tag V) := by
  obtain ⟨h17, h18⟩ := see_meas_fld h m (patOf Γ) (𝒟.seeRd m Γ) V
  have h19 : Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L =>
      𝒟.seeInt m Γ tag V (ω.1, 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2) :=
    (see_int_meas m h hm Γ tag V).comp (measurable_fst.prodMk h17)
  rw [see_ker_eq]
  exact h18.mul h19

/-- The change of variables for the integrand of a family. -/
lemma see_int_swap (h : SeeReg K 𝒟) (hr : 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell) (hm : 𝒟.Period m) {Γ : Finset (Atom m 𝒟.L)}
    {cst : ℝ} (hswap : 𝒟.SeeSwapAt m (patOf Γ) (𝒟.seeRd m Γ) cst) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (V : TorusConfig M m)
    (hi : Integrable (𝒟.seeInt m Γ tag V) ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m (patOf Γ)))) :
    ∫ ω, 𝒟.seeInt m Γ tag V ω ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m (patOf Γ))) =
      cst * ∫ ω, 𝒟.seeKer m Γ tag V ω ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) := by
  refine (hswap V _ (see_int_meas m h hm Γ tag V) (fun u u' Z Z' hu hZ => ?_) (fun ω hne x hx => ?_) hi).2
  · obtain ⟨e1, e2⟩ := see_reads h m (4 * 𝒟.t') (patOf Γ) (covBonds Γ) V tag hu hZ
    exact congrArg₂ (· * ·) e1 (Finset.prod_congr rfl fun α _ => e2 α)
  · exact see_small_chart h hr _ (see_attached h m _ V ω.1 tag ω.2 hne x hx).le

/-- The polynomial and growth factor on the region of small angles, before the change of variables. -/
noncomputable def GasData.seeCap (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Γ : Finset (Atom m 𝒟.L))
    (V : TorusConfig M m) (ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) : ℝ :=
  if ∀ x ∈ 𝒟.seeRd m Γ, ∑ a, 𝒟.ang m (patOf Γ) V ω.1 ω.2 x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2 then
    𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) ω.2) else 0

lemma see_cap_meas (h : SeeReg K 𝒟) (Γ : Finset (Atom m 𝒟.L)) (V : TorusConfig M m) :
    Measurable (𝒟.seeCap m Γ V) := by
  refine Measurable.ite ?_ ((see_tail_meas m Γ).1.comp ((see_ext_meas m (patOf Γ)).comp measurable_snd))
    measurable_const
  have h9 : {ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L | ∀ x ∈ 𝒟.seeRd m Γ,
      ∑ a, 𝒟.ang m (patOf Γ) V ω.1 ω.2 x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2} =
      ⋂ x ∈ 𝒟.seeRd m Γ, {ω | ∑ a, 𝒟.ang m (patOf Γ) V ω.1 ω.2 x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2} := by ext ω; simp
  rw [h9]
  exact Finset.measurableSet_biInter _ fun x _ => measurableSet_le
    (Finset.measurable_fun_sum _ fun a _ => (see_meas_ang m h (patOf Γ) V x a).pow_const 2) measurable_const

lemma see_cap_norm (Γ : Finset (Atom m 𝒟.L)) (V : TorusConfig M m)
    (ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) :
    ‖𝒟.seeCap m Γ V ω‖ ≤ 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) ω.2) := by
  have h8 := (see_tail_meas m Γ).2 (𝒟.seeExt m (patOf Γ) ω.2)
  unfold GasData.seeCap
  split_ifs
  · rw [Real.norm_of_nonneg (by linarith)]
  · rw [norm_zero]; linarith

/-- The bound of the integrand is the image of `seeCap`. -/
lemma see_cap_ker (h : SeeReg K 𝒟) (Γ : Finset (Atom m 𝒟.L)) (V : TorusConfig M m) (top : ℝ)
    (ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) :
    (if 𝒟.SeeOnA m (𝒟.seeRd m Γ) V ω.1 then top * (𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2 *
      𝒟.seeTail m Γ (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2)) else 0) =
    top * (𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2 *
      𝒟.seeCap m Γ V (ω.1, 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2)) := by
  have hb : 0 < 𝒟.b := by
    have h1 := h.b_lo
    rw [h.H_eq] at h1
    linarith [Real.exp_pos 𝒟.ell]
  by_cases hW : ∀ x ∈ 𝒟.seeRd m Γ, 𝒟.seeSpin m V ω.1 x ∈ 𝒟.chart.W₀
  · have hiff : 𝒟.SeeOnA m (𝒟.seeRd m Γ) V ω.1 ↔ ∀ x ∈ 𝒟.seeRd m Γ,
        ∑ a, 𝒟.ang m (patOf Γ) V ω.1 (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2) x a ^ 2 ≤
          2 * (𝒟.R * 𝒟.t) ^ 2 := by
      refine forall₂_congr fun x hx => ?_
      rw [see_ang_fld m hb hx (Finset.mem_filter.mp hx).2.1]
      exact ⟨fun h13 => h13.2, fun h13 => ⟨hW x hx, h13⟩⟩
    unfold GasData.seeCap
    by_cases hon : 𝒟.SeeOnA m (𝒟.seeRd m Γ) V ω.1
    · rw [ite_eq_left hon, ite_eq_left (hiff.mp hon), see_ext_fld]
    · rw [ite_eq_right hon, ite_eq_right fun h14 => hon (hiff.mpr h14), mul_zero, mul_zero]
  · have hon : ¬𝒟.SeeOnA m (𝒟.seeRd m Γ) V ω.1 := fun h15 => hW fun x hx => (h15 x hx).1
    have hw : 𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2 = 0 := by
      unfold GasData.seeWgt; rw [ite_eq_right hW]
    rw [ite_eq_right hon, hw, zero_mul, mul_zero]

/-- The change of variables for the bound of the integrand. -/
lemma see_cap_swap (h : SeeReg K 𝒟) (hr : 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell) {Γ : Finset (Atom m 𝒟.L)}
    {cst : ℝ} (hswap : 𝒟.SeeSwapAt m (patOf Γ) (𝒟.seeRd m Γ) cst) (V : TorusConfig M m)
    (hi : Integrable (fun Z => 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) Z)) (𝒟.law m (patOf Γ))) :
    Integrable (fun ω => 𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2 *
        𝒟.seeCap m Γ V (ω.1, 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2))
      ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) ∧
    cst * ∫ ω, 𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2 *
        𝒟.seeCap m Γ V (ω.1, 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2)
      ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) ≤
      ∫ Z, 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) Z) ∂(𝒟.law m (patOf Γ)) := by
  have hprobL : IsProbabilityMeasure (𝒟.law m (patOf Γ)) := by unfold GasData.law; infer_instance
  have hi2 := hi.comp_snd (M.productHaar (TorusSite (m * 𝒟.L)))
  have hHi : Integrable (𝒟.seeCap m Γ V) ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m (patOf Γ))) :=
    hi2.mono' (see_cap_meas m h Γ V).aestronglyMeasurable (Filter.Eventually.of_forall (see_cap_norm m Γ V))
  obtain ⟨hs1, hs2⟩ := hswap V _ (see_cap_meas m h Γ V) (fun u u' Z Z' hu hZ => by
    have h10 : 𝒟.seeExt m (patOf Γ) Z = 𝒟.seeExt m (patOf Γ) Z' := by
      ext xa
      show (if xa.1 ∈ 𝒟.hole m (patOf Γ) then (0 : ℝ) else Z xa) =
        if xa.1 ∈ 𝒟.hole m (patOf Γ) then (0 : ℝ) else Z' xa
      split_ifs with h11
      · rfl
      · exact hZ xa.1 h11 xa.2
    unfold GasData.seeCap
    simp only [see_ang_reads m (patOf Γ) V hu hZ, h10]) (fun ω hne x hx => by
    by_contra hcon
    refine hne ?_
    unfold GasData.seeCap
    exact ite_eq_right fun h12 => hcon (see_small_chart h hr _ (h12 x hx))) hHi
  refine ⟨hs1, ?_⟩
  rw [← hs2]
  calc _ ≤ ∫ ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L, 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) ω.2)
        ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m (patOf Γ))) :=
        integral_mono hHi hi2 fun ω => (le_abs_self _).trans (see_cap_norm m Γ V ω)
    _ = _ := by
        rw [integral_fun_snd (f := fun Z => 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) Z))]
        simp

end

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hM hT hd0 hd0_lt hσ in
/-- **The derivative bound at one configuration**, for one value of the tags, before the comparison of the scales. -/
theorem see_deriv_raw : ∃ (c : ℝ) (k : ℕ), 0 < c ∧ GasRegime M hM T ch K d0 σ fun 𝒟 =>
    ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → IsSuppConnected (𝒟.supp m) Γ →
      outInv Γ = ∅ → (∀ α ∈ Γ, 𝒟.maj m α ≠ 0) → ∀ O ∈ 𝒟.hull m Γ, ∀ (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
      (V₀ : TorusConfig M m), SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V₀ →
        C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t' {V₀}
          (fun V => ∫ ω, 𝒟.seeInt m Γ tag V ω
              ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m (patOf Γ))))
          (𝒟.seeTop m c k Γ * 2 ^ 𝒟.seeGrowNum m Γ) := by
  obtain ⟨c, k₁, hc, h1⟩ := see_ker_jet M hM T hT ch K hd0 hd0_lt hσ
  obtain ⟨k₂, h2⟩ := see_moment M hM T hT ch K (d0 := d0) (σ := σ)
  obtain ⟨c', hc', h3⟩ := see_point_sup M hM T hT ch K hd0 hd0_lt hσ
  refine ⟨c, k₁ + k₂, hc, ?_⟩
  refine (((h1.and h2).and (h3.and (see_growth M hM T hT ch K))).and (((see_reg hT).and (see_dom M hM T hT ch K)).and
    (((see_swap M hM T hT ch K).and (see_const (fun 𝒟 => 𝒟.chart.r₀⁻¹) fun _ _ _ _ _ _ _ => rfl))))).mono ?_
  rintro 𝒟 ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨hreg, h5⟩, h6, h7⟩ m _ hm Γ hAdm hconn hout hlive O hO tag V₀ hV₀
  have hprob := see_ref_prob (𝒟 := 𝒟) m
  have hprobL : IsProbabilityMeasure (𝒟.law m (patOf Γ)) := by unfold GasData.law; infer_instance
  obtain ⟨cst, hcst, hswap⟩ := h6 m hm (patOf Γ) (𝒟.seeRd m Γ) fun x hx => (Finset.mem_filter.mp hx).2.1
  have hswap' : 𝒟.SeeSwapAt m (patOf Γ) (𝒟.seeRd m Γ) cst := hswap
  obtain ⟨M₁, hM₁0, hM₁⟩ := h5 m hm Γ hlive
  obtain ⟨hmom1, hmom2⟩ := h2 m hm Γ hlive
  have ht'0 : 0 < 𝒟.t' := by
    have hell : 100 ≤ 𝒟.ell := hreg.ell_ge
    have hp0 : 0 < 𝒟.p := lt_of_lt_of_le (by positivity) hreg.p_lo
    have ht0 : 0 < 𝒟.t := by rw [hreg.t_eq]; exact mul_pos (Real.exp_pos _) hp0
    have := hreg.t_le; linarith
  have htop0 : 0 ≤ 𝒟.seeTop m c k₁ Γ := by
    unfold GasData.seeTop
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun α _ => see_size_nonneg hreg m α))
      (by positivity)
  obtain ⟨hs1, hs2⟩ := see_cap_swap m hreg h7 hswap' V₀ hmom1
  refine see_c8_skeleton hreg.frame (fun x => Nat.cast_nonneg _) ht'0 hcst
    (dom := {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V}) (f := 𝒟.seeKer m Γ tag)
    (ν := (M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) (C₁ := 𝒟.seeTop m c k₁ Γ * M₁)
    (fun r v => see_small_open hreg.frame hV₀ v) hV₀ (fun V hV => ?_) (fun V => see_ker_meas m hreg hm Γ tag V)
    (fun V hV ω => h1 m hm Γ hAdm hconn hout hlive O hO tag V hV ω) (fun V ω => ?_) ?_ ?_
  · refine see_int_swap m hreg h7 hm hswap' tag V ?_
    obtain ⟨hint, -⟩ := h4 m hm (patOf Γ) Γ hlive
    refine Integrable.mono' ((hint.comp_snd (M.productHaar (TorusSite (m * 𝒟.L)))).const_mul
      (Real.exp (-(c' * 𝒟.p ^ 2 * (patOf Γ).card)) * ∏ α ∈ Γ, 𝒟.seeSize m α))
      (see_int_meas m hreg hm Γ tag V).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    refine h3 m hm Γ hAdm (4 * 𝒟.t') (Or.inr rfl) V (fun e he => ?_) (fun e he1 he2 _ => (hV e he1 he2).le) tag ω
    rw [hout] at he; exact absurd he (Finset.notMem_empty e)
  · split_ifs with hon
    · exact mul_le_mul_of_nonneg_left (hM₁ V ω.1 ω.2 hon).2 htop0
    · exact mul_nonneg htop0 hM₁0
  · simp_rw [see_cap_ker m hreg Γ V₀ (𝒟.seeTop m c k₁ Γ)]
    exact hs1.const_mul _
  · simp_rw [see_cap_ker m hreg Γ V₀ (𝒟.seeTop m c k₁ Γ)]
    rw [integral_const_mul]
    have h20 := mul_le_mul_of_nonneg_left (hs2.trans hmom2) htop0
    refine le_trans (le_of_eq (by ring)) (h20.trans (le_of_eq ?_))
    have hr : ∀ a b x y g : ℝ, a * b * x * (y * g) = a * b * (x * y) * g := by intros; ring
    unfold GasData.seeTop
    rw [hr, ← pow_add]

/-- The exponent of the polynomial losses may be taken as large as one likes. -/
lemma see_D_ge {hM : IsSimpleNonAbelianModel M} (n : ℕ) : GasRegime M hM T ch K d0 σ fun 𝒟 => n ≤ 𝒟.D :=
  ⟨1, n, one_pos, fun _ _ _ hD _ _ _ => ⟨16, le_rfl, fun _ _ _ _ _ _ _ _ _ => ⟨0, 0, fun _ _ _ _ =>
    ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => hD⟩⟩⟩⟩

include hM hT hd0 hd0_lt hσ in
/-- **The derivative bound** of a family with input or observation seeds and without output seeds. -/
theorem see_deriv_bound : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → IsSuppConnected (𝒟.supp m) Γ → patOf Γ ≠ ∅ → outInv Γ = ∅ →
      ∀ O ∈ 𝒟.hull m Γ, C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t'
        {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V} (𝒟.phi m (4 * 𝒟.t') Γ) (𝒟.famBound m Γ) := by
  obtain ⟨c, k, hc, h1⟩ := see_deriv_raw M hM T hT ch K hd0 hd0_lt hσ
  refine ((h1.and (see_sup_bound M hM T hT ch K hd0 hd0_lt hσ)).and (((see_reg hT).and
    (see_const (fun _ => ((k : ℝ) + 2) / c) fun _ _ _ _ _ _ _ => rfl)).and (see_D_ge M T ch K k))).mono ?_
  rintro 𝒟 ⟨⟨h1, h2⟩, ⟨hreg, hcst⟩, hD⟩ m _ hm Γ hAdm hconn hPt hout O hO
  have hopen : ∀ V ∈ {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V}, ∀ (r : ℕ)
      (v : Fin r → TorusSite m → Fin M.dim → ℝ), ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ),
      moveCfg M 𝒟.T v θ V ∈ {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V} := fun V hV r v =>
    see_small_open hreg.frame hV v
  have hprod0 : 0 ≤ ∏ α ∈ Γ, 𝒟.maj m α := Finset.prod_nonneg fun α _ => see_maj_nonneg hreg m α
  -- it is enough to argue at one configuration
  suffices hone : ∀ V₀ ∈ {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V},
      C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t' {V₀} (𝒟.phi m (4 * 𝒟.t') Γ) (𝒟.famBound m Γ) from
    fun r v hv q hq => hone q hq r v hv q rfl
  intro V₀ hV₀
  by_cases hlive : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0
  swap
  · push Not at hlive
    obtain ⟨α, hα, h0⟩ := hlive
    have hz : ∀ V ∈ {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V}, 𝒟.phi m (4 * 𝒟.t') Γ V = (fun _ => 0) V := by
      intro V hV
      have h3 := h2 m hm Γ hAdm hPt (4 * 𝒟.t') (Or.inr rfl) V
        (fun e he => by rw [hout] at he; exact absurd he (Finset.notMem_empty e))
        (fun e he1 he2 _ => (hV e he1 he2).le)
      rw [Finset.prod_eq_zero hα h0] at h3
      exact abs_eq_zero.mp (le_antisymm h3 (abs_nonneg _))
    refine see_c8_congr (hopen V₀ hV₀) hz (C8Bound.zero ?_)
    unfold GasData.famBound
    exact mul_nonneg (by positivity) hprod0
  -- the sum over the tags
  have hsum := C8Bound.sum (M := M) (T := 𝒟.T) (dist := fun x => (torusSiteDist m O x : ℝ)) (t := 𝒟.t') (dom := {V₀})
    Finset.univ (fun tag _ => (h1 m hm Γ hAdm hconn hout hlive O hO tag V₀ hV₀).const_mul
      (∏ Y, 𝒟.spec.b_wt (tag Y)))
  have hphi : 𝒟.phi m (4 * 𝒟.t') Γ = fun V => ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L,
      (∏ Y, 𝒟.spec.b_wt (tag Y)) * ∫ ω, 𝒟.seeInt m Γ tag V ω
          ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m (patOf Γ))) := by
    funext V; unfold GasData.phi; rw [ite_eq_left hAdm]; rfl
  refine (hsum.congr hphi).weaken subset_rfl ?_
  have hw : ∀ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, |∏ Y, 𝒟.spec.b_wt (tag Y)| = ∏ Y, 𝒟.spec.b_wt (tag Y) :=
    fun tag => abs_of_nonneg (Finset.prod_nonneg fun Y _ => 𝒟.spec.hb_nonneg _)
  simp_rw [hw]
  rw [← Finset.sum_mul, GasData.sum_tag_weights, one_mul]
  -- the reserve pays all powers of `exp p`
  have hell : 100 ≤ 𝒟.ell := hreg.ell_ge
  have hp1 : 𝒟.ell ≤ 𝒟.p := (le_self_pow₀ (by linarith) (by norm_num)).trans hreg.p_lo
  have hcp : (k : ℝ) + 2 ≤ c * 𝒟.p := by
    have := (div_le_iff₀ hc).mp (hcst.trans hp1); linarith
  set n : ℝ := ((patOf Γ).card : ℝ) with hn
  have hn1 : 1 ≤ n := by
    have : 1 ≤ (patOf Γ).card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hPt)
    rw [hn]; exact_mod_cast this
  set s : ℝ := 1 + (𝒟.loadOf m Γ : ℝ) with hs
  have hs1 : 1 ≤ s := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by nlinarith [hreg.R_lo]
  have hexp : Real.exp (-(c * 𝒟.p ^ 2 * n)) * Real.exp 𝒟.p ^ k * Real.exp (2 * 𝒟.p * n) ≤ 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hp0 : 0 ≤ 𝒟.p := by linarith
    have h4 : (k : ℝ) * 𝒟.p ≤ k * 𝒟.p * n := le_mul_of_one_le_right (mul_nonneg hk0 hp0) hn1
    have h5 : ((k : ℝ) + 2) * (𝒟.p * n) ≤ c * 𝒟.p * (𝒟.p * n) :=
      mul_le_mul_of_nonneg_right hcp (mul_nonneg hp0 (by linarith))
    nlinarith
  calc 𝒟.seeTop m c k Γ * 2 ^ 𝒟.seeGrowNum m Γ
      = Real.exp (-(c * 𝒟.p ^ 2 * n)) * Real.exp 𝒟.p ^ k * s ^ k *
          (2 ^ 𝒟.seeGrowNum m Γ * ∏ α ∈ Γ, 𝒟.seeSize m α) := by unfold GasData.seeTop; rw [mul_pow]; ring
    _ ≤ Real.exp (-(c * 𝒟.p ^ 2 * n)) * Real.exp 𝒟.p ^ k * s ^ k *
          (Real.exp (2 * 𝒟.p * n) * ∏ α ∈ Γ, 𝒟.maj m α) :=
        mul_le_mul_of_nonneg_left (see_size_prod hreg m Γ) (by positivity)
    _ = (Real.exp (-(c * 𝒟.p ^ 2 * n)) * Real.exp 𝒟.p ^ k * Real.exp (2 * 𝒟.p * n)) *
          (s ^ k * ∏ α ∈ Γ, 𝒟.maj m α) := by ring
    _ ≤ 1 * (((𝒟.R : ℝ) ^ 𝒟.D * s ^ 𝒟.D) * ∏ α ∈ Γ, 𝒟.maj m α) := by
        refine mul_le_mul hexp (mul_le_mul_of_nonneg_right ?_ hprod0) (mul_nonneg (by positivity) hprod0) zero_le_one
        calc s ^ k ≤ s ^ 𝒟.D := pow_le_pow_right₀ hs1 hD
          _ ≤ (𝒟.R : ℝ) ^ 𝒟.D * s ^ 𝒟.D := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR1)
    _ = 𝒟.famBound m Γ := by unfold GasData.famBound; rw [one_mul]

end PCMMassGap
