-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededCovar30B
public import PCMMassGap.Proofs.SectionThreeGasSeededReads30B
public import PCMMassGap.Proofs.SectionThreeGasSeededChangeMarg30B
public import PCMMassGap.Proofs.SectionThreeGasSeededChangeChart30B
public import PCMMassGap.Proofs.SectionThreeGasSeededChangeLaw30B
import Mathlib

/-!
# Section 3, families with seeds: the change of variables

`v1.tex` lines 1088-1098, `[SharpO4, (5.28)]`.

* `seex_core`: the change of variables for functions with values in `[0, ∞]`.
* `see_swap`: the change of variables for integrable functions.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory Classical Function

/-- Measurability of a change of the coordinates in `A`. -/
lemma seex_upd_meas {S E Ω : Type*} [DecidableEq S] [MeasurableSpace E] [MeasurableSpace Ω] (A : Finset S)
    {f : Ω → S → E} {g : Ω → A → E} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => updateFinset (f ω) A (g ω) := by
  refine measurable_pi_iff.2 fun x => ?_
  by_cases hx : x ∈ A
  · simp only [seex_upd_mem hx]
    exact (measurable_pi_apply (⟨x, hx⟩ : A)).comp hg
  · simp only [seex_upd_notMem hx]
    exact (measurable_pi_apply x).comp hf

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-! ### 1. The new field and the density -/

lemma seex_quad_meas (Pt : Finset (Seed m 𝒟.L)) : Measurable fun W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ =>
    𝒟.seeQuad m Pt (𝒟.seeExt m Pt (seexF W)) := by
  have h1 : Measurable fun Z : Field M m 𝒟.L => 𝒟.seeQuad m Pt Z := by
    unfold seeQuad seePrec
    exact Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun a _ =>
      (seem_field (x, a)).mul (Finset.measurable_fun_sum _ fun y _ => measurable_const.mul (seem_field (y, a)))
  have h2 : Measurable fun Z : Field M m 𝒟.L => 𝒟.seeExt m Pt Z := by
    unfold seeExt
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun xa =>
      Measurable.ite (MeasurableSet.const _) measurable_const (seem_field xa))
  exact h1.comp (h2.comp seex_F_pres.measurable)

/-- The scaled angles of the spins on `A`. -/
noncomputable def seexT (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
    (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) :
    {x // x ∈ A} → Fin M.dim → ℝ :=
  fun x => Real.sqrt 𝒟.b • (𝒟.chart.psi (𝒟.seeSpin m V u x.1) - 𝒟.mean m Pt V u x.1)

lemma seex_T_meas (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m) :
    Measurable (𝒟.seexT m Pt A V) := by
  refine measurable_pi_iff.2 fun x => ?_
  have h1 : Measurable fun u : TorusConfig M (m * 𝒟.L) => 𝒟.chart.psi (𝒟.seeSpin m V u x.1) := by
    unfold seeSpin
    exact 𝒟.chart.psi_meas.comp ((measurable_pi_apply x.1).mul_const _)
  have h2 : Measurable fun u : TorusConfig M (m * 𝒟.L) => 𝒟.mean m Pt V u x.1 :=
    measurable_pi_iff.2 fun a => seem_mean Pt V x.1 a
  exact (h1.sub h2).const_smul (Real.sqrt 𝒟.b)

/-- The new field is the field with the scaled angles on `A`. -/
lemma seex_fld (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) :
    𝒟.seeFld m Pt A V u (seexF W) = 𝒟.seeExt m Pt (seexF (updateFinset W A (𝒟.seexT m Pt A V u))) := by
  ext ⟨x, a⟩
  unfold seeFld seeExt seexF
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true]
  · by_cases hA : x ∈ A
    · simp only [h, hA, ite_true, ite_false, seex_upd_mem hA]
      rfl
    · simp only [h, hA, ite_false, seex_upd_notMem hA]

/-- The Jacobian of the spins on `A`. -/
noncomputable def seexD (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (A : Finset (TorusSite (m * 𝒟.L)))
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) : ℝ :=
  if ∀ x : {x // x ∈ A}, 𝒟.seeSpin m V u x.1 ∈ 𝒟.chart.W₀ then
    (∏ x : {x // x ∈ A}, seexJ 𝒟.T (𝒟.chart.psi (𝒟.seeSpin m V u x.1)))⁻¹ else 0

lemma seex_D_meas (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m) : Measurable (𝒟.seexD m A V) := by
  have h1 : ∀ x : {x // x ∈ A}, Measurable fun u : TorusConfig M (m * 𝒟.L) => 𝒟.seeSpin m V u x.1 := fun x =>
    (measurable_pi_apply x.1).mul_const _
  unfold seexD
  refine Measurable.ite ?_ (Finset.measurable_fun_prod _ fun x _ =>
    seex_J_cont.measurable.comp (𝒟.chart.psi_meas.comp (h1 x))).inv measurable_const
  have h3 : {u : TorusConfig M (m * 𝒟.L) | ∀ x : {x // x ∈ A}, 𝒟.seeSpin m V u x.1 ∈ 𝒟.chart.W₀} =
      ⋂ x : {x // x ∈ A}, {u | 𝒟.seeSpin m V u x.1 ∈ 𝒟.chart.W₀} := by ext u; simp
  rw [h3]
  exact MeasurableSet.iInter fun x => h1 x 𝒟.chart.W₀_open.measurableSet

/-- The density is the Jacobian times a Gaussian weight. -/
lemma seex_wgt (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) :
    𝒟.seeWgt m Pt A V u Z = 𝒟.seexD m A V u *
      Real.exp (-(1 / 2 : ℝ) * 𝒟.seeQuad m Pt (𝒟.seeFld m Pt A V u Z) +
        (∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, Z (x, a) ^ 2) / (16 * 𝒟.ell)) := by
  unfold seeWgt seexD
  by_cases h : ∀ x ∈ A, 𝒟.seeSpin m V u x ∈ 𝒟.chart.W₀
  · rw [ite_eq_left h, ite_eq_left fun x : {x // x ∈ A} => h x.1 x.2,
      Finset.prod_coe_sort A fun x => seexJ 𝒟.T (𝒟.chart.psi (𝒟.seeSpin m V u x))]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun x hx => h' ⟨x, hx⟩, zero_mul]

lemma seex_D_nonneg (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) :
    0 ≤ 𝒟.seexD m A V u := by
  unfold seexD
  by_cases h : ∀ x : {x // x ∈ A}, 𝒟.seeSpin m V u x.1 ∈ 𝒟.chart.W₀
  · rw [ite_eq_left h]
    exact inv_nonneg.2 (Finset.prod_nonneg fun x _ => (𝒟.chart.det_pos _ (𝒟.chart.exp_psi _ (h x)).1).le)
  · rw [ite_eq_right h]

lemma seex_wgt_nonneg (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) : 0 ≤ 𝒟.seeWgt m Pt A V u Z := by
  rw [seex_wgt]
  exact mul_nonneg (seex_D_nonneg A V u) (Real.exp_pos _).le

/-- The density of the reference law and the density of the change of variables. The sites outside of `A` and of the
frozen sites lose their Gaussian weight. -/
lemma seex_wgt_ref (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L)))
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) :
    (∏ x, seexG (1 / (16 * 𝒟.ell)) (W x)) * ENNReal.ofReal (𝒟.seeWgt m Pt A V u (seexF W)) =
      (∏ x ∈ A ∪ 𝒟.hole m Pt, seexG (1 / (16 * 𝒟.ell)) (W x)) * (ENNReal.ofReal (𝒟.seexD m A V u) *
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
          𝒟.seeQuad m Pt (𝒟.seeExt m Pt (seexF (updateFinset W A (𝒟.seexT m Pt A V u))))))) := by
  rw [seex_wgt, seex_fld, ENNReal.ofReal_mul (seex_D_nonneg A V u), Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← Finset.prod_mul_prod_compl (A ∪ 𝒟.hole m Pt), Finset.compl_eq_univ_sdiff]
  have h1 : (∏ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), seexG (1 / (16 * 𝒟.ell)) (W x)) *
      ENNReal.ofReal (Real.exp ((∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt),
        ∑ a, (seexF W : Field M m 𝒟.L) (x, a) ^ 2) / (16 * 𝒟.ell))) = 1 := by
    unfold seexG
    rw [← ENNReal.ofReal_prod_of_nonneg fun x _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have h2 : ∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, (seexF W : Field M m 𝒟.L) (x, a) ^ 2 =
      ∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, W x a ^ 2 := rfl
    rw [h2, one_div, inv_mul_eq_div, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  calc _ = (∏ x ∈ A ∪ 𝒟.hole m Pt, seexG (1 / (16 * 𝒟.ell)) (W x)) * (ENNReal.ofReal (𝒟.seexD m A V u) *
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
          𝒟.seeQuad m Pt (𝒟.seeExt m Pt (seexF (updateFinset W A (𝒟.seexT m Pt A V u))))))) *
        ((∏ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), seexG (1 / (16 * 𝒟.ell)) (W x)) *
      ENNReal.ofReal (Real.exp ((∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt),
        ∑ a, (seexF W : Field M m 𝒟.L) (x, a) ^ 2) / (16 * 𝒟.ell)))) := by ring
    _ = _ := by rw [h1, mul_one]

/-! ### 2. The change of variables for functions with values in `[0, ∞]` -/

/-- A measurable function that reads the frozen spins and the exterior field only, and vanishes unless the angles on `A`
lie in the chart. -/
structure SeexOk (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L)))
    (V : TorusConfig M m) (G : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L → ℝ≥0∞) : Prop where
  meas : Measurable G
  reads : ∀ (u u' : TorusConfig M (m * 𝒟.L)) (Z Z' : Field M m 𝒟.L), (∀ x ∈ 𝒟.hole m Pt, u x = u' x) →
    (∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) → G (u, Z) = G (u', Z')
  supp : ∀ ω, G ω ≠ 0 → ∀ x ∈ A, ‖𝒟.ang m Pt V ω.1 ω.2 x‖ < 𝒟.chart.r₀

/-- The function with the Gaussian weight of the exterior. -/
noncomputable def seexQ (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
    (G : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L → ℝ≥0∞) (u : TorusConfig M (m * 𝒟.L))
    (W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * 𝒟.seeQuad m Pt (𝒟.seeExt m Pt (seexF W)))) * G (u, seexF W)

/-- The same function with the spins on `A` as variables, with their Jacobian. -/
noncomputable def seexP (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
    (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m) (G : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L → ℝ≥0∞)
    (u : TorusConfig M (m * 𝒟.L)) (W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (𝒟.seexD m A V u) * 𝒟.seexQ m Pt G u (updateFinset W A (𝒟.seexT m Pt A V u))

/-- The constant of the chart. -/
noncomputable def seexC (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (A : Finset (TorusSite (m * 𝒟.L))) : ℝ≥0∞ :=
  ENNReal.ofReal (𝒟.chart.c₀ ^ Fintype.card {x // x ∈ A}) *
    ENNReal.ofReal |(Real.sqrt 𝒟.b ^ Module.finrank ℝ ({x // x ∈ A} → Fin M.dim → ℝ))⁻¹|

lemma seex_C_ne (hb : 0 < 𝒟.b) (A : Finset (TorusSite (m * 𝒟.L))) : 𝒟.seexC m A ≠ 0 ∧ 𝒟.seexC m A ≠ ⊤ :=
  ⟨mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos 𝒟.chart.c₀_pos _)).ne'
    (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero (pow_pos (Real.sqrt_pos.2 hb) _).ne'))).ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

section Parts

variable {Pt : Finset (Seed m 𝒟.L)} {A : Finset (TorusSite (m * 𝒟.L))} {V : TorusConfig M m}
  {G : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L → ℝ≥0∞}

lemma seex_Q_comp {Ω : Type*} [MeasurableSpace Ω] (hG : 𝒟.SeexOk m Pt A V G) {f : Ω → TorusConfig M (m * 𝒟.L)}
    {g : Ω → TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => 𝒟.seexQ m Pt G (f ω) (g ω) := by
  have h1 : Measurable fun ω => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
      𝒟.seeQuad m Pt (𝒟.seeExt m Pt (seexF (g ω))))) :=
    (((seex_quad_meas Pt).comp hg).const_mul _).exp.ennreal_ofReal
  have h2 : Measurable fun ω => G (f ω, seexF (g ω)) :=
    hG.meas.comp (hf.prodMk (seex_F_pres.measurable.comp hg))
  exact h1.mul h2

lemma seex_P_meas (hG : 𝒟.SeexOk m Pt A V G) : Measurable fun p : TorusConfig M (m * 𝒟.L) ×
    (TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) => 𝒟.seexP m Pt A V G p.1 p.2 := by
  have h1 : Measurable fun p : TorusConfig M (m * 𝒟.L) × (TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) =>
      ENNReal.ofReal (𝒟.seexD m A V p.1) := ((seex_D_meas A V).comp measurable_fst).ennreal_ofReal
  have h2 : Measurable fun p : TorusConfig M (m * 𝒟.L) × (TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) =>
      updateFinset p.2 A (𝒟.seexT m Pt A V p.1) :=
    seex_upd_meas A measurable_snd ((seex_T_meas Pt A V).comp measurable_fst)
  have h3 := seex_Q_comp hG measurable_fst h2
  exact h1.mul h3

lemma seex_Q_spin (hG : 𝒟.SeexOk m Pt A V G) {u u' : TorusConfig M (m * 𝒟.L)}
    (W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (hu : ∀ x ∈ 𝒟.hole m Pt, u x = u' x) :
    𝒟.seexQ m Pt G u W = 𝒟.seexQ m Pt G u' W := by
  unfold seexQ
  rw [hG.reads u u' (seexF W) (seexF W) hu fun _ _ _ => rfl]

lemma seex_Q_hole (hG : 𝒟.SeexOk m Pt A V G) (u : TorusConfig M (m * 𝒟.L))
    (W W' : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (hW : ∀ x, x ∉ 𝒟.hole m Pt → W x = W' x) :
    𝒟.seexQ m Pt G u W = 𝒟.seexQ m Pt G u W' := by
  have h1 : 𝒟.seeExt m Pt (seexF W) = 𝒟.seeExt m Pt (seexF W') := by
    ext ⟨x, a⟩
    unfold seeExt
    by_cases hx : x ∈ 𝒟.hole m Pt
    · simp only [hx, ite_true]
    · simp only [hx, ite_false]; exact congrFun (hW x hx) a
  unfold seexQ
  rw [h1, hG.reads u u (seexF W) (seexF W') (fun _ _ => rfl) fun x hx a => congrFun (hW x hx) a]

lemma seex_P_hole (hG : 𝒟.SeexOk m Pt A V G) (u : TorusConfig M (m * 𝒟.L))
    (W W' : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (hW : ∀ x, x ∉ A ∪ 𝒟.hole m Pt → W x = W' x) :
    𝒟.seexP m Pt A V G u W = 𝒟.seexP m Pt A V G u W' := by
  unfold seexP
  rw [seex_Q_hole hG u (updateFinset W A (𝒟.seexT m Pt A V u)) (updateFinset W' A (𝒟.seexT m Pt A V u))
    fun x hx => ?_]
  by_cases hxA : x ∈ A
  · rw [seex_upd_mem hxA, seex_upd_mem hxA]
  · rw [seex_upd_notMem hxA, seex_upd_notMem hxA]
    exact hW x (by simp [hxA, hx])

/-- The spins on `A` at fixed other variables. -/
lemma seex_ker (hb : 0 < 𝒟.b) (hA : ∀ x ∈ A, x ∉ 𝒟.hole m Pt) (hG : 𝒟.SeexOk m Pt A V G)
    (u : TorusConfig M (m * 𝒟.L)) (W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) :
    ∫⁻ U : {x // x ∈ A} → M.G, 𝒟.seexP m Pt A V G (updateFinset u A U) W ∂(Measure.pi fun _ => M.haarProb) =
      𝒟.seexC m A * ∫⁻ w : {x // x ∈ A} → Fin M.dim → ℝ, 𝒟.seexQ m Pt G u (updateFinset W A w)
        ∂(Measure.pi fun _ => volume) := by
  have hf : Measurable fun w : {x // x ∈ A} → Fin M.dim → ℝ => 𝒟.seexQ m Pt G u (updateFinset W A w) :=
    seex_Q_comp hG measurable_const (seex_upd_meas A measurable_const measurable_id)
  have h0 : ∀ w : {x // x ∈ A} → Fin M.dim → ℝ, 𝒟.seexQ m Pt G u (updateFinset W A w) ≠ 0 →
      ∀ x : {x // x ∈ A}, ‖𝒟.mean m Pt V u x.1 + (Real.sqrt 𝒟.b)⁻¹ • w x‖ < 𝒟.chart.r₀ := by
    intro w hw x
    unfold seexQ at hw
    have h2 : ‖𝒟.ang m Pt V u (seexF (updateFinset W A w)) x.1‖ < 𝒟.chart.r₀ :=
      hG.supp (u, seexF (updateFinset W A w)) (right_ne_zero_of_mul hw) x.1 x.2
    have h3 : 𝒟.ang m Pt V u (seexF (updateFinset W A w)) x.1 =
        𝒟.mean m Pt V u x.1 + (Real.sqrt 𝒟.b)⁻¹ • w x := by
      funext a
      simp only [ang, hA x.1 x.2, ite_false, seexF, seex_upd_mem x.2, Real.sqrt_inv, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    rwa [h3] at h2
  have h1 := seex_chart 𝒟.chart m A (fun x => V (blockOfFine m 𝒟.L x.1)) (fun x => 𝒟.mean m Pt V u x.1)
    (Real.sqrt_pos.2 hb) hf h0
  refine Eq.trans (lintegral_congr fun U => ?_) h1
  have h2 : ∀ x ∈ 𝒟.hole m Pt, updateFinset u A U x = u x := fun x hx =>
    seex_upd_notMem fun hxA => hA x hxA hx
  have h3 : ∀ x : {x // x ∈ A}, 𝒟.seeSpin m V (updateFinset u A U) x.1 = U x * (V (blockOfFine m 𝒟.L x.1))⁻¹ :=
    fun x => by unfold seeSpin; rw [seex_upd_mem x.2]
  unfold seexP
  rw [seex_Q_spin hG _ h2]
  unfold seexD seexT
  simp only [h3, seem_reads_mean (𝒟 := 𝒟) V h2]

/-- The left side: the law of the pattern has a density. -/
lemma seex_left (hG : 𝒟.SeexOk m Pt A V G) {C₁ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤)
    (hlaw : ∀ F : Field M m 𝒟.L → ℝ≥0∞, Measurable F →
      (∀ Z Z' : Field M m 𝒟.L, (∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) → F Z = F Z') →
      ∫⁻ Z, F Z ∂(𝒟.law m Pt) = C₁ * ∫⁻ W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ,
        (∏ x ∈ 𝒟.hole m Pt, seexG (1 / 2) (W x)) *
          (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * 𝒟.seeQuad m Pt (𝒟.seeExt m Pt (seexF W)))) * F (seexF W))
          ∂(Measure.pi fun _ => volume)) :
    ∫⁻ ω, G ω ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) =
      C₁ * ∫⁻ u, ∫⁻ W, (∏ x ∈ 𝒟.hole m Pt, seexG (1 / 2) (W x)) * 𝒟.seexQ m Pt G u W ∂(Measure.pi fun _ => volume)
        ∂(M.productHaar (TorusSite (m * 𝒟.L))) := by
  have hp1 : IsProbabilityMeasure (𝒟.law m Pt) := by unfold law; infer_instance
  rw [lintegral_prod _ hG.meas.aemeasurable, ← lintegral_const_mul' _ _ hC₁]
  exact lintegral_congr fun u => hlaw (fun Z => G (u, Z)) (hG.meas.comp measurable_prodMk_left) fun Z Z' hZ =>
    hG.reads u u Z Z' (fun _ _ => rfl) hZ

/-- The right side: the reference law has a density. -/
lemma seex_right {K : O4Consts} (h : SeeReg K 𝒟) (hG : 𝒟.SeexOk m Pt A V G) {C₂ : ℝ≥0∞}
    (hC₂ : C₂ ≠ ⊤) (href : ∀ F : Field M m 𝒟.L → ℝ≥0∞, Measurable F →
      ∫⁻ Z, F Z ∂(𝒟.seeRefLaw m) = C₂ * ∫⁻ W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ,
        (∏ x, seexG (1 / (16 * 𝒟.ell)) (W x)) * F (seexF W) ∂(Measure.pi fun _ => volume)) :
    ∫⁻ ω, ENNReal.ofReal (𝒟.seeWgt m Pt A V ω.1 ω.2) * G (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2)
        ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) =
      C₂ * ∫⁻ u, ∫⁻ W, (∏ x ∈ A ∪ 𝒟.hole m Pt, seexG (1 / (16 * 𝒟.ell)) (W x)) * 𝒟.seexP m Pt A V G u W
        ∂(Measure.pi fun _ => volume) ∂(M.productHaar (TorusSite (m * 𝒟.L))) := by
  have hp2 : IsProbabilityMeasure (𝒟.seeRefLaw m) := by
    unfold seeRefLaw
    have h1 : Measurable (WithLp.toLp 2 : (TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) → Field M m 𝒟.L) := by fun_prop
    exact ⟨by rw [Measure.map_apply h1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmf := see_meas_fld h m Pt A V
  have hR1 : Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L =>
      ENNReal.ofReal (𝒟.seeWgt m Pt A V ω.1 ω.2) * G (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2) :=
    hmf.2.ennreal_ofReal.mul (hG.meas.comp (measurable_fst.prodMk hmf.1))
  rw [lintegral_prod _ hR1.aemeasurable, ← lintegral_const_mul' _ _ hC₂]
  refine lintegral_congr fun u => (href _ (hR1.comp measurable_prodMk_left)).trans (congrArg (C₂ * ·) ?_)
  refine lintegral_congr fun W => ?_
  have h2 : G (u, 𝒟.seeFld m Pt A V u (seexF W)) = G (u, seexF (updateFinset W A (𝒟.seexT m Pt A V u))) :=
    hG.reads u u _ _ (fun _ _ => rfl) fun x hx a => by
      rw [seex_fld]; unfold seeExt; simp only [hx, ite_false]
  change (∏ x, seexG (1 / (16 * 𝒟.ell)) (W x)) * (ENNReal.ofReal (𝒟.seeWgt m Pt A V u (seexF W)) *
    G (u, 𝒟.seeFld m Pt A V u (seexF W))) = _
  rw [← mul_assoc, seex_wgt_ref, h2]
  unfold seexP seexQ
  simp only [mul_assoc]

end Parts

/-- **Change of variables** for functions with values in `[0, ∞]`. -/
theorem seex_core {K : O4Consts} (h : SeeReg K 𝒟) (hb : 0 < 𝒟.b) (hell : 0 < 𝒟.ell) {Pt : Finset (Seed m 𝒟.L)}
    (hcov : 𝒟.SeexCov m Pt) {A : Finset (TorusSite (m * 𝒟.L))} (hA : ∀ x ∈ A, x ∉ 𝒟.hole m Pt) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ (V : TorusConfig M m) (G : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L → ℝ≥0∞),
      𝒟.SeexOk m Pt A V G →
      ∫⁻ ω, G ω ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) =
        C * ∫⁻ ω, ENNReal.ofReal (𝒟.seeWgt m Pt A V ω.1 ω.2) * G (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2)
          ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) := by
  obtain ⟨C₁, hC₁, hC₁', hlaw⟩ := 𝒟.seex_law m hcov
  obtain ⟨C₂, hC₂, hC₂', href⟩ := 𝒟.seex_ref m hell
  obtain ⟨hk, hk'⟩ := seex_G_int (d := M.dim) (β := 1 / 2) (by norm_num)
  obtain ⟨hg, hg'⟩ := seex_G_int (d := M.dim) (β := 1 / (16 * 𝒟.ell)) (by positivity)
  obtain ⟨hc, hc'⟩ := seex_C_ne (m := m) hb A
  obtain ⟨α, hα⟩ : ∃ α, α = C₁ * (∫⁻ y : Fin M.dim → ℝ, seexG (1 / 2) y) ^ (𝒟.hole m Pt).card := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = C₂ * ((∫⁻ y : Fin M.dim → ℝ, seexG (1 / (16 * 𝒟.ell)) y) ^ (A ∪ 𝒟.hole m Pt).card *
    𝒟.seexC m A) := ⟨_, rfl⟩
  have hα0 : α ≠ 0 := by rw [hα]; exact mul_ne_zero hC₁ (pow_ne_zero _ hk)
  have hα1 : α ≠ ⊤ := by rw [hα]; exact ENNReal.mul_ne_top hC₁' (ENNReal.pow_ne_top hk')
  have hβ0 : β ≠ 0 := by rw [hβ]; exact mul_ne_zero hC₂ (mul_ne_zero (pow_ne_zero _ hg) hc)
  have hβ1 : β ≠ ⊤ := by rw [hβ]; exact ENNReal.mul_ne_top hC₂' (ENNReal.mul_ne_top (ENNReal.pow_ne_top hg') hc')
  refine ⟨α * β⁻¹, mul_ne_zero hα0 (ENNReal.inv_ne_zero.2 hβ1), ENNReal.mul_ne_top hα1 (ENNReal.inv_ne_top.2 hβ0),
    fun V G hG => ?_⟩
  obtain ⟨I, hI1, hI2⟩ := seex_exchange (S := TorusSite (m * 𝒟.L)) (Q := 𝒟.seexQ m Pt G)
    (Ψ := 𝒟.seexP m Pt A V G) M.haarProb (volume : Measure (Fin M.dim → ℝ))
    (Finset.disjoint_left.2 fun x hx => hA x hx) (seex_G_meas (1 / 2)) (seex_G_meas (1 / (16 * 𝒟.ell)))
    (seex_Q_comp hG measurable_fst measurable_snd) (seex_P_meas hG) (seex_Q_hole hG) (seex_P_hole hG) (seex_ker hb hA hG) 0
  have hL : ∫⁻ ω, G ω ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) = α * I := by
    rw [seex_left hG hC₁' hlaw, hα, mul_assoc]
    exact congrArg (C₁ * ·) hI1
  have hR : ∫⁻ ω, ENNReal.ofReal (𝒟.seeWgt m Pt A V ω.1 ω.2) * G (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2)
      ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) = β * I := by
    rw [seex_right h hG hC₂' href, hβ, mul_assoc, mul_assoc]
    exact congrArg (C₂ * ·) hI2
  rw [hL, hR, mul_assoc, ← mul_assoc β⁻¹, ENNReal.inv_mul_cancel hβ0 hβ1, one_mul]

end GasData

/-! ### 3. The change of variables for integrable functions -/

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ}

include hT in
/-- **Change of variables.** For a function that reads the frozen spins and the exterior field only, and vanishes
unless the angles on `A` lie in the chart, the spins on `A` become free variables with the density `seeWgt`. The
constant does not depend on the output spins. -/
theorem see_swap : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))), (∀ x ∈ A, x ∉ 𝒟.hole m Pt) →
      ∃ cst : ℝ, 0 < cst ∧ ∀ (V : TorusConfig M m)
        (F : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L → ℝ), Measurable F →
        (∀ (u u' : TorusConfig M (m * 𝒟.L)) (Z Z' : GasData.Field M m 𝒟.L), (∀ x ∈ 𝒟.hole m Pt, u x = u' x) →
          (∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) → F (u, Z) = F (u', Z')) →
        (∀ ω, F ω ≠ 0 → ∀ x ∈ A, ‖𝒟.ang m Pt V ω.1 ω.2 x‖ < 𝒟.chart.r₀) →
        Integrable F ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) →
          Integrable (fun ω => 𝒟.seeWgt m Pt A V ω.1 ω.2 * F (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2))
            ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) ∧
          ∫ ω, F ω ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) =
            cst * ∫ ω, 𝒟.seeWgt m Pt A V ω.1 ω.2 * F (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2)
              ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) := by
  refine ((see_reg hT).and (see_winCov_bounds M hM T hT ch K)).mono fun 𝒟 hreg m _ hm Pt A hA => ?_
  obtain ⟨h, hw⟩ := hreg
  obtain ⟨w1, w2, w3⟩ := hw m hm Pt
  have hell : 0 < 𝒟.ell := by linarith [h.ell_ge]
  have hb : 0 < 𝒟.b := by
    have := h.b_lo
    have h1 : 0 < 𝒟.H := by rw [h.H_eq]; exact Real.exp_pos _
    linarith
  obtain ⟨C, hC, hC', hcore⟩ := GasData.seex_core h hb hell
    (𝒟.seex_cov_pos m hell Pt w1 w2 fun w => (w3 w).1) hA
  refine ⟨C.toReal, ENNReal.toReal_pos hC hC', fun V F hF hFr hFs hFi => ?_⟩
  have hw0 : ∀ ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L, 0 ≤ 𝒟.seeWgt m Pt A V ω.1 ω.2 := fun ω =>
    GasData.seex_wgt_nonneg Pt A V ω.1 ω.2
  have hmf := see_meas_fld h m Pt A V
  have hΦ : Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L =>
      𝒟.seeWgt m Pt A V ω.1 ω.2 * F (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2) :=
    hmf.2.mul (hF.comp (measurable_fst.prodMk hmf.1))
  -- the change of variables for a function of `F`
  have hG : ∀ g : ℝ → ℝ≥0∞, Measurable g → g 0 = 0 →
      ∫⁻ ω, g (F ω) ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) =
        C * ∫⁻ ω, ENNReal.ofReal (𝒟.seeWgt m Pt A V ω.1 ω.2) * g (F (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2))
          ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) := fun g hg hg0 =>
    hcore V (fun ω => g (F ω)) ⟨hg.comp hF, fun u u' Z Z' hu hZ => congrArg g (hFr u u' Z Z' hu hZ),
      fun ω hω => hFs ω fun h0 => hω (by simp only [h0, hg0])⟩
  have hint : Integrable (fun ω => 𝒟.seeWgt m Pt A V ω.1 ω.2 * F (ω.1, 𝒟.seeFld m Pt A V ω.1 ω.2))
      ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.seeRefLaw m)) := by
    refine ⟨hΦ.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have h1 := hG (fun x => ‖x‖ₑ) measurable_enorm (by simp)
    have h2 := hasFiniteIntegral_iff_enorm.1 hFi.2
    rw [h1] at h2
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) (ENNReal.lt_top_of_mul_ne_top_right h2.ne hC)
    rw [enorm_mul, Real.enorm_of_nonneg (hw0 ω)]
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    hG (fun x => ENNReal.ofReal x) ENNReal.measurable_ofReal (by simp),
    hG (fun x => ENNReal.ofReal (-x)) (ENNReal.measurable_ofReal.comp measurable_neg) (by simp),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub]
  congr 3
  · exact lintegral_congr fun ω => (ENNReal.ofReal_mul (hw0 ω)).symm
  · refine lintegral_congr fun ω => ?_
    rw [← mul_neg, ENNReal.ofReal_mul (hw0 ω)]

end

end PCMMassGap
