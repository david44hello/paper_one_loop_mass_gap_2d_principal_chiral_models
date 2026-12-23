-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededOwn30B
public import PCMMassGap.Proofs.SectionThreeGasSeededQuad30B
import Mathlib

/-!
# Section 3, families with seeds: derivatives of all letters

The chart default, the linear term, the determinant and the seeds, and then `see_atom_jet` from the four classes of letters.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- The rate of a chart default. -/
lemma see_chart_arith {E B s f ℓ C : ℝ} (hE : 10 ^ 18 ≤ E) (hB : 1 ≤ B) (hs : 1 ≤ s) (hf : 1 ≤ f) (hℓE : ℓ ≤ E)
    (hC : C ≤ ℓ) :
    (C + 1) * (2 * E ^ 2) * (40320 * (1 + 1) * (E * B)) ≤ (E * B * s) ^ 9 * f := by
  have hE1 : 1 ≤ E := by linarith
  calc (C + 1) * (2 * E ^ 2) * (40320 * (1 + 1) * (E * B)) ≤ (2 * E) * (2 * E ^ 2) * (40320 * (1 + 1) * (E * B)) := by
        gcongr; linarith
    _ = 322560 * (E ^ 4 * B) := by ring
    _ ≤ E * (E ^ 4 * B) := by gcongr; linarith
    _ = E ^ 5 * B ^ 1 * 1 * 1 := by ring
    _ ≤ E ^ 9 * B ^ 9 * s ^ 9 * f := by
        gcongr
        · norm_num
        · norm_num
        · exact one_le_pow₀ hs
    _ = _ := by ring

/-- The rate of a linear letter. -/
lemma see_lin_arith {E B s f d c : ℝ} (hE : 10 ^ 18 ≤ E) (hB : 1 ≤ B) (hs : 1 ≤ s) (hf : 1 ≤ f) (hd : d ≤ E)
    (hc0 : 0 ≤ c) (hc : c ≤ E * (d * E + d + (f - 1))) :
    (1 + 4 * E) * (40320 * (1 + c) * (E * B + E * B)) ≤ (E * B * s) ^ 9 * f := by
  have hE1 : 1 ≤ E := by linarith
  have h1 : 1 + c ≤ 4 * (E ^ 3 * f) := by
    have h2 : 1 ≤ E ^ 3 * f := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) hf
    have h3 : E * (d * E) ≤ E ^ 3 * f := by
      calc E * (d * E) ≤ E * (E * E) := by gcongr
        _ = E ^ 3 * 1 := by ring
        _ ≤ _ := by gcongr
    have h4 : E * d ≤ E ^ 3 * f := by
      calc E * d ≤ E * E := by gcongr
        _ = E ^ 2 * 1 := by ring
        _ ≤ _ := by gcongr; norm_num
    have h5 : E * (f - 1) ≤ E ^ 3 * f := by
      calc E * (f - 1) ≤ E ^ 1 * f := by nlinarith
        _ ≤ _ := by gcongr; norm_num
    nlinarith
  calc (1 + 4 * E) * (40320 * (1 + c) * (E * B + E * B)) ≤ (5 * E) * (40320 * (4 * (E ^ 3 * f)) * (E * B + E * B)) := by
        gcongr; linarith
    _ = 1612800 * (E ^ 5 * B * f) := by ring
    _ ≤ E * (E ^ 5 * B * f) := by gcongr; linarith
    _ = E ^ 6 * B ^ 1 * 1 * f := by ring
    _ ≤ E ^ 9 * B ^ 9 * s ^ 9 * f := by
        gcongr
        · norm_num
        · norm_num
        · exact one_le_pow₀ hs
    _ = _ := by ring

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hM hT hd0 hd0_lt hσ in
/-- The size of a letter at the start of a move. -/
lemma see_start_val : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → ∀ V : TorusConfig M m, SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V →
      ∀ α ∈ Γ, ¬α.IsCov → (∀ s, α ≠ .seed s) → ∀ u tag Z,
        |𝒟.atomVal m (4 * 𝒟.t') (patOf Γ) V u tag Z α| ≤
          𝒟.maj m α / 2 * Real.exp (2 * (𝒟.growth m α * 𝒟.fieldSq m α Z)) ∧ 𝒟.seeSize m α = 𝒟.maj m α / 2 := by
  refine ((letter_envelope M hM T hT ch K hd0 hd0_lt hσ).and (see_reg hT)).mono ?_
  rintro 𝒟 ⟨hlet, hreg⟩ m _ hm Γ hAdm V hV α hα hcov hseed u tag Z
  have hsub : 𝒟.supp m α ⊆ 𝒟.hull m Γ := Finset.subset_biUnion_of_mem _ hα
  have h1 := (hlet m hm α hcov hseed).1 (4 * 𝒟.t') (Or.inr rfl) (patOf Γ) (hAdm.1 α hα) V
    (fun e he1 he2 _ => (hV e (hsub he1) (hsub he2)).le) u tag Z
  refine ⟨h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_), ?_⟩
  · linarith [see_grow_nonneg 𝒟 m α Z]
  · linarith [see_maj_nonneg hreg m α]
  · unfold GasData.seeSize
    rw [ite_eq_right hcov, ite_eq_right fun ⟨s, hs⟩ => hseed s hs]

include hM hT hd0 hd0_lt hσ in
/-- **The chart default.** -/
theorem see_chart_jet : GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.SeeAtomJet 9 fun _ _ α => ∃ x, α = .chart x := by
  obtain ⟨C, hC, hsm, hbd⟩ := see_cut_global M.dim
  refine ((((see_exc_jet M hM T hT ch K).and (ang_along M hM T hT ch K hd0 hd0_lt hσ)).and
    (see_start_val M hM T hT ch K hd0 hd0_lt hσ)).and
    ((see_reg hT).and (see_const (fun _ => C) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨⟨⟨h1, h2⟩, hst⟩, hreg, hCl⟩ m _ hm Γ hAdm hout V B r v hv u Z tag hon α hα hlive ⟨x, rfl⟩
  obtain ⟨hl, -, hp1, hR1, hR3, ht0, ht'0, hpe, hRt⟩ := see_nums hreg
  obtain ⟨hb, -, -⟩ := see_sqrt_b hreg
  have hl1 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have hB1 := hv.one_le
  have hEB : 0 ≤ Real.exp 𝒟.p * B := by positivity
  have hxh : x ∉ 𝒟.hole m (patOf Γ) := hAdm.1 _ hα
  obtain ⟨hval, hsz⟩ := hst m hm Γ hAdm V hv.small _ hα not_false (fun s hs => by cases hs) u tag
    (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z)
  have hmaj : 𝒟.maj m (.chart x) = Real.exp (-(2 * 𝒟.p)) := rfl
  have hr₀ := 𝒟.chart.r₀_pos
  have hr₀ℓ : 1 ≤ 𝒟.ell * 𝒟.chart.r₀ := by
    have := mul_le_mul_of_nonneg_right hreg.chart_rad hr₀.le
    rwa [inv_mul_cancel₀ hr₀.ne'] at this
  rw [hsz]
  set a := 𝒟.maj m (.chart x) / 2 * Real.exp (2 * (𝒟.growth m (.chart x) * 𝒟.fieldSq m (.chart x)
    (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z))) with ha
  have ha0 : 𝒟.maj m (.chart x) / 2 ≤ a := by
    refine le_mul_of_one_le_right (by rw [hmaj]; positivity) (Real.one_le_exp ?_)
    exact mul_nonneg zero_le_two (see_grow_nonneg 𝒟 m _ _)
  have hapos : 0 ≤ a := le_trans (by rw [hmaj]; positivity) ha0
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  have hint : ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 4 → Y ∈ 𝒟.hull m Γ := fun Y hY =>
    Finset.mem_biUnion.mpr ⟨_, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, Finset.mem_singleton_self _, by omega⟩⟩
  set s : ℝ := 1 + (𝒟.loadOf m Γ : ℝ) with hs
  have hs1 : 1 ≤ s := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  have hf : 1 ≤ 1 + 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z) := by
    linarith [see_fldOn_nonneg 𝒟 m (𝒟.hull m Γ) (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z)]
  by_cases hxA : x ∈ 𝒟.seeRd m Γ
  · -- a site with a fixed spin has a small angle, so the default holds
    refine SeeJet.of_zero ?_ hapos (by positivity)
    have h3 := (h1 m hm (𝒟.hull m Γ) V B r v hv u x (hint _ (by rw [torusSiteDist_self]; exact Nat.zero_le _))
      fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hon x hxA).2
    have hcont : ContinuousAt (fun θ : Fin r → ℝ => ∑ a, 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) a ^ 2) 0 := by
      have h4 := h3.1.continuousAt
      exact tendsto_finsetSum _ fun a _ => (((continuous_apply a).continuousAt.comp h4).pow 2)
    have h5 : ∑ a, 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v 0 V) u x) a ^ 2 < (𝒟.chart.r₀ / 2) ^ 2 := by
      rw [hmv0]
      refine lt_of_le_of_lt (hon x hxA).2 ?_
      have h6 : 𝒟.R * 𝒟.t * 𝒟.ell ≤ 𝒟.chart.r₀ := by
        refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 𝒟.ell)
        nlinarith
      have h7 : 4 * (𝒟.R * 𝒟.t) < 𝒟.chart.r₀ := by nlinarith [mul_pos (by linarith : (0 : ℝ) < 𝒟.R) ht0]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 𝒟.R) ht0]
    filter_upwards [hcont.eventually (gt_mem_nhds h5)] with θ hθ
    show StepModel.angleCut (𝒟.chart.r₀ / 2) (𝒟.ang m (patOf Γ) _ u _ x) - 1 = 0
    rw [see_ang_fld m hb hxA hxh]
    unfold StepModel.angleCut
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    have h8 : (∑ a, 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) a ^ 2) / (𝒟.chart.r₀ / 2) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr hθ.le
    linarith
  · -- otherwise the field at the site does not move
    have hRe : (𝒟.R : ℝ) ≤ Real.exp 𝒟.p := by
      have h4 := see_ell_pow hreg (n := 3) (by norm_num)
      have h5 : 𝒟.ell ^ 3 ≤ 𝒟.ell * 𝒟.ell ^ 3 := le_mul_of_one_le_left (by positivity) hl1
      linarith
    have hRB : (𝒟.R : ℝ) * B ≤ Real.exp 𝒟.p * B := mul_le_mul_of_nonneg_right hRe (by linarith)
    let g : (Fin r → ℝ) → Fin M.dim → ℝ := fun θ => (𝒟.chart.r₀ / 2)⁻¹ •
      𝒟.ang m (patOf Γ) (moveCfg M 𝒟.T v θ V) u (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z) x
    have hang : ∀ θ : Fin r → ℝ, 𝒟.ang m (patOf Γ) (moveCfg M 𝒟.T v θ V) u
        (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z) x =
        𝒟.ang m (patOf Γ) (moveCfg M 𝒟.T v θ V) u 0 x + fun a => Real.sqrt 𝒟.b⁻¹ * Z (x, a) := fun θ => by
      funext a
      have h9 : 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z (x, a) = Z (x, a) := by
        show (if x ∈ 𝒟.hole m (patOf Γ) then (0 : ℝ) else if x ∈ 𝒟.seeRd m Γ then _ else Z (x, a)) = _
        simp only [hxh, hxA, ite_false]
      have h10 : ∀ Z' : GasData.Field M m 𝒟.L, 𝒟.ang m (patOf Γ) (moveCfg M 𝒟.T v θ V) u Z' x a =
          𝒟.mean m (patOf Γ) (moveCfg M 𝒟.T v θ V) u x a + Real.sqrt 𝒟.b⁻¹ * Z' (x, a) := fun Z' => by
        unfold GasData.ang; rw [ite_eq_right hxh]
      rw [Pi.add_apply, h10, h10, h9]
      simp
    have j0 := ((see_jet_of (h2 m hm (patOf Γ) x _ hint B hB1 r v hv.dir V hv.small u)).mono (by positivity) le_rfl
      (by positivity) hRB).sub_start hEB
    have jg : SeeJet (fun θ => g θ - g 0) 1 (Real.exp 𝒟.p * B) := by
      have h10 := j0.clm ((𝒟.chart.r₀ / 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin M.dim → ℝ)) (c := (𝒟.chart.r₀ / 2)⁻¹) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le)
      have h11 : (fun θ => g θ - g 0) = fun θ => ((𝒟.chart.r₀ / 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin M.dim → ℝ))
          (𝒟.ang m (patOf Γ) (moveCfg M 𝒟.T v θ V) u 0 x - 𝒟.ang m (patOf Γ) (moveCfg M 𝒟.T v 0 V) u 0 x) := by
        funext θ
        simp only [g, hang, _root_.smul_apply, ContinuousLinearMap.id_apply]
        rw [← smul_sub, add_sub_add_right_eq_sub]
      rw [h11]
      refine h10.mono (by positivity) ?_ hEB le_rfl
      have h12 : (𝒟.chart.r₀ / 2)⁻¹ ≤ 2 * 𝒟.ell := by
        rw [inv_div, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hreg.chart_rad zero_le_two
      have h13 : (𝒟.R : ℝ) ^ 9 ≤ 𝒟.ell ^ 27 := by
        calc (𝒟.R : ℝ) ^ 9 ≤ (𝒟.ell ^ 3) ^ 9 := by gcongr
          _ = _ := by ring
      have h14 := see_ell_pow hreg (n := 29) (by norm_num)
      have h15 : 𝒟.p ^ 2 ≤ Real.exp (𝒟.ell / 100) := (pow_le_pow_right₀ hp1 (by norm_num)).trans hreg.p_hi
      calc (𝒟.chart.r₀ / 2)⁻¹ * (2 * (𝒟.R ^ 9 * 𝒟.t)) ≤ 2 * 𝒟.ell * (2 * (𝒟.ell ^ 27 * 𝒟.t)) := by gcongr
        _ = 4 * 𝒟.ell ^ 28 * 𝒟.t := by ring
        _ ≤ 𝒟.p * 𝒟.t := by
            gcongr
            calc 4 * 𝒟.ell ^ 28 ≤ 𝒟.ell ^ 2 * 𝒟.ell ^ 28 := by gcongr; nlinarith
              _ = 𝒟.ell * 𝒟.ell ^ 29 := by ring
              _ ≤ _ := h14
        _ = Real.exp (-(𝒟.ell / 2)) * 𝒟.p ^ 2 := by rw [hreg.t_eq]; ring
        _ ≤ Real.exp (-(𝒟.ell / 2)) * Real.exp (𝒟.ell / 100) := by gcongr
        _ ≤ 1 := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have j1 := (SeeJet.comp_shift hsm (by linarith) hbd jg zero_le_one hEB).sub
      (SeeJet.const (1 : ℝ) (by positivity) (a := 1) (by simp))
    have hform : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') (patOf Γ) (moveCfg M 𝒟.T v θ V) u tag
        (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z) (.chart x)) =
        fun θ => StepModel.angleCut 1 (g θ) - 1 := by
      funext θ
      show StepModel.angleCut (𝒟.chart.r₀ / 2) _ - 1 = _
      rw [see_cut_scale]
    rw [hform]
    have hE2 : Real.exp (-(2 * 𝒟.p)) * Real.exp 𝒟.p ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
    refine (j1.pay (a := a) (q := (C + 1) * (2 * Real.exp 𝒟.p ^ 2)) ?_ (by linarith) (by positivity) ?_ ?_).mono hapos
      le_rfl (by positivity) ?_
    · have h16 := congrFun hform 0
      simp only [hmv0] at h16
      show |StepModel.angleCut 1 (g 0) - 1| ≤ a
      rw [← h16]; exact hval
    · have h17 : 1 ≤ Real.exp 𝒟.p ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    · calc C + 1 = Real.exp (-(2 * 𝒟.p)) / 2 * ((C + 1) * (2 * Real.exp 𝒟.p ^ 2)) := by
            linear_combination (-(C + 1)) * hE2
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [← hmaj]; exact ha0) (by positivity)
    · have hE18 : (10 : ℝ) ^ 18 ≤ Real.exp 𝒟.p := by
        have h20 := see_ell_pow hreg (n := 2) (by norm_num)
        have h21 : (10 : ℝ) ^ 18 ≤ 𝒟.ell * 𝒟.ell ^ 2 := by
          calc (10 : ℝ) ^ 18 = 10 ^ 6 * (10 ^ 6) ^ 2 := by norm_num
            _ ≤ _ := by gcongr
        linarith
      have hEl : 𝒟.ell ≤ Real.exp 𝒟.p := by
        have := see_ell_pow hreg (n := 0) (by norm_num); rw [pow_zero, mul_one] at this; linarith
      exact see_chart_arith hE18 hB1 hs1 hf hEl hCl

include hM hT hd0 hd0_lt hσ in
/-- **The linear term.** -/
theorem see_lin_jet : GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.SeeAtomJet 9 fun _ _ α => ∃ x, α = .lin x := by
  refine ((((see_fld_jet M hM T hT ch K hd0 hd0_lt hσ).and (see_grad_jet M hM T hT ch K hd0 hd0_lt hσ)).and
    (see_start_val M hM T hT ch K hd0 hd0_lt hσ)).and
    ((see_reg hT).and (see_const (fun _ => (M.dim : ℝ)) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨⟨⟨h1, h2⟩, hst⟩, hreg, hdim⟩ m _ hm Γ hAdm hout V B r v hv u Z tag hon α hα hlive ⟨x, rfl⟩
  obtain ⟨hl, -, hp1, hR1, hR3, ht0, ht'0, hpe, hRt⟩ := see_nums hreg
  have hl1 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have hB1 := hv.one_le
  have hEB : 0 ≤ Real.exp 𝒟.p * B := by positivity
  obtain ⟨hval, hsz⟩ := hst m hm Γ hAdm V hv.small _ hα not_false (fun s hs => by cases hs) u tag
    (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z)
  have hmaj : 𝒟.maj m (.lin x) = Real.exp (-(((1 : ℕ) : ℝ) * (𝒟.R : ℝ) ^ (3 / 4 : ℝ))) := rfl
  have hmajp : Real.exp (-𝒟.p) ≤ 𝒟.maj m (.lin x) := by
    rw [hmaj]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h3 : (𝒟.R : ℝ) ^ (3 / 4 : ℝ) ≤ 𝒟.R := by
      calc (𝒟.R : ℝ) ^ (3 / 4 : ℝ) ≤ (𝒟.R : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        _ = _ := Real.rpow_one _
    have h4 := see_ell_pow hreg (n := 3) (by norm_num)
    have h5 : 𝒟.ell ^ 3 ≤ 𝒟.ell * 𝒟.ell ^ 3 := le_mul_of_one_le_left (by positivity) hl1
    rw [Nat.cast_one, one_mul]; linarith
  rw [hsz]
  set Z₀ := 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z with hZ₀
  set a := 𝒟.maj m (.lin x) / 2 * Real.exp (2 * (𝒟.growth m (.lin x) * 𝒟.fieldSq m (.lin x) Z₀)) with ha
  have hmaj0 : 0 < 𝒟.maj m (.lin x) := lt_of_lt_of_le (Real.exp_pos _) hmajp
  have ha0 : 𝒟.maj m (.lin x) / 2 ≤ a := by
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
    exact mul_nonneg zero_le_two (see_grow_nonneg 𝒟 m _ _)
  have hapos : 0 < a := by linarith
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  have hint : ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2 → Y ∈ 𝒟.hull m Γ := fun Y hY =>
    Finset.mem_biUnion.mpr ⟨_, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, Finset.mem_singleton_self _, by omega⟩⟩
  set s : ℝ := 1 + (𝒟.loadOf m Γ : ℝ) with hs
  have hs1 : 1 ≤ s := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  have hfld0 := see_fldOn_nonneg 𝒟 m (𝒟.hull m Γ) Z₀
  by_cases hxh : x ∈ 𝒟.hole m (patOf Γ)
  · -- on a frozen site the letter vanishes
    refine SeeJet.of_zero (Filter.Eventually.of_forall fun θ => ?_) hapos.le (by positivity)
    show Real.exp (-(Real.sqrt 𝒟.b * ∑ a, _ * if x ∈ 𝒟.hole m (patOf Γ) then (0 : ℝ) else _)) - 1 = 0
    simp [hxh]
  let g : (Fin r → ℝ) → ℝ := fun θ => ∑ a, 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z (x, a) *
    (Real.sqrt 𝒟.b * 𝒟.gradRow m (𝒟.statRow m (patOf Γ) (moveCfg M 𝒟.T v θ V) u) x a)
  have hform : (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') (patOf Γ) (moveCfg M 𝒟.T v θ V) u tag
      (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z) (.lin x)) = fun θ => Real.exp (-g θ) - 1 := by
    funext θ
    show Real.exp (-(Real.sqrt 𝒟.b * ∑ a, _ * if x ∈ 𝒟.hole m (patOf Γ) then (0 : ℝ) else _)) - 1 = _
    simp only [hxh, ite_false, g]
    congr 3
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  -- the field at the site
  have jZ : ∀ a, SeeJet (fun θ : Fin r → ℝ => 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z (x, a))
      (Real.exp 𝒟.p + |Z₀ (x, a)|) (Real.exp 𝒟.p * B) := by
    intro a
    by_cases hxA : x ∈ 𝒟.seeRd m Γ
    · exact (h1 m hm (𝒟.hull m Γ) V B r v hv (patOf Γ) _ u Z x hxA hxh hint
        (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hon x hxA) a).mono (Real.exp_pos _).le
        (by linarith [abs_nonneg (Z₀ (x, a))]) hEB le_rfl
    · have h6 : ∀ V', 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V' u Z (x, a) = Z (x, a) := fun V' => by
        show (if x ∈ 𝒟.hole m (patOf Γ) then (0 : ℝ) else if x ∈ 𝒟.seeRd m Γ then _ else Z (x, a)) = _
        simp only [hxh, hxA, ite_false]
      have h7 : Z₀ (x, a) = Z (x, a) := h6 V
      simp only [h6, h7]
      exact SeeJet.const _ hEB (by rw [Real.norm_eq_abs]; linarith [Real.exp_pos 𝒟.p])
  have jg : SeeJet g (∑ a, (Real.exp 𝒟.p + |Z₀ (x, a)|) * Real.exp 𝒟.p) (Real.exp 𝒟.p * B + Real.exp 𝒟.p * B) :=
    SeeJet.sum _ fun a _ => (jZ a).mul (h2 m hm (𝒟.hull m Γ) V B r v hv (patOf Γ) u x hint a) (by positivity) hEB
  have hc0 : 0 ≤ ∑ a, (Real.exp 𝒟.p + |Z₀ (x, a)|) * Real.exp 𝒟.p := Finset.sum_nonneg fun _ _ => by positivity
  have jexp := (jg.neg.exp hc0 (by positivity)).sub (SeeJet.const (1 : ℝ) (by positivity) (a := 1) (by simp))
  have h16 := congrFun hform 0
  simp only [hmv0] at h16
  have hval' : |Real.exp (-g 0) - 1| ≤ a := by rw [← h16]; exact hval
  rw [hform]
  refine (jexp.pay (a := a) (q := 1 + 4 * Real.exp 𝒟.p) hval' (by positivity) (by positivity)
    (by linarith [Real.exp_pos 𝒟.p]) ?_).mono hapos.le le_rfl (by positivity) ?_
  · have h8 := (abs_le.mp hval').2
    have h9 : 2 ≤ a * (4 * Real.exp 𝒟.p) := by
      have h10 : Real.exp (-𝒟.p) * Real.exp 𝒟.p = 1 := by rw [← Real.exp_add]; simp
      have h11 : Real.exp (-𝒟.p) / 2 ≤ a := by linarith
      calc (2 : ℝ) = Real.exp (-𝒟.p) / 2 * (4 * Real.exp 𝒟.p) := by linear_combination (-2) * h10
        _ ≤ _ := mul_le_mul_of_nonneg_right h11 (by positivity)
    linarith
  · have hE18 : (10 : ℝ) ^ 18 ≤ Real.exp 𝒟.p := by
      have h20 := see_ell_pow hreg (n := 2) (by norm_num)
      have h21 : (10 : ℝ) ^ 18 ≤ 𝒟.ell * 𝒟.ell ^ 2 := by
        calc (10 : ℝ) ^ 18 = 10 ^ 6 * (10 ^ 6) ^ 2 := by norm_num
          _ ≤ _ := by gcongr
      linarith
    have hEl : 𝒟.ell ≤ Real.exp 𝒟.p := by
      have := see_ell_pow hreg (n := 0) (by norm_num); rw [pow_zero, mul_one] at this; linarith
    refine see_lin_arith hE18 hB1 hs1 (by linarith) (hdim.trans hEl) hc0 ?_
    -- the sum over the colors
    have h12 : ∑ a, Z₀ (x, a) ^ 2 ≤ 𝒟.seeFldOn m (𝒟.hull m Γ) Z₀ :=
      Finset.single_le_sum (f := fun x => ∑ a, Z₀ (x, a) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)⟩)
    have h13 : ∑ a, |Z₀ (x, a)| ≤ M.dim + ∑ a, Z₀ (x, a) ^ 2 := by
      calc ∑ a, |Z₀ (x, a)| ≤ ∑ a, (1 + Z₀ (x, a) ^ 2) := Finset.sum_le_sum fun a _ => by
            nlinarith [sq_nonneg (|Z₀ (x, a)| - 1), sq_abs (Z₀ (x, a))]
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    have h14 : ∑ a, (Real.exp 𝒟.p + |Z₀ (x, a)|) * Real.exp 𝒟.p =
        Real.exp 𝒟.p * (M.dim * Real.exp 𝒟.p + ∑ a, |Z₀ (x, a)|) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h14]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith

include hM hT hd0 hd0_lt hσ in
/-- **The letters**, with the spins on the attached sites held fixed.

* `inTail`, `theta`, `oldB`, `oldW`, `covB`, `covW`: the function of the spins does not move, only the cutoff does. Its bound for
  all spins follows from `letter_envelope` for the pattern in which every site is frozen.
* `vac`, `defect`, `edge`, `noise`, `outTail`: the letter of the empty pattern at the field that gives the same angles, so the second
  half of `letter_envelope` applies along a curve.
* `chart`, `lin`, `quad`, `det`: directly. -/
theorem see_atom_jet : ∃ k : ℕ, GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → outInv Γ = ∅ → ∀ (V : TorusConfig M m) (B : ℝ) (r : ℕ)
      (v : Fin r → TorusSite m → Fin M.dim → ℝ), 𝒟.SeeMoveOk m (𝒟.hull m Γ) V B v →
      ∀ (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L),
      𝒟.SeeOnA m (𝒟.seeRd m Γ) V u → ∀ α ∈ Γ, 𝒟.maj m α ≠ 0 →
      SeeJet (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') (patOf Γ) (moveCfg M 𝒟.T v θ V) u tag
          (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z) α)
        (𝒟.seeSize m α * Real.exp (2 * (𝒟.growth m α * 𝒟.fieldSq m α
          (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z))))
        ((Real.exp 𝒟.p * B * (1 + 𝒟.loadOf m Γ)) ^ k *
          (1 + 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z))) := by
  refine ⟨9, ((((see_att_jet M hM T hT ch K hd0 hd0_lt hσ).and (see_env_jet M hM T hT ch K hd0 hd0_lt hσ)).and
    ((see_quad_jet M hM T hT ch K hd0 hd0_lt hσ).and (see_chart_jet M hM T hT ch K hd0 hd0_lt hσ))).and
    (((see_lin_jet M hM T hT ch K hd0 hd0_lt hσ).and (see_start_val M hM T hT ch K hd0 hd0_lt hσ)).and
      (see_reg hT))).mono ?_⟩
  rintro 𝒟 ⟨⟨⟨hatt, henv⟩, hquad, hchart⟩, ⟨hlin, hst⟩, hreg⟩ m _ hm Γ hAdm hout V B r v hv u Z tag hon α hα hlive
  have hB1 := hv.one_le
  have hs1 : (1 : ℝ) ≤ 1 + (𝒟.loadOf m Γ : ℝ) := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  have hE1 : 1 ≤ Real.exp 𝒟.p := by
    obtain ⟨-, -, hp1, -, -, -, -, hpe, -⟩ := see_nums hreg; linarith
  have hbig : 1 ≤ Real.exp 𝒟.p * B * (1 + 𝒟.loadOf m Γ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hE1 hB1) hs1
  have hf := see_fldOn_nonneg 𝒟 m (𝒟.hull m Γ) (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z)
  have hrate : 0 ≤ (Real.exp 𝒟.p * B * (1 + 𝒟.loadOf m Γ)) ^ 9 *
      (1 + 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z)) := by positivity
  have hatt' : 𝒟.SeeIsAtt m α → SeeJet (fun θ : Fin r → ℝ => 𝒟.atomVal m (4 * 𝒟.t') (patOf Γ) (moveCfg M 𝒟.T v θ V) u tag
          (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) (moveCfg M 𝒟.T v θ V) u Z) α)
        (𝒟.seeSize m α * Real.exp (2 * (𝒟.growth m α * 𝒟.fieldSq m α
          (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z))))
        ((Real.exp 𝒟.p * B * (1 + 𝒟.loadOf m Γ)) ^ 9 *
          (1 + 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z))) := fun h =>
    (hatt m hm Γ hAdm hout V B r v hv u Z tag hon α hα hlive h).mono
      (mul_nonneg (see_size_nonneg hreg m α) (Real.exp_pos _).le) le_rfl (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbig (by norm_num)) (by linarith))
  cases α with
  | seed s =>
    refine SeeJet.const (1 : ℝ) hrate ?_
    have h1 : 𝒟.seeSize m (.seed s) = 1 := by
      unfold GasData.seeSize
      rw [ite_eq_right (show ¬(Atom.seed s : Atom m 𝒟.L).IsCov from not_false), ite_eq_left ⟨s, rfl⟩]
    rw [h1, norm_one, one_mul]
    exact Real.one_le_exp (mul_nonneg zero_le_two (see_grow_nonneg 𝒟 m _ _))
  | det J =>
    obtain ⟨h1, h2⟩ := hst m hm Γ hAdm V hv.small _ hα not_false (fun s hs => by cases hs) u tag
      (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z)
    rw [h2]
    exact SeeJet.const (Real.exp (𝒟.detAt m (patOf Γ) J) - 1) hrate (by rw [Real.norm_eq_abs]; exact h1)
  | vac i => exact henv m hm Γ hAdm hout V B r v hv u Z tag hon _ hα hlive trivial
  | defect E => exact henv m hm Γ hAdm hout V B r v hv u Z tag hon _ hα hlive trivial
  | outTail E J far => exact henv m hm Γ hAdm hout V B r v hv u Z tag hon _ hα hlive trivial
  | edge e => exact henv m hm Γ hAdm hout V B r v hv u Z tag hon _ hα hlive trivial
  | noise Y => exact henv m hm Γ hAdm hout V B r v hv u Z tag hon _ hα hlive trivial
  | quad J => exact hquad m hm Γ hAdm hout V B r v hv u Z tag hon _ hα hlive ⟨J, rfl⟩
  | chart x => exact hchart m hm Γ hAdm hout V B r v hv u Z tag hon _ hα hlive ⟨x, rfl⟩
  | lin x => exact hlin m hm Γ hAdm hout V B r v hv u Z tag hon _ hα hlive ⟨x, rfl⟩
  | inTail f J far => exact hatt' trivial
  | theta x => exact hatt' trivial
  | oldB x X s => exact hatt' trivial
  | oldW x X => exact hatt' trivial
  | covB x X D s g => exact hatt' trivial
  | covW X D => exact hatt' trivial

end

end PCMMassGap
