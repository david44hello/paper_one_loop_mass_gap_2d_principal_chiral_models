-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededCoreJetMain30B
public import PCMMassGap.Proofs.SectionThreeGasSeededCore30B
import Mathlib

/-!
# Section 3, families with seeds: the core factor along moved output spins

`see_core_jet`: with the spins near the pattern held fixed, the core factor has size `exp (-c p²)` for each seed, and each derivative costs
a power of `exp p` and of the number of seeds. The number `Λ = exp p * B * (1 + |Pt|)` is larger than all constants of a step.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Frobenius
open MeasureTheory Classical

/-- The numbers of one step against `exp p`. -/
lemma seej_nums {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) :
    𝒟.ell ≤ Real.exp 𝒟.p ∧ 𝒟.ell * 𝒟.ell ≤ Real.exp 𝒟.p ∧ (𝒟.R : ℝ) ^ 9 ≤ Real.exp 𝒟.p ∧
      32 * (2 * (24 * 𝒟.R) + 6 * 𝒟.L + 1 : ℝ) ^ 2 ≤ Real.exp 𝒟.p ∧ 𝒟.b ≤ Real.exp 𝒟.p ∧
      ((𝒟.W * 𝒟.t) ^ 2)⁻¹ ≤ Real.exp 𝒟.p ∧ 𝒟.t ≤ 1 ∧ 𝒟.t' ≤ 1 := by
  obtain ⟨hl, -, hp1, hR1, hR3, ht0, ht'0, hpe, hRt⟩ := see_nums h
  have hl1 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have hl0 : (0 : ℝ) ≤ 𝒟.ell := by linarith
  have hpE : 𝒟.p ≤ Real.exp 𝒟.p := by linarith
  have e0 := see_ell_pow h (n := 0) (by norm_num)
  have e1 := see_ell_pow h (n := 1) (by norm_num)
  have e4 := see_ell_pow h (n := 4) (by norm_num)
  have e27 := see_ell_pow h (n := 27) (by norm_num)
  rw [pow_zero, mul_one] at e0
  rw [pow_one] at e1
  have htl : 𝒟.t * 𝒟.ell ≤ 1 := by
    calc 𝒟.t * 𝒟.ell = 1 * 𝒟.t * (𝒟.ell * 1) := by ring
      _ ≤ 𝒟.R * 𝒟.t * (𝒟.ell * 𝒟.ell) := by gcongr
      _ = 𝒟.R * 𝒟.t * 𝒟.ell ^ 2 := by ring
      _ ≤ 1 := hRt
  have ht2 : 2 * 𝒟.t ≤ 1 := by nlinarith
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, by linarith, by linarith [h.t'_le]⟩
  · calc (𝒟.R : ℝ) ^ 9 ≤ (𝒟.ell ^ 3) ^ 9 := pow_le_pow_left₀ (by linarith) hR3 9
      _ = 1 * 𝒟.ell ^ 27 := by ring
      _ ≤ 𝒟.ell * 𝒟.ell ^ 27 := mul_le_mul_of_nonneg_right hl1 (by positivity)
      _ ≤ _ := e27.trans hpE
  · have h1 : (2 * (24 * 𝒟.R) + 6 * 𝒟.L + 1 : ℝ) ≤ 103 * 𝒟.ell ^ 2 := by
      have h2 := h.R_hi
      have h3 := h.L_le
      have h4 : 𝒟.ell ≤ 𝒟.ell ^ 2 := by nlinarith
      nlinarith
    calc 32 * (2 * (24 * 𝒟.R) + 6 * 𝒟.L + 1 : ℝ) ^ 2 ≤ 32 * (103 * 𝒟.ell ^ 2) ^ 2 := by gcongr
      _ = 339488 * 𝒟.ell ^ 4 := by ring
      _ ≤ 𝒟.ell * 𝒟.ell ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := e4.trans hpE
  · have h1 : 𝒟.ell + 1 ≤ 𝒟.p := by nlinarith
    calc 𝒟.b ≤ 2 * Real.exp 𝒟.ell := by rw [← h.H_eq]; exact h.b_hi
      _ ≤ Real.exp 1 * Real.exp 𝒟.ell := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (𝒟.ell + 1) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr h1
  · have h1 : Real.exp (-𝒟.ell) ≤ (𝒟.W * 𝒟.t) ^ 2 := by
      have h2 : Real.exp (-(𝒟.ell / 2)) ≤ 𝒟.W * 𝒟.t := by
        rw [h.t_eq]
        have h3 := Real.exp_pos (-(𝒟.ell / 2))
        calc Real.exp (-(𝒟.ell / 2)) ≤ Real.exp (-(𝒟.ell / 2)) * 𝒟.p := le_mul_of_one_le_right h3.le hp1
          _ ≤ 𝒟.W * (Real.exp (-(𝒟.ell / 2)) * 𝒟.p) := le_mul_of_one_le_left (by positivity) h.W_ge
      calc Real.exp (-𝒟.ell) = Real.exp (-(𝒟.ell / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h2 2
    calc ((𝒟.W * 𝒟.t) ^ 2)⁻¹ ≤ (Real.exp (-𝒟.ell))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
      _ = Real.exp 𝒟.ell := by rw [Real.exp_neg, inv_inv]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hd0 in
/-- The constant `d0` of a step is positive. -/
lemma seej_d0 : GasRegime M hM T ch K d0 σ fun 𝒟 => 0 ≤ 𝒟.d0 :=
  ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ => ⟨16, le_rfl, fun _ _ _ _ _ _ _ _ _ => ⟨0, 0, fun _ _ _ _ =>
    ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => hd0.le⟩⟩⟩⟩

set_option maxHeartbeats 800000 in
include hM hT hd0 hd0_lt hσ in
/-- **The core factor**, with the spins near the pattern held fixed. The hard factors depend on these spins only. The other
factors are smooth functions of the output spins and of the angles near the pattern. -/
theorem see_core_jet : ∃ (c : ℝ) (k : ℕ), 0 < c ∧ GasRegime M hM T ch K d0 σ fun 𝒟 =>
    ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ (X : Finset (TorusSite m)) (V : TorusConfig M m) (B : ℝ) (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
      𝒟.SeeMoveOk m X V B v → ∀ (Pt : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
      (A : Finset (TorusSite (m * 𝒟.L))) (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L)
      (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L), (∀ e, (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt) →
      (∀ x ∈ A, x ∉ 𝒟.hole m Pt) → (∀ x, 𝒟.near m Pt 24 {x} → x ∉ 𝒟.hole m Pt → x ∈ A) →
      (∀ x, 𝒟.near m Pt 24 {x} → ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2 → Y ∈ X) →
      𝒟.SeeOnA m A V u →
      SeeJet (fun θ : Fin r → ℝ => 𝒟.coreVal m (4 * 𝒟.t') Pt cb (moveCfg M 𝒟.T v θ V) u tag
          (𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z)) (Real.exp (-(c * 𝒟.p ^ 2 * Pt.card)))
        ((Real.exp 𝒟.p * B * (1 + Pt.card)) ^ k) := by
  obtain ⟨c, hc, henergy⟩ := see_core_energy M hM T hT ch K (σ := σ) hd0 hd0_lt
  obtain ⟨C₁, hC₁, hstep⟩ := seej_step
  obtain ⟨C₂, hC₂, hcutj⟩ := see_cut_jet M.dim
  let c₁ : GasData M σ → ℝ := fun 𝒟 => if h : IsLieFrame M 𝒟.T then (seej_rho_jet h).choose else 0
  refine ⟨c / 2, 41, by positivity, ?_⟩
  refine (((((see_reg hT).and (see_exa_scales M hM T hT ch K)).and ((see_mask_big M hM T hT ch K).and (see_exc_jet M hM T hT ch K))).and
    ((aff_along M hM T hT ch K hd0 hd0_lt hσ).and (ang_along M hM T hT ch K hd0 hd0_lt hσ))).and
    ((henergy.and (see_core_norm M hM T hT ch K hd0 hd0_lt)).and ((see_core_lists M hM T hT ch K hd0 hd0_lt hσ).and
      (seej_d0 M hM T ch K hd0)))).and
    ((((see_const (fun _ => 4 / c) fun _ _ _ _ _ _ _ => rfl).and (see_const (fun _ => C₁) fun _ _ _ _ _ _ _ => rfl)).and
      ((see_const (fun _ => C₂) fun _ _ _ _ _ _ _ => rfl).and (see_const c₁ fun _ _ _ _ _ _ _ => rfl))).and
    (((see_const (fun 𝒟 => opC 𝒟.fam) fun _ _ _ _ _ _ _ => rfl).and
      (see_const (fun _ => Real.sqrt M.repDim) fun _ _ _ _ _ _ _ => rfl)).and
      ((see_const (fun 𝒟 => 𝒟.d0 * Real.sqrt (8 / 𝒟.fam.c0)) fun _ _ _ _ _ _ _ => rfl).and
        (see_const (fun _ => (M.dim : ℝ)) fun _ _ _ _ _ _ _ => rfl)))) |>.mono ?_
  rintro 𝒟 ⟨⟨⟨⟨⟨hreg, sc⟩, hmask, hexc⟩, haff, hang0⟩, ⟨hen, hnorm⟩, hlists, hd⟩, ⟨⟨k1, k2⟩, k3, k4⟩, ⟨k5, k6⟩, k7, k8⟩
    m _ hm X V B r v hv Pt cb A u Z tag hout hAh hhA hX hon
  simp only [c₁, hreg.frame, dite_true] at k4
  obtain ⟨hCρ, hrho⟩ := (seej_rho_jet hreg.frame).choose_spec
  set Cρ := (seej_rho_jet hreg.frame).choose
  obtain ⟨hl, -, hp1, hR1, -, ht0, ht'0, -, -⟩ := see_nums hreg
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := seej_nums hreg
  obtain ⟨hb, -, -⟩ := see_sqrt_b hreg
  have hB1 := hv.one_le
  have hl1 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have hR0 : (0 : ℝ) ≤ 𝒟.R := by linarith
  have hop := one_le_opC 𝒟.fam
  -- the large number
  set E := Real.exp 𝒟.p with hE
  set N : ℝ := 1 + Pt.card with hN
  set Λ := E * B * N with hΛ
  have hE1 : 10 ^ 6 ≤ E := hl.trans n1
  have hE0 : 0 ≤ E := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hPt0 : (0 : ℝ) ≤ Pt.card := Nat.cast_nonneg _
  have hN1 : 1 ≤ N := by linarith
  have hEBΛ : E * B ≤ Λ := le_mul_of_one_le_right (by positivity) hN1
  have hEΛ : E ≤ Λ := (le_mul_of_one_le_right hE0 hB1).trans hEBΛ
  have hENΛ : E * N ≤ Λ := by
    calc E * N ≤ E * N * B := le_mul_of_one_le_right (by positivity) hB1
      _ = Λ := by rw [hΛ]; ring
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hRE : (𝒟.R : ℝ) ≤ E := (le_self_pow₀ hR1 (by norm_num)).trans n3
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  -- the moved objects
  let Zt : (Fin r → ℝ) → GasData.Field M m 𝒟.L := fun θ => 𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z
  have hself : ∀ x, 𝒟.near m Pt 24 {x} → blockOfFine m 𝒟.L x ∈ X := fun x hx =>
    hX x hx _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)
  have hnear : ∀ {k : ℕ} {x : TorusSite (m * 𝒟.L)}, k ≤ 24 → SeejNear 𝒟 m Pt k x → 𝒟.near m Pt 24 {x} := fun hk hx => by
    have h1 := seej_mono hk hx
    unfold SeejNear at h1
    rwa [Nat.cast_ofNat] at h1
  have hexc' : ∀ x, 𝒟.near m Pt 24 {x} → x ∉ 𝒟.hole m Pt → _ := fun x hx hxh =>
    hexc m hm X V B r v hv u x (hself x hx) fun y hy => by
      rw [Finset.mem_singleton.mp hy]; exact hon x (hhA x hx hxh)
  have hfixed : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ∀ x, 𝒟.near m Pt 24 {x} →
      𝒟.spins m Pt (moveCfg M 𝒟.T v θ V) u (Zt θ) x = u x := by
    refine Filter.eventually_all.mpr fun x => ?_
    by_cases hx : 𝒟.near m Pt 24 {x}
    swap
    · exact Filter.Eventually.of_forall fun θ h => absurd h hx
    by_cases hxh : x ∈ 𝒟.hole m Pt
    · exact Filter.Eventually.of_forall fun θ _ =>
        see_spins_fld m hb (Or.inl hxh) _ u Z fun hxA => absurd hxh (hAh x hxA)
    · filter_upwards [(hexc' x hx hxh).1] with θ hθ _
      exact see_spins_fld m hb (Or.inr (hhA x hx hxh)) _ u Z fun _ => hθ
  have C : SeejCtx 𝒟 m Λ Pt X V v u fun θ => 𝒟.spins m Pt (moveCfg M 𝒟.T v θ V) u (Zt θ) := by
    refine ⟨sc, hmask, by linarith, (k5.trans n1).trans hEΛ, ?_, (k6.trans n1).trans hEΛ, hd, ?_, ?_,
      see_small_open hreg.frame hv.small v, hfixed, hX, fun Y hY => ?_⟩
    · exact ((mul_le_mul k5 hreg.L_le (Nat.cast_nonneg _) (by linarith)).trans n2).trans hEΛ
    · have h1 : 0 ≤ 𝒟.d0 * Real.sqrt (8 / 𝒟.fam.c0) := mul_nonneg hd (Real.sqrt_nonneg _)
      calc 𝒟.d0 * 𝒟.t * Real.sqrt (8 / 𝒟.fam.c0) = 𝒟.d0 * Real.sqrt (8 / 𝒟.fam.c0) * 𝒟.t := by ring
        _ ≤ 𝒟.d0 * Real.sqrt (8 / 𝒟.fam.c0) := mul_le_of_le_one_right h1 n7
        _ ≤ Λ := (k7.trans n1).trans hEΛ
    · calc 32 * (Pt.card * (2 * (24 * 𝒟.R) + 6 * 𝒟.L + 1) ^ 2 : ℝ)
          = 32 * (2 * (24 * 𝒟.R) + 6 * 𝒟.L + 1 : ℝ) ^ 2 * Pt.card := by ring
        _ ≤ E * N := mul_le_mul n4 (by linarith) hPt0 hE0
        _ ≤ Λ := hENΛ
    · have h1 := hrho r (fun k => v k Y) (𝒟.t' * B) (V Y) (by positivity) fun k => hv.dir k Y hY
      refine SeejTame.of_jet h1 (by linarith) (by positivity) (by rw [pow_one]; exact (k4.trans n1).trans hEΛ) ?_
      rw [pow_one]
      calc Cρ * (𝒟.t' * B) ≤ E * (1 * B) := by
            refine mul_le_mul (k4.trans n1) (mul_le_mul_of_nonneg_right n8 hB0) (by positivity) hE0
        _ = E * B := by ring
        _ ≤ Λ := hEBΛ
  by_cases hzero : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.coreVal m (4 * 𝒟.t') Pt cb (moveCfg M 𝒟.T v θ V) u tag (Zt θ) = 0
  · exact SeeJet.of_zero hzero (Real.exp_pos _).le (by positivity)
  -- the angles
  have hang00 : ∀ x, SeejNear 𝒟 m Pt 23 x → SeejTame Λ 1 fun θ : Fin r → ℝ => 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x := by
    intro x hx
    have h1 := see_jet_of (hang0 m hm Pt x X (fun Y hY => hX x (hnear (by norm_num) hx) Y (hY.trans (by omega))) B hB1 r v
      hv.dir V hv.small u)
    refine SeejTame.of_jet h1 (by positivity) (by positivity) ?_ ?_
    · rw [pow_one]; exact ((mul_le_of_le_one_right (by positivity) n7).trans n3).trans hEΛ
    · rw [pow_one]; exact (mul_le_mul_of_nonneg_right hRE hB0).trans hEBΛ
  have hangA : ∀ x, 𝒟.near m Pt 24 {x} → x ∉ 𝒟.hole m Pt → ∀ θ, 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u (Zt θ) x =
      𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) := fun x hx hxh θ => see_ang_fld m hb (hhA x hx hxh) hxh _ u Z
  have hang1 : ∀ x, SeejNear 𝒟 m Pt 23 x → SeejTame Λ 1 fun θ : Fin r → ℝ => 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u (Zt θ) x := by
    intro x hx
    by_cases hxh : x ∈ 𝒟.hole m Pt
    · refine (hang00 x hx).congr (Filter.Eventually.of_forall fun θ => ?_)
      funext a
      simp only [GasData.ang, hxh, ite_true]
    · have hx' := hnear (by norm_num) hx
      have h1 : SeejTame Λ 1 fun θ : Fin r → ℝ => 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) := by
        refine SeejTame.of_jet (hexc' x hx' hxh).2 (by positivity) (by positivity) ?_ (by rw [pow_one]; exact hEBΛ)
        rw [pow_one]
        have h2 : 4 * (𝒟.R : ℝ) ≤ E := by
          have h3 : 4 * (𝒟.R : ℝ) ≤ 32 * (2 * (24 * 𝒟.R) + 6 * 𝒟.L + 1 : ℝ) ^ 2 := by
            have h4 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
            have h5 : (𝒟.R : ℝ) ≤ 2 * (24 * 𝒟.R) + 6 * 𝒟.L + 1 := by linarith
            nlinarith
          exact h3.trans n4
        exact ((mul_le_of_le_one_right (by positivity) n7).trans h2).trans hEΛ
      exact h1.congr (Filter.Eventually.of_forall fun θ => hangA x hx' hxh θ)
  have haff1 : ∀ i : GasData.Row m 𝒟.L, (∀ z ∈ GasData.rowCell i, SeejNear 𝒟 m Pt 9 z) →
      SeejTame Λ 1 fun θ : Fin r → ℝ => 𝒟.affRow m (moveCfg M 𝒟.T v θ V) i := by
    intro i hi
    have h1 := see_jet_of (haff m hm i X (fun x hx Y hY => hX x (hnear (by norm_num) (hi x hx)) Y (hY.trans (by omega))) B hB1 r v
      hv.dir V hv.small)
    refine SeejTame.of_jet h1 (by positivity) (by positivity) ?_ ?_
    · rw [pow_one]
      have h2 : (𝒟.R : ℝ) ^ 2 ≤ E := (pow_le_pow_right₀ hR1 (by norm_num)).trans n3
      exact ((mul_le_of_le_one_right (by positivity) n8).trans h2).trans hEΛ
    · rw [pow_one]; exact (mul_le_mul_of_nonneg_right hRE hB0).trans hEBΛ
  have hcut : ∀ x, 𝒟.near m Pt 24 {x} → x ∉ 𝒟.hole m Pt → SeeJet (fun θ : Fin r → ℝ =>
      StepModel.angleCut (𝒟.R * 𝒟.t) (𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u (Zt θ) x)) 1 (C₂ * (E * B)) := by
    intro x hx hxh
    have h1 : SeeJet (fun θ : Fin r → ℝ => 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x)) (4 * (𝒟.R * 𝒟.t)) (E * B) := by
      rw [← mul_assoc]; exact (hexc' x hx hxh).2
    have h2 := hcutj (ρ := 𝒟.R * 𝒟.t) (by positivity) h1 (by positivity) (by
      show ‖𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v 0 V) u x)‖ ≤ _
      rw [hmv0]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h3 := Finset.single_le_sum (f := fun a => 𝒟.chart.psi (𝒟.seeSpin m V u x) a ^ 2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ a)
      nlinarith [(hon x (hhA x hx hxh)).2, sq_nonneg (𝒟.R * 𝒟.t)])
    refine h2.congr (Filter.Eventually.of_forall fun θ => ?_)
    show StepModel.angleCut _ (𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u (Zt θ) x) = _
    rw [hangA x hx hxh θ]
  have hcutD : C₂ * (E * B) ≤ Λ ^ 2 := by
    rw [pow_two]; exact mul_le_mul ((k3.trans n1).trans hEΛ) hEBΛ (by positivity) hΛ0
  have hWt : ((𝒟.W * 𝒟.t) ^ 2)⁻¹ ≤ Λ ^ 2 := (n6.trans hEΛ).trans (le_self_pow₀ hΛ1 (by norm_num))
  have hPtΛ : (Pt.card : ℝ) ≤ Λ := by
    calc (Pt.card : ℝ) ≤ 1 * N := by linarith
      _ ≤ E * N := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ Λ := hENΛ
  obtain ⟨hN0, hN1'⟩ := hnorm m hm Pt
  have hmain := seej_core C hb.le (n5.trans hEΛ) ((k8.trans n1).trans hEΛ) (by linarith) hPtΛ haff1 hang00 hang1
    (by positivity) hcutD hcut hC₁ ((k2.trans n1).trans hEΛ) (fun hf ha hD => hstep hf ha hD) hWt cb tag hN0 (hlists m hm Pt u)
  -- the size, from the closed tests at `0`
  have hZ0 : ∀ x, 𝒟.near m Pt 24 {x} → x ∉ 𝒟.hole m Pt → ∑ a, 𝒟.ang m Pt V u (Zt 0) x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2 := by
    intro x hx hxh
    have h1 := hangA x hx hxh 0
    rw [hmv0] at h1
    rw [h1]; exact (hon x (hhA x hx hxh)).2
  have htests := seej_tests C hreg (cb := cb) (tag := tag) hout hZ0 hzero
  have hEn := hen m hm (4 * 𝒟.t') (Or.inr rfl) Pt V u tag (Zt 0) htests
  have hL := (abs_le.mp (hlists m hm Pt u)).1
  refine hmain.mono (mul_nonneg hN0.le (Real.exp_pos _).le) ?_ (by positivity) le_rfl
  have hp0 : 0 < 𝒟.p := by linarith
  have hcp : 4 ≤ c * 𝒟.p := by
    have h1 : 𝒟.ell ≤ 𝒟.p := (le_self_pow₀ hl1 (by norm_num)).trans hreg.p_lo
    have := (div_le_iff₀ hc).mp (k1.trans h1); linarith
  calc 𝒟.seeNorm m Pt * Real.exp _ ≤ Real.exp (𝒟.p * Pt.card) * Real.exp (-(c * 𝒟.p ^ 2 * Pt.card - Pt.card)) :=
        mul_le_mul hN1' (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-((c * 𝒟.p ^ 2 - 𝒟.p - 1) * Pt.card)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hPt0))
        nlinarith

end

end PCMMassGap
