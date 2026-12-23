-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededExc30B
import Mathlib

/-!
# Section 3, families with seeds: the field on the sites with fixed spins

On `A` the field is `√b` times the difference of the angle of the fixed spin and the predicted angle.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

section

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- On `A` the angle at the new field is the logarithm of the given spin. -/
lemma see_ang_fld (hb : 0 < 𝒟.b) {Pt : Finset (Seed m 𝒟.L)} {A : Finset (TorusSite (m * 𝒟.L))}
    {x : TorusSite (m * 𝒟.L)} (hx : x ∈ A) (hxh : x ∉ 𝒟.hole m Pt) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L) :
    𝒟.ang m Pt V u (𝒟.seeFld m Pt A V u Z) x = 𝒟.chart.psi (𝒟.seeSpin m V u x) := by
  funext a
  have h1 : 𝒟.seeFld m Pt A V u Z (x, a) =
      Real.sqrt 𝒟.b * (𝒟.chart.psi (𝒟.seeSpin m V u x) a - 𝒟.mean m Pt V u x a) := by
    show (if x ∈ 𝒟.hole m Pt then (0 : ℝ) else if x ∈ A then _ else _) = _
    rw [ite_eq_right hxh, ite_eq_left hx]
  unfold GasData.ang
  rw [ite_eq_right hxh, h1, Real.sqrt_inv, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hb).ne']
  ring

end

/-- Powers of `log H` against `p` and `exp p`. -/
lemma see_ell_pow {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) {n : ℕ} (hn : n ≤ 99) :
    𝒟.ell * 𝒟.ell ^ n ≤ 𝒟.p := by
  have h1 := h.ell_big
  have h0 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  calc 𝒟.ell * 𝒟.ell ^ n = 𝒟.ell ^ (n + 1) := by ring
    _ ≤ 𝒟.ell ^ 100 := pow_le_pow_right₀ h0 (by omega)
    _ ≤ 𝒟.p := h.p_lo

/-- `√b t` is at most `2 p`. -/
lemma see_sqrt_b {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) :
    0 < 𝒟.b ∧ Real.sqrt 𝒟.b * 𝒟.t ≤ 2 * 𝒟.p ∧ Real.sqrt 𝒟.b⁻¹ ≤ 1 := by
  obtain ⟨hl, -, hp1, -, -, ht0, -, -, -⟩ := see_nums h
  have hH : 0 < 𝒟.H := by rw [h.H_eq]; exact Real.exp_pos _
  have hb : 0 < 𝒟.b := by linarith [h.b_lo]
  refine ⟨hb, ?_, ?_⟩
  · have h1 : Real.sqrt 𝒟.b ≤ 2 * Real.exp (𝒟.ell / 2) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, h.b_hi.trans ?_⟩
      have h2 : Real.exp (𝒟.ell / 2) ^ 2 = 𝒟.H := by
        rw [h.H_eq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, h2]; linarith
    calc Real.sqrt 𝒟.b * 𝒟.t ≤ 2 * Real.exp (𝒟.ell / 2) * 𝒟.t := mul_le_mul_of_nonneg_right h1 ht0.le
      _ = 2 * 𝒟.p * (Real.exp (𝒟.ell / 2) * Real.exp (-(𝒟.ell / 2))) := by rw [h.t_eq]; ring
      _ = 2 * 𝒟.p := by rw [← Real.exp_add]; simp
  · have h3 : 1 ≤ 𝒟.b := by
      have h4 : 2 ≤ 𝒟.H := by rw [h.H_eq]; linarith [Real.add_one_le_exp 𝒟.ell]
      linarith [h.b_lo]
    exact Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ h3)

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

/-- A bound of the form of `ang_along` as a `SeeJet`. -/
lemma see_jet_of {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin r → ℝ) → F} {a D : ℝ}
    (h : ContDiffAt ℝ 8 f 0 ∧ (r ≤ 8 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j f 0‖ ≤ D ^ j * a)) : SeeJet f a D :=
  ⟨h.1, fun hr j hj => (h.2 hr j hj).trans (le_of_eq (mul_comm _ _))⟩

include hM hT hd0 hd0_lt hσ in
/-- **The field on `A`.** It is `√b` times the difference of the angle and the predicted angle. -/
theorem see_fld_jet : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ (X : Finset (TorusSite m)) (V : TorusConfig M m) (B : ℝ) (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
      𝒟.SeeMoveOk m X V B v → ∀ (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L)))
      (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)), x ∈ A →
      x ∉ 𝒟.hole m Pt → (∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2 → Y ∈ X) → 𝒟.SeeOnA m {x} V u →
      ∀ a, SeeJet (fun θ : Fin r → ℝ => 𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z (x, a)) (Real.exp 𝒟.p)
        (Real.exp 𝒟.p * B) := by
  refine (((see_exc_jet M hM T hT ch K).and (ang_along M hM T hT ch K hd0 hd0_lt hσ)).and (see_reg hT)).mono ?_
  rintro 𝒟 ⟨⟨h1, h2⟩, hreg⟩ m _ hm X V B r v hv Pt A u Z x hxA hxh hX hon a
  obtain ⟨hl, -, hp1, hR1, hR3, ht0, ht'0, hpe, -⟩ := see_nums hreg
  obtain ⟨hb, hbt, -⟩ := see_sqrt_b hreg
  have hB1 := hv.one_le
  have hl1 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have hxX : blockOfFine m 𝒟.L x ∈ X := hX _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)
  have hRe : (𝒟.R : ℝ) ≤ Real.exp 𝒟.p := by
    have h3 := see_ell_pow hreg (n := 3) (by norm_num)
    have h4 : 𝒟.ell ^ 3 ≤ 𝒟.ell * 𝒟.ell ^ 3 := le_mul_of_one_le_left (by positivity) hl1
    linarith
  -- the angle of the fixed spin and the predicted angle
  have j1 := (h1 m hm X V B r v hv u x hxX hon).2.apply a
  have hjet := see_jet_of (h2 m hm Pt x X (fun Y hY => hX Y (hY.trans (by omega))) B hB1 r v hv.dir V hv.small u)
  have j2 := (hjet.apply a).mono (by positivity) le_rfl (by positivity)
    (mul_le_mul_of_nonneg_right hRe (by linarith : (0 : ℝ) ≤ B))
  have j3 := (j1.sub j2).const_mul (Real.sqrt 𝒟.b)
  have hform : (fun θ : Fin r → ℝ => 𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z (x, a)) = fun θ =>
      Real.sqrt 𝒟.b * (𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) a -
        𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x a) := by
    funext θ
    have h5 : 𝒟.ang m Pt (moveCfg M 𝒟.T v θ V) u 0 x a = 𝒟.mean m Pt (moveCfg M 𝒟.T v θ V) u x a := by
      unfold GasData.ang
      rw [ite_eq_right hxh]
      simp
    rw [h5]
    show (if x ∈ 𝒟.hole m Pt then (0 : ℝ) else if x ∈ A then _ else _) = _
    rw [ite_eq_right hxh, ite_eq_left hxA]
  rw [hform]
  refine j3.mono (by positivity) ?_ (by positivity) le_rfl
  -- the size
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hR9 : (𝒟.R : ℝ) ^ 9 ≤ 𝒟.ell ^ 27 := by
    calc (𝒟.R : ℝ) ^ 9 ≤ (𝒟.ell ^ 3) ^ 9 := pow_le_pow_left₀ (by linarith) hR3 9
      _ = _ := by ring
  have hR9' : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 9 := le_self_pow₀ hR1 (by norm_num)
  have h6 := see_ell_pow hreg (n := 27) (by norm_num)
  calc Real.sqrt 𝒟.b * (4 * 𝒟.R * 𝒟.t + 𝒟.R ^ 9 * 𝒟.t) = Real.sqrt 𝒟.b * 𝒟.t * (4 * 𝒟.R + 𝒟.R ^ 9) := by ring
    _ ≤ 2 * 𝒟.p * (5 * 𝒟.ell ^ 27) := by
        refine mul_le_mul hbt (by linarith) (by positivity) (by linarith)
    _ ≤ 𝒟.p ^ 2 / 2 := by
        have h7 : 20 * 𝒟.ell ^ 27 ≤ 𝒟.p :=
          le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h6
        nlinarith
    _ ≤ Real.exp 𝒟.p := by linarith [Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 𝒟.p)]

end

end PCMMassGap
