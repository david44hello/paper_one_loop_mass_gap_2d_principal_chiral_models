-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGeom30B
public import PCMMassGap.Proofs.SectionThreeGasSeededTests30B
public import PCMMassGap.Proofs.SectionThreeGasSeededEnergy30B
public import PCMMassGap.Proofs.SectionThreeGasSeededLists30B
public import PCMMassGap.Proofs.SectionThreeGasSeededNorm30B
import Mathlib

/-!
# Section 3, families with seeds: size of the core factor

`v1.tex` lines 957-1011, `[SharpO4, Lemma 5.2, (5.23)]`. On the closed tests the core factor is at most
`exp (-c p²)` for each seed. The reserve pays the normalization of the frozen sites and the list terms.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hT hd0 hd0_lt hσ in
/-- **Size of the core factor.** -/
theorem see_core_sup : ∃ c : ℝ, 0 < c ∧ GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ τ : ℝ, τ = 𝒟.t' ∨ τ = 4 * 𝒟.t' → ∀ (Pt : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
      (V : TorusConfig M m), 𝒟.SeeOutOk m τ Pt V → ∀ (u : TorusConfig M (m * 𝒟.L))
      (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L),
      |𝒟.coreVal m τ Pt cb V u tag Z| ≤ Real.exp (-(c * 𝒟.p ^ 2 * Pt.card)) := by
  obtain ⟨c, hc, h1⟩ := see_core_energy M hM T hT ch K (σ := σ) hd0 hd0_lt
  refine ⟨c / 2, by positivity, ?_⟩
  refine (((h1.and (see_core_norm M hM T hT ch K hd0 hd0_lt)).and (see_core_lists M hM T hT ch K hd0 hd0_lt hσ)).and
    ((see_reg hT).and (see_const (fun _ => 4 / c) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ m _ hm τ hτ Pt cb V hV u tag Z
  by_cases hne : 𝒟.coreVal m τ Pt cb V u tag Z = 0
  · rw [hne, abs_zero]; exact (Real.exp_pos _).le
  have hE := h1 m hm τ hτ Pt V u tag Z (see_core_tests h4 m hV hne)
  have hL := (abs_le.mp (h3 m hm Pt (𝒟.spins m Pt V u Z))).1
  obtain ⟨hN0, hN⟩ := h2 m hm Pt
  refine (see_core_le_exp h4 m hN0).trans ?_
  have hell : 100 ≤ 𝒟.ell := h4.ell_ge
  have hp1 : 𝒟.ell ≤ 𝒟.p := (le_self_pow₀ (by linarith) (by norm_num)).trans h4.p_lo
  have hp0 : 0 < 𝒟.p := by linarith
  have hcp : 4 ≤ c * 𝒟.p := by
    have := (div_le_iff₀ hc).mp (h5.trans hp1); linarith
  have hn : (0 : ℝ) ≤ Pt.card := Nat.cast_nonneg _
  calc 𝒟.seeNorm m Pt * Real.exp _ ≤ Real.exp (𝒟.p * Pt.card) * Real.exp (-(c * 𝒟.p ^ 2 * Pt.card - Pt.card)) :=
        mul_le_mul hN (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-((c * 𝒟.p ^ 2 - 𝒟.p - 1) * Pt.card)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hn))
        nlinarith

end

end PCMMassGap
