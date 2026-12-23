-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededEnergyAngles30B
public import PCMMassGap.Proofs.SectionThreeGasSeededTests30B
public import PCMMassGap.Proofs.SectionThreeReserve30B
import Mathlib

/-!
# Section 3, families with seeds: the reserve on the closed tests

`v1.tex` lines 957-1011, `[SharpO4, Lemma 5.2]`. The reserve of `core_reserve` for the whole pattern, in the scales of a
step: `b t ^ 2 ≥ p ^ 2 / 2`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16)

include hT hd0 hd0_lt in
/-- The reserve of a whole pattern in the data of a step. -/
theorem seec_reserve : ∃ c : ℝ, 0 < c ∧ GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ τ : ℝ, 𝒟.t' ≤ τ → τ ≤ 4 * 𝒟.t' →
    ∀ (m : ℕ) [NeZero m] (V : TorusConfig M m) (q : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
      (Pt : Finset (Seed m 𝒟.L)) (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ),
      𝒟.model.SectorTests m 𝒟.W 𝒟.t τ 𝒟.R V q tag Pt →
      (∀ x, 𝒟.near m Pt 6 {x} → ¬𝒟.near m Pt 2 {x} →
        q x = expG M 𝒟.T (ξ x) * V (blockOfFine m 𝒟.L x) ∧ ∑ a, ξ x a ^ 2 ≤ (16 * (𝒟.L + 𝒟.W) * 𝒟.t) ^ 2) →
      c * 𝒟.t ^ 2 * (Pt.card : ℝ) ≤
        𝒟.model.assignedRows m 𝒟.d0 𝒟.t τ 𝒟.R V q tag Pt - 𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt := by
  obtain ⟨c, W₀, hc, hW₀, h1⟩ := core_reserve M hM T hT K hd0 hd0_lt
  refine ⟨c, hc, W₀, 0, hW₀, fun W D hW _ δ hδ hδ_le => ?_⟩
  obtain ⟨L₀, hL₀, h2⟩ := h1 W hW δ hδ hδ_le
  refine ⟨L₀, hL₀, fun L hL neL hLL hk fam hfam hr B => ?_⟩
  obtain ⟨P₀, h3⟩ := h2 L hL hLL hk fam hfam hr
  refine ⟨0, P₀, fun Cadm P _ hP => ?_⟩
  obtain ⟨H₀, h4⟩ := h3 P hP
  refine ⟨H₀, fun H' hH' h lists _ _ b _ _ S _ N _ τ hτ1 hτ2 m _ V q tag Pt ξ htest hang => ?_⟩
  exact h4 H' hH' τ hτ1 hτ2 h lists m V q tag Pt Pt ξ subset_rfl (fun s hs s' hs' hn => absurd hs' hn) htest
    fun x hx6 hx2 => hang x hx6 fun ⟨s, hs, hw⟩ => hx2 s hs hw

include hT hd0 hd0_lt in
/-- **The reserve on the closed tests**, from `core_reserve` and `see_core_angles`. -/
theorem see_core_energy : ∃ c : ℝ, 0 < c ∧ GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ τ : ℝ, τ = 𝒟.t' ∨ τ = 4 * 𝒟.t' → ∀ (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
      (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L),
      𝒟.SeeCoreTests m τ Pt V (𝒟.spins m Pt V u Z) tag (𝒟.ang m Pt V u Z) →
      c * 𝒟.p ^ 2 * Pt.card ≤ 𝒟.seeEnergy m τ Pt V (𝒟.spins m Pt V u Z) tag (𝒟.ang m Pt V u Z) := by
  obtain ⟨c, hc, h1⟩ := seec_reserve M hM T hT ch K (σ := σ) hd0 hd0_lt
  refine ⟨c / 2, half_pos hc, ((see_reg hT).and (h1.and (see_core_angles M hM T hT ch K hd0 hd0_lt))).mono ?_⟩
  rintro 𝒟 ⟨h, h2, h3⟩ m _ hm τ hτ Pt V u tag Z ht
  have ht0 := seeh_t_pos h
  have ht'0 : 0 < 𝒟.t' := by linarith [h.t_le]
  have hb := seeh_b_pos h
  have h4 := h2 τ (by rcases hτ with rfl | rfl <;> linarith) (by rcases hτ with rfl | rfl <;> linarith) m V
    (𝒟.spins m Pt V u Z) tag Pt (𝒟.ang m Pt V u Z) ht.1 (h3 m hm τ Pt V u tag Z ht)
  have hbt : 𝒟.p ^ 2 / 2 ≤ 𝒟.b * 𝒟.t ^ 2 := by
    have h5 : 𝒟.H * Real.exp (-(𝒟.ell / 2)) ^ 2 = 1 := by
      rw [h.H_eq, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      push_cast; ring
    calc 𝒟.p ^ 2 / 2 = 𝒟.H / 2 * 𝒟.t ^ 2 := by
          rw [h.t_eq]
          linear_combination (-(𝒟.p ^ 2 / 2)) * h5
      _ ≤ 𝒟.b * 𝒟.t ^ 2 := mul_le_mul_of_nonneg_right h.b_lo (sq_nonneg _)
  have hn : (0 : ℝ) ≤ Pt.card := Nat.cast_nonneg _
  unfold GasData.seeEnergy
  calc c / 2 * 𝒟.p ^ 2 * Pt.card = 𝒟.p ^ 2 / 2 * (c * Pt.card) := by ring
    _ ≤ 𝒟.b * 𝒟.t ^ 2 * (c * Pt.card) := mul_le_mul_of_nonneg_right hbt (by positivity)
    _ = 𝒟.b * (c * 𝒟.t ^ 2 * Pt.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hb.le

end

end PCMMassGap
