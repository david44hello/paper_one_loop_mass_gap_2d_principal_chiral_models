-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeGasExactSplit30B
import Mathlib

/-!
# Section 3, the gas of one step: exact factorization

`v1.tex` lines 1151-1156, `[SharpO4, Appendix C.4, C.5, Lemma C.2]`. No estimate enters.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- **G2a. Factorization.** The empty family has weight one. Families with disjoint complete supports
factor. A family with a nonzero weight has no atom without support. If a family has no output seed and all
bonds inside its support are good, then the formula with the cutoff `4 t'` agrees with the actual one.

TeX: 1151-1153. O4: Appendix C.4, C.5, Lemma C.2.
Idea: the window cutoff gives zero covariance between separated sets, so the Gaussian law is a product, as are
the laws of the frozen spins and of the tags. Every formula reads only sites over the complete support of
its atom, and the holes near them.
Existing tools:
`centeredGaussProb_block_factorize`, `primary_pattern_torus_geometry`. -/
theorem phi_exact (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      (∀ V, 𝒟.phi m 𝒟.t' ∅ V = 1) ∧
      (∀ Γ₁ Γ₂ V, Disjoint (𝒟.hull m Γ₁) (𝒟.hull m Γ₂) →
        𝒟.phi m 𝒟.t' (Γ₁ ∪ Γ₂) V = 𝒟.phi m 𝒟.t' Γ₁ V * 𝒟.phi m 𝒟.t' Γ₂ V) ∧
      (∀ Γ V, 𝒟.phi m 𝒟.t' Γ V ≠ 0 → ∀ α ∈ Γ, (𝒟.supp m α).Nonempty) ∧
      ∀ Γ V, outInv Γ = ∅ → GoodOnTorus M m 𝒟.t' (𝒟.hull m Γ) V →
        𝒟.phi m (4 * 𝒟.t') Γ V = 𝒟.phi m 𝒟.t' Γ V := by
  refine (exa_regime M hM T hT ch K d0 σ).mono fun 𝒟 hD m _ hm => ⟨fun V => 𝒟.phi_empty m _ V,
    fun Γ₁ Γ₂ V h => exa_phi_mul hD hm le_rfl h V, fun Γ V h α hα => ?_, fun Γ V _ h => exa_phi_good hD hm h⟩
  by_contra hne
  refine h (exa_phi_deg hD hm hα (fun hN => hne ?_) _ V)
  obtain ⟨Y, hY⟩ := hN.1
  exact ⟨Y, Finset.mem_filter.2 ⟨Finset.mem_univ _, Y, hY, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩⟩

end PCMMassGap
