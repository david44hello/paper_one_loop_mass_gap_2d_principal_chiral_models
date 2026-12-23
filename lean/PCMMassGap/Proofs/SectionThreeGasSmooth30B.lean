-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvelope30B
public import PCMMassGap.Proofs.SectionThreeGasHitsFam30B
import Mathlib

/-!
# Section 3, the gas of one step: joint bound of families without seeds

`v1.tex` lines 1067-1130, `[SharpO4, Lemma 5.3, Lemma D.1]` for a product of smooth letters.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- **G3b. Families without seeds.** Their weight has eight normalized derivatives, measured from any site of
the support. They are at most the product of the envelopes times a polynomial in the total load.

Proof from `letter_envelope`: for the empty pattern the law of `Z` does not depend on the output spins, so
one differentiates under the integral at fixed `Z`. A site of the support has distance at most
`16 R' load` from the anchor, which gives `B`. The placements of eight derivatives are polynomial in the
number of letters. The rates at one site have a small sum, so the product of the growth factors has a Gaussian
integral of at most `exp(C_L R⁻²)` for each letter. The factors `1/2` in `letter_envelope` pay for this. No
independence is used.

TeX: 1099-1130. O4: Lemma 5.3, (5.26), Lemma D.1.
Existing tools: `sharpO4_appD_gaussian_product` (or its determinant estimate), `C8Bound.prod`,
`hasFDerivAt_integral_of_dominated_of_fderiv_le`. -/
theorem smooth_family_bound (S4 : SharpO4ClusterBlockInputs) (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → IsSuppConnected (𝒟.supp m) Γ → patOf Γ = ∅ →
      ∀ O ∈ 𝒟.hull m Γ, C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t'
        {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V} (𝒟.phi m (4 * 𝒟.t') Γ) (𝒟.famBound m Γ) := by
  refine ((((letter_envelope M hM T hT ch K hd0 hd0_lt hσ).and (hit_facts M hM T ch K d0 σ)).and
    ((hit_period M hM T ch K d0 σ).and (hit_state M hM T ch K d0 σ))).and
    ((hit_smooth_facts M hM T hT ch K d0 σ).and (gas_scales M hM T ch K d0 σ one_pos))).hit_mono ?_
  rintro 𝒟 ⟨⟨⟨henv, hf⟩, hper, hS, hN⟩, hs, hsc⟩ m _ hm Γ ha hconn hpat O hO
  exact GasData.hit_family (henv m hm) hf ⟨hS, hN, hper m hm⟩ hs
    (GasData.maj_nonneg m hsc ⟨hN.errB_nonneg, hN.errW_nonneg, hN.covB_nonneg, hN.covW_nonneg⟩)
    ha hconn hpat hO

end PCMMassGap
