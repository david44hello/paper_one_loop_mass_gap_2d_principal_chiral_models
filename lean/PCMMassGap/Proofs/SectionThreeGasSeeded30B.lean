-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvelope30B
import PCMMassGap.Proofs.SectionThreeGasSeededDeriv30B
import Mathlib

/-!
# Section 3, the gas of one step: joint bound of families with seeds

`v1.tex` lines 957-1011 and 1079-1130, `[SharpO4, Lemma 5.2, Lemma 5.3, (5.23), (5.28), Corollary D.2]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- **G3c. Families with seeds.** Without output seeds the weight has eight normalized derivatives, with output
seeds only the sup bound is claimed, at configurations whose bad bonds inside the support are the output
seeds. The bound is the product of the envelopes times a polynomial in the total load.

The core pays `exp(-c p²)` for each seed, with `c = c_L`. It pays the normalization of the frozen sites, the
list terms near the core, all fixed powers of `1/g`, and leaves `exp(-2 p)`.

Derivatives: fix the frozen spins, the tags, and the physical spins `q_x` of all exterior sites that are read.
The attached profiles keep each of them in one chart, so `Z_x = (log(q_x V⁻¹) - μ_x) / g` and the Gaussian
marginal on these sites has a smooth density in `V`. Hard factors depend on `q` alone. A derivative of the
density is a polynomial in `Z` and `1/g`. Letters that are smooth in `q` need no separate treatment here,
since every power of `1/g` is paid by the core.

TeX: 957-1011, 1079-1098, 1115-1130. O4: (5.23), (5.28), Appendix C.3, Corollary D.2.
Existing tools: `core_reserve` with `τ = t'` and `τ = 4 t'`, `letter_envelope`, `protected_chart_log_density_deriv`,
`gaussian_quad_score_L4_bound`, `eight_class_prepared_factor_product_bound`,
`centeredGaussProb_marginal_eq`. -/
theorem seeded_family_bound (S4 : SharpO4ClusterBlockInputs) (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → IsSuppConnected (𝒟.supp m) Γ → patOf Γ ≠ ∅ →
      (outInv Γ = ∅ → ∀ O ∈ 𝒟.hull m Γ, C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t'
        {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V} (𝒟.phi m (4 * 𝒟.t') Γ) (𝒟.famBound m Γ)) ∧
      ∀ V : TorusConfig M m,
        (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ 𝒟.hull m Γ ∧ bondEnd2 e ∈ 𝒟.hull m Γ) =
          outInv Γ → |𝒟.phi m 𝒟.t' Γ V| ≤ 𝒟.famBound m Γ := by
  refine ((see_deriv_bound M hM T hT ch K hd0 hd0_lt hσ).and ((see_sup_bound M hM T hT ch K hd0 hd0_lt hσ).and
    (see_reg hT))).mono ?_
  rintro 𝒟 ⟨h1, h2, hreg⟩ m _ hm Γ hAdm hconn hPt
  refine ⟨fun hout O hO => h1 m hm Γ hAdm hconn hPt hout O hO, fun V hbad => ?_⟩
  have h3 := h2 m hm Γ hAdm hPt 𝒟.t' (Or.inl rfl) V (fun e he => ?_) fun e he1 he2 he => ?_
  · refine h3.trans ?_
    unfold GasData.famBound
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun α _ => see_maj_nonneg hreg m α) ?_
    have hR1 : (1 : ℝ) ≤ 𝒟.R := by nlinarith [hreg.R_lo, hreg.ell_ge]
    have hs1 : (1 : ℝ) ≤ 1 + (𝒟.loadOf m Γ : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) (one_le_pow₀ hs1)
  · rw [← hbad] at he
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  · by_contra hcon
    refine he ?_
    rw [← hbad]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hcon⟩, he1, he2⟩

end PCMMassGap
