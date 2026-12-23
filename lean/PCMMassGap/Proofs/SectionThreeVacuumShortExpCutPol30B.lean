-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpGoodP30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpPj30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpBad30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpBadNums30B
import Mathlib

/-!
# Section 3, the vacuum part: the assembly of the comparison of the vertices

`vacx_cut_pol_of_parts`: the connected expectations of the vertices with cutoffs are those of the polynomials of the complete
vertices up to `H'^(-21/10) / 8`, given the size of the predicted angles and the size of one vertex with its cutoffs.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

/-- **The comparison of the connected expectations** from the size of the predicted angles and of the vertices with their
cutoffs. All other parts are proved. -/
theorem vacx_cut_pol_of_parts (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hangle : CoefRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ y ∈ 𝒟.jetDom,
      ∀ O ∈ 𝒟.nearTor m, ∀ x ∈ 𝒟.regTor m O, ∀ a,
        |𝒟.model.predMean m (𝒟.torV m y) x a| ≤ 𝒟.R * 𝒟.t / (2 * (M.dim + 1)))
    (hcut : CoefRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m →
      ∀ (i : StepModel.VacIdx m 𝒟.L) Z,
        JetLe 𝒟.jetDom (𝒟.H' ^ (-(19 / 40 : ℝ))) fun y => 𝒟.cutV m (𝒟.torV m y) i Z) :
    CoefRegime M hM T K d0 σ fun 𝒟 V => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m →
      JetLe 𝒟.jetDom 𝒟.quarter fun y =>
        𝒟.cumAt m (𝒟.model.law m) (𝒟.cutAt m y) - 𝒟.cumAt m (𝒟.model.law m) (𝒟.polAt m V y) := by
  choose! C hC1 hC using vacx_cexp_jet
  set C₀ : ℝ := ∑ n ∈ Finset.range 4, |C n| + 1 with hC₀
  have hCn : ∀ n ≤ 3, C n ≤ C₀ := fun n hn => by
    have h1 := Finset.single_le_sum (f := fun n => |C n|) (fun n _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : n < 4))
    have h2 := le_abs_self (C n)
    linarith
  have hC₀1 : 1 ≤ C₀ := le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => abs_nonneg _)
  refine ((vacx_good_regime M hM T hT K d0 hσ hangle).and (hcut.and ((vacx_pol_jet_proof M hM T hT K d0 hσ).and
    ((vacx_bad_proof M hM T hT K d0 hσ).and (vacx_cut_nums_proof M hM T hT K d0 hσ (4 * C₀)))))).mono ?_
  rintro 𝒟 V ⟨⟨m₁, h1⟩, ⟨m₂, h2⟩, ⟨m₃, h3⟩, ⟨m₄, h4⟩, hN⟩
  refine ⟨m₁ + m₂ + m₃ + m₄, fun m _ hm => vacx_cut_pol_of hN hC₀1 ?_ (h1 m (by omega)) (h2 m (by omega)) (h3 m (by omega))
    (h4 m (by omega))⟩
  intro n hn Ω _ μ _ B _ d D hD δ hδ f h A Δ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  exact (hC n hn μ hD hδ f h A Δ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).mono (mul_le_mul_of_nonneg_right (hCn n hn) hδ.le)

end PCMMassGap
