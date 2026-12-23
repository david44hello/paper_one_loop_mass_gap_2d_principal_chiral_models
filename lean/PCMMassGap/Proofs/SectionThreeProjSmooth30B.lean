-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeLogCurve30B
public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeProjSmoothUnif30B
import Mathlib

/-!
# Section 3, the gas of one step: the nearest-point projection is smooth inside the tube

`v1.tex` lines 847-852 and 1041-1066. The observation and its default use the nearest group element to a block
mean. Inside the tube of unique nearest points it is a smooth function of the matrix, with bounds that depend
only on the group and the radius.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical LogCurve Filter

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

/-- **Smooth nearest point.** Near a matrix `A₀` well inside the tube the nearest point moves by a smooth group
element. The constant `C` does not depend on `L` or on `A₀`.

1. The nearest point is a continuous function on the tube of twice the radius: it is unique there, and the group
   is compact.
2. If `g` is nearest to `g + E` and `|E| < generalTubeMaxRadius`, then `g` is also nearest to `g + s E` for some
   `s > 1`. Follow short steps in the direction `A - P(A)`: by step 1 the distance to the group grows at rate one,
   so by compactness there is a point at distance `s |E|` from `g` whose distance to the group is `s |E|`.
3. So `|Y|² - ⟨E, Y²⟩ ≥ (1 - 1 / s) |Y|²` on the Lie algebra: the critical equation
   `⟨T_a exp(y) g, A - exp(y) g⟩ = 0` has an invertible derivative in `y`. The implicit function theorem gives `F`.
4. Compactness of the set of all `A₀` gives one bound for all derivatives. -/
theorem proj_smooth (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) (hL : 6 ≤ L) (A₀ : Mat M),
      (∃ g : M.G, frobNormSq (A₀ - M.ρ g) ≤ (7 / 8 * δ) ^ 2) →
      ∃ F : Mat M → (Fin M.dim → ℝ), ContDiffAt ℝ 8 F A₀ ∧ F A₀ = 0 ∧
        (∀ᶠ A in 𝓝 A₀, (groupSpec M hM L hL δ hδ hδ_le).proj A =
          expG M T (F A) * (groupSpec M hM L hL δ hδ hδ_le).proj A₀) ∧
        ∀ j ≤ 8, ‖iteratedFDeriv ℝ j F A₀‖ ≤ C := by
  let P : Mat M → M.G := generalTubeProj M δ
  let S : Set (Mat M) := {A | ∃ g : M.G, fnorm (A - M.ρ g) ≤ 7 / 8 * δ}
  have hlt : 7 / 8 * δ < δ := by linarith
  have hnear : ∀ A : Mat M, (∃ g : M.G, fnorm (A - M.ρ g) < δ) → IsNear A (P A) := fun A ⟨g, hg⟩ g' =>
    fnorm_sq_le.mpr (generalTubeProj_nearest M δ A ⟨g, by
      rw [← fnorm_sq]; exact pow_lt_pow_left₀ hg (fnorm_nonneg _) two_ne_zero⟩ g')
  have hloc : ∀ A₀ ∈ S, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ A₁ in 𝓝 A₀, ProjsGood T P C A₁ := by
    rintro A₀ ⟨g, hg⟩
    have h1 : IsNear A₀ (P A₀) := hnear A₀ ⟨g, hg.trans_lt hlt⟩
    have h2 : fnorm (A₀ - M.ρ (P A₀)) ≤ 7 / 8 * δ := (h1 g).trans hg
    obtain ⟨G, hG, hG0, hev⟩ := projs_local hT (nearUniq_max hM) h1 (by linarith)
    refine projs_uniform_local hT hG hG0 ?_
    have h3 : ∀ᶠ A in 𝓝 A₀, fnorm (A - M.ρ (P A₀)) < δ :=
      (continuous_fnorm.comp (continuous_id.sub continuous_const)).continuousAt.eventually_lt continuousAt_const
        (h2.trans_lt hlt)
    filter_upwards [hev, h3] with A hA hA'
    exact hA (P A) (hnear A ⟨_, hA'⟩)
  obtain ⟨C, hC, hgood⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ A ∈ S, ProjsGood T P C A := by
    refine (isCompact_projs_tube M (7 / 8 * δ)).induction_on (p := fun s => ∃ C : ℝ, 1 ≤ C ∧ ∀ A ∈ s, ProjsGood T P C A)
      ⟨1, le_rfl, fun A hA => hA.elim⟩ (fun s t hst ⟨C, hC, h⟩ => ⟨C, hC, fun A hA => h A (hst hA)⟩)
      (fun s t ⟨C, hC, h⟩ ⟨C', _, h'⟩ => ⟨max C C', hC.trans (le_max_left _ _), fun A hA =>
        hA.elim (fun hs => (h A hs).mono (le_max_left _ _)) fun ht => (h' A ht).mono (le_max_right _ _)⟩)
      fun A₀ hA₀ => ?_
    obtain ⟨C, hC, h⟩ := hloc A₀ hA₀
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, C, hC, fun A hA => hA⟩
  refine ⟨C, hC, fun L hL A₀ ⟨g, hg⟩ => ?_⟩
  exact hgood A₀ ⟨g, fnorm_le_of_sq_le (by positivity) hg⟩

end PCMMassGap
