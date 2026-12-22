-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.ExternalInputs
import PCMMassGap.Proofs.CasimirOfSimple

/-!
# The Lie basis of an eligible model, with the Casimir number for every basis vector (TeX lines 87 to 89)

`IsSimpleNonAbelianModel` fixes the number `c_G` only through the total `∑_b ∑_a ‖[T_a, T_b]‖² = dim(𝔤) c_G`. Because the Lie algebra is
simple, the sum over `a` is `c_G` for every single `b` (Schur's lemma, `casimir_const_of_total`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-- The orthonormal basis of the Lie algebra, with `∑_a ‖[T_a, T_b]‖² = c_G` for every `b`. -/
theorem IsSimpleNonAbelianModel.has_orthonormal_lie_basis {M : PCMGroupRep} (hM : IsSimpleNonAbelianModel M) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
        X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        I ≤ Submodule.span ℝ (Set.range T) →
        (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
        I = ⊥ ∨ I = Submodule.span ℝ (Set.range T)) ∧
      (∀ b, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG) := by
  obtain ⟨T, hskew, horth, hexp, hspan, hclosed, hsimple, htot⟩ := hM.exists_orthonormal_lie_basis
  exact ⟨T, hskew, horth, hexp, hspan, hclosed, hsimple, casimir_const_of_total T hskew horth hclosed hsimple htot⟩

end PCMMassGap
