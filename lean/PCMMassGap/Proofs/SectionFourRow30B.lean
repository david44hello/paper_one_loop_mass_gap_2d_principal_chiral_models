-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockClosurePackaging30B
public import PCMMassGap.Proofs.SectionFourClose30B

/-!
# From the renewal of Section 3 to the drift inputs

If the block kernel record of Section 3 uses the coefficients `sectionFourAlpha`, the comparison of
Section 4 supplies the pinned torus system and the drift inputs of Proposition 4.2.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- Sections 3 and 4 combined: a renewal core `D` whose coefficients are `sectionFourAlpha` for one
operator family at the same `L` yields the block record, the pinned torus system and the drift inputs. -/
theorem exists_drift_inputs_of_core (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_blk : GeneralClusterBlockFacts) (G_lap : GeneralLaplaceWickGreenFacts)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    (D : RenewedStepCoreData M hM)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D D.L) (hrates : SectionFourRates fam)
    (halpha : ∀ h : ℕ, D.alpha h = sectionFourAlpha M T D.hL6 fam h) :
    ∃ (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M),
      Nonempty (DriftExternalInputs M B PT) := by
  obtain ⟨hproj_meas, _, _, _⟩ := smoothL5PhysicalKernelForL M hM D.L D.hL6 D.δ_obs D.hδ_pos D.hδ_le
  obtain ⟨C_last, C_prop, c_wind, C_w, hCprop, hc_wind, hCw, hcmp⟩ :=
    section_four_gauss_cmp M D.hL6 fam hrates
      (smoothL5GroupObsSpec M hM D.L D.hL6 D.δ_obs D.hδ_pos D.hδ_le) (fun _ => rfl)
      T hskew horth hclosed hsimple hcas 4 le_rfl
  let B := mkBlockClosureExternalInputs_smoothL5 M hM G_blk D
  have hB : ∀ s : ℕ, (∑ h ∈ Finset.range s, B.alpha h) =
      ∑ h ∈ Finset.range s, sectionFourAlpha M T D.hL6 fam h :=
    fun s => Finset.sum_congr rfl fun h _ => halpha h
  refine ⟨B, (drift_of_one_frame_multilayer_gauss_winding M hM G_lap B
    (smoothL5GroupObsSpec M hM D.L D.hL6 D.δ_obs D.hδ_pos D.hδ_le) hproj_meas
    T hskew horth hexp hspan hclosed 4 le_rfl C_last C_prop c_wind C_w hCprop hc_wind hCw
    (fun s => ?_)).2⟩
  have h := hcmp s
  rw [← hB s] at h
  exact h

end PCMMassGap
