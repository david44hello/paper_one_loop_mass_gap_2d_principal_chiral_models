-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.Hilbert
public import PCMMassGap.Defs.ExternalInputs

/-!
# Concrete Non-Vacuity & Physical-Model Sanity Witness Definitions

Definitions for unconditional physical-model checks on `SU(2) = suNGroupRep 2`:
- `TorusGreenData 4` (exact `4 × 4` discrete torus Green function);
- `SU2PhysicalSanityWitness`: concrete checks that `finVolZ > 0`, `finVolExpect _ _ 1 = 1`,
  `pinnedTorusZ > 0`, and the normalized `SU(2)` matrix-entry function `√2 * U₀₀` has
  exact product Haar `L²` norm `haarL2Sq = 1` and nontrivial `EffectiveGroup` action.
-/

@[expose] public section

namespace PCMMassGap

/-- Concrete physical-model sanity witness on `SU(2) = suNGroupRep 2` confirming that
the concrete Boltzmann partition functions, unit expectations, and Haar-normalized `SU(2)`
matrix-entry observables behave faithfully without degenerate placeholders. -/
structure SU2PhysicalSanityWitness where
  /-- Strictly positive finite-volume partition function on any finite subgraph. -/
  finVolZ_pos : ∀ (β : ℝ) (G_sub : FiniteSubgraphData (suNGroupRep 2 (le_refl 2)) β),
    0 < finVolZ (suNGroupRep 2 (le_refl 2)) G_sub
  /-- Constant observable `1` has exact finite-volume expectation `1`. -/
  finVolExpect_one : ∀ (β : ℝ) (G_sub : FiniteSubgraphData (suNGroupRep 2 (le_refl 2)) β),
    finVolExpect (suNGroupRep 2 (le_refl 2)) G_sub (fun _ => 1) = 1
  /-- Strictly positive pinned torus partition function on `(ℤ / 4ℤ)²`. -/
  pinnedTorusZ_pos : ∀ β : ℝ, 0 < pinnedTorusZ (suNGroupRep 2 (le_refl 2)) 4 β
  /-- Normalized `SU(2)` entry `u ↦ √2 * (u 0).1 0 0` has exact product Haar `L²` norm `1`. -/
  su2_entry_haar_norm_one :
    haarL2Sq (suNGroupRep 2 (le_refl 2))
      (fun u : Fin 1 → (suNGroupRep 2 (le_refl 2)).G =>
        ((Real.sqrt 2 : ℝ) : ℂ) * ((u 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 0 0)) = 1
  /-- `EffectiveGroup (SU 2)` acts nontrivially on `u ↦ √2 * (u 0).1 0 0`. -/
  su2_entry_noninvariant :
    ∃ (q : EffectiveGroup (suNGroupRep 2 (le_refl 2)).G)
      (u : Fin 1 → (suNGroupRep 2 (le_refl 2)).G),
      ((Real.sqrt 2 : ℝ) : ℂ) * ((effectiveAct q (u 0) : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 0 0) ≠
      ((Real.sqrt 2 : ℝ) : ℂ) * ((u 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ).1 0 0)

end PCMMassGap
