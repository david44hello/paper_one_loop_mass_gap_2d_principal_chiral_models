-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededMeasLetters30B
import Mathlib

/-!
# Section 3, families with seeds: measurability of the integrand

* `see_meas_core`: the core factor is measurable in the frozen spins and the field.
* `seem_meas_atom_of_level`, `see_meas_atom`: so is every letter. The letters with winding labels need that the fine torus
  is a period of the input level, since a state is regular at such periods only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ}

/-- The core factor is measurable in the frozen spins and the field. -/
theorem see_meas_core (h : SeeReg K 𝒟) (m : ℕ) [NeZero m] (τ : ℝ) (Pt : Finset (Seed m 𝒟.L))
    (cb : Finset (TorusBond (m * 𝒟.L))) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L => 𝒟.coreVal m τ Pt cb V ω.1 tag ω.2 :=
  GasData.seem_core h.proj_meas τ Pt cb V tag

/-- Every letter is measurable in the frozen spins and the field, if the fine torus is a period of the input level. -/
theorem seem_meas_atom_of_level (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    (hn : LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L))
    (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (α : Atom m 𝒟.L) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L => 𝒟.atomVal m τ Pt V ω.1 tag ω.2 α :=
  GasData.seem_atom h.proj_meas h.state hn τ Pt V tag α

/-- The fine torus is a period of the input level. -/
lemma seem_level (h : SeeReg K 𝒟) (m : ℕ) [NeZero m] (hm : 𝒟.Period m) :
    LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L) := h.level m hm

/-- Every letter is measurable in the frozen spins and the field. -/
theorem see_meas_atom (h : SeeReg K 𝒟) (m : ℕ) [NeZero m] (hm : 𝒟.Period m) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L))
    (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (α : Atom m 𝒟.L) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L => 𝒟.atomVal m τ Pt V ω.1 tag ω.2 α :=
  seem_meas_atom_of_level h m (seem_level h m hm) τ Pt V tag α

end PCMMassGap
