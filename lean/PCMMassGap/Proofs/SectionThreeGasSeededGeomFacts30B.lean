-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGeomHull30B
import Mathlib

/-!
# Section 3, families with seeds: two facts about the scales that `SeeReg` does not list

* The fine torus is an admitted period at the input level. The bounds of the winding labels hold on admitted periods
  only, and `SeeReg` does not say that `L` is a power of two.
* The radius of the chart is at least `1 / log H`. The chart is chosen before `H'`, and `SeeReg` does not mention it.

Both hold in the regime, `seeh_reg_extra`. They should be fields of `SeeReg`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- **The two missing facts hold in the regime.** -/
theorem seeh_reg_extra (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => (∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)) ∧ 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell :=
  (hit_period M hM T ch K d0 σ).and (see_const (fun 𝒟 => 𝒟.chart.r₀⁻¹) fun _ _ _ _ _ _ _ => rfl)

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The fine torus of a period is a period of the input level. -/
lemma seeh_fine_period (h : SeeReg K 𝒟) (hm : 𝒟.Period m) : LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L) := h.level m hm

/-- The radius of the chart is chosen before `H'`. -/
lemma seeh_chart_rad (h : SeeReg K 𝒟) : 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell := h.chart_rad

/-- **Diameter of a complete support.** The letters with a nonzero envelope have connected graphs, a record, or
short steps. -/
theorem see_hull_dist {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]
    (h : SeeReg K 𝒟) (hm : 𝒟.Period m) {Γ : Finset (Atom m 𝒟.L)}
    (hc : IsSuppConnected (𝒟.supp m) Γ) (hlive : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) :
    ∀ O ∈ 𝒟.hull m Γ, ∀ Y ∈ 𝒟.hull m Γ,
      (torusSiteDist m O Y : ℝ) ≤ (𝒟.R : ℝ) ^ 2 * (1 + 𝒟.loadOf m Γ) :=
  seeh_hull_dist h (seeh_fine_period h hm) hc hlive

end GasData

end PCMMassGap
