-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumData30B
public import PCMMassGap.Proofs.SectionThreeVacuumPoly30B
import Mathlib

/-!
# Section 3, the vacuum part: the comparison with the canonical lists at one anchor

* `VacData.FullExp`: the expansion of `anchorLog` for the complete kernels has polynomial coefficients.
* `VacData.ListExp`: the same for the kinetic energy and the new lists.
* `VacData.expValue`: the value of an expansion at the coupling of the step.

The comparison of `lowAnchor` with the expansion for the complete kernels is `low_vs_full` in
`SectionThreeVacuumShortExpEnd30B`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace VacData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ)

/-- The polynomials `c` are the coefficients of the expansion of `anchorLog` for the complete kernels on the
torus of side `m`. -/
def FullExp (m : ℕ) [NeZero m] (c : Fin 5 → MvPolynomial (TorusSite m × Fin M.dim) ℝ) : Prop :=
  (∀ k, (c k).totalDegree ≤ 16) ∧ ∀ Y : TorusSite m → Fin M.dim → ℝ, ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r₀ →
      ExpandsTo (fun g => 𝒟.full.anchorLog m r₁ g Y) fun k => (c k).eval fun p => Y p.1 p.2

/-- The canonical form on the torus of side `m`, as a function of the coupling and of the normalized angles. -/
noncomputable def canonForm (m : ℕ) [NeZero m] (g : ℝ) (Y : TorusSite m → Fin M.dim → ℝ) : ℝ :=
  let V : TorusConfig M m := fun x => expG M 𝒟.T (fun a => g * Y x a)
  (𝒟.al + 𝒟.ka * g ^ 2) * 𝒟.full.kinAnchor m V +
    listsAt 𝒟.T 𝒟.lists' ((g ^ 2)⁻¹ + 𝒟.al + 𝒟.ka * g ^ 2) (fun _ => True) (anchoredCfg V 0)

/-- The polynomials `c` are the coefficients of the expansion of the canonical form. -/
def ListExp (m : ℕ) [NeZero m] (c : Fin 5 → MvPolynomial (TorusSite m × Fin M.dim) ℝ) : Prop :=
  (∀ k, (c k).totalDegree ≤ 16) ∧ ∀ Y : TorusSite m → Fin M.dim → ℝ,
    ExpandsTo (fun g => 𝒟.canonForm m g Y) fun k => (c k).eval fun p => Y p.1 p.2

/-- The value of an expansion at the coupling of the step, for a field on the ball. -/
noncomputable def expValue (m : ℕ) (c : Fin 5 → MvPolynomial (TorusSite m × Fin M.dim) ℝ)
    (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) : ℝ :=
  ∑ k : Fin 5, ((c k).eval (𝒟.extTor m y) - (c k).eval 0) * 𝒟.g ^ (k : ℕ)

end VacData

end PCMMassGap
