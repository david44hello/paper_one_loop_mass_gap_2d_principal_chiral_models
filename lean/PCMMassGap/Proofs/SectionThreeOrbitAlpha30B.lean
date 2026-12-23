-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaI30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h = sectionFourAlpha`

* `alp_quart`: the quartic part of the second order continues the recursion of `V4_bulk`.
* `alp_affine`: the quadratic part of the second order at affine fields is `α_h / 2` times the square of the slopes.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β B r : ℝ}
  {s : DI M L σ β} {V : Fin 4 → Fam (Leg M.dim)}

/-- **The quartic part.** If the old quartic list has the sums of `V4_bulk h`, then the quartic part of the second order
has the sums of `V4_bulk (h + 1)`, on every torus. -/
theorem alp_quart (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) (hP : AlpSame T H.six fam s.h s.l.P4)
    (n : ℕ) [NeZero n] (Y : TorusSite n → Fin M.dim → ℝ) :
    ∑ O : TorusSite n, ((alpPart 4 (kFam L (planeCov fam s.h) V 2)).ev (alpSee Y O)).1 =
      evalTorusQuart n (liftColorQuart T (V4_bulk H.six fam (s.h + 1))) Y :=
  alp_quart_sum H hrates hσ hB hr hV hP n Y

/-- **The affine coefficient.** -/
theorem alp_affine (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ : 0 < σ) (hB : 0 ≤ B) (hr : 0 < r)
    (hV : VertexOrders M T fam spec s τ B r V) (hl : s.l.IsInvariant T) (hP : AlpSame T H.six fam s.h s.l.P4)
    (A₁ A₂ : Fin M.dim → ℝ) :
    ((alpPart 2 (kFam L (planeCov fam s.h) V 2)).ev (alpAff A₁ A₂)).1 =
      sectionFourAlpha M T H.six fam s.h / 2 * ∑ a, (A₁ a ^ 2 + A₂ a ^ 2) :=
  alp_iso H hrates hσ hB hr hV hl hP A₁ A₂

end PCMMassGap
