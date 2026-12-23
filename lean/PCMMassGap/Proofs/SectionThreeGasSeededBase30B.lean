-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededReg30B
public import PCMMassGap.Proofs.SectionThreeGasSeededJet30B
import Mathlib

/-!
# Section 3, families with seeds: notation

* `seeAtt`, `seeRd`: the exterior sites whose physical spins are held fixed under derivatives.
* `seeFld`: the Gaussian field that gives these sites the spins `u`.
* `seeWgt`: the density of the change of variables.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

/-! ### Read sets and the field with prescribed spins -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Sites that carry the alignment profile of a letter. -/
noncomputable def seeAtt : Atom m 𝒟.L → Finset (TorusSite (m * 𝒟.L))
  | .inTail f J _ => J ∪ 𝒟.fball m (fineTurn m 𝒟.L f.1 f.2.2) 𝒟.R
  | .theta x => 𝒟.fball m x 1
  | .oldB x X _ => X.1.image fun z => x + projTorus (m * 𝒟.L) z
  | .oldW _ X => X
  | .covB x X _ _ _ => X.1.image fun z => x + projTorus (m * 𝒟.L) z
  | .covW X _ => X
  | _ => ∅

/-- Exterior sites whose spins are held fixed: those near the pattern and those with a profile of a letter. -/
noncomputable def seeRd (Γ : Finset (Atom m 𝒟.L)) : Finset (TorusSite (m * 𝒟.L)) :=
  Finset.univ.filter fun x => x ∉ 𝒟.hole m (patOf Γ) ∧
    (𝒟.near m (patOf Γ) 24 {x} ∨ ∃ α ∈ Γ, x ∈ 𝒟.seeAtt m α)

/-- The spin at `x` relative to the spin of its block. -/
noncomputable def seeSpin (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) : M.G :=
  u x * (V (blockOfFine m 𝒟.L x))⁻¹

/-- The Gaussian field that has the spin `u x` at the sites of `A`, the value `0` on the frozen sites, and the values of
`Z` elsewhere. -/
noncomputable def seeFld (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) : Field M m 𝒟.L :=
  WithLp.toLp 2 fun xa => if xa.1 ∈ 𝒟.hole m Pt then 0 else if xa.1 ∈ A then
    Real.sqrt 𝒟.b * (𝒟.chart.psi (𝒟.seeSpin m V u xa.1) xa.2 - 𝒟.mean m Pt V u xa.1 xa.2) else Z xa

/-- The field with the value `0` on the frozen sites. -/
noncomputable def seeExt (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L) : Field M m 𝒟.L :=
  WithLp.toLp 2 fun xa => if xa.1 ∈ 𝒟.hole m Pt then 0 else Z xa

/-- All spins of `A` lie in the chart, with angles at most `√2 R t`. -/
def SeeOnA (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) : Prop :=
  ∀ x ∈ A, 𝒟.seeSpin m V u x ∈ 𝒟.chart.W₀ ∧
    ∑ a, 𝒟.chart.psi (𝒟.seeSpin m V u x) a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2

/-- The covariance of a pattern, completed by the identity on the frozen sites. -/
noncomputable def seeCovP (Pt : Finset (Seed m 𝒟.L)) : Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ :=
  𝒟.winCov m Pt + Matrix.diagonal fun x => if x ∈ 𝒟.hole m Pt then 1 else 0

/-- The field `C⁻¹ Z`. -/
noncomputable def seePrec (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L))
    (a : Fin M.dim) : ℝ := ∑ y, (𝒟.seeCovP m Pt)⁻¹ x y * Z (y, a)

/-- The quadratic form `Z · C⁻¹ Z`. -/
noncomputable def seeQuad (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L) : ℝ :=
  ∑ x, ∑ a, Z (x, a) * 𝒟.seePrec m Pt Z x a

/-- Sum of the squares of `C⁻¹ Z` over `A`. -/
noncomputable def seeScore (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))) (Z : Field M m 𝒟.L) : ℝ :=
  ∑ x ∈ A, ∑ a, 𝒟.seePrec m Pt Z x a ^ 2

/-- Sum of the squares of the field over the sites above a set of blocks. -/
noncomputable def seeFldOn (X : Finset (TorusSite m)) (Z : Field M m 𝒟.L) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => blockOfFine m 𝒟.L x ∈ X), ∑ a, Z (x, a) ^ 2

/-- Independent reference field with variance `8 ell`, larger than every covariance of a pattern. -/
noncomputable def seeRefLaw : Measure (Field M m 𝒟.L) :=
  (Measure.pi fun _ : TorusSite (m * 𝒟.L) × Fin M.dim => gaussianReal 0 (Real.toNNReal (8 * 𝒟.ell))).map
    (WithLp.toLp 2)

/-- Density of the change of variables, up to a constant. -/
noncomputable def seeWgt (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) : ℝ :=
  if ∀ x ∈ A, 𝒟.seeSpin m V u x ∈ 𝒟.chart.W₀ then
    (∏ x ∈ A, (dexpBasisMat 𝒟.T (∑ a, (𝒟.chart.psi (𝒟.seeSpin m V u x) a : ℂ) • 𝒟.T a) 1).det)⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * 𝒟.seeQuad m Pt (𝒟.seeFld m Pt A V u Z) +
        (∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, Z (x, a) ^ 2) / (16 * 𝒟.ell))
  else 0

/-- Tests of the output bonds around a pattern. -/
def SeeOutOk (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) : Prop :=
  (∀ e, (.inr (.inr e) : Seed m 𝒟.L) ∈ Pt → τ < torusBondChord M m V e) ∧
  ∀ e, (.inr (.inr e) : Seed m 𝒟.L) ∉ Pt → 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inr (.inr e))) →
    torusBondChord M m V e ≤ τ

/-- The closed tests on which the core factor and all its derivatives live. -/
def SeeCoreTests (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (q : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) : Prop :=
  𝒟.model.SectorTests m 𝒟.W 𝒟.t τ 𝒟.R V q tag Pt ∧
    ∀ x, 𝒟.near m Pt 24 {x} → x ∉ 𝒟.hole m Pt → ∑ a, ξ x a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2

/-- Number of the letters of a family with a Gaussian growth factor. -/
noncomputable def seeGrowNum (Γ : Finset (Atom m 𝒟.L)) : ℕ := (Γ.filter fun α => 𝒟.growth m α ≠ 0).card

/-- Total growth exponent of a family. -/
noncomputable def seeGrowSum (Γ : Finset (Atom m 𝒟.L)) (Z : Field M m 𝒟.L) : ℝ :=
  ∑ α ∈ Γ, 𝒟.growth m α * 𝒟.fieldSq m α Z

/-- Directions of size at most `t' B` on the blocks of `X`, at output spins that are small there. -/
structure SeeMoveOk (X : Finset (TorusSite m)) (V : TorusConfig M m) (B : ℝ) {r : ℕ}
    (v : Fin r → TorusSite m → Fin M.dim → ℝ) : Prop where
  one_le : 1 ≤ B
  small : SmallOnTorus M m (4 * 𝒟.t') X V
  dir : ∀ k, ∀ Y ∈ X, ∑ a, v k Y a ^ 2 ≤ (𝒟.t' * B) ^ 2

/-- Size of a letter in a family: the factor `1/2` pays for the Gaussian mean of its growth factor. -/
noncomputable def seeSize (α : Atom m 𝒟.L) : ℝ :=
  if α.IsCov then 𝒟.maj m α else if ∃ s, α = .seed s then 1 else 𝒟.maj m α / 2

/-- Integrand of a family without output seeds after the change of variables: the spins on `A` are free variables, so
the hard factors do not depend on `V`. -/
noncomputable def seeKer (Γ : Finset (Atom m 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (V : TorusConfig M m) (ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L) : ℝ :=
  let Z' := 𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2
  𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V ω.1 ω.2 *
    (𝒟.coreVal m (4 * 𝒟.t') (patOf Γ) (covBonds Γ) V ω.1 tag Z' *
      ∏ α ∈ Γ, 𝒟.atomVal m (4 * 𝒟.t') (patOf Γ) V ω.1 tag Z' α)

/-- Polynomial and growth factor that remain after eight derivatives. -/
noncomputable def seeTail (Γ : Finset (Atom m 𝒟.L)) (Z : Field M m 𝒟.L) : ℝ :=
  (1 + 𝒟.seeFldOn m (𝒟.hull m Γ) Z) ^ 8 * (1 + 𝒟.seeScore m (patOf Γ) (𝒟.seeRd m Γ) Z) ^ 8 *
    Real.exp (2 * 𝒟.seeGrowSum m Γ Z)

end GasData

end PCMMassGap
