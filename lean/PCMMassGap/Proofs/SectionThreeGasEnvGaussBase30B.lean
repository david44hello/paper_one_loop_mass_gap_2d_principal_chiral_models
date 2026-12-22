-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpins30B
import Mathlib

/-!
# Section 3, the gas of one step: vocabulary for the nonlocal Gaussian letters

`v1.tex` lines 1036-1042 and 1099-1110.

* `envqJoined`: a finite set whose points are joined by allowed steps inside the set.
* `envqJet`: size and eight derivatives of a function of finitely many parameters, with a geometric rate.
* `envqMat`: rows and ranges of the matrices in the quadratic letter and in the determinant letter.
* `envqGrad`: the gradient of the selected rows at angle zero.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- Any two points of `J` are joined by steps `r` inside `J`. -/
def envqJoined {A : Type*} (r : A → A → Prop) (J : Finset A) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, Relation.ReflTransGen (fun a b => a ∈ J ∧ b ∈ J ∧ r a b) x y

/-- `f` is eight times differentiable at zero, and its derivative of order `i` is at most `C κ ^ i`. As in
`GasData.LetterBound` the bounds are asked for at most eight parameters. -/
def envqJet {r : ℕ} (f : (Fin r → ℝ) → ℝ) (C κ : ℝ) : Prop :=
  ContDiffAt ℝ 8 f 0 ∧ (r ≤ 8 → ∀ i ≤ 8, ‖iteratedFDeriv ℝ i f 0‖ ≤ C * κ ^ i)

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- `E = A C_s - 1` on the exterior. -/
noncomputable def envqE (Pt : Finset (Seed m 𝒟.L)) :
    Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ :=
  𝒟.quadMat m Pt * 𝒟.winCov m Pt - 𝒟.extId m Pt

/-- `E_u = (C_s + u) Π_u - 1` on the exterior. -/
noncomputable def envqF (Pt : Finset (Seed m 𝒟.L)) (u : ℝ) :
    Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ :=
  (𝒟.winCov m Pt + u • 𝒟.extId m Pt) * 𝒟.resWin m Pt u - 𝒟.extId m Pt

/-- **Rows and ranges.** `A` and `Π_u` have bounded rows, `E` and `E_u` have rows of size `ε`. The bounds of
`Π_u` and `E_u` decay like `(1 + u)⁻¹`. All steps are at most `2 R`. -/
structure envqMat (Pt : Finset (Seed m 𝒟.L)) (K ε : ℝ) : Prop where
  E_row : ∀ x, ∑ y, |𝒟.envqE m Pt x y| ≤ ε
  E_rng : ∀ x y, 𝒟.envqE m Pt x y ≠ 0 → torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R
  A_row : ∀ x, ∑ y, |𝒟.quadMat m Pt x y| ≤ K
  A_rng : ∀ x y, 𝒟.quadMat m Pt x y ≠ 0 → torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R
  P_row : ∀ u, 0 < u → ∀ x, ∑ y, |𝒟.resWin m Pt u x y| ≤ K * (1 + u)⁻¹
  P_rng : ∀ u, 0 < u → ∀ x y, 𝒟.resWin m Pt u x y ≠ 0 → torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R
  F_row : ∀ u, 0 < u → ∀ x, ∑ y, |𝒟.envqF m Pt u x y| ≤ ε * (1 + u)⁻¹
  F_rng : ∀ u, 0 < u → ∀ x y, 𝒟.envqF m Pt u x y ≠ 0 → torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R

/-- The conditions on the scales under which `envqMat` is proved. `K` and `c` depend on `L` and the operators
only. -/
structure envqOK (K c : ℝ) : Prop where
  six_le : 6 ≤ 𝒟.L
  hist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350
  prec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2
  rng : 100000 * 𝒟.L ≤ 𝒟.R
  small : K * Real.exp (-(c * 𝒟.R)) ≤ 1

/-- The gradient `D* F` of the selected rows at angle zero on the exterior, for the actual frozen angles. The
prediction is `μ = -C_s D* F`. -/
noncomputable def envqGrad (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (z : TorusSite (m * 𝒟.L)) (a : Fin M.dim) : ℝ :=
  𝒟.gradRow m (fun i a => if 𝒟.selRow m Pt i then
    𝒟.affRow m V i a + 𝒟.linRow m (𝒟.holeAngle m Pt V u) i a else 0) z a

end GasData

end PCMMassGap
