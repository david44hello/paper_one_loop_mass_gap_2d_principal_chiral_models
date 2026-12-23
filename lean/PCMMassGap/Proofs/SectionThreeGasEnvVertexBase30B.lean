-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexJet30B
public import PCMMassGap.Proofs.SectionThreeGasSpins30B
import Mathlib

/-!
# Section 3, the gas of one step: vocabulary for the envelopes of the smooth vertices

* `EnvWin`: the spins near one coarse site `Y₀`, in exponential coordinates with eight derivatives.
* `GasData.EnvFar`: no seed of the pattern is near the block of `Y₀`.
* `EnvConst`, `GasData.EnvNums`: constants that may depend on `L`, the operators, the observation and the cap of the
  lists, and the relations between the scales.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-- The output spins `V`, the fine spins `q` and the angles `ξ` near the block of `Y₀`, as functions of parameters.
Every output spin within `ρ` (in fine units) is `exp(y) V_{Y₀}`, every fine spin within `ρ` is
`exp(ξ) V_{[x]}`. The coordinates `y` and `ξ` have size `s`, and each derivative costs a factor `D`. -/
structure EnvWin {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {m L : ℕ}
    [NeZero m] [NeZero L] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → TorusConfig M m) (q : E → TorusConfig M (m * L)) (ξ : E → TorusSite (m * L) → Fin M.dim → ℝ)
    (y : E → TorusSite m → Fin M.dim → ℝ) (Y₀ : TorusSite m) (ρ : ℕ) (θ₀ : E) (D s : ℝ) : Prop where
  D_nonneg : 0 ≤ D
  s_pos : 0 < s
  chart_jet : ∀ Y, EnvJet (fun θ => y θ Y) θ₀ D s
  chart : ∀ Y, L * torusSiteDist m Y Y₀ ≤ ρ → ∀ᶠ θ in 𝓝 θ₀, V θ Y = expG M T (y θ Y) * V θ Y₀
  ang_jet : ∀ x z, blockOfFine m L z = Y₀ → torusSiteDist (m * L) z x ≤ ρ → EnvJet (fun θ => ξ θ x) θ₀ D s
  spin : ∀ x z, blockOfFine m L z = Y₀ → torusSiteDist (m * L) z x ≤ ρ →
    ∀ᶠ θ in 𝓝 θ₀, q θ x = expG M T (ξ θ x) * V θ (blockOfFine m L x)

/-- A number that may depend on `L`, the operators, the observation and the cap `B` of the lists. -/
abbrev EnvConst (M : PCMGroupRep) : Type :=
  ∀ (L : ℕ) [NeZero L], ScalarBlockOperatorFamily smoothL5Profile1D L → GroupObsSpec M L → ℝ → ℝ

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- Every seed of the pattern is farther than `4 R + 10 L` from the block of `Y₀`. Then no site of the window, which
has radius `R + 4 L`, is frozen. -/
def EnvFar (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (Y₀ : TorusSite m) : Prop :=
  ∀ s ∈ Pt, ∀ x, blockOfFine m 𝒟.L x = Y₀ → ∀ z ∈ seedSites m 𝒟.L s,
    4 * (𝒟.R : ℝ) + 10 * (𝒟.L : ℝ) < torusL1Dist (m * 𝒟.L) x z

/-- Radius of the window around a block that the vertices read. -/
noncomputable def envRad : ℕ := 𝒟.R + 4 * 𝒟.L

/-- Size of all coordinates in the window. -/
noncomputable def envSize : ℝ := (𝒟.R : ℝ) ^ 10 * 𝒟.t

/-- The exponentially small number `exp(-c r_*)`. -/
noncomputable def envTail (c : ℝ) : ℝ := Real.exp (-(c * (kernelRange 𝒟.R : ℝ)))

/-- Properties of the data that do not involve the scales, and the relations between the scales. `A` and `c` stand for
numbers that depend on `L`, the operators, the observation and the cap `B` only, `n` for any fixed power of `R`. -/
structure EnvNums (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (B A c : ℝ) (n : ℕ) : Prop where
  T_eq : 𝒟.T = T
  six_le : 6 ≤ 𝒟.L
  hist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350
  prec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2
  weights : ∀ p, 𝒟.spec.b_wt p = smoothL5BumpWeight 𝒟.L p
  lists : 𝒟.lists.CapLe B
  one_le_A : 1 ≤ A
  A_le_R : A ≤ 𝒟.R
  rng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R
  R'_le : 𝒟.R' ≤ 𝒟.R
  R_le : 𝒟.R ≤ 2 * 𝒟.R'
  one_le_H : 1 ≤ 𝒟.H
  t_pos : 0 < 𝒟.t
  t'_pos : 0 < 𝒟.t'
  t'_le : 𝒟.t' ≤ 2 * 𝒟.t
  t_le : 𝒟.t ≤ 2 * 𝒟.t'
  b_pos : 0 < 𝒟.b
  p_pos : 0 < 𝒟.p
  noise : Real.sqrt 𝒟.b⁻¹ * 𝒟.p ≤ 2 * 𝒟.t
  small : A * ((𝒟.R : ℝ) ^ n * 𝒟.t) ≤ 1
  one_le : 1 ≤ 𝒟.b * 𝒟.t ^ 2
  rad : (𝒟.R : ℝ) ^ 2 ≤ 𝒟.b * 𝒟.t
  tail : A * ((𝒟.R : ℝ) ^ n * 𝒟.envTail c) ≤ 𝒟.t ^ 2
  vertex : A * ((𝒟.R : ℝ) ^ n * (𝒟.b * 𝒟.t ^ 3)) ≤ 𝒟.H ^ (-(2 / 5 : ℝ))
  defect : A * ((𝒟.R : ℝ) ^ n * (𝒟.b * 𝒟.envTail c)) ≤ 𝒟.tiny 1
  mask : 2 * Real.sqrt M.repDim ≤ 𝒟.t' * Real.exp ((𝒟.R : ℝ) / (1000 * 𝒟.L) / maskLen 𝒟.fam)

/-- The part of `EnvNums` that the single vertices use, for a general size `s` of the coordinates. -/
structure EnvSmall (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (B r₁ c s : ℝ) : Prop where
  T_eq : 𝒟.T = T
  six_le : 6 ≤ 𝒟.L
  hist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350
  prec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2
  weights : ∀ p, 𝒟.spec.b_wt p = smoothL5BumpWeight 𝒟.L p
  lists : 𝒟.lists.CapLe B
  rng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R
  b_pos : 0 < 𝒟.b
  s_pos : 0 < s
  s_le : s ≤ r₁
  s_le_one : s ≤ 1
  tail : 𝒟.envTail c ≤ s ^ 2
  one_le : 1 ≤ 𝒟.b * s ^ 2
  rad : (𝒟.R : ℝ) ^ 2 ≤ 𝒟.b * s

end GasData

end PCMMassGap
