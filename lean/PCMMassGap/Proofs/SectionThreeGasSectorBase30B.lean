-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
import Mathlib

/-!
# Section 3, the gas of one step: vocabulary for the exact sector identity

`v1.tex` lines 1013-1066, `[SharpO4, (5.15), (5.19), (5.20), Section 5.3, Appendix C.1-C.4]`.

* `SecOK`: what the constants of one step have to satisfy.
* `SecWin`: what the window covariance has to satisfy at one period.
* `secProf`, `secEnergy`, `secReg`, `secCov`: the factors of the original density on one sector,
  as functions of the fine spins.
* `SecCovFam`, `SecLetter`: the two kinds of atoms that go with a pattern.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- The conditions on the constants under which the sector identity is proved. -/
structure SecOK : Prop where
  frame : IsLieFrame M 𝒟.T
  hL : 6 ≤ 𝒟.L
  weights : ∀ p, 𝒟.spec.b_wt p = smoothL5BumpWeight 𝒟.L p
  proj_meas : Measurable fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => 𝒟.spec.proj (blockMatrixMean M 𝒟.spec cfg)
  b_pos : 0 < 𝒟.b
  W_pos : 0 < 𝒟.W
  t_pos : 0 < 𝒟.t
  t'_pos : 0 < 𝒟.t'
  /-- The numerical range is far larger than a block. -/
  rng : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ)
  /-- A mask is not violated by a bond at distance `R / (1000 L)`. -/
  mask : 2 * Real.sqrt M.repDim ≤
    min 𝒟.t 𝒟.t' * Real.exp ((𝒟.R : ℝ) / (1000 * 𝒟.L) / maskLen 𝒟.fam)
  /-- On a sector without seeds the block means are well inside the tube. -/
  tube : (4 * (𝒟.L : ℝ) + 2) * 𝒟.t ≤ 𝒟.spec.δ / 4
  /-- The spins of a sector without seeds are in the chart, with angles far below `R t`. -/
  angle : ∀ g : M.G, M.chordDist g 1 ≤ (4 * (𝒟.L : ℝ) + 2 * 𝒟.W + 2) * 𝒟.t →
    g ∈ 𝒟.chart.W₀ ∧ ∑ a, 𝒟.chart.psi g a ^ 2 ≤ (min (𝒟.R * 𝒟.t) 𝒟.chart.r₀ / 2) ^ 2
  ball : 2 * (𝒟.R * 𝒟.t) ≤ 𝒟.chart.r₀
  state : InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  norms : 𝒟.N.For 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  period : ∀ m : ℕ, 𝒟.Period m → LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)

variable (m : ℕ) [NeZero m]

/-- The exterior sites of a pattern. -/
abbrev SecExt (Pt : Finset (Seed m 𝒟.L)) := {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)}

/-- The window covariance on the exterior. -/
noncomputable def exCov (Pt : Finset (Seed m 𝒟.L)) : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ :=
  Matrix.of fun x y => 𝒟.winCov m Pt x.1 y.1

/-- The quadratic form `Z · C_s⁻¹ Z` of the exterior field. -/
noncomputable def exQuad (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L) : ℝ :=
  ∑ x : 𝒟.SecExt m Pt, ∑ y : 𝒟.SecExt m Pt, (𝒟.exCov m Pt)⁻¹ x y * ∑ a, Z (x.1, a) * Z (y.1, a)

/-- Sum of the squares of the exterior field. -/
noncomputable def exSq (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L) : ℝ :=
  ∑ x : 𝒟.SecExt m Pt, ∑ a, Z (x.1, a) ^ 2

/-- What the sector identity needs to know about the window covariance at one period: it is positive, the
quadratic letters add up to `Z · (C_s⁻¹ - A) Z / 2` and are far below the Gaussian weight, and the two parts of
the determinant add up. -/
structure SecWin : Prop where
  pos : ∀ Pt, (𝒟.exCov m Pt).PosDef
  quad : ∀ (Pt) (Z : Field M m 𝒟.L),
    1 / 2 * ∑ x, ∑ y, 𝒟.ratioMat m Pt Finset.univ x y * ∑ a, Z (x, a) * Z (y, a) =
      1 / 2 * 𝒟.exQuad m Pt Z - 1 / 2 * ∑ x, ∑ y, 𝒟.quadMat m Pt x y * ∑ a, Z (x, a) * Z (y, a)
  small : ∀ Pt, ∃ κ : ℝ, 0 ≤ κ ∧ (∀ Z : Field M m 𝒟.L, ∑ J, |𝒟.quadAt m Pt Z J| ≤ κ * 𝒟.exSq m Pt Z) ∧
    ∀ Z : Field M m 𝒟.L, 4 * κ * 𝒟.exSq m Pt Z ≤ 𝒟.exQuad m Pt Z
  logdet : ∀ Pt, Real.log (𝒟.exCov m Pt).det = ∑ x, 𝒟.detLead m Pt x + 𝒟.detRest m Pt Finset.univ

/-! ### The kinds of atoms -/

/-- The output seeds of a pattern. -/
noncomputable def secOut (Pt : Finset (Seed m 𝒟.L)) : Finset (TorusBond m) :=
  Finset.univ.filter fun e => (.inr (.inr e) : Seed m 𝒟.L) ∈ Pt

/-- Families of old covering labels with nonempty disjoint supports and inventories. -/
def SecCovFam (C : Finset (Atom m 𝒟.L)) : Prop :=
  (∀ α ∈ C, α.IsCov) ∧ (∀ α ∈ C, α.covSites.Nonempty ∧ α.covInv.Nonempty) ∧
    ∀ α ∈ C, ∀ β ∈ C, α ≠ β → Disjoint α.covSites β.covSites ∧ Disjoint α.covInv β.covInv

/-- The letters that may accompany a pattern. -/
def SecLetter (Pt : Finset (Seed m 𝒟.L)) (α : Atom m 𝒟.L) : Prop :=
  ¬α.IsCov ∧ (∀ s, α ≠ .seed s) ∧ 𝒟.Free m Pt α

/-- All letters that may accompany a pattern. -/
noncomputable def secLetters (Pt : Finset (Seed m 𝒟.L)) : Finset (Atom m 𝒟.L) :=
  Finset.univ.filter (𝒟.SecLetter m Pt)

/-! ### The density on one sector -/

/-- Distance of the output spin of a block from the center of its observation. -/
noncomputable def secGap (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (q : TorusConfig M (m * 𝒟.L)) (Y : TorusSite m) : ℝ :=
  M.chordDist (V Y) (𝒟.model.obsCenter m q tag Y)

/-- The opened partition of unity `∏ (G + (1 - G))` for one choice of the seeds. -/
noncomputable def secProf (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (q : TorusConfig M (m * 𝒟.L)) : ℝ :=
  (∏ e : TorusBond (m * 𝒟.L), if 𝒟.inSeed m Pt e then
      1 - edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e) else edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) *
    ∏ Y : TorusSite m, if (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt then
      1 - obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y) else obsProf 𝒟.W 𝒟.t (𝒟.secGap m V tag q Y)

/-- The bad input bonds among the seeds are exactly `cb`. -/
def SecTest (Pt : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L))) (q : TorusConfig M (m * 𝒟.L)) :
    Prop := ∀ e, 𝒟.inSeed m Pt e → (e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e)

/-- The energy rows of the numerical kernels. -/
noncomputable def secRows (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (q : TorusConfig M (m * 𝒟.L)) : ℝ :=
  (∑ f, 𝒟.model.rowF m 𝒟.d0 𝒟.t 𝒟.t' V q f) + (∑ o, 𝒟.model.rowB m 𝒟.t' V q tag o) +
    ∑ E, (𝒟.model.rowC m 𝒟.d0 𝒟.t' V E + 𝒟.model.rowU m 𝒟.t' V q tag E + 𝒟.model.rowN m 𝒟.t' V E)

/-- Tail of the input energy with the actual mask. -/
noncomputable def secInTail (q : TorusConfig M (m * 𝒟.L)) (f : FineRow m 𝒟.L)
    (J : Finset (TorusSite (m * 𝒟.L))) (far : Bool) : ℝ :=
  if 2 ≤ (f.2.1 : ℕ) ∧ 𝒟.model.fineMask m 𝒟.t q f then
    𝒟.b * pairPart ((𝒟.tailModels m far).1.kerX m f.2) ((𝒟.tailModels m far).2.kerX m f.2)
      (fineTurn m 𝒟.L f.1) (fun y => M.ρ (q (fineTurn m 𝒟.L f.1 y))) J
  else 0

/-- Input energy plus observation energy minus output energy, times `b`: the rows and both tails. -/
noncomputable def secEnergy (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (q : TorusConfig M (m * 𝒟.L)) : ℝ :=
  𝒟.b * 𝒟.secRows m V tag q + (∑ f, ∑ J, ∑ far, 𝒟.secInTail m q f J far) -
    ∑ E, ∑ J, ∑ far, 𝒟.outTailAt m 𝒟.t' V E J far

/-- One old error with a bulk label, with the actual mask. -/
noncomputable def secOldB (q : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (X : LatSub (m * 𝒟.L))
    (s : Fin (m * 𝒟.L)) : ℝ :=
  if IsShort (m * 𝒟.L) 𝒟.R s ∧ GoodOn M 𝒟.t X.1 (anchoredCfg q x) then
    𝒟.S.err.bulk X.1 s (anchoredCfg q x) else 0

/-- The old errors with winding labels of one support, with the actual mask. -/
noncomputable def secOldW (q : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L))
    (X : Finset (TorusSite (m * 𝒟.L))) : ℝ :=
  if GoodOnTorus M (m * 𝒟.L) 𝒟.t X q then ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q else 0

/-- The lists of one anchor, with their masks. -/
noncomputable def secList (q : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) : ℝ :=
  listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg q x)) (anchoredCfg q x)

/-- The term `theta S_o` of one anchor, with its mask. -/
noncomputable def secTheta (q : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) : ℝ :=
  if GoodOn M 𝒟.t (latticeBall 1) (anchoredCfg q x) then 𝒟.S.theta * compS M 𝒟.T (anchoredCfg q x) else 0

/-- The regular part of the input density as a finite sum. -/
noncomputable def secReg (q : TorusConfig M (m * 𝒟.L)) : ℝ :=
  (∑ x, 𝒟.secList m q x) + (∑ x, 𝒟.secTheta m q x) + (∑ x, ∑ X, ∑ s, 𝒟.secOldB m q x X s) +
    ∑ x, ∑ X, 𝒟.secOldW m q x X

/-- Weight of an old covering label. -/
noncomputable def secCov (q : TorusConfig M (m * 𝒟.L)) : Atom m 𝒟.L → ℝ
  | .covB x X D s _ =>
      if IsShort (m * 𝒟.L) 𝒟.R s then 𝒟.S.cov.bulk X.1 D.1 s (anchoredCfg q x) / 8 else 0
  | .covW X D => ∑' s : ℕ, 𝒟.S.cov.wind (m * 𝒟.L) X D s q
  | _ => 0

/-- The original integrand on the sector `Pt` with the covering labels `C`, without the output energy. -/
noncomputable def secDens (Pt : Finset (Seed m 𝒟.L)) (C : Finset (Atom m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (q : TorusConfig M (m * 𝒟.L)) : ℝ :=
  𝒟.secProf m Pt V tag q * (if 𝒟.SecTest m Pt (covBonds C) q then 1 else 0) *
    Real.exp (-(𝒟.secEnergy m V tag q + 𝒟.secReg m q)) * ∏ α ∈ C, 𝒟.secCov m q α

/-! ### Constants and the Jacobian -/

/-- The factor `c₀ (2 π / b)^{d/2}` of one site. -/
noncomputable def secNorm : ℝ := 𝒟.chart.c₀ * (2 * Real.pi / 𝒟.b) ^ ((M.dim : ℝ) / 2)

/-- The Haar density in the chart. -/
noncomputable def secHaar (y : Fin M.dim → ℝ) : ℝ := (dexpBasisMat 𝒟.T (∑ a, (y a : ℂ) • 𝒟.T a) 1).det

/-- Chart cutoff and Haar density of all exterior sites. -/
noncomputable def secJac (Pt : Finset (Seed m 𝒟.L)) (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) : ℝ :=
  ∏ x, if x ∈ 𝒟.hole m Pt then 1 else StepModel.angleCut (𝒟.chart.r₀ / 2) (ξ x) * 𝒟.secHaar (ξ x)

/-- The integrand of a family: pattern `Pt`, covering labels `C`, letters `A`. -/
noncomputable def secInt (Pt : Finset (Seed m 𝒟.L)) (C A : Finset (Atom m 𝒟.L)) (V : TorusConfig M m)
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L) : ℝ :=
  𝒟.coreVal m 𝒟.t' Pt (covBonds C) V ω.1 tag ω.2 * (∏ α ∈ C, 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α) *
    ∏ α ∈ A, 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α

end GasData

end PCMMassGap
