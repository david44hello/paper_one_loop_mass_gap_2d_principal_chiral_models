-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
import Mathlib

/-!
# Section 3: the energy rows of one step

`v1.tex` lines 941-957, `[SharpO4, (5.14)-(5.16), Appendices C.1-C.3]`. The rows below are the terms `F, B, C,
U, N + Z` of the completed square on the actual density, with masks, clipping and tags. Seeds, sector tests,
assigned rows and selected affine squares are those of a primary component.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- Chord of the edge of a direct row, recovered from the row `X = √(c₀/8) dq`. -/
noncomputable def rowChord (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  Real.sqrt (8 / 𝒮.fam.c0) * Real.sqrt (frobNormSq X)

/-- Retained energy of one row: `S_t(r)/8` on a direct row, `m_e |X|²/2` on a row of `ℓ_h d`. -/
noncomputable def rowEnergy (d0 t : ℝ) (direct mask : Prop)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  if direct then
    if 𝒮.rowChord X ≤ t then frobNormSq X / 2 else d0 * t * 𝒮.rowChord X / 8
  else if mask then frobNormSq X / 2 else 0

/-- Mask of a fine row, read on the turned field. -/
def fineMask (t : ℝ) (q : TorusConfig M (m * L)) (f : FineRow m L) : Prop :=
  printedBondMask M (m * L) t (maskLen 𝒮.fam) (fun y => q (fineTurn m L f.1 y))
    (f.2.2, decide (f.2.1 = 3)) = true

/-- Mask of a coarse row, read on the turned field. -/
def coarseMask (t' : ℝ) (V : TorusConfig M m) (E : CoarseRow m) : Prop :=
  printedBondMask M m t' (maskLen 𝒮.fam) (fun y => V (coarseTurn m E.1 y))
    (E.2.2, decide (E.2.1 = 3)) = true

/-- The clipped and masked coarse stack `ζ` of `[SharpO4, p. 42]`. -/
noncomputable def zeta (t' : ℝ) (V : TorusConfig M m) (E : CoarseRow m) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  let X' := 𝒮.coarseStack m V E
  if (E.2.1 : ℕ) < 2 then
    if 𝒮.rowChord X' ≤ t' then X' else ((t' / 𝒮.rowChord X' : ℝ) : ℂ) • X'
  else if 𝒮.coarseMask m t' V E then X' else 0

/-- Center of the observation of block `Y`: the projected mean inside the tube, the tagged spin outside. -/
noncomputable def obsCenter (q : TorusConfig M (m * L)) (tag : TorusSite m → Fin L × Fin L)
    (Y : TorusSite m) : M.G :=
  if inObsTube M 𝒮.spec (readTorusBlock m L Y q) then 𝒮.spec.proj (𝒮.blockMean m q Y)
  else readTorusBlock m L Y q (tag Y)

/-- The observation row `Y = V - m̂`. -/
noncomputable def obsStack (V : TorusConfig M m) (q : TorusConfig M (m * L))
    (tag : TorusSite m → Fin L × Fin L) (o : ObsRow m) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ((rowWeight : ℝ) : ℂ) • (M.ρ (V (coarseTurn m o.1 o.2)) -
    M.ρ (𝒮.obsCenter m q tag (coarseTurn m o.1 o.2)))

/-- `M* (A, B)` on a coarse row. -/
noncomputable def adjOf (A : FineRow m L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (B : ObsRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (E : CoarseRow m) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  (∑ e : Fin 4 × TorusSite (m * L), (𝒮.kerMf m e E.2 : ℂ) • A (E.1, e)) +
    ∑ Y : TorusSite m, (𝒮.kerMc m Y E.2 : ℂ) • B (E.1, Y)

/-- Row `F` of `[SharpO4, (5.15)]`. -/
noncomputable def rowF (d0 t t' : ℝ) (V : TorusConfig M m) (q : TorusConfig M (m * L))
    (f : FineRow m L) : ℝ :=
  let ν := 𝒮.nuOf m (𝒮.zeta m t' V) f
  𝒮.rowEnergy d0 t ((f.2.1 : ℕ) < 2) (𝒮.fineMask m t q f) (𝒮.fineStack m q f) -
    frobInner ν (𝒮.fineStack m q f) + frobNormSq ν / 2

/-- Row `B`. -/
noncomputable def rowB (t' : ℝ) (V : TorusConfig M m) (q : TorusConfig M (m * L))
    (tag : TorusSite m → Fin L × Fin L) (o : ObsRow m) : ℝ :=
  frobNormSq (𝒮.obsStack m V q tag o - 𝒮.wOf m (𝒮.zeta m t' V) o) / 2

/-- Row `C`. -/
noncomputable def rowC (d0 t' : ℝ) (V : TorusConfig M m) (E : CoarseRow m) : ℝ :=
  frobInner (𝒮.zeta m t' V E) (𝒮.coarseStack m V E) - frobNormSq (𝒮.zeta m t' V E) / 2 -
    𝒮.rowEnergy d0 t' ((E.2.1 : ℕ) < 2) (𝒮.coarseMask m t' V E) (𝒮.coarseStack m V E)

/-- Row `U`. -/
noncomputable def rowU (t' : ℝ) (V : TorusConfig M m) (q : TorusConfig M (m * L))
    (tag : TorusSite m → Fin L × Fin L) (E : CoarseRow m) : ℝ :=
  frobInner (𝒮.zeta m t' V E)
    (𝒮.adjOf m (𝒮.fineStack m q) (𝒮.obsStack m V q tag) E - 𝒮.coarseStack m V E)

/-- Rows `N` and `Z` together: `ζ · (1 - M* M) ζ / 2`. -/
noncomputable def rowN (t' : ℝ) (V : TorusConfig M m) (E : CoarseRow m) : ℝ :=
  frobInner (𝒮.zeta m t' V E) (𝒮.zeta m t' V E -
    𝒮.adjOf m (𝒮.nuOf m (𝒮.zeta m t' V)) (𝒮.wOf m (𝒮.zeta m t' V)) E) / 2

end StepModel

/-- Seeds: input bonds, observation blocks, output bonds. -/
abbrev Seed (m L : ℕ) := TorusBond (m * L) ⊕ TorusSite m ⊕ TorusBond m

/-- Fine sites of the block `Y`. -/
noncomputable def blockSites (m L : ℕ) [NeZero m] [NeZero L] (Y : TorusSite m) : Finset (TorusSite (m * L)) :=
  Finset.univ.filter fun x => blockOfFine m L x = Y

/-- Fine sites of a seed: both ends of an input bond, the block of an observation, the blocks of both ends of
an output bond. All distances to seeds are measured from these sets, so the geometry of a pattern moves with
the turns about block centers. -/
noncomputable def seedSites (m L : ℕ) [NeZero m] [NeZero L] : Seed m L → Finset (TorusSite (m * L))
  | .inl e => {bondEnd1 e, bondEnd2 e}
  | .inr (.inl Y) => blockSites m L Y
  | .inr (.inr e) => blockSites m L (bondEnd1 e) ∪ blockSites m L (bondEnd2 e)

/-- Some site of `A` lies within distance `r` of the seed `s`. -/
def SeedWithin (m L : ℕ) [NeZero m] [NeZero L] (r : ℝ) (A : Finset (TorusSite (m * L))) (s : Seed m L) :
    Prop :=
  ∃ x ∈ A, ∃ z ∈ seedSites m L s, torusL1Dist (m * L) x z ≤ r

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- The lower tests of the seeds in `Cp`, and the default tests of all other seeds within `14 R` of `Cp`:
`[SharpO4, Sections 5.2 and C.2]`. -/
def SectorTests (W t t' R : ℝ) (V : TorusConfig M m) (q : TorusConfig M (m * L))
    (tag : TorusSite m → Fin L × Fin L) (Cp : Finset (Seed m L)) : Prop :=
  (∀ e, (.inl e : Seed m L) ∈ Cp → t / 4 ≤ torusBondChord M (m * L) q e) ∧
  (∀ Y, (.inr (.inl Y) : Seed m L) ∈ Cp → W * t ≤ M.chordDist (V Y) (𝒮.obsCenter m q tag Y)) ∧
  (∀ e, (.inr (.inr e) : Seed m L) ∈ Cp → t' < torusBondChord M m V e) ∧
  ∀ s : Seed m L, s ∉ Cp →
    (∃ s' ∈ Cp, SeedWithin m L (14 * R) (seedSites m L s) s') →
    match s with
    | .inl e => torusBondChord M (m * L) q e ≤ t / 2
    | .inr (.inl Y) => M.chordDist (V Y) (𝒮.obsCenter m q tag Y) ≤ 2 * W * t
    | .inr (.inr e) => torusBondChord M m V e ≤ t'

/-- Sum of the energy rows assigned to `Cp`, those within `5 R`. Rows of the observation and coarse rows are
placed at their whole blocks. -/
noncomputable def assignedRows (d0 t t' R : ℝ) (V : TorusConfig M m) (q : TorusConfig M (m * L))
    (tag : TorusSite m → Fin L × Fin L) (Cp : Finset (Seed m L)) : ℝ :=
  let near : Finset (TorusSite (m * L)) → Prop := fun A => ∃ s ∈ Cp, SeedWithin m L (5 * R) A s
  (∑ f : FineRow m L, if near {fineTurn m L f.1 f.2.2} then 𝒮.rowF m d0 t t' V q f else 0) +
  (∑ o : ObsRow m, if near (blockSites m L (coarseTurn m o.1 o.2)) then
    𝒮.rowB m t' V q tag o else 0) +
  ∑ E : CoarseRow m, if near (blockSites m L (coarseTurn m E.1 E.2.2)) then
    𝒮.rowC m d0 t' V E + 𝒮.rowU m t' V q tag E + 𝒮.rowN m t' V E else 0

/-- Sum of the affine squares of the selected rows assigned to `Cp`: those within `5 R` of `Cp` and
farther than `5 R / 2` from every seed of the pattern. -/
noncomputable def selectedSquares (R : ℝ) (V : TorusConfig M m)
    (ξ : TorusSite (m * L) → Fin M.dim → ℝ) (Pat Cp : Finset (Seed m L)) : ℝ :=
  let sel : Finset (TorusSite (m * L)) → Prop := fun A =>
    (∃ s ∈ Cp, SeedWithin m L (5 * R) A s) ∧ ∀ s ∈ Pat, ¬SeedWithin m L (5 / 2 * R) A s
  (∑ f : FineRow m L, if sel {fineTurn m L f.1 f.2.2} then
    (∑ a, (𝒮.linF m ξ f a + 𝒮.affF m V f a) ^ 2) / 2 else 0) +
  ∑ o : ObsRow m, if sel (blockSites m L (coarseTurn m o.1 o.2)) then
    (∑ a, (linO (M := M) (L := L) m ξ o a + 𝒮.affO m V o a) ^ 2) / 2 else 0

end StepModel

end PCMMassGap
