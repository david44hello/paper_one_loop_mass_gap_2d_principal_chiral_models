-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs

/-!
# Pinned Cells: Currents, Norms, and the Form of Liu's Statements Used in the Proofs (`[Liu, §§4–7]`)

Definitions only: subcells and the coarse ring, the current of a field on the edges, the discrete `C¹` norm,
evaluations of Fourier modes, and the record `LiuPinnedCellInputs`. The outside input of the final theorems is
`LiuStatements` (`Defs/LiuStatements.lean`). `LiuPinnedCellInputs` follows from it by `LiuStatements.toPinnedCellInputs`
(`Proofs/LiuInterpolation.lean`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Subcell Coordinates, Coarse-Ring Sites, and Subcell Restriction -/

/-- Shift a local `R × R` cell site `q` into subcell `c : Fin L × Fin L` of the `(R * L) × (R * L)` cell. -/
def subcellShiftSite (R : ℕ) {L : ℕ} (c : Fin L × Fin L) (q : LatticeSite) : LatticeSite :=
  (q.1 + ((c.1.1 * R : ℕ) : ℤ), q.2 + ((c.2.1 * R : ℕ) : ℤ))

public lemma subcellShiftSite_injective (R : ℕ) {L : ℕ} (c : Fin L × Fin L) :
    Function.Injective (subcellShiftSite R c) := by
  intro p q h
  unfold subcellShiftSite at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (by omega) (by omega)

/-- Interior sites of subcell `c : Fin L × Fin L` inside the `(R * L) × (R * L)` cell. -/
def subcellInterior (R L : ℕ) (c : Fin L × Fin L) : Finset LatticeSite :=
  (cellInterior R).map ⟨subcellShiftSite R c, subcellShiftSite_injective R c⟩

/-- Coarse ring sites inside `cellInterior (R * L)`: all interior sites not in any subcell interior. -/
def ringSites (R L : ℕ) : Finset LatticeSite :=
  cellInterior (R * L) \ Finset.univ.biUnion (subcellInterior R L)

/-- Extend a coarse-ring spin assignment `ω_ring` by the outer boundary pins of `C`. -/
def ringExtendConfig {M : PCMGroupRep} {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) : LatticeConfig M.G :=
  fun x => if hx : x ∈ ringSites R L then ω_ring ⟨x, hx⟩ else C.pinValues x

/-- Restrict a permitted `(R * L) × (R * L)` cell `C` and coarse-ring configuration `ω_ring`
to the permitted `R × R` subcell `c : Fin L × Fin L`. -/
def restrictSubcell {M : PCMGroupRep} {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (c : Fin L × Fin L) : PinnedCellData M β R where
  pinValues := fun q => ringExtendConfig C ω_ring (subcellShiftSite R c q)
  horizCoupling := fun q => C.horizCoupling (subcellShiftSite R c q)
  vertCoupling := fun q => C.vertCoupling (subcellShiftSite R c q)
  horiz_bound := fun q => C.horiz_bound (subcellShiftSite R c q)
  vert_bound := fun q => C.vert_bound (subcellShiftSite R c q)

/-! ### 2. Coarse-Ring Weight and Boltzmann Expectation -/

/-- Coarse-ring unnormalized Boltzmann weight `∏_c Z_c(ω_ring)` obtained by integrating out
all `L²` subcell interiors. -/
noncomputable def ringWeight (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) : ℝ :=
  ∏ c : Fin L × Fin L, pinnedCellZ M (restrictSubcell C ω_ring c)

/-- Concrete coarse-ring Boltzmann expectation `E_ring[g]` (`[Liu, (6.3)]`). -/
noncomputable def ringExpect (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (g : ({x // x ∈ ringSites R L} → M.G) → ℝ) : ℝ :=
  (pinnedCellZ M C)⁻¹ *
    ∫ ω_ring : {x // x ∈ ringSites R L} → M.G,
      ringWeight M C ω_ring * g ω_ring
      ∂(M.productHaar {x // x ∈ ringSites R L})

/-! ### 3. Concrete Staggered Edge-Field Current and Valid-Neighbor Discrete `C¹` Norm -/

/-- Concrete `S × S` pinned-cell current `X_S(F)` tested against staggered matrix-valued edge
fields `F₁` (on `cellHorizEdges S`) and `F₂` (on `cellVertEdges S`), with halved tangential
boundary weights and `1 / S` normalization (`[Liu, §4]`). -/
noncomputable def pinnedCellCurrentOfField (M : PCMGroupRep) {β : ℝ} {S : ℕ}
    (C : PinnedCellData M β S)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω : LatticeConfig M.G) : ℝ :=
  -((1 : ℝ) / (S : ℝ)) * (
    (∑ p ∈ cellHorizEdges S,
      horizEdgeWeight S p * C.horizCoupling p *
        ((M.ρ (ω p))ᴴ * F₁ p * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    (∑ p ∈ cellVertEdges S,
      vertEdgeWeight S p * C.vertCoupling p *
        ((M.ρ (ω p))ᴴ * F₂ p * M.ρ (ω (p.1, p.2 + 1))).trace.re))

/-- Nonnegative finite-set supremum helper (returns `0` on empty finsets, exact at `S = 1`). -/
noncomputable def finsetSupNonneg {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  if h : s.Nonempty then max 0 (s.sup' h f) else 0

/-- Valid neighbor pairs `(p, p + δ)` inside a grid finset `E` (`δ ∈ {(1, 0), (0, 1)}`). -/
def validGridNeighbors (E : Finset LatticeSite) (δ : LatticeSite) : Finset LatticeSite :=
  E.filter (fun p => (p.1 + δ.1, p.2 + δ.2) ∈ E)

/-- Exact valid-neighbor discrete `C¹` norm of a staggered edge field `(F₁, F₂)` on the `S × S`
square (`cellHorizEdges S` of size `S × (S + 1)` and `cellVertEdges S` of size `(S + 1) × S`),
taking differences only between valid neighbors inside each component grid (with empty maxima
equal to `0`, exact at `S = 1`). Matches the clamped cubic `3t² - 2t³` tensor-interpolation
corollary of `[Liu, Prop. 5.1]`. -/
noncomputable def staggeredCellC1Norm {N : ℕ} (S : ℕ)
    (F₁ F₂ : LatticeSite → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  finsetSupNonneg (cellHorizEdges S) (fun p => Real.sqrt (frobNormSq (F₁ p))) +
  finsetSupNonneg (cellVertEdges S) (fun p => Real.sqrt (frobNormSq (F₂ p))) +
  (S : ℝ) * (
    finsetSupNonneg (validGridNeighbors (cellHorizEdges S) (1, 0))
      (fun p => Real.sqrt (frobNormSq (F₁ (p.1 + 1, p.2) - F₁ p))) +
    finsetSupNonneg (validGridNeighbors (cellHorizEdges S) (0, 1))
      (fun p => Real.sqrt (frobNormSq (F₁ (p.1, p.2 + 1) - F₁ p))) +
    finsetSupNonneg (validGridNeighbors (cellVertEdges S) (1, 0))
      (fun p => Real.sqrt (frobNormSq (F₂ (p.1 + 1, p.2) - F₂ p))) +
    finsetSupNonneg (validGridNeighbors (cellVertEdges S) (0, 1))
      (fun p => Real.sqrt (frobNormSq (F₂ (p.1, p.2 + 1) - F₂ p))))

/-! ### 4. Physical Frequency-Disk Mode Evaluations and `LiuPinnedCellInputs` -/

/-- Physical 2D frequency norm `|2π n| = 2π √(n₁² + n₂²)` for `n ∈ ℤ × ℤ`. -/
noncomputable def norm2Pi (n : ℤ × ℤ) : ℝ :=
  2 * Real.pi * Real.sqrt (((n.1 : ℝ) ^ 2 + (n.2 : ℝ) ^ 2))

/-- Integer frequency disk `{n ∈ ℤ² | |2π n| ≤ R_cut}` (`[Liu, (6.13)]`). -/
noncomputable def intFreqDisk2Pi (R_cut : ℝ) : Finset (ℤ × ℤ) :=
  let N : ℤ := Int.ceil (max 0 R_cut / (2 * Real.pi)) + 1
  (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).filter (fun n => norm2Pi n ≤ R_cut)

/-- Smooth periodic cutoff `χ(z) = ((1 - cos^{2m}(π z₁)) (1 - cos^{2m}(π z₂)))²` on `[0, 1]²`. -/
noncomputable def cutoffChiReal (m : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  ((1 - (Real.cos (Real.pi * z₁)) ^ (2 * m)) *
   (1 - (Real.cos (Real.pi * z₂)) ^ (2 * m))) ^ 2

/-- Staggered edge-midpoint evaluation of `χ(z) · φ(2π n · z)` (`φ = cos` or `sin`) in spatial
direction `μ ∈ Fin 2` and Lie-algebra color `T_a`, paired with its exact lower-left cell-corner
anchor evaluation at `z_c = (c.1 / L, c.2 / L)` (`[Liu, (6.13)]`). -/
noncomputable def modeMidField {N : ℕ} (S m : ℕ) (n : ℤ × ℤ) (phase : ℝ → ℝ)
    (T_a : Matrix (Fin N) (Fin N) ℂ) (μ : Fin 2) :
    (LatticeSite → Matrix (Fin N) (Fin N) ℂ) × (LatticeSite → Matrix (Fin N) (Fin N) ℂ) :=
  let evalH : LatticeSite → Matrix (Fin N) (Fin N) ℂ := fun p =>
    if μ = 0 then
      let z₁ : ℝ := ((p.1 : ℝ) + 1 / 2) / (S : ℝ)
      let z₂ : ℝ := (p.2 : ℝ) / (S : ℝ)
      ((cutoffChiReal m z₁ z₂ * phase (2 * Real.pi * ((n.1 : ℝ) * z₁ + (n.2 : ℝ) * z₂)) : ℝ) : ℂ) • T_a
    else 0
  let evalV : LatticeSite → Matrix (Fin N) (Fin N) ℂ := fun p =>
    if μ = 1 then
      let z₁ : ℝ := (p.1 : ℝ) / (S : ℝ)
      let z₂ : ℝ := ((p.2 : ℝ) + 1 / 2) / (S : ℝ)
      ((cutoffChiReal m z₁ z₂ * phase (2 * Real.pi * ((n.1 : ℝ) * z₁ + (n.2 : ℝ) * z₂)) : ℝ) : ℂ) • T_a
    else 0
  (evalH, evalV)

/-- Anchor evaluation of `χ(z_c) · φ(2π n · z_c)` at cell `c : Fin L × Fin L` (`z_c = (c.1/L, c.2/L)`). -/
noncomputable def modeAnchorVal (L m : ℕ) (n : ℤ × ℤ) (phase : ℝ → ℝ) (c : Fin L × Fin L) : ℝ :=
  let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
  let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
  cutoffChiReal m z₁ z₂ * phase (2 * Real.pi * ((n.1 : ℝ) * z₁ + (n.2 : ℝ) * z₂))

/-- Concrete subcell-averaged conditional current `j(F)` for an arbitrary staggered edge field
`(F₁, F₂)` on the `(R * L) × (R * L)` cell. -/
noncomputable def ringFieldCurrent (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) : ℝ :=
  (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
    pinnedCellExpect M (restrictSubcell C ω_ring c)
      (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
        (fun q => F₁ (subcellShiftSite R c q))
        (fun q => F₂ (subcellShiftSite R c q)))

/-- Liu's statements in the form that the proofs use, a consequence of `LiuStatements`. Common choices:
size rate `γG = M.cG / 2`, orbital derivative bound `κ = (M.repDim : ℝ)`, staggered midpoint and
anchor evaluations. Liu's transverse current bound (Lemma 6.5 and the paragraph after it) is not part of it. For long
steps it is proved from the first field in `Proofs/TransverseBoundMain.lean`. -/
structure LiuPinnedCellInputs : Prop where
  /-- The bound of `[Liu, Prop. 5.1]` for arbitrary values on the edges of the `S × S` square, with a discrete `C¹` norm.
  It is proved from the printed form by interpolation, `liu_discrete_of_print`. -/
  liu_prop_5_1 :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
    ∀ (p : ℕ), 1 ≤ p →
      ∃ C_p : ℝ, 0 < C_p ∧
        ∀ (β : ℝ), 0 < β → ∀ (S : ℕ), 1 ≤ S →
        ∀ (C : PinnedCellData M β S)
          (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          (∀ e, IsInLieAlg M (F₁ e)) →
          (∀ e, IsInLieAlg M (F₂ e)) →
          (pinnedCellExpect M C (fun ω => |pinnedCellCurrentOfField M C F₁ F₂ ω| ^ p)) ^
              (1 / (p : ℝ)) ≤
            C_p * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
              staggeredCellC1Norm S F₁ F₂
  /-- One short step, the same statement as `LiuStatements.liu_short_step`, see there. -/
  liu_short_step :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
      ∃ c_sh : ℝ, 0 < c_sh ∧
        ∀ (D : ℝ), 1 ≤ D →
          ∃ J : ℕ, 1 ≤ J ∧
            ∀ (A0 : ℝ), 1 ≤ A0 →
              ∃ B0_min : ℝ, 16 ≤ B0_min ∧
                ∀ (B0 : ℝ), B0_min ≤ B0 →
                ∀ (β : ℝ), 0 < β →
                let B := max B0 (1 + β * (M.repDim : ℝ))
                let Cstar := 8 * Real.pi / (M.cG / 2) + 2
                let L := Nat.ceil (B ^ (11 * J))
                ∀ (R : ℕ) (h : ℝ), 1 ≤ R →
                  B ^ (-D) < h → h < A0 * Real.log B →
                  concretePinnedHessianSup M β R ≤ h →
                  Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ Cstar * B →
                  concretePinnedHessianSup M β (R * L) ≤ h - 3 / 4 * c_sh * min h 1
  /-- Disagreement percolation, the same statement as `LiuStatements.liu_prop_7_5`, see there. -/
  liu_prop_7_5 :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
      ∃ D : ℝ, 1 ≤ D ∧
        ∀ (C_D : ℝ), 0 ≤ C_D →
          ∃ C0 C c B0_min : ℝ, 0 ≤ C0 ∧ 0 < C ∧ 0 < c ∧ 16 ≤ B0_min ∧
            ∀ (B0 : ℝ), B0_min ≤ B0 →
            ∀ (β : ℝ), 0 < β →
            let B := max B0 (1 + β * (M.repDim : ℝ))
            ∀ (R : ℕ), 1 ≤ R →
              Real.log (R : ℝ) ≤
                (8 * Real.pi / M.cG) * β + C_D * Real.sqrt (B * Real.log B) →
              concretePinnedHessianSup M β R ≤ B ^ (-D) →
              ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
                (F : LocalObs M.G) (normF : ℝ),
                A ⊆ G_sub.unpinned → SetsSeparatedBy A G_sub.pins r →
                Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
                HasZeroLeftAvg M F →
                ‖finVolExpect M G_sub F‖ ≤
                  C * (A.card : ℝ) * normF *
                    Real.exp (-(c * (r : ℝ) / ((R : ℝ) * (Nat.ceil (B ^ (D + C0)) : ℝ))))

end PCMMassGap
