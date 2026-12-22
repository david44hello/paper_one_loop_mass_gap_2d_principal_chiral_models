-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeDefs30B
public import PCMMassGap.Proofs.FrozenAngleChartsAndHoleResolvent30B
public import PCMMassGap.Proofs.BlockDensityRenewal30B
public import PCMMassGap.Proofs.ExteriorGaussianRefFieldAndSplit30B
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib

/-!
# Section 3: the objects of one block step

* `StepModel`: the kernels, lists and covariance of one step, either complete or cut at a finite range.
* `resF`, `resO`, `affF`, `affO`, `predMean`: the rows `R = (X - ν, Y - w)` in the principal chart, their
  affine parts, and the predicted angles (`v1.tex` lines 975-988, 1050-1060).
* `vertex`: the vertices `[SharpO4, (5.31)]` with the group observation, the tangent coordinates and the
  Haar density.
* `anchorLog`, `IsCanonicalStep`: the expansion that defines the seven new lists, `α_h` and `κ_h`.
* `vacActivity`, `gasSum`: the polymers of the smooth part, and the polymer form of an integrated step.

All rows carry an index `g : Fin 8`: they are read on fields turned by `g`, with weight `1/8`. This
matches the averaged energy `kinEnergy`. Fine fields are turned about block centers, so that the block
average commutes with the turn.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Rows and folded kernels -/

/-- Rows of the fine edge operator: turn, component, fine site. -/
abbrev FineRow (m L : ℕ) := Fin 8 × Fin 4 × TorusSite (m * L)

/-- Rows of the coarse edge operator: turn, component, coarse site. -/
abbrev CoarseRow (m : ℕ) := Fin 8 × Fin 4 × TorusSite m

/-- Rows of the observation: turn, coarse site. -/
abbrev ObsRow (m : ℕ) := Fin 8 × TorusSite m

/-- Turn of the fine torus about the center of the block over `0`. -/
def fineTurn (m L : ℕ) (g : Fin 8) (x : TorusSite (m * L)) : TorusSite (m * L) :=
  squareAct (((L - 1 : ℕ) : ZMod (m * L))) g x

/-- Turn of the coarse torus about `0`. -/
def coarseTurn (m : ℕ) (g : Fin 8) (Y : TorusSite m) : TorusSite m := squareAct 0 g Y

/-- First site of the block over `Y`. -/
def blockCorner (m L : ℕ) (Y : TorusSite m) : TorusSite (m * L) :=
  (((Y.1.val * L : ℕ) : ZMod (m * L)), ((Y.2.val * L : ℕ) : ZMod (m * L)))

/-- The kernels, lists and covariance of one step. `cut` selects the kernel entries that are kept, as a
condition on their length in fine units, `listCut` the path lengths kept in the lists. -/
structure StepModel (M : PCMGroupRep) (L : ℕ) (σ : ℝ) where
  T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ
  fam : ScalarBlockOperatorFamily smoothL5Profile1D L
  spec : GroupObsSpec M L
  h : ℕ
  lists : CanonLists M σ
  cut : ℝ → Prop
  listCut : ℝ → Prop
  cov : ∀ m : ℕ, TorusSite (m * L) → TorusSite (m * L) → ℝ

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- `X_h` on the fine torus. -/
noncomputable def kerX (e : Fin 4 × TorusSite (m * L)) (y : TorusSite (m * L)) : ℝ :=
  ∑' k : LatticeSite, let p := latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)
    if 𝒮.cut (latDist (liftSite e.2) p) then 𝒮.fam.X_ker 𝒮.h (e.1, liftSite e.2) p else 0

/-- `X_{h+1}` on the coarse torus. -/
noncomputable def kerX' (e : Fin 4 × TorusSite m) (y : TorusSite m) : ℝ :=
  ∑' k : LatticeSite, let p := latAdd (liftSite y) (latScale (m : ℤ) k)
    if 𝒮.cut (L * latDist (liftSite e.2) p) then 𝒮.fam.X_ker (𝒮.h + 1) (e.1, liftSite e.2) p else 0

/-- Fine part of `M_h`. -/
noncomputable def kerMf (e₁ : Fin 4 × TorusSite (m * L)) (e₂ : Fin 4 × TorusSite m) : ℝ :=
  ∑' k : LatticeSite, let p := latAdd (liftSite e₂.2) (latScale (m : ℤ) k)
    if 𝒮.cut (L * siteDistToCoarse L (liftSite e₁.2) p) then
      𝒮.fam.M_fine 𝒮.h (e₁.1, liftSite e₁.2) (e₂.1, p) else 0

/-- Coarse part of `M_h`. -/
noncomputable def kerMc (w : TorusSite m) (e₂ : Fin 4 × TorusSite m) : ℝ :=
  ∑' k : LatticeSite, let p := latAdd (liftSite e₂.2) (latScale (m : ℤ) k)
    if 𝒮.cut (L * latDist (liftSite w) p) then 𝒮.fam.M_coarse 𝒮.h (liftSite w) (e₂.1, p) else 0

/-- Common factor `1/√8` of all rows. -/
noncomputable def rowWeight : ℝ := Real.sqrt (1 / 8)

/-! ### 2. The rows as functions of the spins -/

/-- `X' = X_{h+1} V`. -/
noncomputable def coarseStack (V : TorusConfig M m) (E : CoarseRow m) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ((rowWeight : ℝ) : ℂ) • ∑ Z : TorusSite m, (𝒮.kerX' m E.2 Z : ℂ) • M.ρ (V (coarseTurn m E.1 Z))

/-- `X = X_h q`. -/
noncomputable def fineStack (q : TorusConfig M (m * L)) (f : FineRow m L) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ((rowWeight : ℝ) : ℂ) •
    ∑ y : TorusSite (m * L), (𝒮.kerX m f.2 y : ℂ) • M.ρ (q (fineTurn m L f.1 y))

/-- Fine part `ν` of `M_h ζ` for a coarse stack `ζ`. -/
noncomputable def nuOf (ζ : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : FineRow m L) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ∑ E : Fin 4 × TorusSite m, (𝒮.kerMf m f.2 E : ℂ) • ζ (f.1, E)

/-- Observation part `w` of `M_h ζ`. -/
noncomputable def wOf (ζ : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (o : ObsRow m) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ∑ E : Fin 4 × TorusSite m, (𝒮.kerMc m o.2 E : ℂ) • ζ (o.1, E)

/-- Block mean `m_Y`. -/
noncomputable def blockMean (q : TorusConfig M (m * L)) (Y : TorusSite m) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  blockMatrixMean M 𝒮.spec (readTorusBlock m L Y q)

/-- Projection error `m_Y - 𝒫(m_Y)`. -/
noncomputable def projError (q : TorusConfig M (m * L)) (Y : TorusSite m) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  𝒮.blockMean m q Y - M.ρ (𝒮.spec.proj (𝒮.blockMean m q Y))

/-- Block to which a fine row is referred. -/
def refF (f : FineRow m L) : TorusSite m := blockOfFine m L (fineTurn m L f.1 f.2.2)

/-- The row `X - ν`, turned back to the identity by its reference spin. -/
noncomputable def resF (V : TorusConfig M m) (q : TorusConfig M (m * L)) (f : FineRow m L) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  (𝒮.fineStack m q f - 𝒮.nuOf m (𝒮.coarseStack m V) f) * (M.ρ (V (refF m f)))ᴴ

/-- The row `Y - w` with `Y = V - 𝒫(m)`, turned back to the identity by its reference spin. -/
noncomputable def resO (V : TorusConfig M m) (q : TorusConfig M (m * L)) (o : ObsRow m) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  (((rowWeight : ℝ) : ℂ) • (M.ρ (V (coarseTurn m o.1 o.2)) -
      M.ρ (𝒮.spec.proj (𝒮.blockMean m q (coarseTurn m o.1 o.2)))) -
    𝒮.wOf m (𝒮.coarseStack m V) o) * (M.ρ (V (coarseTurn m o.1 o.2)))ᴴ

/-! ### 3. Affine rows and the prediction -/

/-- Configuration with all angles zero: each fine spin equals the spin of its block. -/
def baseCfg (V : TorusConfig M m) : TorusConfig M (m * L) := fun x => V (blockOfFine m L x)

/-- Linear part of a fine row in the angles `ξ`. -/
noncomputable def linF (ξ : TorusSite (m * L) → Fin M.dim → ℝ) (f : FineRow m L) (a : Fin M.dim) : ℝ :=
  rowWeight * ∑ y : TorusSite (m * L), 𝒮.kerX m f.2 y * ξ (fineTurn m L f.1 y) a

/-- Linear part of an observation row in the angles `ξ`. -/
noncomputable def linO (ξ : TorusSite (m * L) → Fin M.dim → ℝ) (o : ObsRow m) (a : Fin M.dim) : ℝ :=
  -(rowWeight * ∑ x : TorusSite (m * L),
    torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x * ξ x a)

/-- Tangent coordinates of a fine row at angle zero. -/
noncomputable def affF (V : TorusConfig M m) (f : FineRow m L) (a : Fin M.dim) : ℝ :=
  frobInner (𝒮.T a) (𝒮.resF m V (baseCfg m V) f)

/-- Tangent coordinates of an observation row at angle zero. -/
noncomputable def affO (V : TorusConfig M m) (o : ObsRow m) (a : Fin M.dim) : ℝ :=
  frobInner (𝒮.T a) (𝒮.resO m V (baseCfg m V) o)

/-- The gradient `D* F` at a fine site. -/
noncomputable def affGrad (V : TorusConfig M m) (x : TorusSite (m * L)) (a : Fin M.dim) : ℝ :=
  rowWeight * (∑ f : FineRow m L, ∑ y : TorusSite (m * L),
      if fineTurn m L f.1 y = x then 𝒮.kerX m f.2 y * 𝒮.affF m V f a else 0) -
    rowWeight * ∑ o : ObsRow m, torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x * 𝒮.affO m V o a

/-- The predicted angles `μ = -C D* F`. -/
noncomputable def predMean (V : TorusConfig M m) (x : TorusSite (m * L)) (a : Fin M.dim) : ℝ :=
  -∑ y : TorusSite (m * L), 𝒮.cov m x y * 𝒮.affGrad m V y a

/-- Law of the fluctuation: centered, covariance `cov` for each color, independent colors. -/
noncomputable def law : Measure (EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :=
  multivariateGaussian 0 (Matrix.of fun p p' : TorusSite (m * L) × Fin M.dim =>
    if p.2 = p'.2 then 𝒮.cov m p.1 p'.1 else 0)

/-- The angles `ξ = μ + b^{-1/2} Z`. -/
noncomputable def angle (b : ℝ) (V : TorusConfig M m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (x : TorusSite (m * L)) (a : Fin M.dim) : ℝ :=
  𝒮.predMean m V x a + Real.sqrt b⁻¹ * Z (x, a)

/-- The fine spins `q_x = exp(ξ_x) V_{[x]}`. -/
noncomputable def spin (b : ℝ) (V : TorusConfig M m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : TorusConfig M (m * L) :=
  fun x => expG M 𝒮.T (𝒮.angle m b V Z x) * V (blockOfFine m L x)

/-! ### 4. The vertices -/

/-- Origins of the vertices: fine and observation rows, coarse rows, stationary squares of the fine and
observation rows, anchors of the old lists, sites with their Haar density. -/
abbrev VacIdx (m L : ℕ) :=
  (FineRow m L ⊕ ObsRow m) ⊕ CoarseRow m ⊕ (FineRow m L ⊕ ObsRow m) ⊕
    (TorusSite (m * L) ⊕ TorusSite (m * L))

/-- The negative-log vertices `[SharpO4, (5.31)]`. -/
noncomputable def vertex (b : ℝ) (V : TorusConfig M m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : VacIdx m L → ℝ
  | .inl (.inl f) => b / 2 * (frobNormSq (𝒮.resF m V (𝒮.spin m b V Z) f) -
      ∑ a, (𝒮.linF m (𝒮.angle m b V Z) f a + 𝒮.affF m V f a) ^ 2)
  | .inl (.inr o) => b / 2 * (frobNormSq (𝒮.resO m V (𝒮.spin m b V Z) o) -
      ∑ a, (linO (M := M) (L := L) m (𝒮.angle m b V Z) o a + 𝒮.affO m V o a) ^ 2)
  | .inr (.inl E) => b * frobInner (𝒮.coarseStack m V E)
      (∑ Y : TorusSite m, (𝒮.kerMc m Y E.2 : ℂ) •
        (((rowWeight : ℝ) : ℂ) • 𝒮.projError m (𝒮.spin m b V Z) (coarseTurn m E.1 Y)))
  | .inr (.inr (.inl (.inl f))) =>
      b / 2 * ∑ a, (𝒮.linF m (𝒮.predMean m V) f a + 𝒮.affF m V f a) ^ 2
  | .inr (.inr (.inl (.inr o))) =>
      b / 2 * ∑ a, (linO (M := M) (L := L) m (𝒮.predMean m V) o a + 𝒮.affO m V o a) ^ 2
  | .inr (.inr (.inr (.inl x))) =>
      listsAt 𝒮.T 𝒮.lists b 𝒮.listCut (anchoredCfg (𝒮.spin m b V Z) x)
  | .inr (.inr (.inr (.inr x))) =>
      -Real.log (dexpBasisMat 𝒮.T (∑ a, (𝒮.angle m b V Z x a : ℂ) • 𝒮.T a) 1).det

/-- Fine site at which a vertex sits. -/
def vacSite : VacIdx m L → TorusSite (m * L)
  | .inl (.inl f) => fineTurn m L f.1 f.2.2
  | .inl (.inr o) => blockCorner m L (coarseTurn m o.1 o.2)
  | .inr (.inl E) => blockCorner m L (coarseTurn m E.1 E.2.2)
  | .inr (.inr (.inl (.inl f))) => fineTurn m L f.1 f.2.2
  | .inr (.inr (.inl (.inr o))) => blockCorner m L (coarseTurn m o.1 o.2)
  | .inr (.inr (.inr (.inl x))) => x
  | .inr (.inr (.inr (.inr x))) => x

/-- Output anchor of a vertex. -/
def vacAnchor (i : VacIdx m L) : TorusSite m := blockOfFine m L (vacSite m i)

/-! ### 5. The expansion that defines the new lists -/

/-- Sum of the vertices with output anchor `0`. -/
noncomputable def anchorVertex (b : ℝ) (V : TorusConfig M m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ :=
  ∑ i : VacIdx m L, if vacAnchor m i = 0 then 𝒮.vertex m b V Z i else 0

/-- Sum of all vertices. -/
noncomputable def totalVertex (b : ℝ) (V : TorusConfig M m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ :=
  ∑ i : VacIdx m L, 𝒮.vertex m b V Z i

/-- The part of `-log E exp(-∑ vertices)` that belongs to the output anchor `0`, on small angles
`|g Z| ≤ r₁`, at coupling `b = g⁻²` and coarse field `exp(g Y)`. Writing the logarithm as an integral over
`λ ∈ [0, 1]` of the mean of the vertices, the anchor is the anchor of the vertex under the mean. In
the expansion in `g` this gives every connected contraction to the anchor of its first vertex. -/
noncomputable def anchorLog (r₁ g : ℝ) (Y : TorusSite m → Fin M.dim → ℝ) : ℝ :=
  let V : TorusConfig M m := fun x => expG M 𝒮.T (fun a => g * Y x a)
  let small : Set (EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) := {Z | ∀ p, |g * Z p| ≤ r₁}
  ∫ lam in (0 : ℝ)..1,
    (∫ Z in small, 𝒮.anchorVertex m (g ^ 2)⁻¹ V Z *
        Real.exp (-lam * 𝒮.totalVertex m (g ^ 2)⁻¹ V Z) ∂(𝒮.law m)) /
      ∫ Z in small, Real.exp (-lam * 𝒮.totalVertex m (g ^ 2)⁻¹ V Z) ∂(𝒮.law m)

/-- The unmasked output kinetic energy at the anchor `0`. -/
noncomputable def kinAnchor (V : TorusConfig M m) : ℝ :=
  (1 / 2 : ℝ) * ∑ E : CoarseRow m,
    if coarseTurn m E.1 E.2.2 = 0 then frobNormSq (𝒮.coarseStack m V E) else 0

/-- The canonical step `[SharpO4, (5.32)]` in one statement: through order `g⁴` the anchored expansion
of the step is the new lists plus `(α + κ g²)` times the kinetic energy, up to constants. The lists
are written with the coupling `g⁻² + α + κ g²`, which produces the subtraction of `α P₄'`. On the torus
of side `m` the coefficients agree up to `C exp(-c m)`. -/
def IsCanonicalStep (lists' : CanonLists M σ) (α κ : ℝ) : Prop :=
  ∃ (scal : Fin 5 → ℝ) (r₀ C c : ℝ), 0 < r₀ ∧ 0 ≤ C ∧ 0 < c ∧
    ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r₀ → ∀ (m : ℕ) [NeZero m], 4 ≤ m →
    ∀ Y : TorusSite m → Fin M.dim → ℝ, (∀ x a, |Y x a| ≤ 1) →
    ∃ d : Fin 5 → ℝ, (∀ k, |d k - scal k| ≤ C * Real.exp (-c * m)) ∧
      (fun g : ℝ =>
        let V : TorusConfig M m := fun x => expG M 𝒮.T (fun a => g * Y x a)
        𝒮.anchorLog m r₁ g Y - ((α + κ * g ^ 2) * 𝒮.kinAnchor m V +
          listsAt 𝒮.T lists' ((g ^ 2)⁻¹ + α + κ * g ^ 2) (fun _ => True) (anchoredCfg V 0)) -
          ∑ k : Fin 5, d k * g ^ (k : ℕ)) =o[nhdsWithin 0 (Set.Ioi 0)] fun g : ℝ => g ^ 4

end StepModel

/-- The step with complete kernels and the full conditional covariance `C_h`. -/
noncomputable def fullModel {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (h : ℕ)
    (lists : CanonLists M σ) : StepModel M L σ where
  T := T
  fam := fam
  spec := spec
  h := h
  lists := lists
  cut := fun _ => True
  listCut := fun _ => True
  cov := fun m x y => if hm : m = 0 then 0 else haveI : NeZero m := ⟨hm⟩; torusC fam h m x y

/-- Range of the numerical kernels and of the inverse windows, a small fraction of `R`. -/
def kernelRange (R : ℕ) : ℕ := R / 1000

/-- The precision `K_h + Q* Q` on the fine torus, with `K_h` cut at the range `4 r_*`. On an admitted period each
entry has at most one image, so the entries do not depend on the period. -/
noncomputable def cutPrec {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (h m R : ℕ) [NeZero m] (x y : TorusSite (m * L)) : ℝ :=
  (∑' k : LatticeSite, let z := latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)
    if latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ) then fam.K h (liftSite x) z else 0) +
    torusQstarQ L m x y

/-- Symmetrized window covariance of the empty pattern, `[SharpO4, p. 44]`, for the cut precision `cutPrec`.
So it does not feel the images of `K_h` that wind around the torus. -/
noncomputable def windowCov {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (h m R : ℕ) [NeZero m] (x y : TorusSite (m * L)) : ℝ :=
  let W := principalWindowInvMat
    (fun x y : {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} => cutPrec fam h m R x.1 y.1)
    (holeExtWindow m L ∅ (kernelRange R : ℝ))
  let e : TorusSite (m * L) → {z // z ∈ holeExteriorSites m L (∅ : Finset (TorusSite (m * L)))} :=
    fun z => ⟨z, by simp [holeExteriorSites]⟩
  (1 / 2 : ℝ) * (W (e x) (e y) + W (e y) (e x))

/-- The step with numerical kernels of finite range, the window covariance, and lists cut at path
length `R`. -/
noncomputable def shortModel {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (h : ℕ)
    (lists : CanonLists M σ) (R : ℕ) : StepModel M L σ where
  T := T
  fam := fam
  spec := spec
  h := h
  lists := lists
  cut := fun d => d ≤ kernelRange R
  listCut := fun u => u ≤ R
  cov := fun m x y => if hm : m = 0 then 0 else haveI : NeZero m := ⟨hm⟩; windowCov fam h m R x y

/-! ### 6. The polymers of the smooth part -/

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- Smooth cutoff of one angle: `1` for `|ξ| ≤ ρ` and `0` for `|ξ|² ≥ 2 ρ²`. -/
noncomputable def angleCut {d : ℕ} (ρ : ℝ) (ξ : Fin d → ℝ) : ℝ :=
  Real.smoothTransition (2 - (∑ a, ξ a ^ 2) / ρ ^ 2)

/-- The letter `exp(-χ v) - 1` of one vertex. The cutoff `χ` keeps every angle within distance `2 R` of
the block of the vertex below `2 R t`; it is `1` as long as these angles are at most `R t`. The distance is
measured from the whole block, so the region moves with the turns about block centers. -/
noncomputable def letter (R : ℕ) (t b : ℝ) (V : TorusConfig M m) (i : VacIdx m L)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ :=
  Real.exp (-((∏ x ∈ Finset.univ.filter
      (fun x : TorusSite (m * L) =>
        ∃ z, blockOfFine m L z = vacAnchor m i ∧ torusSiteDist (m * L) z x ≤ 2 * R),
        angleCut (R * t) (𝒮.angle m b V Z x)) * 𝒮.vertex m b V Z i)) - 1

/-- Complete support of a letter: the coarse ball of radius `R'` around its anchor. -/
noncomputable def letterSupp (R' : ℕ) (i : VacIdx m L) : Finset (TorusSite m) :=
  Finset.univ.filter fun Y => torusSiteDist m (vacAnchor m i) Y ≤ R'

/-- Activity of the polymer with support `X`: the connected families of letters whose supports have
union `X`, integrated over the fluctuation. -/
noncomputable def vacActivity (R R' : ℕ) (t b : ℝ) (V : TorusConfig M m) (X : Finset (TorusSite m)) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset (VacIdx m L))).filter (fun A : Finset (VacIdx m L) =>
      A.Nonempty ∧ IsSuppConnected (letterSupp (L := L) m R') A ∧
        A.biUnion (letterSupp (L := L) m R') = X),
    ∫ Z, ∏ i ∈ A, 𝒮.letter m R t b V i Z ∂(𝒮.law m)

end StepModel

/-! ### 7. The polymer form of an integrated step -/

/-- Total weight of the labels of an error family with support `X`, without mask. -/
noncomputable def ErrFamily.setWeight {M : PCMGroupRep} (F : ErrFamily M) (R n : ℕ) [NeZero n]
    (V : TorusConfig M n) (X : Finset (TorusSite n)) : ℝ :=
  ∑ o : TorusSite n,
    ((∑' l : Finset LatticeSite × ℕ,
      if IsShort n R l.2 ∧ l.1.image (fun x => o + projTorus n x) = X then
        F.bulk l.1 l.2 (anchoredCfg V o) else 0) + ∑' s : ℕ, F.wind n o X s V)

/-- Sum of an error family over the torus, with its masks. -/
noncomputable def ErrFamily.torusSum {M : PCMGroupRep} (F : ErrFamily M) (R n : ℕ) [NeZero n] (t : ℝ)
    (V : TorusConfig M n) : ℝ := ∑ o : TorusSite n, F.anchorSum R n t V o

/-- Families of polymers with disjoint supports. A polymer `(X, ∅)` has weight `reg X`. A polymer with a
nonempty inventory `D` has weight `seed X D`. The inventories partition `Bad`. -/
noncomputable def gasSum {Site Bond : Type*} [Fintype Site] [DecidableEq Site]
    [Fintype Bond] [DecidableEq Bond] (reg : Finset Site → ℝ) (seed : Finset Site → Finset Bond → ℝ)
    (Bad : Finset Bond) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Finset Site × Finset Bond))).filter
    (fun Γ : Finset (Finset Site × Finset Bond) => (∀ γ ∈ Γ, γ.1.Nonempty) ∧
      (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.fst ∧
      (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.snd ∧ Γ.biUnion Prod.snd = Bad),
    ∏ γ ∈ Γ, if γ.2 = ∅ then reg γ.1 else seed γ.1 γ.2

/-- A weight of supports, set to zero off its mask. -/
noncomputable def maskedReg (M : PCMGroupRep) (n : ℕ) [NeZero n] (t : ℝ) (V : TorusConfig M n)
    (k : Finset (TorusSite n) → ℝ) (X : Finset (TorusSite n)) : ℝ :=
  if GoodOnTorus M n t X V then k X else 0

/-- Support exponent of integrated polymers. The three exponents only have to be far apart. The step to
`rawExponent` pays for the eight turns of a support, for the absorption of corrections and for the cluster
sum. -/
def gasExponent : ℝ := 2 ^ 17

/-- Support exponent between the connected sums and the extraction. -/
def rawExponent : ℝ := 2 ^ 10

/-- Cap of the integrated polymers with bad output bonds (`v1.tex:1275`). -/
noncomputable def seedCap (P H : ℝ) : ℝ := Real.exp (-(((Real.log H) ^ P) ^ (3 / 10 : ℝ)))

/-- Cap of the cover between the connected sums and the extraction. -/
noncomputable def rawCovCap (P H : ℝ) : ℝ := Real.exp (-((1 / 2) * ((Real.log H) ^ P) ^ (3 / 10 : ℝ)))

/-- Corrections: additive labels that vanish unless a bond inside their support is bad
(`[SharpO4, p. 49]`, after (5.30)). No smoothness is required. -/
structure ErrFamily.IsCorrection {M : PCMGroupRep} (L : ℕ) (Cadm P H A cap : ℝ) (F : ErrFamily M) :
    Prop where
  bulk_shape : ∀ X s, F.bulk X s ≠ 0 → BulkShape (levelRad H) X s
  bulk_local : ∀ X s, DependsOnSites X (F.bulk X s)
  bulk_meas : ∀ X s, Measurable (F.bulk X s)
  bulk_spin : ∀ X s (u v : M.G) q, F.bulk X s (fun x => u * q x * v) = F.bulk X s q
  bulk_square : ∀ X s (g : Fin 8) q,
    F.bulk (X.image (squareSym g)) s q = F.bulk X s (fun x => q (squareSym g x))
  bulk_bad : ∀ X s q, GoodOn M (terminalCutoff P H) X q → F.bulk X s q = 0
  bulk_bound : ∃ N : Finset LatticeSite × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ X s q, |F.bulk X s q| ≤ N (X, s)) ∧
    ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, Real.exp (A * l.2) * N l ≤ cap
  wind_shape : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o X s, F.wind n o X s ≠ 0 →
    WindShape (levelRad H) n o X s
  wind_local : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o X s, DependsOnSites X (F.wind n o X s)
  wind_meas : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o X s, Measurable (F.wind n o X s)
  wind_bad : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o X s V,
    GoodOnTorus M n (terminalCutoff P H) X V → F.wind n o X s V = 0
  wind_bound : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o : TorusSite n,
    ∃ N : Finset (TorusSite n) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧ (∀ X s V, |F.wind n o X s V| ≤ N (X, s)) ∧
    ∀ S : Finset (Finset (TorusSite n) × ℕ), ∑ l ∈ S, Real.exp (A * l.2) * N l ≤ cap

/-- Sum of a family over the torus without masks. -/
noncomputable def ErrFamily.bareSum {M : PCMGroupRep} (F : ErrFamily M) (R n : ℕ) [NeZero n]
    (V : TorusConfig M n) : ℝ :=
  ∑ o : TorusSite n,
    ((∑' l : Finset LatticeSite × ℕ, if IsShort n R l.2 then F.bulk l.1 l.2 (anchoredCfg V o) else 0) +
      ∑' l : Finset (TorusSite n) × ℕ, F.wind n o l.1 l.2 V)

end PCMMassGap
