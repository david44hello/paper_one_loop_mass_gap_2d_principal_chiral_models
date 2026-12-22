-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import PCMMassGap.Proofs.BlockClosurePackaging30B
public import PCMMassGap.Proofs.OneStepKineticAndC8Norm30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.RightChartScaledAppDAndSplitX30B
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib

/-!
# Section 3: the retained density class on the group

Concrete definitions for `v1.tex` lines 862-932, which adapt `[SharpO4, (5.3)-(5.10)]`.

* `anchoredCfg`: a torus configuration, unfolded to `ℤ²` and seen from an anchor. Every bulk
  functional is evaluated on it, so supports and paths are always the lifted ones.
* `relCoord`, `compS`: the chart `y_o(x) = Π(q_x q_o⁻¹ - I)` and the quadratic `S_o`.
* `CanonLists`, `listsAt`: the seven coefficient lists, with a color index for the tensors.
* `kinEnergy`: the retained kinetic energy `E_{h,t}`, averaged over the square group.
* `ErrFamily`, `CovFamily`: regular errors with eight normalized derivatives, and the labels of the
  mandatory cover. Each family has bulk labels on `ℤ²` and, for each period, winding labels.
* `ClassState`, `InClass`, `classWeight`: the density class.

A label carries an integer load `s ≥ 1`. It is short at period `n` if `64 s R < n`, where `R` is the
radius `⌈(log H)²⌉`. Short labels on a torus are the bulk labels, long ones are the winding labels.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. The Lie frame and the exponential -/

/-- An orthonormal frame of the Lie algebra of `ρ(G)`, with the properties listed in
`IsSimpleNonAbelianModel.has_orthonormal_lie_basis`. -/
structure IsLieFrame (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : Prop where
  skew : ∀ a, (T a)ᴴ = -T a
  orth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0
  exp_mem : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)
  mem_span : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
    Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
    X ∈ Submodule.span ℝ (Set.range T)
  closed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)
  simple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
    I ≤ Submodule.span ℝ (Set.range T) →
    (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
    I = ⊥ ∨ I = Submodule.span ℝ (Set.range T)
  casimir : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG

lemma exists_isLieFrame (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ, IsLieFrame M T := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := hM.has_orthonormal_lie_basis
  exact ⟨T, ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- The group element `exp(∑ y_a T_a)`. For a Lie frame it exists for every `y`
(`IsLieFrame.rho_expG`); outside that case the value is `1`. -/
noncomputable def expG (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y : Fin M.dim → ℝ) : M.G :=
  if h : ∃ g : M.G, M.ρ g = NormedSpace.exp (∑ a, (y a : ℂ) • T a) then h.choose else 1

lemma IsLieFrame.rho_expG {M : PCMGroupRep}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    (y : Fin M.dim → ℝ) :
    M.ρ (expG M T y) = NormedSpace.exp (∑ a, (y a : ℂ) • T a) := by
  obtain ⟨_, _, _, _, _, _, expMap, _, _, _, _, _, hexpMap, _⟩ :=
    exterior_right_product_haar_chart M T hT.skew hT.orth hT.exp_mem hT.mem_span hT.closed
  have h : ∃ g : M.G, M.ρ g = NormedSpace.exp (∑ a, (y a : ℂ) • T a) := ⟨expMap y, hexpMap y⟩
  unfold expG
  rw [dite_eq_left h]
  exact h.choose_spec

lemma expG_zero (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    expG M T 0 = 1 := by
  have h : ∃ g : M.G, M.ρ g = NormedSpace.exp (∑ a, (((0 : Fin M.dim → ℝ) a : ℝ) : ℂ) • T a) :=
    ⟨1, by simp⟩
  unfold expG
  rw [dite_eq_left h]
  apply M.ρ_faithful
  rw [h.choose_spec]
  simp

/-! ### 2. Lifted configurations, bonds and masks -/

/-- The configuration `V` on the torus, unfolded to `ℤ²` and translated so that the anchor `o` sits at
the origin. -/
def anchoredCfg {M : PCMGroupRep} {n : ℕ} (V : TorusConfig M n) (o : TorusSite n) :
    LatticeSite → M.G := fun x => V (o + projTorus n x)

/-- Bonds of `ℤ²`: `(x, false)` joins `x` to `x + (1, 0)`, `(x, true)` joins `x` to `x + (0, 1)`. -/
abbrev LatticeBond := LatticeSite × Bool

/-- Second endpoint of a bond of `ℤ²`. -/
def latBondTip (e : LatticeBond) : LatticeSite :=
  if e.2 then (e.1.1, e.1.2 + 1) else (e.1.1 + 1, e.1.2)

/-- Chord of a bond in a configuration on `ℤ²`. -/
noncomputable def latBondChord (M : PCMGroupRep) (q : LatticeSite → M.G) (e : LatticeBond) : ℝ :=
  M.chordDist (q e.1) (q (latBondTip e))

/-- All bonds inside `X` have chord at most `t`: the mask `1_X` of `v1.tex:908`. -/
def GoodOn (M : PCMGroupRep) (t : ℝ) (X : Finset LatticeSite) (q : LatticeSite → M.G) : Prop :=
  ∀ e : LatticeBond, e.1 ∈ X → latBondTip e ∈ X → latBondChord M q e ≤ t

/-- All bonds inside `X` have chord strictly below `r`: the domain of a regular error. -/
def SmallOn (M : PCMGroupRep) (r : ℝ) (X : Finset LatticeSite) (q : LatticeSite → M.G) : Prop :=
  ∀ e : LatticeBond, e.1 ∈ X → latBondTip e ∈ X → latBondChord M q e < r

/-- The mask of a set of torus sites. -/
def GoodOnTorus (M : PCMGroupRep) (n : ℕ) [NeZero n] (t : ℝ) (X : Finset (TorusSite n))
    (V : TorusConfig M n) : Prop :=
  ∀ e : TorusBond n, bondEnd1 e ∈ X → bondEnd2 e ∈ X → torusBondChord M n V e ≤ t

/-- The domain of a winding error. -/
def SmallOnTorus (M : PCMGroupRep) (n : ℕ) [NeZero n] (r : ℝ) (X : Finset (TorusSite n))
    (V : TorusConfig M n) : Prop :=
  ∀ e : TorusBond n, bondEnd1 e ∈ X → bondEnd2 e ∈ X → torusBondChord M n V e < r

/-- The radius `𝓜_j = ⌈(log H_j)²⌉` of `v1.tex:865`. -/
noncomputable def levelRad (H : ℝ) : ℕ := ⌈(Real.log H) ^ 2⌉₊

/-- A label of load `s` is short at period `n`. -/
def IsShort (n R s : ℕ) : Prop := 64 * s * R < n

/-- `X` is connected to the origin by nearest-neighbor steps inside `X`. -/
def LatConnected (X : Finset LatticeSite) : Prop :=
  ∀ x ∈ X, Relation.ReflTransGen
    (fun u v => u ∈ X ∧ v ∈ X ∧ |u.1 - v.1| + |u.2 - v.2| = 1) ((0, 0) : LatticeSite) x

/-- `X` is connected to `o` by nearest-neighbor steps inside `X`, on the torus. -/
def TorusConnected (n : ℕ) (o : TorusSite n) (X : Finset (TorusSite n)) : Prop :=
  ∀ x ∈ X, Relation.ReflTransGen
    (fun u v => u ∈ X ∧ v ∈ X ∧ torusSiteDist n u v = 1) o x

/-- A connected record of load `s`: at most `s` balls of radius `8 R` cover `X`, and their centers are
linked by steps of length at most `16 R` (`[SharpO4, p. 39]`). If two sets meet, the union of their records
is a record of the union, so loads add. -/
def LatRecord (R : ℕ) (X : Finset LatticeSite) (s : ℕ) : Prop :=
  ∃ Z : Finset LatticeSite, Z.card ≤ s ∧
    (∀ x ∈ X, ∃ z ∈ Z, |x.1 - z.1| + |x.2 - z.2| ≤ ((8 * R : ℕ) : ℤ)) ∧
    ∀ u ∈ Z, ∀ v ∈ Z, Relation.ReflTransGen
      (fun a b => a ∈ Z ∧ b ∈ Z ∧ |a.1 - b.1| + |a.2 - b.2| ≤ ((16 * R : ℕ) : ℤ)) u v

/-- A connected record of load `s` on the torus. -/
def TorusRecord (n R : ℕ) (X : Finset (TorusSite n)) (s : ℕ) : Prop :=
  ∃ Z : Finset (TorusSite n), Z.card ≤ s ∧
    (∀ x ∈ X, ∃ z ∈ Z, torusSiteDist n x z ≤ 8 * R) ∧
    ∀ u ∈ Z, ∀ v ∈ Z, Relation.ReflTransGen
      (fun a b => a ∈ Z ∧ b ∈ Z ∧ torusSiteDist n a b ≤ 16 * R) u v

/-! ### 3. The relative chart and the compensator -/

/-- Coordinates of the relative chart `y_0(x) = Π(q_x q_0⁻¹ - I)` (`v1.tex:886`). The anchor is the
origin; other anchors are reached with `anchoredCfg`. -/
noncomputable def relCoord (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (q : LatticeSite → M.G) (x : LatticeSite) (a : Fin M.dim) : ℝ :=
  frobInner (T a) (M.ρ (q x) * (M.ρ (q (0, 0)))ᴴ - 1)

/-- The compensating quadratic `S_0 = (1/4) ∑_{|e| = 1} |y_0(e)|²` (`v1.tex:887`). -/
noncomputable def compS (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (q : LatticeSite → M.G) : ℝ :=
  (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, relCoord M T q e a ^ 2

/-- The adjoint action in the frame `T`. -/
noncomputable def adCoord (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : M.G) (a b : Fin M.dim) : ℝ :=
  frobInner (T a) (M.ρ g * T b * (M.ρ g)ᴴ)

/-! ### 4. The seven canonical lists -/

/-- Coefficient lists of degree `n`: a real number for each color multi-index and each tuple of
displacements, summable with the path weight `[SharpO4, (5.5)]`. -/
abbrev ColorList (M : PCMGroupRep) (n : ℕ) (σ : ℝ) :=
  FullTensorPathCoeffSpace (Fin n → Fin M.dim) n σ

/-- Each color tensor of the list is invariant under the adjoint action, so that the list expands in any
basis of the invariant tensors of degree `n` (`v1.tex` lines 896-898). The coefficients do not change
when all displacements are turned by a symmetry of the square (`[SharpO4, p. 41]`). -/
def ColorList.IsInvariant {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {n : ℕ} {σ : ℝ}
    (c : ColorList M n σ) : Prop :=
  (∀ (g : M.G) (r : Fin n → LatticeSite) (a : Fin n → Fin M.dim),
    ∑ a' : Fin n → Fin M.dim, (∏ i, adCoord M T g (a i) (a' i)) * c.coeff (a', r) = c.coeff (a, r)) ∧
  ∀ (g : Fin 8) (r : Fin n → LatticeSite) (a : Fin n → Fin M.dim),
    c.coeff (a, fun i => squareSym g (r i)) = c.coeff (a, r)

/-- The seven lists `P₄, I₂, P₅, I₃, P₆, I₄, J₂` of `v1.tex:900`, without their powers of `b`. -/
structure CanonLists (M : PCMGroupRep) (σ : ℝ) where
  P4 : ColorList M 4 σ
  I2 : FullQuadCoeffSpace σ
  P5 : ColorList M 5 σ
  I3 : ColorList M 3 σ
  P6 : ColorList M 6 σ
  I4 : ColorList M 4 σ
  J2 : FullQuadCoeffSpace σ

/-- All seven lists are zero. -/
noncomputable def CanonLists.zero (M : PCMGroupRep) (σ : ℝ) : CanonLists M σ :=
  ⟨weightedL1Zero, weightedL1Zero, weightedL1Zero, weightedL1Zero, weightedL1Zero, weightedL1Zero,
    weightedL1Zero⟩

/-- All seven norms are at most `B`. -/
def CanonLists.CapLe {M : PCMGroupRep} {σ : ℝ} (P : CanonLists M σ) (B : ℝ) : Prop :=
  weightedL1Norm P.P4 ≤ B ∧ weightedL1Norm P.I2 ≤ B ∧ weightedL1Norm P.P5 ≤ B ∧
    weightedL1Norm P.I3 ≤ B ∧ weightedL1Norm P.P6 ≤ B ∧ weightedL1Norm P.I4 ≤ B ∧
    weightedL1Norm P.J2 ≤ B

/-- The lists of degree three to six are invariant. The quadratic packets are so by definition. -/
def CanonLists.IsInvariant {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} (P : CanonLists M σ) : Prop :=
  P.P4.IsInvariant T ∧ P.P5.IsInvariant T ∧ P.I3.IsInvariant T ∧ P.P6.IsInvariant T ∧
    P.I4.IsInvariant T

/-- Radius of the ball whose bonds are tested by the mask of a term with path length `u`
(`[SharpO4, p. 40]`: a ball of radius a multiple of `R`, padded for longer paths). -/
noncomputable def listMaskRad (R : ℕ) (u : ℝ) : ℕ := 4 * (R + ⌈u⌉₊)

/-- Value of a list of degree `n` at the anchor `0`. A term of path length `u` counts only if `mask u`
holds. -/
noncomputable def evalColor {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {n : ℕ} {σ : ℝ}
    (c : ColorList M n σ) (mask : ℝ → Prop) (q : LatticeSite → M.G) : ℝ :=
  ∑' p : (Fin n → Fin M.dim) × (Fin n → LatticeSite),
    c.coeff p * if mask (pathParam p.2) then ∏ i, relCoord M T q (p.2 i) (p.1 i) else 0

/-- The compensated packet `Q_{r,s} = M_{r,s} - (r · s) S_0` of `[SharpO4, (B.2)]`. -/
noncomputable def quadPacket (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (q : LatticeSite → M.G) (rs : LatticeSite × LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a,
      relCoord M T q (squareSym g rs.1) a * relCoord M T q (squareSym g rs.2) a -
    ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * compS M T q

/-- Value of a list of compensated packets at the anchor `0`. -/
noncomputable def evalQuad {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ}
    (c : FullQuadCoeffSpace σ) (mask : ℝ → Prop) (q : LatticeSite → M.G) : ℝ :=
  ∑' rs : LatticeSite × LatticeSite, c.coeff rs *
    if mask (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) then quadPacket M T q rs else 0

/-- The seven lists at the anchor `0`, with the powers of `b` of `v1.tex:900`. -/
noncomputable def listsAt {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ}
    (P : CanonLists M σ) (b : ℝ) (mask : ℝ → Prop) (q : LatticeSite → M.G) : ℝ :=
  b * evalColor T P.P4 mask q + evalQuad T P.I2 mask q + b * evalColor T P.P5 mask q +
    evalColor T P.I3 mask q + b * evalColor T P.P6 mask q + evalColor T P.I4 mask q +
    b⁻¹ * evalQuad T P.J2 mask q

/-- The mask of the lists in the density: the path length `u` is at most `R`, and all bonds of the ball
`listMaskRad R u` are good. Longer terms are smaller than any power of `H⁻¹`. The density does not keep
them, they belong to the regular errors. -/
def ballMask (M : PCMGroupRep) (t : ℝ) (R : ℕ) (q : LatticeSite → M.G) (u : ℝ) : Prop :=
  u ≤ R ∧ GoodOn M t (latticeBall (listMaskRad R u)) q

/-! ### 5. The retained kinetic energy -/

/-- The eight symmetries of the square acting on pairs, with `κ` the sum of the coordinates that a
reflection exchanges: `κ = 0` turns about a site, `κ = L - 1` about the center of an `L`-block. -/
def squareAct {A : Type*} [Sub A] (κ : A) : Fin 8 → A × A → A × A
  | ⟨0, _⟩, p => (p.1, p.2)
  | ⟨1, _⟩, p => (κ - p.2, p.1)
  | ⟨2, _⟩, p => (κ - p.1, κ - p.2)
  | ⟨3, _⟩, p => (p.2, κ - p.1)
  | ⟨4, _⟩, p => (p.1, κ - p.2)
  | ⟨5, _⟩, p => (p.2, p.1)
  | ⟨6, _⟩, p => (κ - p.1, p.2)
  | ⟨7, _⟩, p => (κ - p.2, κ - p.1)

/-- The edge operator `X_h` folded to the torus of side `n`. -/
noncomputable def torusXAt {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (h n : ℕ) (e : Fin 4 × TorusSite n) (y : TorusSite n) : ℝ :=
  ∑' k : LatticeSite, fam.X_ker h (e.1, liftSite e.2) (latAdd (liftSite y) (latScale (n : ℤ) k))

/-- Length `R_*` in the mask `r_f ≤ t exp(dist(e, f) / R_*)`: it only has to be large compared with
the localization length `1 / m_op` of `ℓ_h`. -/
noncomputable def maskLen {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  8 / fam.m_op

/-- The second part `(1/2) ∑_e m_e |(ℓ_h dq)_e|²` of the retained energy (`v1.tex:876`). -/
noncomputable def auxEnergy {M : PCMGroupRep} {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n] (t : ℝ)
    (V : TorusConfig M n) : ℝ :=
  (1 / 2 : ℝ) * ∑ e : Fin 2 × TorusSite n,
    if printedBondMask M n t (maskLen fam) V (e.2, decide (e.1 = 1)) then
      frobNormSq (∑ y : TorusSite n,
        (torusXAt fam h n (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (V y) - 1))
    else 0

/-- The retained kinetic energy `E_{h,t}` of `v1.tex` lines 875-882. The second part is averaged over
the eight symmetries of the square. The unmasked energy and the case `h = 0` do not change by this,
and the energy becomes invariant under the square group for every `ℓ_h` allowed by
`ScalarBlockOperatorFamily`. -/
noncomputable def kinEnergy {M : PCMGroupRep} {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (d0 : ℝ) (h n : ℕ) [NeZero n] (t : ℝ)
    (V : TorusConfig M n) : ℝ :=
  printedDirectEnergy M fam.c0 d0 n t V +
    (1 / 8 : ℝ) * ∑ g : Fin 8, auxEnergy fam h n t (fun x => V (squareAct 0 g x))

/-! ### 6. Normalized derivatives -/

/-- Move the spin at `x` by `exp(∑_i θ_i v_{i,x})` on the left. -/
noncomputable def moveCfg (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {S : Type*} {r : ℕ}
    (v : Fin r → S → Fin M.dim → ℝ) (θ : Fin r → ℝ) (q : S → M.G) : S → M.G :=
  fun x => expG M T (fun a => ∑ i, θ i * v i x a) * q x

/-- A direction of size at most `t (1 + dist)⁸`, `[SharpO4, (5.7)]`. -/
def DirectionLe {d : ℕ} {S : Type*} (dist : S → ℝ) (t : ℝ) (v : S → Fin d → ℝ) : Prop :=
  ∀ x, ∑ a, v x a ^ 2 ≤ (t * (1 + dist x) ^ 8) ^ 2

/-- `f` is eight times differentiable along every finite number of these directions, and all derivatives
through order eight are at most `K` on the domain `dom`. For a function of finitely many spins this is joint
smoothness, so `f` may be composed with every smooth change of the spins. Eight directions at a time would
not be enough for that. -/
def C8Bound (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {S : Type*} (dist : S → ℝ) (t : ℝ) (dom : Set (S → M.G)) (f : (S → M.G) → ℝ) (K : ℝ) : Prop :=
  ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), (∀ i, DirectionLe dist t (v i)) →
    ∀ q ∈ dom, ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) 0 ∧
      (r ≤ 8 → |iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) 0
        (fun i => Pi.single i 1)| ≤ K)

/-- `ℓ¹` distance to the origin of `ℤ²`. -/
def latNorm (x : LatticeSite) : ℝ := ((|x.1| + |x.2| : ℤ) : ℝ)

/-- `f` depends only on the spins in `X`. -/
def DependsOnSites {S G : Type*} (X : Finset S) (f : (S → G) → ℝ) : Prop :=
  ∀ q q' : S → G, (∀ x ∈ X, q x = q' x) → f q = f q'

/-! ### 7. Regular errors -/

/-- Regular errors: bulk labels `(X, s)` anchored at the origin of `ℤ²`, and winding labels
`(o, X, s)` for each period. -/
structure ErrFamily (M : PCMGroupRep) where
  bulk : Finset LatticeSite → ℕ → (LatticeSite → M.G) → ℝ
  wind : ∀ n : ℕ, TorusSite n → Finset (TorusSite n) → ℕ → TorusConfig M n → ℝ

/-- No errors. -/
def ErrFamily.zero (M : PCMGroupRep) : ErrFamily M := ⟨fun _ _ _ => 0, fun _ _ _ _ _ => 0⟩

/-- The errors assigned to the anchor `o` on the torus of side `n`: the short bulk labels, unfolded, and
the winding labels, each with its mask. -/
noncomputable def ErrFamily.anchorSum {M : PCMGroupRep} (F : ErrFamily M) (R n : ℕ) [NeZero n]
    (t : ℝ) (V : TorusConfig M n) (o : TorusSite n) : ℝ :=
  (∑' l : Finset LatticeSite × ℕ,
    if IsShort n R l.2 ∧ GoodOn M t l.1 (anchoredCfg V o) then
      F.bulk l.1 l.2 (anchoredCfg V o) else 0) +
  ∑' l : Finset (TorusSite n) × ℕ,
    if GoodOnTorus M n t l.1 V then F.wind n o l.1 l.2 V else 0

/-- Shape of a bulk label: the support contains the origin, is connected, and has a record of load `s`. It
then lies within `16 R s` of the origin and has at most `s (16 R + 1)²` sites. -/
def BulkShape (R : ℕ) (X : Finset LatticeSite) (s : ℕ) : Prop :=
  1 ≤ s ∧ ((0, 0) : LatticeSite) ∈ X ∧ LatConnected X ∧ LatRecord R X s

/-- Shape of a winding label at period `n`. -/
def WindShape (R n : ℕ) (o : TorusSite n) (X : Finset (TorusSite n)) (s : ℕ) : Prop :=
  1 ≤ s ∧ ¬IsShort n R s ∧ o ∈ X ∧ TorusConnected n o X ∧ TorusRecord n R X s

/-- The periods on which the class at level `H` is used: those admitted one step earlier. -/
def LevelPeriod (M : PCMGroupRep) (L : ℕ) (Cadm H : ℝ) (n : ℕ) : Prop :=
  IsAdmittedPeriodAt Cadm (H + blockGamma M L) n

/-- The family is regular at level `H` with support exponent `A` and norm at most `cap`:
`[SharpO4, (5.7)-(5.8)]`, with the locality and the symmetries of `v1.tex` lines 905-913. The norm is
the sum over the labels at one anchor. -/
structure ErrFamily.Reg {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (L : ℕ) (Cadm P H A cap : ℝ) (F : ErrFamily M) : Prop where
  bulk_shape : ∀ X s, F.bulk X s ≠ 0 → BulkShape (levelRad H) X s
  bulk_local : ∀ X s, DependsOnSites X (F.bulk X s)
  bulk_meas : ∀ X s, Measurable (F.bulk X s)
  bulk_spin : ∀ X s (u v : M.G) q, F.bulk X s (fun x => u * q x * v) = F.bulk X s q
  bulk_square : ∀ X s (g : Fin 8) q,
    F.bulk (X.image (squareSym g)) s q = F.bulk X s (fun x => q (squareSym g x))
  bulk_bound : ∃ N : Finset LatticeSite × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ X s, C8Bound M T latNorm (terminalCutoff P H) {q | SmallOn M (4 * terminalCutoff P H) X q}
      (F.bulk X s) (N (X, s))) ∧
    ∀ S : Finset (Finset LatticeSite × ℕ), ∑ l ∈ S, Real.exp (A * l.2) * N l ≤ cap
  wind_shape : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o X s, F.wind n o X s ≠ 0 →
    WindShape (levelRad H) n o X s
  wind_local : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o X s, DependsOnSites X (F.wind n o X s)
  wind_meas : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o X s, Measurable (F.wind n o X s)
  wind_bound : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o : TorusSite n,
    ∃ N : Finset (TorusSite n) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ X s, C8Bound M T (fun x => (torusSiteDist n o x : ℝ)) (terminalCutoff P H)
      {V | SmallOnTorus M n (4 * terminalCutoff P H) X V} (F.wind n o X s) (N (X, s))) ∧
    ∀ S : Finset (Finset (TorusSite n) × ℕ), ∑ l ∈ S, Real.exp (A * l.2) * N l ≤ cap

/-- Every bulk support is invariant under the square group. With `Reg.bulk_square` each bulk error is
then invariant itself. -/
def ErrFamily.SquareShape {M : PCMGroupRep} (F : ErrFamily M) : Prop :=
  ∀ X s, F.bulk X s ≠ 0 → ∀ g : Fin 8, X.image (squareSym g) = X

/-- Every bulk error vanishes at the identity, and so does its second derivative along every affine
tangent field `x ↦ x₁ A₁ + x₂ A₂` (`[SharpO4, p. 40]`). -/
def ErrFamily.Normalized {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (F : ErrFamily M) : Prop :=
  ∀ X s, F.bulk X s (fun _ => 1) = 0 ∧ ∀ A₁ A₂ : Fin M.dim → ℝ,
    iteratedDeriv 2 (fun θ : ℝ => F.bulk X s
      (fun x => expG M T (fun a => θ * ((x.1 : ℝ) * A₁ a + (x.2 : ℝ) * A₂ a)))) 0 = 0

/-! ### 8. The mandatory cover -/

/-- Labels of the cover: a support, a nonempty inventory of bad bonds and a load. Bulk labels are
anchored at the origin, which belongs to the support. -/
structure CovFamily (M : PCMGroupRep) where
  bulk : Finset LatticeSite → Finset LatticeBond → ℕ → (LatticeSite → M.G) → ℝ
  wind : ∀ n : ℕ, Finset (TorusSite n) → Finset (TorusBond n) → ℕ → TorusConfig M n → ℝ

/-- No labels. The cover is then `1` if there is no bad bond and `0` otherwise. -/
def CovFamily.zero (M : PCMGroupRep) : CovFamily M := ⟨fun _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩

/-- Total weight on the torus of side `n` of the labels with support `S` and inventory `D`. -/
noncomputable def CovFamily.torusWeight {M : PCMGroupRep} (F : CovFamily M) (R n : ℕ) [NeZero n]
    (V : TorusConfig M n) (S : Finset (TorusSite n)) (D : Finset (TorusBond n)) : ℝ :=
  (∑ o : TorusSite n, ∑' l : (Finset LatticeSite × Finset LatticeBond) × ℕ,
    if IsShort n R l.2 ∧ l.1.1.image (fun x => o + projTorus n x) = S ∧
        l.1.2.image (fun e => (o + projTorus n e.1, e.2)) = D then
      F.bulk l.1.1 l.1.2 l.2 (anchoredCfg V o) else 0) +
  ∑' s : ℕ, F.wind n S D s V

/-- The mandatory cover sum: families of labels with nonempty disjoint supports, whose nonempty
inventories partition `Bad` (`v1.tex` lines 909-913, `[SharpO4, (5.9)]`). -/
noncomputable def mandatorySum {Site Bond : Type*} [Fintype Site] [DecidableEq Site]
    [Fintype Bond] [DecidableEq Bond]
    (k : Finset Site → Finset Bond → ℝ) (Bad : Finset Bond) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Finset Site × Finset Bond))).filter
    (fun Γ : Finset (Finset Site × Finset Bond) =>
      (∀ γ ∈ Γ, γ.1.Nonempty ∧ γ.2.Nonempty) ∧
      (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.fst ∧
      (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.snd ∧ Γ.biUnion Prod.snd = Bad),
    ∏ γ ∈ Γ, k γ.1 γ.2

/-- Image of a bond of `ℤ²` under a symmetry of the square. -/
def squareBond (g : Fin 8) (e : LatticeBond) : LatticeBond :=
  let u := squareSym g e.1
  let v := squareSym g (latBondTip e)
  (if u.1 ≤ v.1 ∧ u.2 ≤ v.2 then u else v, decide (u.1 = v.1))

/-- The family is regular at level `H` with support exponent `A` and site-hit norm at most `cap`
(`[SharpO4, (5.9)]`). In the bulk a site is hit by the `|S|` translates of a label. -/
structure CovFamily.Reg {M : PCMGroupRep} (L : ℕ) (Cadm H A cap : ℝ) (F : CovFamily M) : Prop where
  bulk_shape : ∀ S D s, F.bulk S D s ≠ 0 → 1 ≤ s ∧ ((0, 0) : LatticeSite) ∈ S ∧ D.Nonempty ∧
    (∀ e ∈ D, e.1 ∈ S ∧ latBondTip e ∈ S) ∧
    LatRecord (levelRad H) S s
  bulk_local : ∀ S D s, DependsOnSites S (F.bulk S D s)
  bulk_meas : ∀ S D s, Measurable (F.bulk S D s)
  bulk_spin : ∀ S D s (u v : M.G) q, F.bulk S D s (fun x => u * q x * v) = F.bulk S D s q
  bulk_square : ∀ S D s (g : Fin 8) q,
    F.bulk (S.image (squareSym g)) (D.image (squareBond g)) s q =
      F.bulk S D s (fun x => q (squareSym g x))
  bulk_bound : ∃ N : (Finset LatticeSite × Finset LatticeBond) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ S D s q, |F.bulk S D s q| ≤ N ((S, D), s)) ∧
    ∀ Λ : Finset ((Finset LatticeSite × Finset LatticeBond) × ℕ),
      ∑ l ∈ Λ, (l.1.1.card : ℝ) * Real.exp (A * l.2) * N l ≤ cap
  wind_shape : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ S D s, F.wind n S D s ≠ 0 →
    1 ≤ s ∧ ¬IsShort n (levelRad H) s ∧ S.Nonempty ∧ D.Nonempty ∧
    (∀ e ∈ D, bondEnd1 e ∈ S ∧ bondEnd2 e ∈ S) ∧
    TorusRecord n (levelRad H) S s
  wind_local : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ S D s, DependsOnSites S (F.wind n S D s)
  wind_meas : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ S D s, Measurable (F.wind n S D s)
  wind_bound : ∀ n [NeZero n], LevelPeriod M L Cadm H n →
    ∃ N : (Finset (TorusSite n) × Finset (TorusBond n)) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ S D s V, |F.wind n S D s V| ≤ N ((S, D), s)) ∧
    ∀ (x : TorusSite n) (Λ : Finset ((Finset (TorusSite n) × Finset (TorusBond n)) × ℕ)),
      ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * N l ≤ cap

/-! ### 9. The class -/

/-- The parts of a density that are not fixed by the free history: the regular errors, the cover, and
one number `theta` that multiplies `∑_o S_o`. The number is a small affine coefficient that has been
left inside the regular part. It is extracted at the next step. -/
structure ClassState (M : PCMGroupRep) where
  theta : ℝ
  err : ErrFamily M
  cov : CovFamily M

/-- The state without errors and labels. -/
def ClassState.zero (M : PCMGroupRep) : ClassState M := ⟨0, ErrFamily.zero M, CovFamily.zero M⟩

/-- The regular part `R` of the density `exp(-b E - R) Ξ` (`v1.tex` lines 903-906). -/
noncomputable def ClassState.regularPart {M : PCMGroupRep} (S : ClassState M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {σ : ℝ} (lists : CanonLists M σ)
    (P H b : ℝ) (n : ℕ) [NeZero n] (V : TorusConfig M n) : ℝ :=
  ∑ o : TorusSite n,
    (listsAt T lists b (ballMask M (terminalCutoff P H) (levelRad H) (anchoredCfg V o))
        (anchoredCfg V o) +
      (if GoodOn M (terminalCutoff P H) (latticeBall 1) (anchoredCfg V o) then
        S.theta * compS M T (anchoredCfg V o) else 0) +
      S.err.anchorSum (levelRad H) n (terminalCutoff P H) V o)

/-- The cover factor `Ξ`. -/
noncomputable def ClassState.coverPart {M : PCMGroupRep} (S : ClassState M)
    (P H : ℝ) (n : ℕ) [NeZero n] (V : TorusConfig M n) : ℝ :=
  mandatorySum (S.cov.torusWeight (levelRad H) n V) (badBonds M n (terminalCutoff P H) V)

/-- The caps of the class at level `H` (`v1.tex` lines 908 and 912). -/
noncomputable def errCap (H : ℝ) : ℝ := H ^ (-(2.05 : ℝ))

/-- The cap of the cover at level `H`. -/
noncomputable def covCap (P H : ℝ) : ℝ := Real.exp (-(((Real.log H) ^ P) ^ (1 / 4 : ℝ)))

/-- Support exponent of the class, `[SharpO4, (5.8)]`. -/
def classExponent : ℝ := 64

/-- Membership in the density class at level `H`. -/
structure InClass {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (L : ℕ) (Cadm P H : ℝ) (S : ClassState M) : Prop where
  theta_le : |S.theta| ≤ H ^ (-(2 : ℝ))
  err_reg : S.err.Reg T L Cadm P H classExponent (errCap H)
  err_square : S.err.SquareShape
  err_normalized : S.err.Normalized T
  cov_reg : S.cov.Reg L Cadm H classExponent (covCap P H)

/-- The density `exp(-b E_{h,t} - R) Ξ` of `v1.tex:905`. -/
noncomputable def classWeight {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (d0 : ℝ) {σ : ℝ} (lists : CanonLists M σ)
    (P : ℝ) (h : ℕ) (H b : ℝ) (S : ClassState M) (n : ℕ) [NeZero n] : TorusConfig M n → ℝ :=
  retainedDensityWeight b (kinEnergy fam d0 h n (terminalCutoff P H))
    (S.regularPart T lists P H b n) (S.coverPart P H n)

end PCMMassGap
