-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeReserve30B
public import PCMMassGap.Proofs.SectionThreeRecord30B
import Mathlib

/-!
# Section 3, the gas of one step: the atoms of the integrated step

Concrete definitions for `v1.tex` lines 1013-1130 and `[SharpO4, Sections 5.2-5.4, Appendix C]`.

* `LieChart`, `ClassNorms`, `GasData`: the data of one step.
* `Atom`: seeds, prepared letters and old covering labels, a finite type for each period.
* `GasData.coreVal`, `GasData.atomVal`: the compulsory core factor `[SharpO4, (C.1)]` and the letters.
* `GasData.phi`: the integral of one selection of atoms.
* `GasData.supp`, `GasData.load`, `GasData.maj`, `GasData.gain`: complete supports, loads, envelopes.
* `AnchoredW`, `SeedW`: weights of supports on every torus, with the properties needed to lift them.
* `GasRegime`: the order in which the constants are chosen.

A letter that is a function of the physical fine spins alone keeps its hard mask only if the pattern has an
input seed inside its graph. Otherwise the mask is replaced by a smooth cutoff, or dropped. So a family of
atoms without seeds is a smooth function of the output spins for each value of the Gaussian field.

Nonlocal quadratic forms are cut into pieces by inclusion and exclusion over the set of sites that they
visit (`moeb`). So there are finitely many letters at each period, and no path sums in the definitions.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. The data of one step -/

/-- An exponential chart at the identity with its Haar density, in the form of
`exterior_right_product_haar_chart`. -/
structure LieChart (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) where
  r₀ : ℝ
  W₀ : Set M.G
  psi : M.G → Fin M.dim → ℝ
  c₀ : ℝ
  r₀_pos : 0 < r₀
  W₀_open : IsOpen W₀
  one_mem : (1 : M.G) ∈ W₀
  c₀_pos : 0 < c₀
  psi_meas : Measurable psi
  psi_cont : ContinuousOn psi W₀
  exp_cont : Continuous (expG M T)
  det_pos : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
    0 < (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det
  exp_psi : ∀ u ∈ W₀, psi u ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀ ∧ expG M T (psi u) = u
  psi_exp : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, expG M T y ∈ W₀ ∧ psi (expG M T y) = y
  haar : ∀ {L : ℕ} [NeZero L] (m : ℕ) [NeZero m] (Hole : Finset (TorusSite (m * L)))
    (q0 : {x // x ∈ holeExteriorSites m L Hole} → M.G)
    (F : ({x // x ∈ holeExteriorSites m L Hole} → M.G) → ℝ), Measurable F →
    ∫ U in Set.univ.pi (fun x : {x // x ∈ holeExteriorSites m L Hole} => (fun g => g * q0 x) '' W₀),
        F U ∂(M.productHaar {x // x ∈ holeExteriorSites m L Hole}) =
      c₀ ^ Fintype.card {x // x ∈ holeExteriorSites m L Hole} *
        ∫ y in Set.univ.pi (fun _ : {x // x ∈ holeExteriorSites m L Hole} =>
            Metric.ball (0 : Fin M.dim → ℝ) r₀),
          (∏ x, (dexpBasisMat T (∑ a : Fin M.dim, (y x a : ℂ) • T a) 1).det) *
            F (fun x => expG M T (y x) * q0 x)
          ∂(Measure.pi fun _ : {x // x ∈ holeExteriorSites m L Hole} =>
            (volume : Measure (Fin M.dim → ℝ)))

/-- Norms of the single labels of a state. -/
structure ClassNorms (M : PCMGroupRep) where
  errB : Finset LatticeSite × ℕ → ℝ
  errW : ∀ n : ℕ, TorusSite n → Finset (TorusSite n) × ℕ → ℝ
  covB : (Finset LatticeSite × Finset LatticeBond) × ℕ → ℝ
  covW : ∀ n : ℕ, (Finset (TorusSite n) × Finset (TorusBond n)) × ℕ → ℝ

/-- The numbers bound the labels of a state of the class, their weighted sums are at most the caps, and
they vanish for labels that vanish. -/
structure ClassNorms.For {M : PCMGroupRep} (N : ClassNorms M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (L : ℕ) (Cadm P H : ℝ) (S : ClassState M) : Prop where
  errB_nonneg : ∀ l, 0 ≤ N.errB l
  errB_zero : ∀ X s, S.err.bulk X s = 0 → N.errB (X, s) = 0
  errB_bound : ∀ X s, C8Bound M T latNorm (terminalCutoff P H)
    {q | SmallOn M (4 * terminalCutoff P H) X q} (S.err.bulk X s) (N.errB (X, s))
  errB_sum : ∀ Λ : Finset (Finset LatticeSite × ℕ),
    ∑ l ∈ Λ, Real.exp (classExponent * l.2) * N.errB l ≤ errCap H
  errW_nonneg : ∀ n o l, 0 ≤ N.errW n o l
  errW_zero : ∀ n o X s, S.err.wind n o X s = 0 → N.errW n o (X, s) = 0
  errW_bound : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o X s,
    C8Bound M T (fun x => (torusSiteDist n o x : ℝ)) (terminalCutoff P H)
      {V | SmallOnTorus M n (4 * terminalCutoff P H) X V} (S.err.wind n o X s) (N.errW n o (X, s))
  errW_sum : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ o (Λ : Finset (Finset (TorusSite n) × ℕ)),
    ∑ l ∈ Λ, Real.exp (classExponent * l.2) * N.errW n o l ≤ errCap H
  covB_nonneg : ∀ l, 0 ≤ N.covB l
  covB_zero : ∀ X D s, S.cov.bulk X D s = 0 → N.covB ((X, D), s) = 0
  covB_bound : ∀ X D s q, |S.cov.bulk X D s q| ≤ N.covB ((X, D), s)
  covB_sum : ∀ Λ : Finset ((Finset LatticeSite × Finset LatticeBond) × ℕ),
    ∑ l ∈ Λ, (l.1.1.card : ℝ) * Real.exp (classExponent * l.2) * N.covB l ≤ covCap P H
  covW_nonneg : ∀ n l, 0 ≤ N.covW n l
  covW_zero : ∀ n X D s, S.cov.wind n X D s = 0 → N.covW n ((X, D), s) = 0
  covW_bound : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ X D s V,
    |S.cov.wind n X D s V| ≤ N.covW n ((X, D), s)
  covW_sum : ∀ n [NeZero n], LevelPeriod M L Cadm H n → ∀ (x : TorusSite n)
    (Λ : Finset ((Finset (TorusSite n) × Finset (TorusBond n)) × ℕ)),
    ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (classExponent * l.2) * N.covW n l ≤ covCap P H

/-- The data of one step: the model, the scales, the state, the chart, the norms, the noise threshold `W` and
the exponent `D` of the polynomial losses. -/
structure GasData (M : PCMGroupRep) (σ : ℝ) where
  T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ
  chart : LieChart M T
  W : ℝ
  D : ℕ
  L : ℕ
  neL : NeZero L
  fam : ScalarBlockOperatorFamily smoothL5Profile1D L
  spec : GroupObsSpec M L
  d0 : ℝ
  Cadm : ℝ
  P : ℝ
  H' : ℝ
  h : ℕ
  lists : CanonLists M σ
  b : ℝ
  S : ClassState M
  N : ClassNorms M

attribute [instance] GasData.neL

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- Input level. -/
noncomputable def H : ℝ := 𝒟.H' + blockGamma M 𝒟.L
/-- Radius of the input level. -/
noncomputable def R : ℕ := levelRad 𝒟.H
/-- Radius of the output level. -/
noncomputable def R' : ℕ := levelRad 𝒟.H'
/-- Input cutoff. -/
noncomputable def t : ℝ := terminalCutoff 𝒟.P 𝒟.H
/-- Output cutoff. -/
noncomputable def t' : ℝ := terminalCutoff 𝒟.P 𝒟.H'
/-- The number `p = (log H)^P`. -/
noncomputable def p : ℝ := (Real.log 𝒟.H) ^ 𝒟.P
/-- The step with numerical kernels. -/
noncomputable def model : StepModel M 𝒟.L σ :=
  shortModel 𝒟.T 𝒟.fam 𝒟.spec 𝒟.h 𝒟.lists 𝒟.R
/-- The same step with another cut of the kernels. -/
noncomputable def cutModel (cut : ℝ → Prop) : StepModel M 𝒟.L σ := { 𝒟.model with cut := cut }

/-- A period of the output torus at this level. -/
def Period (m : ℕ) : Prop := LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H' m

end GasData

/-! ### 2. Atoms -/

/-- Lattice supports that fit into the torus of side `n`. -/
abbrev LatSub (n : ℕ) := {X : Finset LatticeSite // X ∈ (latticeBall n).powerset}

/-- Lattice inventories that fit into the torus of side `n`. -/
abbrev LatInv (n : ℕ) :=
  {D : Finset LatticeBond // D ∈ (latticeBall n ×ˢ (Finset.univ : Finset Bool)).powerset}

/-- The atoms of one step on the torus of side `m`:

* `seed`: input bonds, observation blocks, output bonds;
* `vac`: the letters of the smooth part, at the origins `VacIdx`;
* `defect`: the numerical defect of the rows `C + U + N` at a coarse row;
* `inTail`, `outTail`: the part of the kinetic energies beyond the numerical range. The set holds the
  sites that are read. The flag is `true` for the images of the kernel that wind around the torus;
* `theta`: the term `theta S_o`;
* `oldB`, `oldW`: old errors with a bulk or a winding label;
* `lin`, `quad`: the linear and quadratic terms of `[SharpO4, (5.19)]`;
* `det`: the change of the determinant beyond its leading windows;
* `edge`, `noise`, `chart`: opened defaults of input bonds, observations and charts;
* `covB`, `covW`: old covering labels. A bulk label has eight copies of weight `1/8`, whose complete supports
  contain a joining record that is read in the eight positions of the square. -/
inductive Atom (m L : ℕ) : Type
  | seed (s : Seed m L)
  | vac (i : StepModel.VacIdx m L)
  | defect (E : CoarseRow m)
  | inTail (f : FineRow m L) (J : Finset (TorusSite (m * L))) (far : Bool)
  | outTail (E : CoarseRow m) (J : Finset (TorusSite m)) (far : Bool)
  | theta (x : TorusSite (m * L))
  | oldB (x : TorusSite (m * L)) (X : LatSub (m * L)) (s : Fin (m * L))
  | oldW (x : TorusSite (m * L)) (X : Finset (TorusSite (m * L)))
  | lin (x : TorusSite (m * L))
  | quad (J : Finset (TorusSite (m * L)))
  | det (J : Finset (TorusSite (m * L)))
  | edge (e : TorusBond (m * L))
  | noise (Y : TorusSite m)
  | chart (x : TorusSite (m * L))
  | covB (x : TorusSite (m * L)) (X : LatSub (m * L)) (D : LatInv (m * L)) (s : Fin (m * L)) (g : Fin 8)
  | covW (X : Finset (TorusSite (m * L))) (D : Finset (TorusBond (m * L)))

namespace Atom

variable {m L : ℕ}

/-- The atoms as a sum type. -/
def toSum : Atom m L →
    (Seed m L ⊕ StepModel.VacIdx m L ⊕ CoarseRow m ⊕ (FineRow m L × Finset (TorusSite (m * L)) × Bool)) ⊕
    ((CoarseRow m × Finset (TorusSite m) × Bool) ⊕
      TorusSite (m * L) ⊕ (TorusSite (m * L) × LatSub (m * L) × Fin (m * L))) ⊕
    ((TorusSite (m * L) × Finset (TorusSite (m * L))) ⊕ TorusSite (m * L) ⊕
      Finset (TorusSite (m * L)) ⊕ Finset (TorusSite (m * L))) ⊕
    (TorusBond (m * L) ⊕ TorusSite m ⊕ TorusSite (m * L)) ⊕
    ((TorusSite (m * L) × LatSub (m * L) × LatInv (m * L) × Fin (m * L) × Fin 8) ⊕
      (Finset (TorusSite (m * L)) × Finset (TorusBond (m * L))))
  | seed s => .inl (.inl s)
  | vac i => .inl (.inr (.inl i))
  | defect E => .inl (.inr (.inr (.inl E)))
  | inTail f J b => .inl (.inr (.inr (.inr (f, J, b))))
  | outTail E J b => .inr (.inl (.inl (E, J, b)))
  | theta x => .inr (.inl (.inr (.inl x)))
  | oldB x X s => .inr (.inl (.inr (.inr (x, X, s))))
  | oldW x X => .inr (.inr (.inl (.inl (x, X))))
  | lin x => .inr (.inr (.inl (.inr (.inl x))))
  | quad J => .inr (.inr (.inl (.inr (.inr (.inl J)))))
  | det J => .inr (.inr (.inl (.inr (.inr (.inr J)))))
  | edge e => .inr (.inr (.inr (.inl (.inl e))))
  | noise Y => .inr (.inr (.inr (.inl (.inr (.inl Y)))))
  | chart x => .inr (.inr (.inr (.inl (.inr (.inr x)))))
  | covB x X D s g => .inr (.inr (.inr (.inr (.inl (x, X, D, s, g)))))
  | covW X D => .inr (.inr (.inr (.inr (.inr (X, D)))))

lemma toSum_injective : Function.Injective (toSum (m := m) (L := L)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toSum]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable instance [NeZero m] [NeZero L] : Fintype (Atom m L) :=
  Fintype.ofInjective toSum toSum_injective

noncomputable instance : DecidableEq (Atom m L) := Classical.decEq _

/-- Bad output bonds supplied by an atom. -/
def inv : Atom m L → Finset (TorusBond m)
  | seed (.inr (.inr e)) => {e}
  | _ => ∅

/-- Letters of the smooth part. -/
def IsVac : Atom m L → Prop
  | vac _ => True
  | _ => False

/-- Old errors. -/
def IsOld : Atom m L → Prop
  | oldB _ _ _ => True
  | oldW _ _ => True
  | _ => False

/-- Old covering labels. -/
def IsCov : Atom m L → Prop
  | covB _ _ _ _ _ => True
  | covW _ _ => True
  | _ => False

/-- Fine support of an old covering label. -/
noncomputable def covSites [NeZero m] [NeZero L] : Atom m L → Finset (TorusSite (m * L))
  | covB x X _ _ _ => X.1.image fun z => x + projTorus (m * L) z
  | covW X _ => X
  | _ => ∅

/-- Inventory of an old covering label. -/
noncomputable def covInv [NeZero m] [NeZero L] : Atom m L → Finset (TorusBond (m * L))
  | covB x _ D _ _ => D.1.image fun e => (x + projTorus (m * L) e.1, e.2)
  | covW _ D => D
  | _ => ∅

end Atom

/-- The seeds of a family of atoms. -/
noncomputable def patOf {m L : ℕ} [NeZero m] [NeZero L] (Γ : Finset (Atom m L)) : Finset (Seed m L) :=
  Finset.univ.filter fun s => Atom.seed s ∈ Γ

/-- The bad output bonds supplied by a family of atoms. -/
noncomputable def outInv {m L : ℕ} (Γ : Finset (Atom m L)) : Finset (TorusBond m) := Γ.biUnion Atom.inv

/-- The bad input bonds supplied by the covering labels of a family. -/
noncomputable def covBonds {m L : ℕ} [NeZero m] [NeZero L] (Γ : Finset (Atom m L)) :
    Finset (TorusBond (m * L)) := Γ.biUnion Atom.covInv

/-! ### 3. Matrices, inclusion and exclusion -/

/-- Inclusion and exclusion over the subsets of `J`. The sum over all `J` gives back `F univ`. -/
noncomputable def moeb {A : Type*} (F : Finset A → ℝ) (J : Finset A) : ℝ :=
  ∑ I ∈ J.powerset, (-1 : ℝ) ^ (J \ I).card * F I

/-- Restriction of a matrix to the sites of `I`, zero elsewhere. -/
noncomputable def cutMat {A : Type*} (I : Finset A) (B : Matrix A A ℝ) : Matrix A A ℝ :=
  Matrix.of fun x y => if x ∈ I ∧ y ∈ I then B x y else 0

/-- Smooth cutoff of a chord: `1` up to `t / 2` and `0` from `2 t` on. -/
noncomputable def chordCut (t r : ℝ) : ℝ := Real.smoothTransition ((4 - r ^ 2 / t ^ 2) / (15 / 4))

/-- Profile of an input default: `1` up to `t / 4` and `0` from `t / 2` on. -/
noncomputable def edgeProf (t r : ℝ) : ℝ :=
  Real.smoothTransition ((1 / 4 - r ^ 2 / t ^ 2) / (3 / 16))

/-- Profile of an observation default: `1` up to `W t` and `0` from `2 W t` on. -/
noncomputable def obsProf (W t r : ℝ) : ℝ := Real.smoothTransition ((4 - r ^ 2 / (W * t) ^ 2) / 3)

/-- Smooth cutoff of all bonds of a graph on `ℤ²`. -/
noncomputable def latCut (M : PCMGroupRep) (t : ℝ) (X : Finset LatticeSite) (q : LatticeSite → M.G) : ℝ :=
  ∏ e ∈ (X ×ˢ (Finset.univ : Finset Bool)).filter (fun e : LatticeBond => latBondTip e ∈ X),
    chordCut t (latBondChord M q e)

/-- Smooth cutoff of all bonds of a graph on the torus. -/
noncomputable def torCut (M : PCMGroupRep) (n : ℕ) [NeZero n] (t : ℝ) (X : Finset (TorusSite n))
    (q : TorusConfig M n) : ℝ :=
  ∏ e ∈ Finset.univ.filter (fun e : TorusBond n => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X),
    chordCut t (torusBondChord M n q e)

/-- `c` lies between `a` and `b` on the circle `ZMod m`. -/
def btw (m : ℕ) (a c b : ZMod m) : Prop := zmodDist m a c + zmodDist m c b = zmodDist m a b

/-- The two shortest coordinate paths from `a` to `b` on the torus. The set does not depend on a choice, so
it is covariant under the symmetries of the square. -/
noncomputable def boxPath (m : ℕ) [NeZero m] (a b : TorusSite m) : Finset (TorusSite m) :=
  Finset.univ.filter fun c =>
    (btw m a.1 c.1 b.1 ∧ (c.2 = a.2 ∨ c.2 = b.2)) ∨ (btw m a.2 c.2 b.2 ∧ (c.1 = a.1 ∨ c.1 = b.1))

/-- The balls of radius `8 R` around the centers of one record of `X`. They cover `X`, and their union is
connected. -/
noncomputable def joinLat (R : ℕ) (X : Finset LatticeSite) (s : ℕ) : Finset LatticeSite :=
  if h : LatRecord R X s then h.choose.biUnion fun z => (latticeBall (8 * R)).image fun w => z + w else ∅

/-- The same on the torus. -/
noncomputable def joinTor (n R : ℕ) [NeZero n] (X : Finset (TorusSite n)) (s : ℕ) : Finset (TorusSite n) :=
  if h : TorusRecord n R X s then h.choose.biUnion fun z =>
    Finset.univ.filter fun w => torusSiteDist n z w ≤ 8 * R else ∅

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-! ### 4. Geometry of a pattern -/

/-- A set of fine sites comes within `r R` of a seed of `Pt`. Distances are measured from the sets
`seedSites` and `blockSites`, so all conditions move with the turns about block centers. -/
def near (Pt : Finset (Seed m 𝒟.L)) (r : ℝ) (B : Finset (TorusSite (m * 𝒟.L))) : Prop :=
  ∃ s ∈ Pt, SeedWithin m 𝒟.L (r * 𝒟.R) B s

/-- The frozen sites, those within `3 R` of a seed. -/
noncomputable def hole (Pt : Finset (Seed m 𝒟.L)) : Finset (TorusSite (m * 𝒟.L)) :=
  Finset.univ.filter fun x => 𝒟.near m Pt 3 {x}

/-- The input bond `e` is a seed. -/
def inSeed (Pt : Finset (Seed m 𝒟.L)) (e : TorusBond (m * 𝒟.L)) : Prop := (.inl e : Seed m 𝒟.L) ∈ Pt

/-! ### 5. The window covariance of a pattern -/

/-- The precision `K_h + Q* Q`, cut at the range `4 r_*`. -/
noncomputable def prec (x y : TorusSite (m * 𝒟.L)) : ℝ := cutPrec 𝒟.fam 𝒟.h m 𝒟.R x y

/-- Extension by zero of a matrix on the exterior of the holes. -/
noncomputable def extend (Hole : Finset (TorusSite (m * 𝒟.L)))
    (B : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ) :
    Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ :=
  Matrix.of fun x y => if hx : x ∈ holeExteriorSites m 𝒟.L Hole then
    if hy : y ∈ holeExteriorSites m 𝒟.L Hole then B ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0

/-- The symmetrized window covariance `C_s` of a pattern, zero on the frozen sites. For the empty pattern it
is `windowCov`, see `winCov_empty`. -/
noncomputable def winCov (Pt : Finset (Seed m 𝒟.L)) :
    Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ :=
  let Pi0 := principalWindowInvMat
    (fun x y : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)} => 𝒟.prec m x.1 y.1)
    (holeExtWindow m 𝒟.L (𝒟.hole m Pt) (kernelRange 𝒟.R : ℝ))
  𝒟.extend m (𝒟.hole m Pt) ((1 / 2 : ℝ) • (Pi0 + Pi0ᵀ))

/-- Law of the fluctuation of a pattern: centered, covariance `winCov` for each color. -/
noncomputable def law (Pt : Finset (Seed m 𝒟.L)) :
    Measure (EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim)) :=
  multivariateGaussian 0 (Matrix.of fun a a' : TorusSite (m * 𝒟.L) × Fin M.dim =>
    if a.2 = a'.2 then 𝒟.winCov m Pt a.1 a'.1 else 0)

/-! ### 6. Rows, mean and spins of a pattern -/

/-- Fine and observation rows. -/
abbrev Row (m L : ℕ) := FineRow m L ⊕ ObsRow m

/-- Fine sites at which a row sits: one site for a fine row, the whole block for an observation. -/
noncomputable def rowCell {m L : ℕ} [NeZero m] [NeZero L] : Row m L → Finset (TorusSite (m * L))
  | .inl f => {fineTurn m L f.1 f.2.2}
  | .inr o => blockSites m L (coarseTurn m o.1 o.2)

/-- A row is selected if it is farther than `5 R / 2` from every seed. -/
def selRow (Pt : Finset (Seed m 𝒟.L)) (i : Row m 𝒟.L) : Prop :=
  ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * (𝒟.R : ℝ)) (rowCell i) s

/-- Affine rows at angle zero. -/
noncomputable def affRow (V : TorusConfig M m) (i : Row m 𝒟.L) (a : Fin M.dim) : ℝ :=
  match i with
  | .inl f => 𝒟.model.affF m V f a
  | .inr o => 𝒟.model.affO m V o a

/-- Linear parts of the rows. -/
noncomputable def linRow (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (i : Row m 𝒟.L) (a : Fin M.dim) : ℝ :=
  match i with
  | .inl f => 𝒟.model.linF m ξ f a
  | .inr o => StepModel.linO (M := M) (L := 𝒟.L) m ξ o a

/-- The matrix `D` of the linear parts. -/
noncomputable def rowMat (i : Row m 𝒟.L) (x : TorusSite (m * 𝒟.L)) : ℝ :=
  match i with
  | .inl f => StepModel.rowWeight *
      ∑ y : TorusSite (m * 𝒟.L), if fineTurn m 𝒟.L f.1 y = x then 𝒟.model.kerX m f.2 y else 0
  | .inr o => -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x)

/-- `D* w` for a vector `w` on the rows. -/
noncomputable def gradRow (w : Row m 𝒟.L → Fin M.dim → ℝ) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) : ℝ :=
  ∑ i, 𝒟.rowMat m i x * w i a

/-- The angle of a frozen spin relative to its block spin, cut off smoothly at `R t / √2`. -/
noncomputable def frzAngle (u v : M.G) (a : Fin M.dim) : ℝ :=
  if u * v⁻¹ ∈ 𝒟.chart.W₀ then
    StepModel.angleCut (𝒟.R * 𝒟.t / 2) (𝒟.chart.psi (u * v⁻¹)) * 𝒟.chart.psi (u * v⁻¹) a else 0

/-- The angles of the frozen spins, zero on the exterior. -/
noncomputable def holeAngle (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) : ℝ :=
  if x ∈ 𝒟.hole m Pt then 𝒟.frzAngle (u x) (V (blockOfFine m 𝒟.L x)) a else 0

/-- The predicted angles `μ = -C_s D* F` of a pattern, zero on the frozen sites. -/
noncomputable def mean (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) : ℝ :=
  -∑ y, 𝒟.winCov m Pt x y * 𝒟.gradRow m (fun i a => if 𝒟.selRow m Pt i then
    𝒟.affRow m V i a + 𝒟.linRow m (𝒟.holeAngle m Pt V u) i a else 0) y a

/-- The rows at the prediction, `r_s = D μ + F`. -/
noncomputable def statRow (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (i : Row m 𝒟.L) (a : Fin M.dim) : ℝ :=
  if 𝒟.selRow m Pt i then
    𝒟.affRow m V i a + 𝒟.linRow m (𝒟.holeAngle m Pt V u) i a + 𝒟.linRow m (𝒟.mean m Pt V u) i a
  else 0

/-- The Gaussian field of all fine sites and colors. -/
abbrev Field (M : PCMGroupRep) (m L : ℕ) := EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)

/-- All angles: the frozen ones, and `μ + b^{-1/2} Z` on the exterior. -/
noncomputable def ang (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) : ℝ :=
  if x ∈ 𝒟.hole m Pt then 𝒟.holeAngle m Pt V u x a
  else 𝒟.mean m Pt V u x a + Real.sqrt 𝒟.b⁻¹ * Z (x, a)

/-- The fine spins: the frozen ones, and `exp(ξ_x) V_{[x]}` on the exterior. -/
noncomputable def spins (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : Field M m 𝒟.L) : TorusConfig M (m * 𝒟.L) := fun x =>
  if x ∈ 𝒟.hole m Pt then u x else expG M 𝒟.T (𝒟.ang m Pt V u Z x) * V (blockOfFine m 𝒟.L x)

/-- Cutoff of the angles of all sites of `B`: `1` if they are at most `R t`, and `0` from `√2 R t` on. -/
noncomputable def cutOn (B : Finset (TorusSite (m * 𝒟.L)))
    (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) : ℝ :=
  ∏ x ∈ B, StepModel.angleCut (𝒟.R * 𝒟.t) (ξ x)

/-- Ball of radius `r` on the fine torus. -/
noncomputable def fball (x : TorusSite (m * 𝒟.L)) (r : ℕ) : Finset (TorusSite (m * 𝒟.L)) :=
  Finset.univ.filter fun y => torusSiteDist (m * 𝒟.L) x y ≤ r

/-- All fine sites within `r` of the block `Y`, the cutoff region of `StepModel.letter`. -/
noncomputable def blockBall (Y : TorusSite m) (r : ℕ) : Finset (TorusSite (m * 𝒟.L)) :=
  Finset.univ.filter fun x => ∃ z, blockOfFine m 𝒟.L z = Y ∧ torusSiteDist (m * 𝒟.L) z x ≤ r

/-! ### 7. Exponents of the letters -/

/-- The vertices of `StepModel.vertex` for general angles `ξ`, predictions `μ` and spins `q`. -/
noncomputable def vertexAt (V : TorusConfig M m) (μ ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ)
    (q : TorusConfig M (m * 𝒟.L)) : StepModel.VacIdx m 𝒟.L → ℝ
  | .inl (.inl f) => 𝒟.b / 2 * (frobNormSq (𝒟.model.resF m V q f) -
      ∑ a, (𝒟.model.linF m ξ f a + 𝒟.model.affF m V f a) ^ 2)
  | .inl (.inr o) => 𝒟.b / 2 * (frobNormSq (𝒟.model.resO m V q o) -
      ∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m ξ o a + 𝒟.model.affO m V o a) ^ 2)
  | .inr (.inl E) => 𝒟.b * frobInner (𝒟.model.coarseStack m V E)
      (∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m q (coarseTurn m E.1 Y)))
  | .inr (.inr (.inl (.inl f))) =>
      𝒟.b / 2 * ∑ a, (𝒟.model.linF m μ f a + 𝒟.model.affF m V f a) ^ 2
  | .inr (.inr (.inl (.inr o))) =>
      𝒟.b / 2 * ∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m μ o a + 𝒟.model.affO m V o a) ^ 2
  | .inr (.inr (.inr (.inl x))) =>
      listsAt 𝒟.T 𝒟.lists 𝒟.b 𝒟.model.listCut (anchoredCfg q x)
  | .inr (.inr (.inr (.inr x))) =>
      -Real.log (dexpBasisMat 𝒟.T (∑ a, (ξ x a : ℂ) • 𝒟.T a) 1).det

/-- The defect of the coarse rows: `b (C + U + N)` minus the smooth vertex of `U`. It vanishes for complete
kernels on the full sector. -/
noncomputable def defectAt (τ : ℝ) (V : TorusConfig M m) (q : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (E : CoarseRow m) : ℝ :=
  𝒟.b * (𝒟.model.rowC m 𝒟.d0 τ V E + 𝒟.model.rowU m τ V q tag E + 𝒟.model.rowN m τ V E) -
    𝒟.b * frobInner (𝒟.model.coarseStack m V E)
      (∑ Y : TorusSite m, (𝒟.model.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒟.model.projError m q (coarseTurn m E.1 Y)))

/-- The part of `(|∑ k₁ A|² - |∑ k₂ A|²) / 2` whose two sites are the sites of `J`. -/
noncomputable def pairPart {n n' : ℕ} [NeZero n] (k₁ k₂ : TorusSite n → ℝ) (site : TorusSite n → TorusSite n')
    (A : TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (J : Finset (TorusSite n')) : ℝ :=
  ∑ y, ∑ z, if ({site y, site z} : Finset (TorusSite n')) = J then
    StepModel.rowWeight ^ 2 / 2 * (k₁ y * k₁ z - k₂ y * k₂ z) * frobInner (A y) (A z) else 0

/-- Cuts of the kernels of a tail: from the numerical range to a quarter of the period, or everything
beyond. Lengths are in fine units. -/
noncomputable def tailModels (far : Bool) : StepModel M 𝒟.L σ × StepModel M 𝒟.L σ :=
  if far then (𝒟.cutModel fun _ => True, 𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L)
  else (𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L, 𝒟.model)

/-- Tail of the input energy at one second-stack row. The mask is dropped if no input seed is near. -/
noncomputable def inTailAt (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L)) (f : FineRow m 𝒟.L)
    (J : Finset (TorusSite (m * 𝒟.L))) (far : Bool) : ℝ :=
  if 2 ≤ (f.2.1 : ℕ) ∧ ((∃ e, 𝒟.inSeed m Pt e ∧
      SeedWithin m 𝒟.L 𝒟.R {fineTurn m 𝒟.L f.1 f.2.2} (.inl e)) → 𝒟.model.fineMask m 𝒟.t q f) then
    𝒟.b * pairPart ((𝒟.tailModels m far).1.kerX m f.2) ((𝒟.tailModels m far).2.kerX m f.2)
      (fineTurn m 𝒟.L f.1) (fun y => M.ρ (q (fineTurn m 𝒟.L f.1 y))) J
  else 0

/-- Tail of the output energy at one second-stack row, with the mask at the cutoff `τ`. -/
noncomputable def outTailAt (τ : ℝ) (V : TorusConfig M m) (E : CoarseRow m) (J : Finset (TorusSite m))
    (far : Bool) : ℝ :=
  if 2 ≤ (E.2.1 : ℕ) ∧ 𝒟.model.coarseMask m τ V E then
    𝒟.b * pairPart ((𝒟.tailModels m far).1.kerX' m E.2) ((𝒟.tailModels m far).2.kerX' m E.2)
      (coarseTurn m E.1) (fun y => M.ρ (V (coarseTurn m E.1 y))) J
  else 0

/-- Mask of a lattice graph at the anchor `x`: hard if the graph contains an input seed, smooth if not. -/
noncomputable def latGate (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L))
    (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) : ℝ :=
  if ∃ e : LatticeBond, e.1 ∈ X ∧ latBondTip e ∈ X ∧ 𝒟.inSeed m Pt (x + projTorus (m * 𝒟.L) e.1, e.2) then
    if GoodOn M 𝒟.t X (anchoredCfg q x) then 1 else 0
  else latCut M 𝒟.t X (anchoredCfg q x)

/-- Mask of a graph on the torus, by the same rule. -/
noncomputable def torGate (Pt : Finset (Seed m 𝒟.L)) (q : TorusConfig M (m * 𝒟.L))
    (X : Finset (TorusSite (m * 𝒟.L))) : ℝ :=
  if ∃ e : TorusBond (m * 𝒟.L), bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X ∧ 𝒟.inSeed m Pt e then
    if GoodOnTorus M (m * 𝒟.L) 𝒟.t X q then 1 else 0
  else torCut M (m * 𝒟.L) 𝒟.t X q

/-- Indicator matrix of the exterior sites. -/
noncomputable def extId (Pt : Finset (Seed m 𝒟.L)) :
    Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ :=
  Matrix.diagonal fun x => if x ∈ 𝒟.hole m Pt then 0 else 1

/-- The exterior quadratic `A = D* D` of the selected rows. -/
noncomputable def quadMat (Pt : Finset (Seed m 𝒟.L)) :
    Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ :=
  Matrix.of fun x y => if x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt then 0
    else ∑ i, if 𝒟.selRow m Pt i then 𝒟.rowMat m i x * 𝒟.rowMat m i y else 0

/-- `((1 + E)⁻¹ - 1) A` with `E = A C_s - 1`, all restricted to the sites of `I`. On all sites this is
`C_s⁻¹ - A` on the exterior. -/
noncomputable def ratioMat (Pt : Finset (Seed m 𝒟.L)) (I : Finset (TorusSite (m * 𝒟.L))) :
    Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ :=
  ((1 + cutMat I (𝒟.quadMat m Pt * 𝒟.winCov m Pt - 𝒟.extId m Pt))⁻¹ - 1) * cutMat I (𝒟.quadMat m Pt)

/-- The quadratic letter: the part of `Z · (C_s⁻¹ - A) Z / 2` that visits exactly the sites of `J`. -/
noncomputable def quadAt (Pt : Finset (Seed m 𝒟.L)) (Z : Field M m 𝒟.L)
    (J : Finset (TorusSite (m * 𝒟.L))) : ℝ :=
  1 / 2 * ∑ x, ∑ y, moeb (fun I => 𝒟.ratioMat m Pt I x y) J * ∑ a, Z (x, a) * Z (y, a)

/-- Window inverse of `C_s + u` with windows of radius `R`, zero on the frozen sites. -/
noncomputable def resWin (Pt : Finset (Seed m 𝒟.L)) (u : ℝ) :
    Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ :=
  𝒟.extend m (𝒟.hole m Pt) (principalWindowInvMat
    (Matrix.of fun x y : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)} =>
      𝒟.winCov m Pt x.1 y.1 + if x = y then u else 0)
    (holeExtWindow m 𝒟.L (𝒟.hole m Pt) (𝒟.R : ℝ)))

/-- Leading term of `log det C_s` at a site. -/
noncomputable def detLead (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) : ℝ :=
  if x ∈ 𝒟.hole m Pt then 0
  else ∫ u in Set.Ioi (0 : ℝ), ((1 + u)⁻¹ - 𝒟.resWin m Pt u x x)

/-- The rest of `log det C_s`, restricted to the sites of `I`:
`-∫ Tr Π_u ((1 + E_u)⁻¹ - 1) du` with `E_u = (C_s + u) Π_u - 1`. -/
noncomputable def detRest (Pt : Finset (Seed m 𝒟.L)) (I : Finset (TorusSite (m * 𝒟.L))) : ℝ :=
  -∫ u in Set.Ioi (0 : ℝ), (cutMat I (𝒟.resWin m Pt u) *
    ((1 + cutMat I ((𝒟.winCov m Pt + u • 𝒟.extId m Pt) * 𝒟.resWin m Pt u - 𝒟.extId m Pt))⁻¹ - 1)).trace

/-- The determinant letter: change against the empty pattern of the part that visits exactly `J`. -/
noncomputable def detAt (Pt : Finset (Seed m 𝒟.L)) (J : Finset (TorusSite (m * 𝒟.L))) : ℝ :=
  (M.dim : ℝ) / 2 * (moeb (𝒟.detRest m Pt) J - moeb (𝒟.detRest m ∅) J)

/-- The observation default for a free block: a smooth function of the block mean, equal to the default if
the mean is well inside the tube. -/
noncomputable def freeNoise (V : TorusConfig M m) (q : TorusConfig M (m * 𝒟.L)) (Y : TorusSite m) : ℝ :=
  if inObsTube M 𝒟.spec (readTorusBlock m 𝒟.L Y q) then
    Real.smoothTransition ((9 / 16 - frobNormSq (𝒟.model.projError m q Y) / 𝒟.spec.δ ^ 2) / (5 / 16)) *
      obsProf 𝒟.W 𝒟.t (M.chordDist (V Y) (𝒟.spec.proj (𝒟.model.blockMean m q Y)))
  else 0

/-! ### 8. Core and letters -/

/-- Which atoms may accompany a pattern. A row, square, list, default or chart letter is free if it is not
owned by the pattern (`[SharpO4, Appendix C.1]`). All other letters are always free. -/
def Free (Pt : Finset (Seed m 𝒟.L)) : Atom m 𝒟.L → Prop
  | .vac (.inl i) => ¬𝒟.near m Pt 5 (rowCell i)
  | .vac (.inr (.inl E)) => ¬𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2))
  | .vac (.inr (.inr (.inl i))) => ¬𝒟.near m Pt 8 (rowCell i)
  | .vac (.inr (.inr (.inr (.inl x)))) => ¬𝒟.near m Pt 14 {x}
  | .vac (.inr (.inr (.inr (.inr x)))) => x ∉ 𝒟.hole m Pt
  | .defect E => ¬𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2))
  | .edge e => ¬𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e))
  | .noise Y => ¬𝒟.near m Pt 14 (blockSites m 𝒟.L Y)
  | .chart x => x ∉ 𝒟.hole m Pt
  | _ => True

/-- Admissible families: the letters are free, the covering labels have nonempty disjoint supports and
inventories, and their inventories consist of input seeds. -/
def Adm (Γ : Finset (Atom m 𝒟.L)) : Prop :=
  (∀ α ∈ Γ, 𝒟.Free m (patOf Γ) α) ∧
  (∀ α ∈ Γ, α.IsCov → α.covSites.Nonempty ∧ α.covInv.Nonempty) ∧
  (∀ α ∈ Γ, ∀ β ∈ Γ, α.IsCov → β.IsCov → α ≠ β →
    Disjoint α.covSites β.covSites ∧ Disjoint α.covInv β.covInv) ∧
  ∀ e ∈ covBonds Γ, 𝒟.inSeed m (patOf Γ) e

/-- Cutoff of the exterior angles of the sites of `B`. The alignment profile of `[SharpO4, Appendix C.2]`. -/
noncomputable def attach (Pt : Finset (Seed m 𝒟.L)) (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ)
    (B : Finset (TorusSite (m * 𝒟.L))) : ℝ := 𝒟.cutOn m (B \ 𝒟.hole m Pt) ξ

/-- The value of an atom at the frozen spins `u`, the tags and the Gaussian field `Z`, for output spins `V`
and output cutoff `τ`. Seeds have the value `1`, their factors belong to `coreVal`. -/
noncomputable def atomVal (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : Field M m 𝒟.L) :
    Atom m 𝒟.L → ℝ :=
  let ξ := 𝒟.ang m Pt V u Z
  let q := 𝒟.spins m Pt V u Z
  let att := 𝒟.attach m Pt ξ
  fun
  | .seed _ => 1
  | .vac i => Real.exp (-(𝒟.cutOn m (𝒟.blockBall m (StepModel.vacAnchor m i) (2 * 𝒟.R)) ξ *
      𝒟.vertexAt m V (𝒟.mean m Pt V u) ξ q i)) - 1
  | .defect E => Real.exp (-(𝒟.cutOn m
      (𝒟.blockBall m (coarseTurn m E.1 E.2.2) (2 * 𝒟.R)) ξ *
        𝒟.defectAt m τ V q tag E)) - 1
  | .inTail f J far => att (J ∪ 𝒟.fball m (fineTurn m 𝒟.L f.1 f.2.2) 𝒟.R) *
      (Real.exp (-𝒟.inTailAt m Pt q f J far) - 1)
  | .outTail E J far => Real.exp (𝒟.outTailAt m τ V E J far) - 1
  | .theta x => att (𝒟.fball m x 1) *
      (Real.exp (-(𝒟.latGate m Pt q x (latticeBall 1) *
        (𝒟.S.theta * compS M 𝒟.T (anchoredCfg q x)))) - 1)
  | .oldB x X s => att (X.1.image fun z => x + projTorus (m * 𝒟.L) z) *
      (Real.exp (-(if IsShort (m * 𝒟.L) 𝒟.R s then
        𝒟.latGate m Pt q x X.1 * 𝒟.S.err.bulk X.1 s (anchoredCfg q x) else 0)) - 1)
  | .oldW x X => att X *
      (Real.exp (-(𝒟.torGate m Pt q X * ∑' s : ℕ, 𝒟.S.err.wind (m * 𝒟.L) x X s q)) - 1)
  | .lin x => Real.exp (-(Real.sqrt 𝒟.b * ∑ a, Z (x, a) *
      if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt V u) x a)) - 1
  | .quad J => Real.exp (𝒟.quadAt m Pt Z J) - 1
  | .det J => Real.exp (𝒟.detAt m Pt J) - 1
  | .edge e => edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e) - 1
  | .noise Y => 𝒟.freeNoise m V q Y - 1
  | .chart x => StepModel.angleCut (𝒟.chart.r₀ / 2) (ξ x) - 1
  | .covB x X D s _ => att (X.1.image fun z => x + projTorus (m * 𝒟.L) z) *
      if IsShort (m * 𝒟.L) 𝒟.R s then 𝒟.S.cov.bulk X.1 D.1 s (anchoredCfg q x) / 8 else 0
  | .covW X D => att X * ∑' s : ℕ, 𝒟.S.cov.wind (m * 𝒟.L) X D s q

/-- The compulsory core factor `[SharpO4, (C.1)]` of all seeds of a pattern: primary profiles, defaults within
`14 R`, inventory tests, alignment profiles, the normalization of the frozen sites, the leading change of
the determinant, the rows within `5 R` minus the affine squares, the stationary squares within `8 R`, and
the list terms within `14 R` with their masks. A list mask reads a ball of radius at most `8 R`, so the alignment
profiles go out to `24 R`: every exterior spin that a hard factor reads carries one. -/
noncomputable def coreVal (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Z : Field M m 𝒟.L) : ℝ :=
  let ξ := 𝒟.ang m Pt V u Z
  let q := 𝒟.spins m Pt V u Z
  let chord := fun e => torusBondChord M (m * 𝒟.L) q e
  let gap := fun Y => M.chordDist (V Y) (𝒟.model.obsCenter m q tag Y)
  (∏ e : TorusBond (m * 𝒟.L), if 𝒟.inSeed m Pt e then
      (1 - edgeProf 𝒟.t (chord e)) * (if e ∈ cb ↔ 𝒟.t < chord e then 1 else 0)
    else if 𝒟.near m Pt 14 (seedSites m 𝒟.L (.inl e)) then edgeProf 𝒟.t (chord e) else 1) *
  (∏ Y : TorusSite m, if (.inr (.inl Y) : Seed m 𝒟.L) ∈ Pt then 1 - obsProf 𝒟.W 𝒟.t (gap Y)
    else if 𝒟.near m Pt 14 (blockSites m 𝒟.L Y) then obsProf 𝒟.W 𝒟.t (gap Y) else 1) *
  𝒟.attach m Pt ξ (Finset.univ.filter fun x => 𝒟.near m Pt 24 {x}) *
  ((𝒟.chart.c₀ * (2 * Real.pi / 𝒟.b) ^ ((M.dim : ℝ) / 2)) ^ (𝒟.hole m Pt).card)⁻¹ *
  Real.exp ((M.dim : ℝ) / 2 * ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x)) *
  Real.exp (-(𝒟.b * (𝒟.model.assignedRows m 𝒟.d0 𝒟.t τ 𝒟.R V q tag Pt -
        𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt) +
      𝒟.b / 2 * (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then
        ∑ a, 𝒟.statRow m Pt V u i a ^ 2 else 0) +
      ∑ x : TorusSite (m * 𝒟.L), if 𝒟.near m Pt 14 {x} then
        listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg q x)) (anchoredCfg q x) else 0))

/-- The integral of one family of atoms over the frozen spins, the tags and the Gaussian field. -/
noncomputable def phi (τ : ℝ) (Γ : Finset (Atom m 𝒟.L)) (V : TorusConfig M m) : ℝ :=
  if 𝒟.Adm m Γ then
    ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, (∏ Y, 𝒟.spec.b_wt (tag Y)) *
      ∫ ω, 𝒟.coreVal m τ (patOf Γ) (covBonds Γ) V ω.1 tag ω.2 *
        ∏ α ∈ Γ, 𝒟.atomVal m τ (patOf Γ) V ω.1 tag ω.2 α
      ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m (patOf Γ)))
  else 0

/-! ### 9. Supports, loads, envelopes -/

/-- Coarse sites read by an atom, before thickening. Long letters are joined to their anchor by coordinate
paths, covering labels are joined by their record. -/
noncomputable def raw : Atom m 𝒟.L → Finset (TorusSite m)
  | .seed s => (seedSites m 𝒟.L s).image (blockOfFine m 𝒟.L)
  | .vac i => {StepModel.vacAnchor m i}
  | .defect E => {coarseTurn m E.1 E.2.2}
  | .inTail f J _ => insert (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2))
      (J.biUnion fun y => boxPath m (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2)) (blockOfFine m 𝒟.L y))
  | .outTail E J _ => insert (coarseTurn m E.1 E.2.2) (J.biUnion (boxPath m (coarseTurn m E.1 E.2.2)))
  | .theta x => {blockOfFine m 𝒟.L x}
  | .oldB x X _ => X.1.image fun z => blockOfFine m 𝒟.L (x + projTorus (m * 𝒟.L) z)
  | .oldW _ X => X.image (blockOfFine m 𝒟.L)
  | .lin x => {blockOfFine m 𝒟.L x}
  | .quad J => J.image (blockOfFine m 𝒟.L)
  | .det J => J.image (blockOfFine m 𝒟.L)
  | .edge e => (seedSites m 𝒟.L (.inl e)).image (blockOfFine m 𝒟.L)
  | .noise Y => {Y}
  | .chart x => {blockOfFine m 𝒟.L x}
  | .covB x X _ s g => (X.1 ∪ (joinLat 𝒟.R (X.1.image (squareSym g)) s).image (squareSym (squareSymInv g))).image
      fun z => blockOfFine m 𝒟.L (x + projTorus (m * 𝒟.L) z)
  | .covW X D => (X ∪ joinTor (m * 𝒟.L) 𝒟.R X (sInf {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0})).image
      (blockOfFine m 𝒟.L)

/-- Complete support of an atom: all coarse sites within `R'` of a site that it reads. For a letter of the
smooth part this is `StepModel.letterSupp`. -/
noncomputable def supp (α : Atom m 𝒟.L) : Finset (TorusSite m) :=
  Finset.univ.filter fun Y => ∃ y ∈ 𝒟.raw m α, torusSiteDist m y Y ≤ 𝒟.R'

/-- Complete support of a family. -/
noncomputable def hull (Γ : Finset (Atom m 𝒟.L)) : Finset (TorusSite m) := Γ.biUnion (𝒟.supp m)

/-- Load of a star of coordinate paths from `x` to the sites of `J`. -/
noncomputable def starLoad (x : TorusSite m) (J : Finset (TorusSite m)) : ℕ :=
  1 + ∑ y ∈ J, (2 * (torusSiteDist m x y / 𝒟.R') + 4)

/-- Projected load of an old label, `[SharpO4, (5.4)]`. -/
def projLoad (s : ℕ) : ℕ := 32 * (s / 𝒟.L) + 32

/-- Load of an atom that has the shape of its class. A tail that winds around the torus gets the smallest
extra load that is never short. It cannot get more: in coarse units its size is `exp(-c m)` with `c`
independent of `L`. -/
noncomputable def baseLoad : Atom m 𝒟.L → ℕ
  | .inTail f J far => 𝒟.starLoad m (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2))
      (J.image (blockOfFine m 𝒟.L)) + if far then m / 𝒟.R' + 1 else 0
  | .outTail E J far => 𝒟.starLoad m (coarseTurn m E.1 E.2.2) J + if far then m / 𝒟.R' + 1 else 0
  | .oldB _ _ s => 𝒟.projLoad s
  | .oldW x X => 𝒟.projLoad (sInf {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0})
  | .quad J => max 1 J.card
  | .det J => max 1 J.card
  | .covB _ _ _ s _ => 𝒟.projLoad s
  | .covW X D => 𝒟.projLoad (sInf {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0})
  | _ => 1

/-- Load of an atom. It is raised if the support is too large for the class, so that the bound on the number
of sites holds for every atom. This does not happen for atoms with a nonzero value. -/
noncomputable def load (α : Atom m 𝒟.L) : ℕ :=
  if (𝒟.supp m α).card ≤ (16 * 𝒟.R' + 1) ^ 2 * 𝒟.baseLoad m α then 𝒟.baseLoad m α
  else (𝒟.supp m α).card + 𝒟.baseLoad m α

/-- Total load of a family. -/
noncomputable def loadOf (Γ : Finset (Atom m 𝒟.L)) : ℕ := ∑ α ∈ Γ, 𝒟.load m α

/-- A set of fine sites joined by steps of length at most `2 R`. -/
def hopConn (J : Finset (TorusSite (m * 𝒟.L))) : Prop :=
  J.Nonempty ∧ ∀ x ∈ J, ∀ y ∈ J, Relation.ReflTransGen
    (fun a b => a ∈ J ∧ b ∈ J ∧ torusSiteDist (m * 𝒟.L) a b ≤ 2 * 𝒟.R) x y

/-- The size `exp(-R^{3/4})` of an exceptional letter of load one. It is far larger than the true size
`exp(-c R)`, and smaller than every power of `H`. -/
noncomputable def tiny (s : ℕ) : ℝ := Real.exp (-((s : ℝ) * (𝒟.R : ℝ) ^ (3 / 4 : ℝ)))

/-- Envelope of an atom, `[SharpO4, Section 5.3 and Appendix D.1]`. -/
noncomputable def maj : Atom m 𝒟.L → ℝ
  | .seed _ => Real.exp (-(2 * 𝒟.p))
  | .vac _ => 𝒟.H ^ (-(2 / 5 : ℝ))
  | .defect _ => 𝒟.tiny 1
  | .inTail f J far => 𝒟.tiny (𝒟.baseLoad m (.inTail f J far))
  | .outTail E J far => 𝒟.tiny (𝒟.baseLoad m (.outTail E J far))
  | .theta _ => 𝒟.H ^ (-(5 / 2 : ℝ))
  | .oldB _ X s => (𝒟.R : ℝ) ^ 𝒟.D * (1 + (s : ℕ) : ℝ) ^ 𝒟.D * 𝒟.N.errB (X.1, s)
  | .oldW x X => (𝒟.R : ℝ) ^ 𝒟.D *
      ∑' s : ℕ, (1 + s : ℝ) ^ 𝒟.D * 𝒟.N.errW (m * 𝒟.L) x (X, s)
  | .lin _ => 𝒟.tiny 1
  | .quad J => if 𝒟.hopConn m J then 𝒟.tiny J.card else 0
  | .det J => if 𝒟.hopConn m J then 𝒟.tiny J.card else 0
  | .edge _ => Real.exp (-(2 * 𝒟.p))
  | .noise _ => Real.exp (-(2 * 𝒟.p))
  | .chart _ => Real.exp (-(2 * 𝒟.p))
  | .covB _ X D s _ => 𝒟.N.covB ((X.1, D.1), s)
  | .covW X D => ∑' s : ℕ, 𝒟.N.covW (m * 𝒟.L) ((X, D), s)

/-- What an atom can spare. The product of the envelopes of a family is the product of `gain * maj`, which is
summable, divided by the product of the gains. A family that is neither smooth nor a single old error has
gain at least `H^{21/10}`. -/
noncomputable def gain : Atom m 𝒟.L → ℝ
  | .seed _ => Real.exp 𝒟.p
  | .vac _ => 𝒟.H ^ (1 / 5 : ℝ)
  | .theta _ => 𝒟.H ^ (11 / 5 : ℝ)
  | .oldB _ _ _ => 𝒟.H ^ (19 / 10 : ℝ)
  | .oldW _ _ => 𝒟.H ^ (19 / 10 : ℝ)
  | .covB _ _ _ _ _ => 1
  | .covW _ _ => 1
  | _ => 𝒟.H ^ (3 : ℝ)

/-- Bound of a family: the product of the envelopes times a polynomial in the total load. -/
noncomputable def famBound (Γ : Finset (Atom m 𝒟.L)) : ℝ :=
  (𝒟.R : ℝ) ^ 𝒟.D * (1 + (𝒟.loadOf m Γ : ℝ)) ^ 𝒟.D * ∏ α ∈ Γ, 𝒟.maj m α

/-- Rate of the Gaussian growth of a letter. For an opened default this is the exponential Chebyshev form of
the failure test `[SharpO4, (5.27)]`. -/
noncomputable def growth : Atom m 𝒟.L → ℝ
  | .lin _ => 𝒟.tiny 1
  | .quad J => 𝒟.tiny (max 1 J.card)
  | .edge _ => ((𝒟.R : ℝ) ^ 4)⁻¹
  | .noise _ => ((𝒟.R : ℝ) ^ 4)⁻¹
  | .chart _ => ((𝒟.R : ℝ) ^ 4)⁻¹
  | _ => 0

/-- Sum of the squares of the Gaussian field over the fine sites above the support of an atom. -/
noncomputable def fieldSq (α : Atom m 𝒟.L) (Z : Field M m 𝒟.L) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => blockOfFine m 𝒟.L x ∈ 𝒟.supp m α), ∑ a, Z (x, a) ^ 2

/-! ### 10. The weights of the polymers -/

/-- Connected families with given complete support and load. -/
noncomputable def famsOf (X : Finset (TorusSite m)) (s : ℕ) : Finset (Finset (Atom m 𝒟.L)) :=
  Finset.univ.filter fun Γ => Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧
    𝒟.hull m Γ = X ∧ 𝒟.loadOf m Γ = s

/-- A family without bad output bonds that is neither smooth nor a single old error. -/
def IsRest (Γ : Finset (Atom m 𝒟.L)) : Prop :=
  outInv Γ = ∅ ∧ (∃ α ∈ Γ, ¬α.IsVac) ∧ ¬∃ α, α.IsOld ∧ Γ = {α}

/-- Coarse anchor of an old error. -/
noncomputable def oldAnchor : Atom m 𝒟.L → TorusSite m
  | .oldB x _ _ => blockOfFine m 𝒟.L x
  | .oldW x _ => blockOfFine m 𝒟.L x
  | _ => 0

end GasData

/-- Weights with an anchor, a support and a load on every torus. -/
abbrev AnchoredW (M : PCMGroupRep) :=
  ∀ (m : ℕ) [NeZero m], TorusSite m → Finset (TorusSite m) → ℕ → TorusConfig M m → ℝ

/-- Weights with a support, an inventory and a load on every torus. -/
abbrev SeedW (M : PCMGroupRep) :=
  ∀ (m : ℕ) [NeZero m], Finset (TorusSite m) → Finset (TorusBond m) → ℕ → TorusConfig M m → ℝ

/-- Total weight of a support. -/
noncomputable def AnchoredW.total {M : PCMGroupRep} (w : AnchoredW M) (m : ℕ) [NeZero m]
    (V : TorusConfig M m) (X : Finset (TorusSite m)) : ℝ := ∑ O, ∑' s : ℕ, w m O X s V

/-- The exact properties that allow to lift anchored weights to a family on `ℤ²`: shape, locality, and for short
labels the symmetries and independence of the period. -/
structure AnchoredW.Exact {M : PCMGroupRep} (L : ℕ) (Cadm H : ℝ) (w : AnchoredW M) : Prop where
  shape : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ O X s V, w m O X s V ≠ 0 →
    1 ≤ s ∧ O ∈ X ∧ TorusConnected m O X ∧ TorusRecord m (levelRad H) X s
  fin : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∃ s₀ : ℕ, ∀ O X s V, s₀ < s → w m O X s V = 0
  loc : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ O X s, DependsOnSites X (w m O X s)
  meas : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ O X s, Measurable (w m O X s)
  spin : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ O X s, IsShort m (levelRad H) s →
    ∀ (u v : M.G) V, w m O X s (fun x => u * V x * v) = w m O X s V
  transl : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ O X s, IsShort m (levelRad H) s →
    ∀ a V, w m (O + a) (X.image fun x => x + a) s V = w m O X s (fun x => V (x + a))
  square : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ X s, IsShort m (levelRad H) s →
    ∀ g V, w m 0 (X.image (coarseTurn m g)) s V = w m 0 X s (fun x => V (coarseTurn m g x))
  period : ∀ (m m' : ℕ) [NeZero m] [NeZero m'], LevelPeriod M L Cadm H m → LevelPeriod M L Cadm H m' →
    ∀ (X : Finset LatticeSite) (s : ℕ), IsShort m (levelRad H) s → IsShort m' (levelRad H) s →
    ((0, 0) : LatticeSite) ∈ X → (∀ x ∈ X, |x.1| + |x.2| ≤ (16 * levelRad H * s : ℕ)) →
    ∀ V V', (∀ x ∈ X, V (projTorus m x) = V' (projTorus m' x)) →
      w m 0 (X.image (projTorus m)) s V = w m' 0 (X.image (projTorus m')) s V'

/-- Norm of anchored weights, in the form of `ErrFamily.Reg.wind_bound` for all labels. -/
def AnchoredW.Bound {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (L : ℕ) (Cadm P H A cap : ℝ) (w : AnchoredW M) : Prop :=
  ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ O : TorusSite m,
    ∃ N : Finset (TorusSite m) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ X s, C8Bound M T (fun x => (torusSiteDist m O x : ℝ)) (terminalCutoff P H)
      {V | SmallOnTorus M m (4 * terminalCutoff P H) X V} (w m O X s) (N (X, s))) ∧
    ∀ Λ : Finset (Finset (TorusSite m) × ℕ), ∑ l ∈ Λ, Real.exp (A * l.2) * N l ≤ cap

/-- The exact properties that allow to lift weights with an inventory. -/
structure SeedW.Exact {M : PCMGroupRep} (L : ℕ) (Cadm H : ℝ) (w : SeedW M) : Prop where
  shape : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ X D s V, w m X D s V ≠ 0 →
    1 ≤ s ∧ X.Nonempty ∧ D.Nonempty ∧ (∀ e ∈ D, bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) ∧
      TorusRecord m (levelRad H) X s
  fin : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∃ s₀ : ℕ, ∀ X D s V, s₀ < s → w m X D s V = 0
  loc : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ X D s, DependsOnSites X (w m X D s)
  meas : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ X D s, Measurable (w m X D s)
  spin : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ X D s, IsShort m (levelRad H) s →
    ∀ (u v : M.G) V, w m X D s (fun x => u * V x * v) = w m X D s V
  transl : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ X D s, IsShort m (levelRad H) s →
    ∀ a V, w m (X.image fun x => x + a) (D.image fun e => (e.1 + a, e.2)) s V =
      w m X D s (fun x => V (x + a))
  period : ∀ (m m' : ℕ) [NeZero m] [NeZero m'], LevelPeriod M L Cadm H m → LevelPeriod M L Cadm H m' →
    ∀ (X : Finset LatticeSite) (D : Finset LatticeBond) (s : ℕ),
    IsShort m (levelRad H) s → IsShort m' (levelRad H) s →
    ((0, 0) : LatticeSite) ∈ X → (∀ x ∈ X, |x.1| + |x.2| ≤ (16 * levelRad H * s : ℕ)) →
    (∀ e ∈ D, e.1 ∈ X ∧ latBondTip e ∈ X) →
    ∀ V V', (∀ x ∈ X, V (projTorus m x) = V' (projTorus m' x)) →
      w m (X.image (projTorus m)) (D.image fun e => (projTorus m e.1, e.2)) s V =
        w m' (X.image (projTorus m')) (D.image fun e => (projTorus m' e.1, e.2)) s V'
  square : ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m →
    ∀ (X : Finset LatticeSite) (D : Finset LatticeBond) (s : ℕ), IsShort m (levelRad H) s →
    ((0, 0) : LatticeSite) ∈ X → (∀ x ∈ X, |x.1| + |x.2| ≤ (16 * levelRad H * s : ℕ)) →
    (∀ e ∈ D, e.1 ∈ X ∧ latBondTip e ∈ X) → ∀ (g : Fin 8) V,
      w m ((X.image (squareSym g)).image (projTorus m))
          ((D.image (squareBond g)).image fun e => (projTorus m e.1, e.2)) s V =
        w m (X.image (projTorus m)) (D.image fun e => (projTorus m e.1, e.2)) s
          (fun x => V (coarseTurn m g x))

/-- Norm of weights with an inventory, in the form of `CovFamily.Reg.wind_bound` for all labels. -/
def SeedW.Bound {M : PCMGroupRep} (L : ℕ) (Cadm H A cap : ℝ) (w : SeedW M) : Prop :=
  ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m →
    ∃ N : (Finset (TorusSite m) × Finset (TorusBond m)) × ℕ → ℝ, (∀ l, 0 ≤ N l) ∧
    (∀ X D s V, |w m X D s V| ≤ N ((X, D), s)) ∧
    ∀ (x : TorusSite m) (Λ : Finset ((Finset (TorusSite m) × Finset (TorusBond m)) × ℕ)),
      ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * N l ≤ cap

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- Single old errors, at the block of the old anchor. They need the sharp bound of `[SharpO4, Lemma 5.5]`, so
the anchor may not be moved. -/
noncomputable def oldW : AnchoredW M := fun m _ O X s V =>
  ∑ α : Atom m 𝒟.L, if α.IsOld ∧ 𝒟.oldAnchor m α = O ∧ {α} ∈ 𝒟.famsOf m X s then
    𝒟.phi m (4 * 𝒟.t') {α} V else 0

/-- All other families without bad output bonds that are not smooth, spread equally over the sites of the
support. -/
noncomputable def restW : AnchoredW M := fun m _ O X s V =>
  if O ∈ X then (∑ Γ ∈ (𝒟.famsOf m X s).filter (𝒟.IsRest m), 𝒟.phi m (4 * 𝒟.t') Γ V) / X.card else 0

/-- Families with bad output bonds. The weight is zero unless the inventory is the set of all bad bonds
inside the support. -/
noncomputable def seedW : SeedW M := fun m _ X D s V =>
  if D.Nonempty ∧ (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) = D then
    ∑ Γ ∈ (𝒟.famsOf m X s).filter (fun Γ => outInv Γ = D), 𝒟.phi m 𝒟.t' Γ V else 0

/-- Activity of the smooth part with the cut precision: `StepModel.vacActivity` for `law ∅`. -/
noncomputable def vacCut (m : ℕ) [NeZero m] (V : TorusConfig M m) (X : Finset (TorusSite m)) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Atom m 𝒟.L))).filter (fun Γ => Γ.Nonempty ∧
      IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.hull m Γ = X ∧ ∀ α ∈ Γ, α.IsVac), 𝒟.phi m (4 * 𝒟.t') Γ V

end GasData

/-! ### 11. The order of the constants -/

/-- `Q` holds for the data of one step in the order of `[SharpO4, (5.43)]`: first the group, the chart and the
O4 constants, then the noise threshold `W` and the exponent `D` of the polynomial losses, then the tube radius
`δ`, then `L`, then the family and the list cap `B`, then `Cadm` and `P`, then `H'`, uniformly in the depth, the lists, the coupling
and the state. -/
def GasRegime (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts)
    (d0 σ : ℝ) (Q : GasData M σ → Prop) : Prop :=
  ∃ (W₀ : ℝ) (D₀ : ℕ), 0 < W₀ ∧ ∀ (W : ℝ) (D : ℕ), W₀ ≤ W → D₀ ≤ D →
  ∀ (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2),
  ∃ L₀ : ℕ, 16 ≤ L₀ ∧
    ∀ (L : ℕ) (hL : 6 ≤ L) (neL : NeZero L), L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → SectionFourRates fam →
    ∀ B : ℝ, ∃ Cadm₀ P₀ : ℝ, ∀ Cadm P : ℝ, Cadm₀ ≤ Cadm → P₀ ≤ P → ∃ H₀ : ℝ, ∀ H' : ℝ, H₀ ≤ H' →
      ∀ (h : ℕ) (lists : CanonLists M σ), lists.CapLe B → lists.IsInvariant T →
      ∀ b : ℝ, (H' + blockGamma M L) / 2 ≤ b → b ≤ 2 * (H' + blockGamma M L) →
      ∀ S : ClassState M, InClass T L Cadm P (H' + blockGamma M L) S →
      ∀ N : ClassNorms M, N.For T L Cadm P (H' + blockGamma M L) S →
      Q { T := T, chart := ch, W := W, D := D, L := L, neL := neL, fam := fam,
          spec := groupSpec M hM L hL δ hδ hδ_le, d0 := d0, Cadm := Cadm, P := P, H' := H', h := h,
          lists := lists, b := b, S := S, N := N }

end PCMMassGap
