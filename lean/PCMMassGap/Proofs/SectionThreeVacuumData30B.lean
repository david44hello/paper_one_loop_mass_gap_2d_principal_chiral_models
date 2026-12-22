-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeVacuumLog30B
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib

/-!
# Section 3, the vacuum part: the data of one step and the objects of the comparison

* `VacData`: the model, the scales and the lists of one step. `VacRegime`: the order in which the constants
  are chosen.
* `StepModel.vacActS`: the part of `vacActivity` with a given number of letters.
* `markLow`: the connected sums with at most four letters, assigned to the letter that is marked by the
  derivative in the coupling of the vertices, as in `StepModel.anchorLog`.
* `VacData.lowAnchor`, `VacData.kinBall`: the short part of the logarithm and the kinetic energy at the
  anchor `0`, as functions on `ℤ²`.
* `ExpandsTo`: expansions through order four in the coupling.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. The data of one step -/

/-- The data of one step. `lists`, `lists'` are the canonical lists of the depths `h`, `h + 1`, and `al`, `ka` the
numbers `α_h`, `κ_h`. -/
structure VacData (M : PCMGroupRep) (σ : ℝ) where
  T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ
  L : ℕ
  neL : NeZero L
  fam : ScalarBlockOperatorFamily smoothL5Profile1D L
  spec : GroupObsSpec M L
  d0 : ℝ
  Cadm : ℝ
  P : ℝ
  H' : ℝ
  h : ℕ
  b : ℝ
  lists : CanonLists M σ
  lists' : CanonLists M σ
  al : ℝ
  ka : ℝ

attribute [instance] VacData.neL

namespace VacData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ)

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
/-- The periods of the output torus. -/
def Per (m : ℕ) : Prop := LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H' m
/-- Coupling after the canonical part of the step. -/
noncomputable def b' : ℝ := 𝒟.b + 𝒟.al + 𝒟.ka / 𝒟.b
/-- The number `g = b^{-1/2}`. -/
noncomputable def g : ℝ := Real.sqrt 𝒟.b⁻¹
/-- The step with numerical kernels. -/
noncomputable def model : StepModel M 𝒟.L σ := shortModel 𝒟.T 𝒟.fam 𝒟.spec 𝒟.h 𝒟.lists 𝒟.R
/-- The step with complete kernels. -/
noncomputable def full : StepModel M 𝒟.L σ := fullModel 𝒟.T 𝒟.fam 𝒟.spec 𝒟.h 𝒟.lists
/-- Support exponent of the smooth polymers: every unit of load gains almost one power of `g`. -/
noncomputable def bigExp : ℝ := 9 / 20 * Real.log 𝒟.H'

end VacData

/-- `Q` holds for the data of one step in the order of `vacuum_log`: first `L`, then the family and the orbit,
then `Cadm` and `P`, then `ε`, then `H'`, uniformly in the depth and in the coupling. -/
def VacRegime (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (d0 σ : ℝ)
    (Q : VacData M σ → ℝ → Prop) : Prop :=
  ∃ L₀ : ℕ, 16 ≤ L₀ ∧
    ∀ (L : ℕ) (hL : 6 ≤ L) (neL : NeZero L), L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → SectionFourRates fam →
    ∀ (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2)
      (orb : CanonOrbit T hL fam (groupSpec M hM L hL δ hδ hδ_le) σ),
    ∃ Cadm₀ P₀ : ℝ, ∀ Cadm P : ℝ, Cadm₀ ≤ Cadm → P₀ ≤ P → ∀ ε : ℝ, 0 < ε →
    ∃ H₀ : ℝ, ∀ H' : ℝ, H₀ ≤ H' → ∀ (h : ℕ) (b : ℝ),
      (H' + blockGamma M L) / 2 ≤ b → b ≤ 2 * (H' + blockGamma M L) →
      Q { T := T, L := L, neL := neL, fam := fam, spec := groupSpec M hM L hL δ hδ hδ_le, d0 := d0,
          Cadm := Cadm, P := P, H' := H', h := h, b := b, lists := orb.lists h, lists' := orb.lists (h + 1),
          al := sectionFourAlpha M T hL fam h, ka := orb.kappa h } ε

section Regime

variable {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
  {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {d0 σ : ℝ}
  {Q Q' : VacData M σ → ℝ → Prop}

lemma VacRegime.mono (h : VacRegime M hM T K d0 σ Q) (hQ : ∀ 𝒟 ε, 0 < ε → Q 𝒟 ε → Q' 𝒟 ε) :
    VacRegime M hM T K d0 σ Q' := by
  obtain ⟨L₀, h16, h1⟩ := h
  refine ⟨L₀, h16, fun L hL neL hL₀ hk fam hK hr δ hδ hδ_le orb => ?_⟩
  obtain ⟨C₀, P₀, h2⟩ := h1 L hL neL hL₀ hk fam hK hr δ hδ hδ_le orb
  refine ⟨C₀, P₀, fun Cadm P hC hP ε hε => ?_⟩
  obtain ⟨H₀, h3⟩ := h2 Cadm P hC hP ε hε
  exact ⟨H₀, fun H' hH h b hb hb' => hQ _ _ hε (h3 H' hH h b hb hb')⟩

lemma VacRegime.and (h : VacRegime M hM T K d0 σ Q) (h' : VacRegime M hM T K d0 σ Q') :
    VacRegime M hM T K d0 σ fun 𝒟 ε => Q 𝒟 ε ∧ Q' 𝒟 ε := by
  obtain ⟨L₀, h16, h1⟩ := h
  obtain ⟨L₁, _, k1⟩ := h'
  refine ⟨max L₀ L₁, h16.trans (le_max_left _ _), fun L hL neL hL₀ hk fam hK hr δ hδ hδ_le orb => ?_⟩
  obtain ⟨C₀, P₀, h2⟩ := h1 L hL neL ((le_max_left _ _).trans hL₀) hk fam hK hr δ hδ hδ_le orb
  obtain ⟨C₁, P₁, k2⟩ := k1 L hL neL ((le_max_right _ _).trans hL₀) hk fam hK hr δ hδ hδ_le orb
  refine ⟨max C₀ C₁, max P₀ P₁, fun Cadm P hC hP ε hε => ?_⟩
  obtain ⟨H₀, h3⟩ := h2 Cadm P ((le_max_left _ _).trans hC) ((le_max_left _ _).trans hP) ε hε
  obtain ⟨H₁, k3⟩ := k2 Cadm P ((le_max_right _ _).trans hC) ((le_max_right _ _).trans hP) ε hε
  exact ⟨max H₀ H₁, fun H' hH h b hb hb' => ⟨h3 H' ((le_max_left _ _).trans hH) h b hb hb',
    k3 H' ((le_max_right _ _).trans hH) h b hb hb'⟩⟩

/-- The number `ε` may be replaced by any positive function of it. -/
lemma VacRegime.eps (h : VacRegime M hM T K d0 σ Q) (c : ℝ → ℝ) (hc : ∀ ε, 0 < ε → 0 < c ε) :
    VacRegime M hM T K d0 σ fun 𝒟 ε => Q 𝒟 (c ε) := by
  obtain ⟨L₀, h16, h1⟩ := h
  refine ⟨L₀, h16, fun L hL neL hL₀ hk fam hK hr δ hδ hδ_le orb => ?_⟩
  obtain ⟨C₀, P₀, h2⟩ := h1 L hL neL hL₀ hk fam hK hr δ hδ hδ_le orb
  exact ⟨C₀, P₀, fun Cadm P hC hP ε hε => h2 Cadm P hC hP (c ε) (hc ε hε)⟩

end Regime

/-! ### 2. Letters and connected sums with few letters -/

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- A vertex times its cutoff. The letter of the vertex is `exp(-cutVertex) - 1`. -/
noncomputable def cutVertex (R : ℕ) (t b : ℝ) (V : TorusConfig M m) (i : VacIdx m L)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : ℝ :=
  (∏ x ∈ Finset.univ.filter
      (fun x : TorusSite (m * L) =>
        ∃ z, blockOfFine m L z = vacAnchor m i ∧ torusSiteDist (m * L) z x ≤ 2 * R),
        angleCut (R * t) (𝒮.angle m b V Z x)) * 𝒮.vertex m b V Z i

lemma letter_eq (R : ℕ) (t b : ℝ) (V : TorusConfig M m) (i : VacIdx m L)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    𝒮.letter m R t b V i Z = Real.exp (-𝒮.cutVertex m R t b V i Z) - 1 := rfl

/-- The families with `s` letters in `vacActivity`. -/
noncomputable def vacActS (R R' : ℕ) (t b : ℝ) (V : TorusConfig M m) (s : ℕ) (X : Finset (TorusSite m)) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset (VacIdx m L))).filter (fun A : Finset (VacIdx m L) =>
      A.card = s ∧ A.Nonempty ∧ IsSuppConnected (letterSupp (L := L) m R') A ∧
        A.biUnion (letterSupp (L := L) m R') = X),
    ∫ Z, ∏ i ∈ A, 𝒮.letter m R t b V i Z ∂(𝒮.law m)

/-- The activity is the sum over the number of letters. -/
lemma vacActivity_eq_sum (R R' : ℕ) (t b : ℝ) (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    𝒮.vacActivity m R R' t b V X =
      ∑ s ∈ Finset.range (Fintype.card (VacIdx m L) + 1), 𝒮.vacActS m R R' t b V s X := by
  unfold vacActivity vacActS
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (Fintype.card (VacIdx m L) + 1))
    fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A))]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

lemma vacActS_eq_zero (R R' : ℕ) (t b : ℝ) (V : TorusConfig M m) {s : ℕ}
    (hs : Fintype.card (VacIdx m L) < s) (X : Finset (TorusSite m)) : 𝒮.vacActS m R R' t b V s X = 0 := by
  unfold vacActS
  refine Finset.sum_eq_zero fun A hA => ?_
  have h1 := (Finset.mem_filter.mp hA).2.1
  exact absurd (Finset.card_le_univ A) (by omega)

end StepModel

section Marked

variable {ι S Ω : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S] [MeasurableSpace Ω]

/-- Mean of the letters `exp(-u_i w_i) - 1` of a family `A`. -/
noncomputable def famMean (μ : Measure Ω) (w : ι → Ω → ℝ) (u : ι → ℝ) (A : Finset ι) : ℝ :=
  ∫ ω, ∏ i ∈ A, (Real.exp (-(u i * w i ω)) - 1) ∂μ

/-- Connected families with `s` letters and support `X`. -/
noncomputable def famAct (supp : ι → Finset S) (μ : Measure Ω) (w : ι → Ω → ℝ) (u : ι → ℝ) (s : ℕ)
    (X : Finset S) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A : Finset ι =>
      A.card = s ∧ A.Nonempty ∧ IsSuppConnected supp A ∧ A.biUnion supp = X), famMean μ w u A

/-- Connected sums with at most four letters and support `Y`. -/
noncomputable def famLow (supp : ι → Finset S) (μ : Measure Ω) (w : ι → Ω → ℝ) (u : ι → ℝ)
    (Y : Finset S) : ℝ :=
  ∑ s ∈ Finset.range 5, clusG 1 logCoef (fun X s => famAct supp μ w u s X) Y s

/-- The part of `famLow` that belongs to the letters with the property `p`: the integral over `r ∈ [0, 1]` of the
derivative in the coupling of these letters, at the common coupling `r`. -/
noncomputable def markLow (supp : ι → Finset S) (μ : Measure Ω) (w : ι → Ω → ℝ) (p : ι → Prop)
    (Y : Finset S) : ℝ :=
  ∫ r in (0 : ℝ)..1, deriv (fun e : ℝ => famLow supp μ w (fun i => r + if p i then e else 0) Y) 0

end Marked

lemma StepModel.vacActS_eq {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ)
    [NeZero m] (R R' : ℕ) (t b : ℝ) (V : TorusConfig M m) (s : ℕ) (X : Finset (TorusSite m)) :
    𝒮.vacActS m R R' t b V s X =
      famAct (StepModel.letterSupp (L := L) m R') (𝒮.law m) (𝒮.cutVertex m R t b V) (fun _ => 1) s X := by
  unfold vacActS famAct famMean
  simp only [letter_eq, one_mul]

/-! ### 3. The functions at the anchor `0` -/

/-- Representative of a site of the torus in the centered cell. -/
def cellLift {m : ℕ} (x : TorusSite m) : LatticeSite := (ZMod.valMinAbs x.1, ZMod.valMinAbs x.2)

/-- A configuration on `ℤ²`, read on the centered cell of the torus. -/
def foldCfg {M : PCMGroupRep} (m : ℕ) (q : LatticeSite → M.G) : TorusConfig M m := fun x => q (cellLift x)

namespace VacData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ)

/-- Radius of the ball that contains every connected sum with at most four letters through the anchor. -/
noncomputable def ballRad : ℕ := 64 * 𝒟.R'

/-- The ball around the anchor. -/
noncomputable def ball : Finset LatticeSite := latticeBall 𝒟.ballRad

/-- Load of the ball. -/
def ballLoad : ℕ := 17 ^ 2

/-- Connected sums with at most four letters and support `Y`. -/
noncomputable def lowSum (m : ℕ) [NeZero m] (V : TorusConfig M m) (Y : Finset (TorusSite m)) : ℝ :=
  famLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.model.cutVertex m 𝒟.R 𝒟.t 𝒟.b V)
    (fun _ => 1) Y

/-- The part of `lowSum` that belongs to the anchor `o`. -/
noncomputable def lowAt (m : ℕ) [NeZero m] (V : TorusConfig M m) (o : TorusSite m)
    (Y : Finset (TorusSite m)) : ℝ :=
  markLow (StepModel.letterSupp (L := 𝒟.L) m 𝒟.R') (𝒟.model.law m) (𝒟.model.cutVertex m 𝒟.R 𝒟.t 𝒟.b V)
    (fun i => StepModel.vacAnchor m i = o) Y

/-- A period that is large against the ball. -/
noncomputable def refPer : ℕ := 2 ^ 20 * (𝒟.R' + 1)

instance : NeZero 𝒟.refPer := ⟨by unfold refPer; positivity⟩

/-- Everything of order at most four letters at the anchor `0`, as a function on `ℤ²`. -/
noncomputable def lowAnchor (q : LatticeSite → M.G) : ℝ :=
  ∑ Y : Finset (TorusSite 𝒟.refPer), 𝒟.lowAt 𝒟.refPer (foldCfg 𝒟.refPer q) 0 Y

/-- Kinetic energy of the rows at the anchor `0`, with the kernel cut at distance `R'`. -/
noncomputable def kinBall (q : LatticeSite → M.G) : ℝ :=
  (1 / 16 : ℝ) * ∑ g : Fin 8, ∑ c : Fin 4,
    frobNormSq (∑ y ∈ latticeBall 𝒟.R', (𝒟.fam.X_ker (𝒟.h + 1) (c, (0, 0)) y : ℂ) •
      (M.ρ (q (squareSym g y)) - M.ρ (q (0, 0))))

/-- Value of the new lists at the anchor `0`, with path lengths at most `R'` and no mask. -/
noncomputable def listBall (q : LatticeSite → M.G) : ℝ :=
  listsAt 𝒟.T 𝒟.lists' 𝒟.b' (fun u => u ≤ 𝒟.R') q

/-- The difference between the short part of the logarithm and its canonical form. -/
noncomputable def lowRest (q : LatticeSite → M.G) : ℝ :=
  𝒟.lowAnchor q - 𝒟.lowAnchor (fun _ => 1) + ((𝒟.al + 𝒟.ka / 𝒟.b) * 𝒟.kinBall q + 𝒟.listBall q)

/-- The spins `exp(τ y)`. -/
noncomputable def expCfg {S : Type*} (τ : ℝ) (y : S → Fin M.dim → ℝ) : S → M.G :=
  fun x => expG M 𝒟.T fun a => τ * y x a

/-- A field on the ball, extended by zero. -/
noncomputable def extBall (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) : LatticeSite → Fin M.dim → ℝ :=
  fun x => if h : x ∈ 𝒟.ball then y ⟨x, h⟩ else 0

/-- A field on the ball, extended by zero and read on the centered cell of the torus. -/
noncomputable def extTor (m : ℕ) (y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) :
    TorusSite m × Fin M.dim → ℝ := fun p => 𝒟.extBall y (cellLift p.1) p.2

/-- The number `(log H')^P`. -/
noncomputable def pn : ℝ := Real.log 𝒟.H' ^ 𝒟.P

/-- Radius of the normalized angles that occur on good supports. -/
noncomputable def jetRad : ℝ := (𝒟.R' : ℝ) ^ 2 * 𝒟.pn

/-- The normalized angles that occur on good supports: they are at most `jetRad`, and they differ by less than
`√R' (log H')^P` at the two ends of a bond. The second condition keeps the predicted angles of the step far below
the cutoffs of the letters. -/
def jetDom : Set ({x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) :=
  {y | ‖y‖ < 𝒟.jetRad ∧ ∀ (e : LatticeBond) (h1 : e.1 ∈ 𝒟.ball) (h2 : latBondTip e ∈ 𝒟.ball),
    ‖y ⟨e.1, h1⟩ - y ⟨latBondTip e, h2⟩‖ < Real.sqrt 𝒟.R' * 𝒟.pn}

/-- Loss in the change from normalized angles to spins. -/
noncomputable def loss : ℝ := ((𝒟.R' : ℝ) ^ 10 * 𝒟.pn) ^ 10

end VacData

/-! ### 4. Expansions in the coupling -/

/-- `f` has the expansion `∑_k c_k g^k` through order four as `g → 0+`. -/
def ExpandsTo (f : ℝ → ℝ) (c : Fin 5 → ℝ) : Prop :=
  (fun g : ℝ => f g - ∑ k : Fin 5, c k * g ^ (k : ℕ)) =o[nhdsWithin 0 (Set.Ioi 0)] fun g : ℝ => g ^ 4

/-- Eight derivatives of `f` are at most `K` on the set `D`. -/
def JetLe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set E) (K : ℝ) (f : E → ℝ) : Prop :=
  ∀ y ∈ D, ContDiffAt ℝ 8 f y ∧ ∀ k : ℕ, k ≤ 8 → ‖iteratedFDeriv ℝ k f y‖ ≤ K

end PCMMassGap
