/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # The definitions of the compared theorems

The groups and their representations, Gibbs states on `ℤ²`, the reflection Hilbert space with its transfer operator and symmetry
sectors, and the statements of Liu that the final theorems take as a hypothesis. `RegistryChallenge.lean` repeats these definitions
word for word. -/

@[expose] public section
noncomputable section
namespace PCMMassGap
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ## 1. The group, its unitary representation and Haar measure -/

/-- The real inner product `Re Tr(Aᴴ B)` of two complex `N × N` matrices. -/
def frobInner {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : ℝ := ((Aᴴ * B).trace).re
/-- The squared Hilbert–Schmidt norm `Re Tr(Aᴴ A)`. -/
def frobNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ := frobInner A A
/-- The commutator `X Y - Y X`. -/
def matAd {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := X * Y - Y * X

/-- The data of a model: a compact Hausdorff second-countable topological group `G` with more than one element and with its Borel
sets, a continuous faithful unitary representation `ρ` of dimension `repDim`, and two positive numbers `dim` and `cG`. That `G` is
connected and non-Abelian with a simple Lie algebra, that `dim` is the dimension of this Lie algebra and that `cG` is its adjoint Casimir
number `c_G` is required in `IsSimpleNonAbelianModel`, not here. -/
structure PCMGroupRep where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  [secondCountable : SecondCountableTopology G]
  [isTopGrp : IsTopologicalGroup G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  exists_ne_one : ∃ g : G, g ≠ 1
  repDim : ℕ
  repDim_pos : 0 < repDim
  ρ : G →* Matrix (Fin repDim) (Fin repDim) ℂ
  ρ_continuous : Continuous ρ
  ρ_faithful : Function.Injective ρ
  ρ_unitary : ∀ g : G, (ρ g)ᴴ * ρ g = 1
  dim : ℕ
  dim_pos : 0 < dim
  cG : ℝ
  cG_pos : 0 < cG

attribute [instance] PCMGroupRep.grp PCMGroupRep.top PCMGroupRep.compact PCMGroupRep.t2 PCMGroupRep.secondCountable
  PCMGroupRep.isTopGrp PCMGroupRep.meas PCMGroupRep.borel

/-- Haar measure on `G` with total mass one. -/
def PCMGroupRep.haarProb (M : PCMGroupRep) : Measure M.G :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, (interior_univ (X := M.G)).symm ▸ Set.univ_nonempty⟩
/-- The product of these measures over a finite index set `ι`. -/
def PCMGroupRep.productHaar (M : PCMGroupRep) (ι : Type*) [Fintype ι] : Measure (ι → M.G) := Measure.pi (fun _ : ι => M.haarProb)
/-- The interaction `Re Tr(ρ(x)ᴴ ρ(y))` of two neighbouring spins. -/
def PCMGroupRep.interaction (M : PCMGroupRep) (x y : M.G) : ℝ := frobInner (M.ρ x) (M.ρ y)

/-- `X` belongs to the Lie algebra of the image of `ρ`: `X` is skew-Hermitian and `exp(tX)` lies in the image for every real `t`. -/
def IsInLieAlg (M : PCMGroupRep) (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : Prop :=
  Xᴴ = -X ∧ ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)

/-- The groups of the paper: `G` is connected and non-Abelian, and its Lie algebra (in the representation `ρ`) is simple. The last
field gives an orthonormal basis `T` of the Lie algebra with `dim` elements. Its clauses say in this order: the `T a` are
skew-Hermitian, orthonormal and in the Lie algebra, they span it, the span is closed under commutators, it has no ideals except `0`
and itself, and the sum of `‖[T a, T b]‖²` over all `a` and `b` is `dim · c_G`. The last clause fixes the number `c_G`. -/
structure IsSimpleNonAbelianModel (M : PCMGroupRep) : Prop where
  connected : ConnectedSpace M.G
  nonabelian : ∃ a b : M.G, a * b ≠ b * a
  exists_orthonormal_lie_basis :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a)) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) → X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        I ≤ Submodule.span ℝ (Set.range T) →
        (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
        I = ⊥ ∨ I = Submodule.span ℝ (Set.range T)) ∧
      (∑ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = (M.dim : ℝ) * M.cG)

/-! ### The case `SU(N)` -/

/-- Used in `suNGroupRep`: multiplication and inverse of `SU(N)` are continuous. -/
instance suN_isTopologicalGroup (N : ℕ) : IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin N) ℂ) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))

/-- Used in `suNGroupRep`: `SU(N)` is compact. -/
theorem suN_compactSpace (N : ℕ) : CompactSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) := by
  have himg : IsCompact
      (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1) ?_ ?_
    · have hclosed1 : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | Aᴴ * A = 1} := by
        refine isClosed_eq ?_ continuous_const
        have hct : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
          continuous_pi fun i => continuous_pi fun j =>
            continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
        exact hct.matrix_mul continuous_id
      have hclosed2 : IsClosed {A : Matrix (Fin N) (Fin N) ℂ | A.det = 1} :=
        isClosed_eq continuous_id.matrix_det continuous_const
      convert hclosed1.inter hclosed2 using 1
      ext A
      simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff',
        Matrix.star_eq_conjTranspose]
    · intro A hA i _ j _
      rw [Metric.mem_closedBall, dist_zero_right]
      have hU : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.1
      have hjj : (Aᴴ * A) j j = 1 := by rw [hU]; simp
      rw [Matrix.mul_apply] at hjj
      have hre := congrArg Complex.re hjj
      rw [Complex.one_re, Complex.re_sum] at hre
      have hterm_le : ‖A i j‖ ^ 2 ≤ ∑ k : Fin N, ((Aᴴ j k * A k j).re) := by
        have hsingle := Finset.single_le_sum
          (f := fun k : Fin N => (Aᴴ j k * A k j).re)
          (fun k _ => by
            simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
              Complex.conj_re, Complex.conj_im]
            nlinarith [sq_nonneg (A k j).re, sq_nonneg (A k j).im])
          (Finset.mem_univ i)
        have heq : (Aᴴ j i * A i j).re = ‖A i j‖ ^ 2 := by
          simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
          ring
        linarith
      have hsq : ‖A i j‖ ^ 2 ≤ 1 := by linarith
      nlinarith [norm_nonneg (A i j)]
  exact isCompact_iff_compactSpace.mp himg

attribute [instance] suN_compactSpace

/-- Used in `suNGroupRep`: `SU(N)` has more than one element for `N ≥ 2`. -/
theorem suN_exists_ne_one (N : ℕ) (hN : 2 ≤ N) : ∃ g : Matrix.specialUnitaryGroup (Fin N) ℂ, g ≠ 1 := by
  let i0 : Fin N := ⟨0, lt_of_lt_of_le (Nat.succ_pos 1) hN⟩
  let i1 : Fin N := ⟨1, lt_of_lt_of_le (Nat.lt_succ_self 1) hN⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let d : Fin N → ℂ := fun i => if i = i0 ∨ i = i1 then -1 else 1
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal d
  have hD_unit : D ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply]
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, d]
        split_ifs <;> simp
      · intro k _ hki
        simp [hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · simp only [hij, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
  have hD_det : D.det = 1 := by
    rw [Matrix.det_diagonal]
    have hpair : ({i0, i1} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_sdiff hpair]
    have hrest : ∏ i ∈ Finset.univ \ ({i0, i1} : Finset (Fin N)), d i = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hi
      simp [d, hi.1, hi.2]
    rw [hrest, one_mul, Finset.prod_pair hi01]
    simp [d]
  refine ⟨⟨D, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hD_unit, hD_det⟩⟩, ?_⟩
  intro heq
  have hval := congrArg (fun x : Matrix.specialUnitaryGroup (Fin N) ℂ => x.1 i0 i0) heq
  simp [D, d] at hval
  norm_num at hval

/-- The group `SU(N)` for `N ≥ 2` in its defining representation, with `dim = N² - 1` and `c_G = 2N`. -/
def suNGroupRep (N : ℕ) (hN : 2 ≤ N) : PCMGroupRep where
  G := Matrix.specialUnitaryGroup (Fin N) ℂ
  grp := inferInstance
  top := inferInstance
  compact := suN_compactSpace N
  t2 := inferInstance
  secondCountable := by
    have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
      @secondCountable_of_proper (Fin N → Fin N → ℂ) _ (FiniteDimensional.proper_real _)
    exact TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val
  isTopGrp := suN_isTopologicalGroup N
  meas := borel (Matrix.specialUnitaryGroup (Fin N) ℂ)
  borel := @BorelSpace.mk _ _ (borel _) rfl
  exists_ne_one := suN_exists_ne_one N hN
  repDim := N
  repDim_pos := lt_of_lt_of_le (Nat.succ_pos 1) hN
  ρ := { toFun := fun U => (U : Matrix (Fin N) (Fin N) ℂ), map_one' := rfl, map_mul' := fun _ _ => rfl }
  ρ_continuous := continuous_subtype_val
  ρ_faithful := Subtype.val_injective
  ρ_unitary := fun U => (Matrix.mem_unitaryGroup_iff'.mp U.prop.1)
  dim := N ^ 2 - 1
  dim_pos := by exact Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hN)
  cG := 2 * (N : ℝ)
  cG_pos := by exact mul_pos two_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos 1) hN))

/-! ## 2. The symmetry group `G_eff = (G × G) / {(z, z) : z central}` and its irreducible representations -/

/-- The left-right action `(a, b) · u = a u b⁻¹` of `G × G` on `G`. -/
def leftRightAct {G : Type*} [Group G] (p : G × G) (u : G) : G := p.1 * u * p.2⁻¹
/-- The subgroup of all pairs `(z, z)` with `z` in the center of `G`. -/
def diagCenter (G : Type*) [Group G] : Subgroup (G × G) where
  carrier := {p | p.1 = p.2 ∧ p.1 ∈ Subgroup.center G}
  mul_mem' := fun h₁ h₂ => ⟨congrArg₂ (· * ·) h₁.1 h₂.1, Subgroup.mul_mem _ h₁.2 h₂.2⟩
  one_mem' := ⟨rfl, Subgroup.one_mem _⟩
  inv_mem' := fun h => ⟨congrArg Inv.inv h.1, Subgroup.inv_mem _ h.2⟩

/-- Used in `EffectiveGroup`: this subgroup is normal. -/
instance diagCenter_normal (G : Type*) [Group G] : (diagCenter G).Normal := by
  constructor
  rintro ⟨a, b⟩ ⟨hab, hz⟩ ⟨g₁, g₂⟩
  obtain rfl : a = b := hab
  have h : ∀ g : G, g * a * g⁻¹ = a := fun g => by rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
  exact ⟨(h g₁).trans (h g₂).symm, (congrArg (· ∈ Subgroup.center G) (h g₁)).mpr hz⟩

/-- The effective symmetry group `G_eff`, the quotient of `G × G` by this subgroup. -/
abbrev EffectiveGroup (G : Type*) [Group G] := (G × G) ⧸ diagCenter G

/-- Used in `effectiveAct`: two pairs of the same class act in the same way. -/
theorem leftRightAct_congr {G : Type*} [Group G] (u : G) (p₁ p₂ : G × G)
    (hrel : QuotientGroup.leftRel (diagCenter G) p₁ p₂) : leftRightAct p₁ u = leftRightAct p₂ u := by
  obtain ⟨z, rfl⟩ : ∃ z, p₂ = p₁ * z := ⟨p₁⁻¹ * p₂, (mul_inv_cancel_left p₁ p₂).symm⟩
  have hz := QuotientGroup.leftRel_apply.mp hrel
  rw [inv_mul_cancel_left] at hz
  obtain ⟨h1 : z.1 = z.2, h2⟩ := hz
  change p₁.1 * u * p₁.2⁻¹ = p₁.1 * z.1 * u * (p₁.2 * z.2)⁻¹
  rw [← h1, mul_inv_rev, mul_assoc p₁.1 z.1 u, ← Subgroup.mem_center_iff.mp h2 u, ← mul_assoc p₁.1, mul_assoc _ z.1, mul_inv_cancel_left]

/-- The action of `G_eff` on `G`. -/
def effectiveAct {G : Type*} [Group G] (q : EffectiveGroup G) (u : G) : G :=
  Quotient.liftOn' q (fun p => leftRightAct p u) (leftRightAct_congr u)
/-- The action of `G_eff` on configurations on `ℤ²`, the same element at every site. -/
def effectiveActConfig {G : Type*} [Group G] (q : EffectiveGroup G) (ω : (ℤ × ℤ) → G) : (ℤ × ℤ) → G := fun x => effectiveAct q (ω x)

/-- An irreducible representation of `G_eff`: a continuous homomorphism `rep` into the unitary maps of a nonzero complex Hilbert space
`V` of finite dimension that leaves no subspace invariant except `0` and `V`. -/
structure EffectiveIrrep (M : PCMGroupRep) where
  V : Type
  [normedV : NormedAddCommGroup V]
  [innerV : InnerProductSpace ℂ V]
  [finDimV : FiniteDimensional ℂ V]
  nontrivialV : Nontrivial V
  rep : EffectiveGroup M.G →* (V →ₗᵢ[ℂ] V)
  rep_continuous : ∀ v : V, Continuous (fun q : EffectiveGroup M.G => rep q v)
  irreducible : ∀ W : Submodule ℂ V, (∀ q, ∀ v ∈ W, rep q v ∈ W) → W = ⊥ ∨ W = ⊤

attribute [instance] EffectiveIrrep.normedV EffectiveIrrep.innerV EffectiveIrrep.finDimV EffectiveIrrep.nontrivialV

/-- The representation is nontrivial: some element of `G_eff` moves some vector. -/
def EffectiveIrrep.IsNontrivial {M : PCMGroupRep} (π : EffectiveIrrep M) : Prop := ∃ (q : EffectiveGroup M.G) (v : π.V), π.rep q v ≠ v

/-! ## 3. Gibbs states on `ℤ²` -/

/-- The sites `x = (x₁, x₂)` of the square lattice. The first coordinate is the time. -/
abbrev LatticeSite := ℤ × ℤ
/-- The distance `max(|x₁ - y₁|, |x₂ - y₂|)`. -/
def latticeDist (x y : LatticeSite) : ℕ := max (x.1 - y.1).natAbs (x.2 - y.2).natAbs
/-- Every site of `A` has distance at least `r` from every site of `B`. -/
def SetsSeparatedBy (A B : Finset LatticeSite) (r : ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ B, r ≤ latticeDist x y
/-- The translation `ω ↦ (x ↦ ω(x + (dx, dy)))` of configurations. -/
def shiftLattice {G : Type*} (dx dy : ℤ) (ω : LatticeSite → G) : LatticeSite → G := fun x => ω (x.1 + dx, x.2 + dy)
/-- The reflection `ω ↦ (x ↦ ω(-x₁, x₂))` at the time zero. -/
def siteReflect {G : Type*} (ω : LatticeSite → G) : LatticeSite → G := fun x => ω (-x.1, x.2)
/-- A configuration: one element of `G` at every site. -/
abbrev LatticeConfig (G : Type) := LatticeSite → G
/-- An observable: a complex function of the configuration. -/
abbrev LocalObs (G : Type) := LatticeConfig G → ℂ
/-- `F` depends only on the spins in the finite set `A`. -/
def SupportedOn {G : Type} (A : Finset LatticeSite) (F : LocalObs G) : Prop :=
  ∀ ω₁ ω₂ : LatticeConfig G, (∀ x ∈ A, ω₁ x = ω₂ x) → F ω₁ = F ω₂
/-- `H` depends only on the spins outside `Λ`. -/
def SupportedOutside {G : Type} (Λ : Finset LatticeSite) (H : LocalObs G) : Prop :=
  ∀ ω₁ ω₂ : LatticeConfig G, (∀ x, x ∉ Λ → ω₁ x = ω₂ x) → H ω₁ = H ω₂
/-- `|F|` is at most `M` everywhere. -/
def BoundedObs {G : Type} (M : ℝ) (F : LocalObs G) : Prop := ∀ ω : LatticeConfig G, ‖F ω‖ ≤ M
/-- Multiplication of every spin from the left by `g`. -/
def shiftLeftConfig {G : Type} [Group G] (g : G) (ω : LatticeConfig G) : LatticeConfig G := fun x => g * ω x
/-- The average of `F` over all left multiplications is zero, for every configuration. (Lean's integral is `0` for a function that is
not integrable. The theorems use this only for bounded measurable functions.) -/
def HasZeroLeftAvg (M : PCMGroupRep) (F : LocalObs M.G) : Prop :=
  ∀ ω : LatticeConfig M.G, ∫ g : M.G, F (shiftLeftConfig g ω) ∂M.haarProb = 0

/-- A finite system: a finite set of sites, a set of pinned sites with prescribed spins, and a real coupling for every edge, of
absolute value at most `β`. -/
structure FiniteSubgraphData (M : PCMGroupRep) (β : ℝ) where
  sites : Finset LatticeSite
  pins : Finset LatticeSite
  pinValues : LatticeSite → M.G
  edgeCoupling : LatticeSite → LatticeSite → ℝ
  coupling_bound : ∀ x y, |edgeCoupling x y| ≤ β

/-- The sites that are not pinned. -/
def FiniteSubgraphData.unpinned {M : PCMGroupRep} {β : ℝ} (G_sub : FiniteSubgraphData M β) : Finset LatticeSite := G_sub.sites \ G_sub.pins
/-- The configuration with the spins `η` at the free sites and the prescribed spins everywhere else. -/
def FiniteSubgraphData.extendConfig {M : PCMGroupRep} {β : ℝ}
    (G_sub : FiniteSubgraphData M β) (η : {x // x ∈ G_sub.unpinned} → M.G) : LatticeConfig M.G :=
  fun x => if hx : x ∈ G_sub.unpinned then η ⟨x, hx⟩ else G_sub.pinValues x
/-- The Boltzmann weight: the exponential of the sum of coupling times interaction over all edges between neighbouring sites of the
system, each edge once. -/
def finVolBoltzmann (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β) (η : {x // x ∈ G_sub.unpinned} → M.G) : ℝ :=
  let ω := G_sub.extendConfig η
  Real.exp (∑ x ∈ G_sub.sites,
    ((if (x.1 + 1, x.2) ∈ G_sub.sites then G_sub.edgeCoupling x (x.1 + 1, x.2) * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0) +
     (if (x.1, x.2 + 1) ∈ G_sub.sites then G_sub.edgeCoupling x (x.1, x.2 + 1) * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0)))
/-- The partition function. -/
def finVolZ (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β) : ℝ :=
  ∫ η : {x // x ∈ G_sub.unpinned} → M.G, finVolBoltzmann M G_sub η ∂(M.productHaar {x // x ∈ G_sub.unpinned})
/-- The expectation of `F` in the finite system, for a bounded measurable function `F`. -/
def finVolExpect (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β) (F : LocalObs M.G) : ℂ :=
  ((finVolZ M G_sub : ℝ) : ℂ)⁻¹ *
    ∫ η : {x // x ∈ G_sub.unpinned} → M.G, ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * F (G_sub.extendConfig η)
      ∂(M.productHaar {x // x ∈ G_sub.unpinned})

/-- The sites outside `Λ` with a neighbour in `Λ`. -/
def latticeBoundary (Λ : Finset LatticeSite) : Finset LatticeSite :=
  (Λ.biUnion fun x => {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}) \ Λ
/-- The finite system on `Λ` and its boundary with the coupling `β` on every edge, where the spins of the boundary are those of `ω`. -/
def dlrSubgraph (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) : FiniteSubgraphData M β where
  sites := Λ ∪ latticeBoundary Λ
  pins := latticeBoundary Λ
  pinValues := ω
  edgeCoupling := fun _ _ => β
  coupling_bound := fun _ _ => (abs_of_nonneg hβ).le

/-- `μ` is a Gibbs state in infinite volume at the inverse temperature `β` (Dobrushin, Lanford and Ruelle): a probability measure on
the configurations that has, for every finite `Λ`, the finite-volume expectation with the outer spins held fixed as its conditional
expectation. -/
structure IsGibbsState (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β) (μ : Measure (LatticeConfig M.G)) : Prop where
  isProb : IsProbabilityMeasure μ
  dlr_eq : ∀ (Λ : Finset LatticeSite) (F H : LocalObs M.G) (normF normH : ℝ),
    Measurable F → Measurable H → BoundedObs normF F → BoundedObs normH H → SupportedOutside Λ H →
    ∫ ω, F ω * H ω ∂μ = ∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * H ω ∂μ

/-- `μ` is invariant under all translations of `ℤ²`. -/
def IsTranslationInvariant (M : PCMGroupRep) (μ : Measure (LatticeConfig M.G)) : Prop :=
  ∀ (dx dy : ℤ), Measure.map (shiftLattice dx dy) μ = μ
/-- `μ` is invariant under `G_eff`, tested on all bounded measurable functions of finitely many spins. -/
def IsGeffInvariant (M : PCMGroupRep) (μ : Measure (LatticeConfig M.G)) : Prop :=
  ∀ (q : EffectiveGroup M.G) (A : Finset LatticeSite) (F : LocalObs M.G) (normF : ℝ),
    Measurable F → SupportedOn A F → BoundedObs normF F → ∫ ω, F (effectiveActConfig q ω) ∂μ = ∫ ω, F ω ∂μ

/-! ## 4. Observables at nonnegative times and reflection-positive states -/

/-- A bounded measurable function of finitely many spins at sites with time `x₁ ≥ 0`. -/
structure PosObs (M : PCMGroupRep) where
  toFun : LocalObs M.G
  meas : Measurable toFun
  supp : ∃ A : Finset LatticeSite, (∀ x ∈ A, 0 ≤ x.1) ∧ SupportedOn A toFun
  bdd : ∃ C : ℝ, 0 ≤ C ∧ BoundedObs C toFun

theorem PosObs.ext {M : PCMGroupRep} {F G : PosObs M} (h : F.toFun = G.toFun) : F = G := by
  cases F; cases G; cases h; rfl

/-! These observables are a complex vector space with the pointwise operations. -/

instance PosObs.instZero (M : PCMGroupRep) : Zero (PosObs M) where
  zero :=
    { toFun := fun _ => 0
      meas := measurable_const
      supp := ⟨∅, fun _ hx => (Finset.notMem_empty _ hx).elim, fun _ _ _ => rfl⟩
      bdd := ⟨0, le_refl 0, fun _ => norm_zero.le⟩ }

instance PosObs.instAdd (M : PCMGroupRep) : Add (PosObs M) where
  add F G :=
    { toFun := fun ω => F.toFun ω + G.toFun ω
      meas := F.meas.add G.meas
      supp := by
        obtain ⟨A, hA, hF⟩ := F.supp
        obtain ⟨B, hB, hG⟩ := G.supp
        exact ⟨A ∪ B, fun x hx => (Finset.mem_union.mp hx).elim (hA x) (hB x), fun ω₁ ω₂ h => congrArg₂ (· + ·)
          (hF ω₁ ω₂ fun x hx => h x (Finset.mem_union_left B hx)) (hG ω₁ ω₂ fun x hx => h x (Finset.mem_union_right A hx))⟩
      bdd := by
        obtain ⟨C, hC, hF⟩ := F.bdd
        obtain ⟨D, hD, hG⟩ := G.bdd
        exact ⟨C + D, add_nonneg hC hD, fun ω => (norm_add_le _ _).trans (add_le_add (hF ω) (hG ω))⟩ }

instance PosObs.instNeg (M : PCMGroupRep) : Neg (PosObs M) where
  neg F :=
    { toFun := fun ω => -F.toFun ω
      meas := F.meas.neg
      supp := F.supp.imp fun _ h => ⟨h.1, fun ω₁ ω₂ hω => congrArg Neg.neg (h.2 ω₁ ω₂ hω)⟩
      bdd := F.bdd.imp fun _ h => ⟨h.1, fun ω => (norm_neg _).trans_le (h.2 ω)⟩ }

instance PosObs.instSub (M : PCMGroupRep) : Sub (PosObs M) where
  sub F G := F + (-G)

instance PosObs.instSMul (M : PCMGroupRep) : SMul ℂ (PosObs M) where
  smul c F :=
    { toFun := fun ω => c * F.toFun ω
      meas := measurable_const.mul F.meas
      supp := F.supp.imp fun _ h => ⟨h.1, fun ω₁ ω₂ hω => congrArg (c * ·) (h.2 ω₁ ω₂ hω)⟩
      bdd := by
        obtain ⟨C, hC, hF⟩ := F.bdd
        exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun ω =>
          (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hF ω) (norm_nonneg c))⟩ }

instance PosObs.instAddCommGroup (M : PCMGroupRep) : AddCommGroup (PosObs M) where
  add_assoc F G H := PosObs.ext (funext fun ω => add_assoc (F.toFun ω) (G.toFun ω) (H.toFun ω))
  zero_add F := PosObs.ext (funext fun ω => zero_add (F.toFun ω))
  add_zero F := PosObs.ext (funext fun ω => add_zero (F.toFun ω))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel F := PosObs.ext (funext fun ω => neg_add_cancel (F.toFun ω))
  add_comm F G := PosObs.ext (funext fun ω => add_comm (F.toFun ω) (G.toFun ω))
  sub_eq_add_neg _ _ := rfl

instance PosObs.instModule (M : PCMGroupRep) : Module ℂ (PosObs M) where
  one_smul F := PosObs.ext (funext fun ω => one_mul (F.toFun ω))
  mul_smul a b F := PosObs.ext (funext fun ω => mul_assoc a b (F.toFun ω))
  smul_zero a := PosObs.ext (funext fun _ => mul_zero a)
  smul_add a F G := PosObs.ext (funext fun ω => mul_add a (F.toFun ω) (G.toFun ω))
  add_smul a b F := PosObs.ext (funext fun ω => add_mul a b (F.toFun ω))
  zero_smul F := PosObs.ext (funext fun ω => zero_mul (F.toFun ω))

theorem measurable_siteReflect (M : PCMGroupRep) : Measurable (siteReflect (G := M.G)) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (-x.1, x.2)

theorem measurable_shiftLattice (M : PCMGroupRep) (dx dy : ℤ) : Measurable (shiftLattice (G := M.G) dx dy) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (x.1 + dx, x.2 + dy)

theorem measurable_effectiveAct (M : PCMGroupRep) (q : EffectiveGroup M.G) : Measurable (effectiveAct q) := by
  induction q using QuotientGroup.induction_on with
  | H p => exact ((continuous_const.mul continuous_id).mul continuous_const).measurable

theorem measurable_effectiveActConfig (M : PCMGroupRep) (q : EffectiveGroup M.G) : Measurable (effectiveActConfig q) :=
  measurable_pi_iff.mpr fun x => (measurable_effectiveAct M q).comp (measurable_pi_apply x)

/-- The time shift by one step on observables, `(τ F)(ω) = F(x ↦ ω(x₁ + 1, x₂))`. -/
def shiftPosObs (M : PCMGroupRep) : PosObs M →ₗ[ℂ] PosObs M where
  toFun F :=
    { toFun := fun ω => F.toFun (shiftLattice 1 0 ω)
      meas := F.meas.comp (measurable_shiftLattice M 1 0)
      supp := by
        obtain ⟨A, hA, hF⟩ := F.supp
        refine ⟨A.image fun x => (x.1 + 1, x.2), fun y hy => ?_, fun ω₁ ω₂ h => hF _ _ fun x hx => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact add_nonneg (hA x hx) zero_le_one
        · change ω₁ (x.1 + 1, x.2 + 0) = ω₂ (x.1 + 1, x.2 + 0)
          rw [add_zero]
          exact h _ (Finset.mem_image_of_mem _ hx)
      bdd := F.bdd.imp fun _ h => ⟨h.1, fun ω => h.2 (shiftLattice 1 0 ω)⟩ }
  map_add' _ _ := PosObs.ext rfl
  map_smul' _ _ := PosObs.ext rfl

/-- The action of `G_eff` on observables, `(q · F)(ω) = F(q⁻¹ · ω)`. -/
def geffActPosObs (M : PCMGroupRep) (q : EffectiveGroup M.G) : PosObs M →ₗ[ℂ] PosObs M where
  toFun F :=
    { toFun := fun ω => F.toFun (effectiveActConfig q⁻¹ ω)
      meas := F.meas.comp (measurable_effectiveActConfig M q⁻¹)
      supp := F.supp.imp fun _ h => ⟨h.1, fun _ _ hω => h.2 _ _ fun x hx => congrArg (effectiveAct q⁻¹) (hω x hx)⟩
      bdd := F.bdd.imp fun _ h => ⟨h.1, fun ω => h.2 (effectiveActConfig q⁻¹ ω)⟩ }
  map_add' _ _ := PosObs.ext rfl
  map_smul' _ _ := PosObs.ext rfl

/-- The states of the paper: Gibbs states at the inverse temperature `β` that are invariant under translations and under the reflection
at time zero, and for which the two reflection forms have a real part `≥ 0`. With `θ` the reflection and `τ` the time shift these
are `∫ conj(F(θω)) F(ω) dμ` (reflection through sites) and `∫ conj(F(θω)) (τF)(ω) dμ` (reflection through bonds), for every
observable `F` at nonnegative times. -/
structure RPState (M : PCMGroupRep) (β : ℝ) where
  hβ : 0 ≤ β
  measure : Measure (LatticeConfig M.G)
  gibbs : IsGibbsState M hβ measure
  transInv : IsTranslationInvariant M measure
  siteReflectInv : Measure.map siteReflect measure = measure
  siteRP : ∀ F : PosObs M, 0 ≤ (∫ ω, star (F.toFun (siteReflect ω)) * F.toFun ω ∂measure).re
  bondRP : ∀ F : PosObs M, 0 ≤ (∫ ω, star (F.toFun (siteReflect ω)) * (shiftPosObs M F).toFun ω ∂measure).re

instance RPState.isProb (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : IsProbabilityMeasure μ.measure :=
  μ.gibbs.isProb

/-! ## 5. The reflection Hilbert space (Osterwalder and Schrader) -/

/-- The observables at nonnegative times once more, as the space that carries the inner product of the state `μ`. -/
def PosObsSpace (M : PCMGroupRep) {β : ℝ} (_μ : RPState M β) : Type := PosObs M
/-- An element of this space, read as an observable. -/
def PosObsSpace.toPosObs {M : PCMGroupRep} {β : ℝ} {μ : RPState M β} (x : PosObsSpace M μ) : PosObs M := x
/-- An observable, read as an element of this space. -/
def PosObsSpace.ofPosObs {M : PCMGroupRep} {β : ℝ} {μ : RPState M β} (F : PosObs M) : PosObsSpace M μ := F

instance PosObsSpace.instAddCommGroup (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : AddCommGroup (PosObsSpace M μ) :=
  inferInstanceAs (AddCommGroup (PosObs M))

instance PosObsSpace.instModule (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : Module ℂ (PosObsSpace M μ) :=
  inferInstanceAs (Module ℂ (PosObs M))

/-- The reflection form `⟨F, G⟩ = ∫ conj(F(θω)) G(ω) dμ`. -/
def reflectionForm (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (F G : PosObs M) : ℂ :=
  ∫ ω, star (F.toFun (siteReflect ω)) * G.toFun ω ∂μ.measure

theorem posObs_integrable_prod {M : PCMGroupRep} {β : ℝ} (μ : RPState M β)
    (F G : PosObs M) :
    Integrable (fun ω => star (F.toFun (siteReflect ω)) * G.toFun ω) μ.measure := by
  rcases F.bdd with ⟨CF, hCF, hFb⟩
  rcases G.bdd with ⟨CG, hCG, hGb⟩
  have hmeas : Measurable (fun ω => star (F.toFun (siteReflect ω)) * G.toFun ω) :=
    (continuous_star.measurable.comp (F.meas.comp (measurable_siteReflect M))).mul G.meas
  refine (integrable_const (CF * CG)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul (hFb _) (hGb _) (norm_nonneg _) hCF

theorem siteReflect_involutive {G : Type} (ω : LatticeConfig G) :
    siteReflect (siteReflect ω) = ω := by
  funext x
  simp [siteReflect]

theorem reflectionForm_conj_symm (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (F G : PosObs M) :
    reflectionForm M μ G F = starRingEnd ℂ (reflectionForm M μ F G) := by
  unfold reflectionForm
  have hconj : starRingEnd ℂ (∫ ω, star (F.toFun (siteReflect ω)) * G.toFun ω ∂μ.measure) =
      ∫ ω, star (G.toFun ω) * F.toFun (siteReflect ω) ∂μ.measure := by
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap
      (posObs_integrable_prod μ F G)
    change Complex.conjCLE.toContinuousLinearMap
      (∫ ω, star (F.toFun (siteReflect ω)) * G.toFun ω ∂μ.measure) = _
    rw [← hcomm]
    congr 1; funext ω
    change starRingEnd ℂ (star (F.toFun (siteReflect ω)) * G.toFun ω) = _
    rw [map_mul]
    simp [mul_comm]
  rw [hconj]
  have hmap := μ.siteReflectInv
  have hmeas : Measurable (fun ω => star (G.toFun (siteReflect ω)) * F.toFun ω) :=
    (continuous_star.measurable.comp (G.meas.comp (measurable_siteReflect M))).mul F.meas
  have hEq : ∫ ω, star (G.toFun (siteReflect ω)) * F.toFun ω ∂μ.measure =
      ∫ ω, star (G.toFun (siteReflect ω)) * F.toFun ω ∂(Measure.map siteReflect μ.measure) := by
    rw [hmap]
  rw [hEq, integral_map (measurable_siteReflect M).aemeasurable hmeas.aestronglyMeasurable]
  congr 1; funext ω
  rw [siteReflect_involutive]

theorem reflectionForm_add_left (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (F₁ F₂ G : PosObs M) :
    reflectionForm M μ (F₁ + F₂) G = reflectionForm M μ F₁ G + reflectionForm M μ F₂ G := by
  unfold reflectionForm
  have hfun : (fun ω => star ((F₁ + F₂).toFun (siteReflect ω)) * G.toFun ω) =
      fun ω => star (F₁.toFun (siteReflect ω)) * G.toFun ω + star (F₂.toFun (siteReflect ω)) * G.toFun ω := by
    funext ω
    change star (F₁.toFun (siteReflect ω) + F₂.toFun (siteReflect ω)) * G.toFun ω = _
    rw [star_add, add_mul]
  rw [hfun, integral_add (posObs_integrable_prod μ F₁ G) (posObs_integrable_prod μ F₂ G)]

theorem reflectionForm_smul_left (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (r : ℂ) (F G : PosObs M) :
    reflectionForm M μ (r • F) G = starRingEnd ℂ r * reflectionForm M μ F G := by
  unfold reflectionForm
  have hfun : (fun ω => star ((r • F).toFun (siteReflect ω)) * G.toFun ω) =
      fun ω => starRingEnd ℂ r * (star (F.toFun (siteReflect ω)) * G.toFun ω) := by
    funext ω
    change star (r * F.toFun (siteReflect ω)) * G.toFun ω = _
    rw [star_mul', mul_assoc]; rfl
  rw [hfun, integral_const_mul]

/-- Used in `reflectionCore`: the reflection form is Hermitian, additive in the first argument, and a factor `r` in the first argument
comes out as its complex conjugate. -/
theorem reflectionForm_sesquilinear (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    (∀ F G : PosObs M, starRingEnd ℂ (reflectionForm M μ G F) = reflectionForm M μ F G) ∧
    (∀ F₁ F₂ G : PosObs M, reflectionForm M μ (F₁ + F₂) G = reflectionForm M μ F₁ G + reflectionForm M μ F₂ G) ∧
    (∀ (r : ℂ) (F G : PosObs M), reflectionForm M μ (r • F) G = starRingEnd ℂ r * reflectionForm M μ F G) := by
  exact ⟨fun F G => (reflectionForm_conj_symm M μ G F).symm, reflectionForm_add_left M μ, reflectionForm_smul_left M μ⟩

/-- The reflection form as a positive semidefinite inner product. -/
@[instance_reducible]
def reflectionCore (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : PreInnerProductSpace.Core ℂ (PosObsSpace M μ) where
  inner x y := reflectionForm M μ x.toPosObs y.toPosObs
  conj_inner_symm x y := (reflectionForm_sesquilinear M μ).1 x.toPosObs y.toPosObs
  re_inner_nonneg x := μ.siteRP x.toPosObs
  add_left x y z := (reflectionForm_sesquilinear M μ).2.1 x.toPosObs y.toPosObs z.toPosObs
  smul_left x y r := (reflectionForm_sesquilinear M μ).2.2 r x.toPosObs y.toPosObs

/-- The seminorm `‖F‖ = √⟨F, F⟩`. -/
instance PosObsSpace.instSeminormedAddCommGroup (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : SeminormedAddCommGroup (PosObsSpace M μ) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (PosObsSpace M μ) _ _ _ (reflectionCore M μ)

instance PosObsSpace.instInnerProductSpace (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : InnerProductSpace ℂ (PosObsSpace M μ) :=
  InnerProductSpace.ofCore (reflectionCore M μ)

theorem posObsSpace_norm_sq (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (x : PosObsSpace M μ) :
    ‖x‖ ^ 2 = (reflectionForm M μ x.toPosObs x.toPosObs).re := by
  have h : inner ℂ x x = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
  have hre := congrArg Complex.re h
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre.symm

/-- The Hilbert space of the state `μ`: the observables modulo those of seminorm zero, completed. -/
abbrev ReflectionHilbert (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) := UniformSpace.Completion (SeparationQuotient (PosObsSpace M μ))

/-- The map `F ↦ [F]` from observables to vectors of the Hilbert space. -/
def embedPosObs (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : PosObsSpace M μ →L[ℂ] ReflectionHilbert M μ :=
  let mkCLM : PosObsSpace M μ →L[ℂ] SeparationQuotient (PosObsSpace M μ) :=
    { toFun := SeparationQuotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := SeparationQuotient.continuous_mk }
  (UniformSpace.Completion.toComplL (S := ℂ)).comp mkCLM

theorem embedPosObs_norm (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (x : PosObsSpace M μ) : ‖embedPosObs M μ x‖ = ‖x‖ := by
  change ‖(↑(SeparationQuotient.mk x) : ReflectionHilbert M μ)‖ = ‖x‖
  rw [UniformSpace.Completion.norm_coe, SeparationQuotient.norm_mk]

/-- Used in `shiftQuotMap` and `geffQuotMap`: a linear map of the observables that does not increase the seminorm takes observables with
the same class to observables with the same class. -/
theorem embedPosObs_congr (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (T : PosObs M →ₗ[ℂ] PosObs M)
    (hT : ∀ x : PosObsSpace M μ, ‖(PosObsSpace.ofPosObs (T x.toPosObs) : PosObsSpace M μ)‖ ≤ ‖x‖)
    (x y : PosObsSpace M μ) (hxy : Inseparable x y) :
    embedPosObs M μ (PosObsSpace.ofPosObs (T x.toPosObs)) = embedPosObs M μ (PosObsSpace.ofPosObs (T y.toPosObs)) := by
  have hmk : SeparationQuotient.mk x = SeparationQuotient.mk y := SeparationQuotient.mk_eq_mk.mpr hxy
  have hdiff : SeparationQuotient.mk (x - y) = 0 := by
    change SeparationQuotient.mk x - SeparationQuotient.mk y = 0
    rw [hmk, sub_self]
  have hnorm0 : ‖x - y‖ = 0 := by
    rw [← SeparationQuotient.norm_mk (x - y), hdiff, norm_zero]
  have hsub : ‖(PosObsSpace.ofPosObs (T (x - y).toPosObs) : PosObsSpace M μ)‖ = 0 :=
    le_antisymm (hnorm0 ▸ hT (x - y)) (norm_nonneg _)
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, embedPosObs_norm]
  have hEq : (PosObsSpace.ofPosObs (T x.toPosObs) - PosObsSpace.ofPosObs (T y.toPosObs) : PosObsSpace M μ) =
      PosObsSpace.ofPosObs (T (x - y).toPosObs) := (map_sub T x.toPosObs y.toPosObs).symm
  rw [hEq, hsub]

/-! ## 6. The transfer operator -/

/-- Symmetry of the time shift `τ` under the reflection form: `B_μ(τ F, G) = B_μ(F, τ G)`. -/
theorem reflectionForm_shift_symm (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (F G : PosObs M) :
    reflectionForm M μ (shiftPosObs M F) G = reflectionForm M μ F (shiftPosObs M G) := by
  unfold reflectionForm
  have hmeas : Measurable (fun ω => star ((shiftPosObs M F).toFun (siteReflect ω)) * G.toFun ω) :=
    (continuous_star.measurable.comp ((shiftPosObs M F).meas.comp (measurable_siteReflect M))).mul G.meas
  have hEq : ∫ ω, star ((shiftPosObs M F).toFun (siteReflect ω)) * G.toFun ω ∂μ.measure =
      ∫ ω, star ((shiftPosObs M F).toFun (siteReflect ω)) * G.toFun ω
        ∂(Measure.map (shiftLattice 1 0) μ.measure) := by
    rw [μ.transInv 1 0]
  rw [hEq, integral_map (measurable_shiftLattice M 1 0).aemeasurable hmeas.aestronglyMeasurable]
  congr 1; funext η
  have hshift : shiftLattice 1 0 (siteReflect (shiftLattice 1 0 η)) = siteReflect η := by
    funext x
    simp only [shiftLattice, siteReflect]
    have hcoord : -(x.1 + 1) + 1 = -x.1 := by omega
    rw [hcoord, add_zero, add_zero]
  change star (F.toFun (shiftLattice 1 0 (siteReflect (shiftLattice 1 0 η)))) *
      G.toFun (shiftLattice 1 0 η) = _
  rw [hshift]
  rfl

/-- Iterates of `τ` stay uniformly bounded in the reflection form by `‖F‖_∞²`. -/
theorem reflectionForm_shift_bdd (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (F : PosObs M) :
    ∃ C : ℝ, ∀ k : ℕ,
      (reflectionForm M μ ((shiftPosObs M)^[k] F) ((shiftPosObs M)^[k] F)).re ≤ C := by
  rcases F.bdd with ⟨CF, hCF, hFb⟩
  refine ⟨CF ^ 2, fun k => ?_⟩
  have hiter_bdd : ∀ n : ℕ, BoundedObs CF ((shiftPosObs M)^[n] F).toFun := by
    intro n
    induction n with
    | zero => exact hFb
    | succ n ih =>
      intro ω
      rw [Function.iterate_succ_apply']
      exact ih (shiftLattice 1 0 ω)
  have hle : ‖reflectionForm M μ ((shiftPosObs M)^[k] F) ((shiftPosObs M)^[k] F)‖ ≤ CF ^ 2 := by
    unfold reflectionForm
    calc ‖∫ ω, star (((shiftPosObs M)^[k] F).toFun (siteReflect ω)) *
            ((shiftPosObs M)^[k] F).toFun ω ∂μ.measure‖
        ≤ ∫ ω, ‖star (((shiftPosObs M)^[k] F).toFun (siteReflect ω)) *
            ((shiftPosObs M)^[k] F).toFun ω‖ ∂μ.measure := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, CF ^ 2 ∂μ.measure := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _)
          refine Filter.Eventually.of_forall fun ω => ?_
          dsimp only
          rw [norm_mul, norm_star, sq]
          exact mul_le_mul (hiter_bdd k _) (hiter_bdd k _) (norm_nonneg _) hCF
      _ = CF ^ 2 := by simp
  exact le_trans (Complex.re_le_norm _) hle

/-- Section 5.2 of the paper, used in `transferOp`: the time shift does not increase the seminorm. -/
theorem shiftPosObs_contraction (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (x : PosObsSpace M μ) :
    ‖(PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs) : PosObsSpace M μ)‖ ≤ ‖x‖ := by
  let τ : PosObsSpace M μ →ₗ[ℂ] PosObsSpace M μ := shiftPosObs M
  have hτ_symm : ∀ y z : PosObsSpace M μ, inner ℂ (τ y) z = inner ℂ y (τ z) :=
    fun y z => reflectionForm_shift_symm M μ y.toPosObs z.toPosObs
  set a : ℕ → ℝ := fun k => ‖τ^[k] x‖ ^ 2
  have ha0 : ∀ k, 0 ≤ a k := fun k => sq_nonneg _
  have hac : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2) := by
    intro k
    set y := τ^[k] x
    have hy1 : τ^[k + 1] x = τ y := Function.iterate_succ_apply' τ k x
    have hy2 : τ^[k + 2] x = τ (τ y) := by
      rw [Function.iterate_succ_apply', hy1]
    change (‖τ^[k + 1] x‖ ^ 2) ^ 2 ≤ ‖τ^[k] x‖ ^ 2 * ‖τ^[k + 2] x‖ ^ 2
    rw [hy1, hy2]
    have hinner : (‖τ y‖ : ℂ) ^ 2 = inner ℂ y (τ (τ y)) := by
      rw [← hτ_symm y (τ y)]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (τ y)).symm
    have hcs := norm_inner_le_norm (𝕜 := ℂ) y (τ (τ y))
    have hnorm_eq : ‖inner ℂ y (τ (τ y))‖ = ‖τ y‖ ^ 2 := by
      rw [← hinner, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hnorm_eq] at hcs
    nlinarith [norm_nonneg y, norm_nonneg (τ y), norm_nonneg (τ (τ y))]
  rcases reflectionForm_shift_bdd M μ x.toPosObs with ⟨C, hC⟩
  have hbdd : ∀ k, a k ≤ C := by
    intro k
    have hk_eq : (τ^[k] x).toPosObs = (shiftPosObs M)^[k] x.toPosObs := by
      induction k with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change shiftPosObs M (τ^[n] x).toPosObs = _
        rw [ih]
    change ‖τ^[k] x‖ ^ 2 ≤ C
    rw [posObsSpace_norm_sq, hk_eq]
    exact hC k
  have hle_sq : a 1 ≤ a 0 := by
    by_cases h0 : a 0 = 0
    · have h1 := hac 0
      rw [h0, zero_mul] at h1
      nlinarith [ha0 1]
    · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha0 0) (Ne.symm h0)
      by_contra hgt
      push Not at hgt
      have hmono : ∀ n : ℕ, 0 < a n ∧ a 1 * a n ≤ a 0 * a (n + 1) := by
        intro n
        induction n with
        | zero => exact ⟨ha0_pos, by linarith⟩
        | succ m ih =>
          have ham1 : 0 < a (m + 1) := by nlinarith [ih.1, ih.2]
          refine ⟨ham1, ?_⟩
          have hstep := hac m
          have hmul : a 1 * a m * a (m + 1) ≤ a 0 * a m * a (m + 2) := by
            calc a 1 * a m * a (m + 1) = (a 1 * a m) * a (m + 1) := by ring
              _ ≤ (a 0 * a (m + 1)) * a (m + 1) :=
                  mul_le_mul_of_nonneg_right ih.2 (le_of_lt ham1)
              _ = a 0 * a (m + 1) ^ 2 := by ring
              _ ≤ a 0 * (a m * a (m + 2)) :=
                  mul_le_mul_of_nonneg_left hstep (le_of_lt ha0_pos)
              _ = a 0 * a m * a (m + 2) := by ring
          nlinarith [ih.1]
      have hpow : ∀ k : ℕ, a 0 * (a 1 / a 0) ^ k ≤ a k := by
        intro k
        induction k with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          have h1 : a 0 * ((a 1 / a 0) ^ n * (a 1 / a 0)) =
              (a 0 * (a 1 / a 0) ^ n) * (a 1 / a 0) := by ring
          rw [h1]
          have h2 : (a 0 * (a 1 / a 0) ^ n) * (a 1 / a 0) ≤ a n * (a 1 / a 0) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
          have h3 : a n * (a 1 / a 0) ≤ a (n + 1) := by
            rw [mul_div_assoc', div_le_iff₀ ha0_pos]
            linarith [(hmono n).2]
          exact le_trans h2 h3
      set d : ℝ := a 1 / a 0 - 1
      have hd_pos : 0 < d := by
        dsimp only [d]
        have : 1 < a 1 / a 0 := (one_lt_div ha0_pos).mpr hgt
        linarith
      set k : ℕ := Nat.ceil (max 0 C / (a 0 * d)) + 1
      have hbern : 1 + (k : ℝ) * d ≤ (1 + d) ^ k :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ d) k
      have h1d : 1 + d = a 1 / a 0 := by dsimp only [d]; ring
      rw [h1d] at hbern
      have hk_gt : max 0 C / (a 0 * d) < (k : ℝ) := by
        dsimp only [k]
        have := Nat.le_ceil (max 0 C / (a 0 * d))
        push_cast; linarith
      have hmul_gt : max 0 C < (k : ℝ) * (a 0 * d) :=
        (div_lt_iff₀ (mul_pos ha0_pos hd_pos)).mp hk_gt
      have hC_le : C ≤ max 0 C := le_max_right _ _
      have h3 : a 0 * (1 + (k : ℝ) * d) ≤ a 0 * (a 1 / a 0) ^ k :=
        mul_le_mul_of_nonneg_left hbern (le_of_lt ha0_pos)
      have h4 := hpow k
      have h5 := hbdd k
      nlinarith
  change ‖τ x‖ ≤ ‖x‖
  have ha1 : a 1 = ‖τ x‖ ^ 2 := rfl
  have ha0' : a 0 = ‖x‖ ^ 2 := rfl
  nlinarith [norm_nonneg (τ x), norm_nonneg x]

/-- The time shift `[F] ↦ [τ F]` on classes of observables. -/
def shiftQuotMap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : SeparationQuotient (PosObsSpace M μ) → ReflectionHilbert M μ :=
  SeparationQuotient.lift (fun x : PosObsSpace M μ => embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs)))
    (embedPosObs_congr M μ (shiftPosObs M) (shiftPosObs_contraction M μ))

/-- The same map as a continuous linear map of norm at most one. -/
def shiftQuotCLM (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ :=
  LinearMap.mkContinuous
    { toFun := shiftQuotMap M μ
      map_add' := fun q₁ q₂ => by
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
        obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
        exact (congrArg (embedPosObs M μ) (map_add (shiftPosObs M) x.toPosObs y.toPosObs)).trans (map_add (embedPosObs M μ) _ _)
      map_smul' := fun c q => by
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
        exact (congrArg (embedPosObs M μ) (map_smul (shiftPosObs M) c x.toPosObs)).trans (map_smul (embedPosObs M μ) _ _) }
    1
    (fun q => by
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
      rw [one_mul, SeparationQuotient.norm_mk]
      exact (embedPosObs_norm M μ _).trans_le (shiftPosObs_contraction M μ x))

/-- The transfer operator `T` on the Hilbert space of `μ`, the continuous extension of `[F] ↦ [τ F]` (Section 5.2). -/
def transferOp (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : ReflectionHilbert M μ →L[ℂ] ReflectionHilbert M μ :=
  (shiftQuotCLM M μ).extend
    (UniformSpace.Completion.toComplL (S := ℂ) : SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ)

/-! ## 7. The action of `G_eff` on the Hilbert space and the symmetry sectors -/

/-- Under `IsGeffInvariant M μ`, `geffActPosObs M q` preserves `reflectionForm`. -/
theorem reflectionForm_geff_inv (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G) (F G : PosObs M) :
    reflectionForm M μ (geffActPosObs M q F) (geffActPosObs M q G) =
      reflectionForm M μ F G := by
  unfold reflectionForm
  rcases F.supp with ⟨AF, _, hFAF⟩
  rcases G.supp with ⟨AG, _, hGAG⟩
  rcases F.bdd with ⟨CF, hCF, hFb⟩
  rcases G.bdd with ⟨CG, hCG, hGb⟩
  classical
  let H : LocalObs M.G := fun ω => star (F.toFun (siteReflect ω)) * G.toFun ω
  have hH_meas : Measurable H :=
    (continuous_star.measurable.comp (F.meas.comp (measurable_siteReflect M))).mul G.meas
  have hH_supp : SupportedOn (AF.image (fun x => (-x.1, x.2)) ∪ AG) H := by
    intro ω₁ ω₂ h
    dsimp only [H]
    have h1 : F.toFun (siteReflect ω₁) = F.toFun (siteReflect ω₂) := by
      apply hFAF
      intro x hx
      exact h (-x.1, x.2) (Finset.mem_union_left AG (Finset.mem_image_of_mem _ hx))
    have h2 : G.toFun ω₁ = G.toFun ω₂ := by
      apply hGAG
      intro x hx
      exact h x (Finset.mem_union_right _ hx)
    rw [h1, h2]
  have hH_bdd : BoundedObs (CF * CG) H := fun ω => by
    dsimp only [H]
    rw [norm_mul, norm_star]
    exact mul_le_mul (hFb _) (hGb _) (norm_nonneg _) hCF
  have hcomm : ∀ ω, siteReflect (effectiveActConfig q⁻¹ ω) =
      effectiveActConfig q⁻¹ (siteReflect ω) := fun _ => rfl
  have hfun : (fun ω => star ((geffActPosObs M q F).toFun (siteReflect ω)) *
      (geffActPosObs M q G).toFun ω) = fun ω => H (effectiveActConfig q⁻¹ ω) := by
    funext ω
    dsimp only [H, geffActPosObs, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hcomm ω]
  rw [hfun]
  exact hInv q⁻¹ _ H (CF * CG) hH_meas hH_supp hH_bdd

/-- Used in `geffOp`: in an invariant state the action of `G_eff` on observables does not change the seminorm. -/
theorem geffActPosObs_norm (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G)
    (x : PosObsSpace M μ) : ‖(PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs) : PosObsSpace M μ)‖ = ‖x‖ := by
  have h1 := posObsSpace_norm_sq M μ (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs))
  have h2 := posObsSpace_norm_sq M μ x
  have h3 : (reflectionForm M μ (geffActPosObs M q x.toPosObs) (geffActPosObs M q x.toPosObs)).re =
      (reflectionForm M μ x.toPosObs x.toPosObs).re := congrArg Complex.re (reflectionForm_geff_inv M μ hInv q _ _)
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  exact h1.trans (h3.trans h2.symm)

/-- The action `[F] ↦ [q · F]` on classes of observables. -/
def geffQuotMap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G) :
    SeparationQuotient (PosObsSpace M μ) → ReflectionHilbert M μ :=
  SeparationQuotient.lift (fun x : PosObsSpace M μ => embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs)))
    (embedPosObs_congr M μ (geffActPosObs M q) fun x => (geffActPosObs_norm M μ hInv q x).le)

/-- The same map as a continuous linear map. -/
def geffQuotCLM (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G) :
    SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ :=
  LinearMap.mkContinuous
    { toFun := geffQuotMap M μ hInv q
      map_add' := fun s₁ s₂ => by
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk s₁
        obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk s₂
        exact (congrArg (embedPosObs M μ) (map_add (geffActPosObs M q) x.toPosObs y.toPosObs)).trans (map_add (embedPosObs M μ) _ _)
      map_smul' := fun c s => by
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk s
        exact (congrArg (embedPosObs M μ) (map_smul (geffActPosObs M q) c x.toPosObs)).trans (map_smul (embedPosObs M μ) _ _) }
    1
    (fun s => by
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk s
      rw [one_mul, SeparationQuotient.norm_mk]
      exact (embedPosObs_norm M μ _).trans_le (geffActPosObs_norm M μ hInv q x).le)

/-- The operator of `q` on the Hilbert space of an invariant state, the continuous extension of `[F] ↦ [q · F]`. -/
def geffOp (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G) :
    ReflectionHilbert M μ →L[ℂ] ReflectionHilbert M μ :=
  (geffQuotCLM M μ hInv q).extend
    (UniformSpace.Completion.toComplL (S := ℂ) : SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ)

/-- The subspace of the vectors that are invariant under `G_eff`. -/
def H_inv (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure) : Submodule ℂ (ReflectionHilbert M μ) where
  carrier := {v | ∀ q : EffectiveGroup M.G, geffOp M μ hInv q v = v}
  add_mem' := fun ha hb q => by rw [map_add, ha q, hb q]
  zero_mem' := fun q => map_zero _
  smul_mem' := fun c _ hx q => by rw [map_smul, hx q]
/-- The charged subspace, the orthogonal complement of the invariant vectors. -/
def H_charged (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure) : Submodule ℂ (ReflectionHilbert M μ) :=
  (H_inv M μ hInv)ᗮ
/-- The subspace of the vectors that are invariant under all left multiplications, the classes of `(g, 1)`. -/
def H_left_inv (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure) : Submodule ℂ (ReflectionHilbert M μ) where
  carrier := {v | ∀ g : M.G, geffOp M μ hInv (QuotientGroup.mk (g, 1)) v = v}
  add_mem' := fun ha hb g => by rw [map_add, ha g, hb g]
  zero_mem' := fun g => map_zero _
  smul_mem' := fun c _ hx g => by rw [map_smul, hx g]
/-- The orthogonal complement of the left-invariant vectors. -/
def H_left_charged (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure) :
    Submodule ℂ (ReflectionHilbert M μ) := (H_left_inv M μ hInv)ᗮ
/-- The sector of the type `π`: the closed span of the images of all linear maps from `V_π` to the Hilbert space that commute with
the action of `G_eff`. -/
def H_sector (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure) (π : EffectiveIrrep M) :
    Submodule ℂ (ReflectionHilbert M μ) :=
  (Submodule.span ℂ {w : ReflectionHilbert M μ | ∃ (Φ : π.V →ₗ[ℂ] ReflectionHilbert M μ) (v : π.V),
    (∀ q u, Φ (π.rep q u) = geffOp M μ hInv q (Φ u)) ∧ Φ v = w}).topologicalClosure

/-! ## 8. Gaps and uniform limits -/

/-- The norm `‖T|_K‖` of an operator `T` on a subspace `K`. -/
def restrictedOpNorm {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] (T : ℋ →L[ℂ] ℋ) (K : Submodule ℂ ℋ) : ℝ :=
  ‖T.comp K.subtypeL‖
/-- The mass gap `-log r` that belongs to a norm `r`. In Lean `log 0 = 0`. For the sectors, clause (c) of the main theorem gives
`0 < r < 1`. For the two complements, WHAT_TO_READ.md has the reason why `0 < r < 1` holds there, too. -/
def spectralGap (opNorm : ℝ) : ℝ := -Real.log opNorm
/-- The gap `m_π = -log ‖T|_{H_π}‖` in the sector of `π`. A state that is not invariant gets the value `0`. For the groups of the main
theorem and `β > 0` there is no such state, given `LiuStatements` (first clause there). -/
def sectorGap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (π : EffectiveIrrep M) : ℝ :=
  open Classical in
  if hInv : IsGeffInvariant M μ.measure then spectralGap (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) else 0
/-- The gap on the charged subspace. -/
def chargedGap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : ℝ :=
  open Classical in
  if hInv : IsGeffInvariant M μ.measure then spectralGap (restrictedOpNorm (transferOp M μ) (H_charged M μ hInv)) else 0
/-- The gap on the orthogonal complement of the left-invariant vectors. -/
def leftChargedGap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : ℝ :=
  open Classical in
  if hInv : IsGeffInvariant M μ.measure then spectralGap (restrictedOpNorm (transferOp M μ) (H_left_charged M μ hInv)) else 0
/-- `f β s` tends to `L` as `β → ∞`, uniformly in `s`: for every `ε` there is one threshold `β₀` for all `s`. -/
def TendstoUniformlyAtTop {State : ℝ → Type*} (f : ∀ β, State β → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀, ∀ s : State β, |f β s - L| < ε

/-! ## 9. Pinned squares and the results of Liu that are taken as a hypothesis -/

/-- The sites `{0, …, R} × {0, …, R}` of the square of side `R`. -/
def cellSites (R : ℕ) : Finset LatticeSite := Finset.Icc (0 : ℤ) (R : ℤ) ×ˢ Finset.Icc (0 : ℤ) (R : ℤ)
/-- The sites on the boundary of the square. -/
def cellBoundary (R : ℕ) : Finset LatticeSite := (cellSites R).filter (fun p => p.1 = 0 ∨ p.1 = (R : ℤ) ∨ p.2 = 0 ∨ p.2 = (R : ℤ))
/-- The sites in the interior of the square. -/
def cellInterior (R : ℕ) : Finset LatticeSite := cellSites R \ cellBoundary R
/-- The horizontal edges of the square, each given by its left end. -/
def cellHorizEdges (R : ℕ) : Finset LatticeSite := Finset.Ico (0 : ℤ) (R : ℤ) ×ˢ Finset.Icc (0 : ℤ) (R : ℤ)
/-- The vertical edges of the square, each given by its lower end. -/
def cellVertEdges (R : ℕ) : Finset LatticeSite := Finset.Icc (0 : ℤ) (R : ℤ) ×ˢ Finset.Ico (0 : ℤ) (R : ℤ)
/-- The weight of a horizontal edge: `1/2` on the boundary of the square, `1` inside. -/
def horizEdgeWeight (R : ℕ) (p : LatticeSite) : ℝ := if p.2 = 0 ∨ p.2 = (R : ℤ) then (1 / 2 : ℝ) else 1
/-- The weight of a vertical edge: `1/2` on the boundary of the square, `1` inside. -/
def vertEdgeWeight (R : ℕ) (p : LatticeSite) : ℝ := if p.1 = 0 ∨ p.1 = (R : ℤ) then (1 / 2 : ℝ) else 1

/-- A pinned square of side `R`: prescribed spins on the boundary and real couplings of the edges of absolute value at most `β`. -/
structure PinnedCellData (M : PCMGroupRep) (β : ℝ) (R : ℕ) where
  pinValues : LatticeSite → M.G
  horizCoupling : LatticeSite → ℝ
  vertCoupling : LatticeSite → ℝ
  horiz_bound : ∀ p, |horizCoupling p| ≤ β
  vert_bound : ∀ p, |vertCoupling p| ≤ β

/-- The configuration with the spins `η` in the interior and the prescribed spins everywhere else. -/
def PinnedCellData.extendConfig {M : PCMGroupRep} {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) (η : {x // x ∈ cellInterior R} → M.G) : LatticeConfig M.G :=
  fun x => if hx : x ∈ cellInterior R then η ⟨x, hx⟩ else C.pinValues x
/-- The Boltzmann weight of the pinned square. -/
def pinnedCellBoltzmann (M : PCMGroupRep) {β : ℝ} {R : ℕ} (C : PinnedCellData M β R) (η : {x // x ∈ cellInterior R} → M.G) : ℝ :=
  let ω := C.extendConfig η
  Real.exp (
    (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C.horizCoupling p * M.interaction (ω p) (ω (p.1 + 1, p.2))) +
    (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C.vertCoupling p * M.interaction (ω p) (ω (p.1, p.2 + 1))))
/-- The partition function of the pinned square. -/
def pinnedCellZ (M : PCMGroupRep) {β : ℝ} {R : ℕ} (C : PinnedCellData M β R) : ℝ :=
  ∫ η : {x // x ∈ cellInterior R} → M.G, pinnedCellBoltzmann M C η ∂(M.productHaar {x // x ∈ cellInterior R})
/-- The expectation of `f` in the pinned square, for a bounded measurable function `f`. -/
def pinnedCellExpect (M : PCMGroupRep) {β : ℝ} {R : ℕ} (C : PinnedCellData M β R) (f : LatticeConfig M.G → ℝ) : ℝ :=
  (pinnedCellZ M C)⁻¹ *
    ∫ η : {x // x ∈ cellInterior R} → M.G, pinnedCellBoltzmann M C η * f (C.extendConfig η) ∂(M.productHaar {x // x ∈ cellInterior R})
/-- The current of a constant field with the horizontal part `A₁` and the vertical part `A₂`, divided by the side `R`. -/
def pinnedCellCurrent (M : PCMGroupRep) {β : ℝ} {R : ℕ} (C : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) : ℝ :=
  -((1 : ℝ) / (R : ℝ)) * (
    (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C.horizCoupling p * ((M.ρ (ω p))ᴴ * A₁ * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C.vertCoupling p * ((M.ρ (ω p))ᴴ * A₂ * M.ρ (ω (p.1, p.2 + 1))).trace.re))
/-- The contact term of the same field: the matrices are replaced by their squares, and the sum is divided by `R²`. -/
def pinnedCellContact (M : PCMGroupRep) {β : ℝ} {R : ℕ} (C : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) : ℝ :=
  -((1 : ℝ) / ((R : ℝ) ^ 2)) * (
    (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C.horizCoupling p * ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C.vertCoupling p * ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re))
/-- The Hessian of the pinned square in the direction `(A₁, A₂)`: the expectation of the contact term minus the variance of the current. -/
def pinnedCellHessian (M : PCMGroupRep) {β : ℝ} {R : ℕ} (C : PinnedCellData M β R) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  let mX := pinnedCellExpect M C (pinnedCellCurrent M C A₁ A₂)
  pinnedCellExpect M C (pinnedCellContact M C A₁ A₂) - pinnedCellExpect M C (fun ω => (pinnedCellCurrent M C A₁ A₂ ω - mX) ^ 2)
/-- All values of the Hessian for pinned squares of side `R` and directions `(A₁, A₂)` in the Lie algebra with `|A₁|² + |A₂|² = 1`. -/
def pinnedCellHessianSet (M : PCMGroupRep) (β : ℝ) (R : ℕ) : Set ℝ :=
  {h : ℝ | ∃ (C : PinnedCellData M β R) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      IsInLieAlg M A₁ ∧ IsInLieAlg M A₂ ∧ frobNormSq A₁ + frobNormSq A₂ = 1 ∧ h = pinnedCellHessian M C A₁ A₂}
/-- The largest value `H` of the Hessian for pinned squares of side `R`: the supremum of the set above. For the groups of the main
theorem, `β > 0` and `R ≥ 1` this set is nonempty and bounded. For an empty or unbounded set Lean gives `0`. -/
def concretePinnedHessianSup (M : PCMGroupRep) (β : ℝ) (R : ℕ) : ℝ := sSup (pinnedCellHessianSet M β R)
/-- The current of a field that depends on the edge: `F₁` on the horizontal edges, `F₂` on the vertical ones, divided by the side `S`. -/
def pinnedCellCurrentOfField (M : PCMGroupRep) {β : ℝ} {S : ℕ} (C : PinnedCellData M β S)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) : ℝ :=
  -((1 : ℝ) / (S : ℝ)) * (
    (∑ p ∈ cellHorizEdges S, horizEdgeWeight S p * C.horizCoupling p * ((M.ρ (ω p))ᴴ * F₁ p * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    (∑ p ∈ cellVertEdges S, vertEdgeWeight S p * C.vertCoupling p * ((M.ρ (ω p))ᴴ * F₂ p * M.ρ (ω (p.1, p.2 + 1))).trace.re))

/-- The closed unit square. -/
def unitSquare : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1}
/-- The derivative of a field of matrices in the direction `v`, entry by entry. (Lean gives `0` for an entry that is not differentiable.
It is used here only for `C¹` fields.) -/
def matPartial {N : ℕ} (F : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ) (v z : ℝ × ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => fderiv ℝ (fun w => F w i j) z v

/-- **Liu, Proposition 5.1,** for fields that are `C¹` on the plane, and with `κ = repDim`. Liu's `κ` is at most as large, so this says no
more than the original. Let `F = (F₁, F₂)` be such a field, on the unit square with values in the Lie algebra, taken at the midpoints of
the edges divided by `S`. The `p`-th moment norm of its current is at most `C_p (1 + β κ) log(2 + S) ‖F‖_{C¹}` with
`‖F‖_{C¹} = sup |F| + sup |∇F|` on the unit square. Here `A` and `A'` are any upper bounds of the two suprema, and `|∇F|` is the
Euclidean norm of all partial derivatives. -/
def LiuCurrentMoments : Prop :=
  ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
  ∀ (p : ℕ), 1 ≤ p →
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (β : ℝ), 0 < β → ∀ (S : ℕ), 1 ≤ S →
      ∀ (C : PinnedCellData M β S) (F₁ F₂ : ℝ × ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ i j, ContDiff ℝ 1 fun z => F₁ z i j) →
        (∀ i j, ContDiff ℝ 1 fun z => F₂ z i j) →
        (∀ z ∈ unitSquare, IsInLieAlg M (F₁ z) ∧ IsInLieAlg M (F₂ z)) →
        ∀ (A A' : ℝ),
        (∀ z ∈ unitSquare, Real.sqrt (frobNormSq (F₁ z) + frobNormSq (F₂ z)) ≤ A) →
        (∀ z ∈ unitSquare,
          Real.sqrt (frobNormSq (matPartial F₁ (1, 0) z) + frobNormSq (matPartial F₁ (0, 1) z) +
            frobNormSq (matPartial F₂ (1, 0) z) + frobNormSq (matPartial F₂ (0, 1) z)) ≤ A') →
        (pinnedCellExpect M C (fun ω => |pinnedCellCurrentOfField M C
            (fun e => F₁ (((e.1 : ℝ) + 1 / 2) / S, (e.2 : ℝ) / S))
            (fun e => F₂ ((e.1 : ℝ) / S, ((e.2 : ℝ) + 1 / 2) / S)) ω| ^ p)) ^ (1 / (p : ℝ)) ≤
          C_p * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) * (A + A')

/-- **The only outside hypothesis of the two main theorems:** three statements based on D. Z. Liu, *Exponential decay of charged
correlations at all temperatures in two-dimensional lattice sigma models with non-Abelian symmetry* (Zenodo, 2026), for the interaction
`Re Tr(ρ(x)ᴴ ρ(y))` on the groups of `IsSimpleNonAbelianModel`. It is only a definition of type `Prop`. A theorem that uses it names it
among its hypotheses. -/
structure LiuStatements : Prop where
  /-- Liu, Proposition 5.1, see `LiuCurrentMoments`. -/
  liu_prop_5_1 : LiuCurrentMoments
  /-- **One short step**, from Section 6.9 of Liu ("Short steps", in the proof of Theorem 6.1), with Proposition 6.6. It is a printed step
  of a proof, not a numbered result. The constant `c_sh > 0` depends only on the model. For every `D ≥ 1` there is `J ≥ 1`, and for every
  `A0 ≥ 1` a number `B0_min` such that the following holds for all `B0 ≥ B0_min`, all `β > 0` and all `R ≥ 1`. Let `B = max(B0, 1 + β κ)`
  and `L = ⌈B^(11 J)⌉`. If the Hessian of all pinned squares of side `R` is at most `h` with `B^(-D) < h < A0 log B`, and
  `log(2 + R L) ≤ (8π / (c_G / 2) + 2) B`, then for the side `R L` it is at most `h - (3/4) c_sh min(h, 1)`. The paper corrects a weight
  in the proof of Liu's Proposition 6.4. The corrected bound is proved in the library for the long steps. The paper remarks at the end of
  Section 2.1 that the same correction applies to the short steps. This remark is not formalized, and the short step is taken here as Liu
  states it. -/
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
  /-- **Decay of charged observables**, Liu, Proposition 7.5, for the left action of `G`. There is `D ≥ 1` such that for every `C_D ≥ 0`
  there are `C0`, `C`, `c` and `B0_min` as follows, for all `B0 ≥ B0_min` and all `β > 0`. Let `B = max(B0, 1 + β κ)`, and let `R` be a
  side with `log R ≤ (8π / c_G) β + C_D √(B log B)` for which the Hessian of all pinned squares is at most `B^(-D)`. Then every bounded
  measurable function `F` of the spins in a set `A` of free sites with zero left average satisfies `|⟨F⟩| ≤ C |A| ‖F‖ exp(-c r / s)`,
  where `r` is a lower bound of the distance from `A` to the pinned sites and `s = R ⌈B^(D + C0)⌉`. Liu states this for the side `R_*` of
  Theorem 6.1. Here it is taken for every side with the two properties, because Liu's Section 7 uses only these. The paper makes this
  remark in Section 2.4, and it is not formalized. -/
  liu_prop_7_5 :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
      ∃ D : ℝ, 1 ≤ D ∧
        ∀ (C_D : ℝ), 0 ≤ C_D →
          ∃ C0 C c B0_min : ℝ, 0 ≤ C0 ∧ 0 < C ∧ 0 < c ∧ 16 ≤ B0_min ∧
            ∀ (B0 : ℝ), B0_min ≤ B0 →
            ∀ (β : ℝ), 0 < β →
            let B := max B0 (1 + β * (M.repDim : ℝ))
            ∀ (R : ℕ), 1 ≤ R →
              Real.log (R : ℝ) ≤ (8 * Real.pi / M.cG) * β + C_D * Real.sqrt (B * Real.log B) →
              concretePinnedHessianSup M β R ≤ B ^ (-D) →
              ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ) (F : LocalObs M.G) (normF : ℝ),
                A ⊆ G_sub.unpinned → SetsSeparatedBy A G_sub.pins r →
                Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF → HasZeroLeftAvg M F →
                ‖finVolExpect M G_sub F‖ ≤
                  C * (A.card : ℝ) * normF * Real.exp (-(c * (r : ℝ) / ((R : ℝ) * (Nat.ceil (B ^ (D + C0)) : ℝ))))

end PCMMassGap
