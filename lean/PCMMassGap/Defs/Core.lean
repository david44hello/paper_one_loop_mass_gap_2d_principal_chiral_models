-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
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

/-!
# Core Physical Definitions for Two-Dimensional Principal Chiral Model Mass Gap

Concrete compact-group, Haar-probability, nearest-neighbor Boltzmann, DLR Gibbs,
torus partition-function, `EffectiveGroup` irreducible unitary representation,
reflection-positive state, and spectral-gap structures for
*One-Loop Mass-Gap Law Proven in Every Charged Sector of 2D Principal Chiral Models*.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory

/-! ### Matrix Frobenius inner product and squared chord norm (§1, §3, §4) -/

/-- Real Frobenius inner product `Re Tr(Aᴴ B)` on `N × N` complex matrices. -/
noncomputable def frobInner {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((Aᴴ * B).trace).re

/-- Squared Frobenius norm `‖A‖_HS² = Re Tr(Aᴴ A)`. -/
noncomputable def frobNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  frobInner A A

/-- Matrix commutator `ad_X(Y) = X Y - Y X` on `N × N` complex matrices. -/
def matAd {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  X * Y - Y * X

/-- Complex trace of `Z ↦ ad_X(ad_Y(Z))` on `M_N(ℂ)` computed in the matrix-unit basis `E_{ij}`.
For `X, Y ∈ 𝔰𝔲(N)` this equals the real trace of `ad_X ∘ ad_Y` on `𝔰𝔲(N)`, since `ad_X` annihilates scalar
matrices and `𝔰𝔩_N(ℂ) = 𝔰𝔲(N) ⊕ i 𝔰𝔲(N)`. -/
def adOperatorTrace {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∑ i : Fin N, ∑ j : Fin N, matAd X (matAd Y (Matrix.single i j (1 : ℂ))) i j

/-- Membership in `𝔰𝔲(N)` (skew-Hermitian, traceless `N × N` complex matrices). -/
def IsInSuN {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Xᴴ = -X ∧ X.trace = 0

/-! ### Compact topological/Borel group + faithful unitary representation + Haar probability (§1) -/

/-- The data of a model: a nontrivial compact Hausdorff second-countable topological group `G` with its Borel
structure, a continuous faithful unitary representation `ρ` of dimension `repDim`, and two positive numbers `dim`
and `cG`. That `G` is connected, non-Abelian and simple, that `dim` is the dimension of its Lie algebra and that
`cG` is its adjoint Casimir constant is required in `IsSimpleNonAbelianModel`, not here. -/
structure PCMGroupRep where
  /-- Underlying group `G`. -/
  G : Type
  /-- Group structure on `G`. -/
  [grp : Group G]
  /-- Topology on `G`. -/
  [top : TopologicalSpace G]
  /-- Compactness of `G`. -/
  [compact : CompactSpace G]
  /-- Hausdorff separation of `G`. -/
  [t2 : T2Space G]
  /-- Second-countability of `G`. -/
  [secondCountable : SecondCountableTopology G]
  /-- Topological group structure on `G`. -/
  [isTopGrp : IsTopologicalGroup G]
  /-- Measurable space structure on `G`. -/
  [meas : MeasurableSpace G]
  /-- Borel measurability on `G`. -/
  [borel : BorelSpace G]
  /-- Nontriviality of `G` (`G` has at least one non-identity element). -/
  exists_ne_one : ∃ g : G, g ≠ 1
  /-- Dimension of the faithful unitary representation `ρ`. -/
  repDim : ℕ
  /-- Positivity of the representation dimension. -/
  repDim_pos : 0 < repDim
  /-- Faithful finite-dimensional unitary representation `ρ : G →* M_{repDim}(ℂ)`. -/
  ρ : G →* Matrix (Fin repDim) (Fin repDim) ℂ
  /-- Continuity of `ρ`. -/
  ρ_continuous : Continuous ρ
  /-- Faithfulness (injectivity) of `ρ`. -/
  ρ_faithful : Function.Injective ρ
  /-- Unitarity `ρ(g)ᴴ ρ(g) = I` for every `g ∈ G`. -/
  ρ_unitary : ∀ g : G, (ρ g)ᴴ * ρ g = 1
  /-- The number `d`, for eligible models the dimension of the Lie algebra. -/
  dim : ℕ
  /-- Positivity of `dim`. -/
  dim_pos : 0 < dim
  /-- The number `c_G`, for eligible models the adjoint Casimir constant in the trace metric `-Tr(ρ_*(X) ρ_*(Y))`. -/
  cG : ℝ
  /-- Strict positivity of `c_G`. -/
  cG_pos : 0 < cG

attribute [instance] PCMGroupRep.grp PCMGroupRep.top PCMGroupRep.compact PCMGroupRep.t2
  PCMGroupRep.secondCountable PCMGroupRep.isTopGrp PCMGroupRep.meas PCMGroupRep.borel

/-- Canonical normalized Haar probability measure `dg` on a compact group `M.G`, defined
directly via Mathlib's `MeasureTheory.Measure.haarMeasure`. -/
noncomputable def PCMGroupRep.haarProb (M : PCMGroupRep) : Measure M.G :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩

instance PCMGroupRep.haarProb_isProb (M : PCMGroupRep) : IsProbabilityMeasure M.haarProb :=
  ⟨Measure.haarMeasure_self⟩

instance PCMGroupRep.haarProb_isHaar (M : PCMGroupRep) : M.haarProb.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- Product normalized Haar probability measure `dg^{\otimes ι}` on any finite index set `ι`. -/
noncomputable def PCMGroupRep.productHaar (M : PCMGroupRep) (ι : Type*) [Fintype ι] :
    Measure (ι → M.G) :=
  Measure.pi (fun _ : ι => M.haarProb)

instance PCMGroupRep.productHaar_isProb (M : PCMGroupRep) (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (M.productHaar ι) := by
  unfold PCMGroupRep.productHaar
  infer_instance

/-- The number `λ = c_G / 4`. In the paper this is the Ricci coefficient of the trace metric. The curvature formula
is not formalized. -/
noncomputable def PCMGroupRep.ricciCoeff (M : PCMGroupRep) : ℝ :=
  M.cG / 4

/-- Leading one-loop logarithmic mass-gap coefficient `8π / c_G`. -/
noncomputable def PCMGroupRep.oneLoopCoeff (M : PCMGroupRep) : ℝ :=
  8 * Real.pi / M.cG

/-- Nearest-neighbor principal chiral interaction `Φ(x, y) = Re Tr(ρ(x)ᴴ ρ(y))`. -/
noncomputable def PCMGroupRep.interaction (M : PCMGroupRep) (x y : M.G) : ℝ :=
  frobInner (M.ρ x) (M.ρ y)

/-- Ambient Hilbert–Schmidt chord distance `δ(x, y) = ‖ρ(x) - ρ(y)‖_HS`. -/
noncomputable def PCMGroupRep.chordDist (M : PCMGroupRep) (x y : M.G) : ℝ :=
  Real.sqrt (frobNormSq (M.ρ x - M.ρ y))

/-! ### Concrete compact topological/Borel instances for `SU(N)` (`N ≥ 2`) -/

instance suN_isTopologicalGroup (N : ℕ) :
    IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin N) ℂ) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    change Continuous fun x : Matrix.specialUnitaryGroup (Fin N) ℂ => (x.1)ᴴ
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))

instance suN_compactSpace (N : ℕ) : CompactSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) := by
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

/-- Concrete defining representation of `SU(N)` (`N ≥ 2`) using Mathlib's
`Matrix.specialUnitaryGroup (Fin N) ℂ` with its compact topological-group & Borel structure,
`dim = N² - 1`, and `c_G = 2 N`. -/
noncomputable def suNGroupRep (N : ℕ) (hN : 2 ≤ N) : PCMGroupRep where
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
  exists_ne_one := by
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
  repDim := N
  repDim_pos := lt_of_lt_of_le (Nat.succ_pos 1) hN
  ρ :=
    { toFun := fun U => (U : Matrix (Fin N) (Fin N) ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  ρ_continuous := continuous_subtype_val
  ρ_faithful := Subtype.val_injective
  ρ_unitary := fun U => (Matrix.mem_unitaryGroup_iff'.mp U.prop.1)
  dim := N ^ 2 - 1
  dim_pos := by
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    omega
  cG := 2 * (N : ℝ)
  cG_pos := by
    have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos 1) hN)
    linarith

/-! ### Effective left-right symmetry group `G_eff = (G × G) / diag Z(G)` & irreps (§1, §5.3) -/

/-- Left-right action `(a, b) · u = a u b⁻¹` of `G × G` on `G`. -/
def leftRightAct {G : Type*} [Group G] (p : G × G) (u : G) : G :=
  p.1 * u * p.2⁻¹

/-- Diagonal center subgroup `diag Z(G) = {(z, z) | z ∈ Z(G)}` of `G × G`. -/
def diagCenter (G : Type*) [Group G] : Subgroup (G × G) where
  carrier := {p | p.1 = p.2 ∧ p.1 ∈ Subgroup.center G}
  mul_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨h₁, hz₁⟩ ⟨h₂, hz₂⟩
    dsimp only at h₁ h₂ hz₁ hz₂ ⊢
    exact ⟨congrArg₂ (· * ·) h₁ h₂, Subgroup.mul_mem _ hz₁ hz₂⟩
  one_mem' := ⟨rfl, Subgroup.one_mem _⟩
  inv_mem' := by
    rintro ⟨a, b⟩ ⟨h, hz⟩
    dsimp only at h hz ⊢
    exact ⟨congrArg Inv.inv h, Subgroup.inv_mem _ hz⟩

/-- `diag Z(G)` is a normal subgroup of `G × G`. -/
instance diagCenter_normal (G : Type*) [Group G] : (diagCenter G).Normal where
  conj_mem := by
    rintro ⟨a, b⟩ ⟨hab, hz⟩ ⟨g₁, g₂⟩
    dsimp only [diagCenter, Subgroup.mem_mk, Set.mem_ofPred_eq] at hab hz ⊢
    subst hab
    have h1 : g₁ * a * g₁⁻¹ = a := by
      rw [Subgroup.mem_center_iff.mp hz g₁]
      simp
    have h2 : g₂ * a * g₂⁻¹ = a := by
      rw [Subgroup.mem_center_iff.mp hz g₂]
      simp
    exact ⟨by simp [h1, h2], by simp [h1, hz]⟩

/-- Concrete effective left-right symmetry quotient group `G_eff = (G × G) ⧸ diag Z(G)`. -/
abbrev EffectiveGroup (G : Type*) [Group G] := (G × G) ⧸ diagCenter G

/-- Induced faithful action of `EffectiveGroup G` on `G`. -/
def effectiveAct {G : Type*} [Group G] (q : EffectiveGroup G) (u : G) : G :=
  Quotient.liftOn' q (fun p => leftRightAct p u) (by
    intro p₁ p₂ hrel
    have hmem : p₁⁻¹ * p₂ ∈ diagCenter G := (QuotientGroup.leftRel_apply).mp hrel
    have h1 : p₁.1⁻¹ * p₂.1 = p₁.2⁻¹ * p₂.2 := hmem.1
    have h2 : p₁.1⁻¹ * p₂.1 ∈ Subgroup.center G := hmem.2
    have hcomm := Subgroup.mem_center_iff.mp h2 u
    dsimp only [leftRightAct]
    calc p₁.1 * u * p₁.2⁻¹
        = p₁.1 * (u * (p₁.1⁻¹ * p₂.1) * (p₁.1⁻¹ * p₂.1)⁻¹) * p₁.2⁻¹ := by
            simp [mul_assoc]
      _ = p₁.1 * ((p₁.1⁻¹ * p₂.1) * u * (p₁.2⁻¹ * p₂.2)⁻¹) * p₁.2⁻¹ := by
            rw [← hcomm, h1]
      _ = p₂.1 * u * p₂.2⁻¹ := by
            simp [mul_assoc])

/-- Action of `EffectiveGroup G` on lattice configurations `(q · ω)(x) = effectiveAct q (ω x)`. -/
def effectiveActConfig {G : Type*} [Group G] (q : EffectiveGroup G) (ω : (ℤ × ℤ) → G) :
    (ℤ × ℤ) → G :=
  fun x => effectiveAct q (ω x)

/-- Continuous finite-dimensional complex irreducible unitary representation `π` of
`EffectiveGroup M.G` (`§1`, `§5.2`, `§5.3`). -/
structure EffectiveIrrep (M : PCMGroupRep) where
  /-- Representation Hilbert space `V_π`. -/
  V : Type
  [normedV : NormedAddCommGroup V]
  [innerV : InnerProductSpace ℂ V]
  [finDimV : FiniteDimensional ℂ V]
  /-- Nonzero dimension (`V_π ≠ 0`). -/
  nontrivialV : Nontrivial V
  /-- Unitary representation homomorphism `ρ_π : G_eff →* U(V_π)`. -/
  rep : EffectiveGroup M.G →* (V →ₗᵢ[ℂ] V)
  /-- Continuity of orbit maps `q ↦ ρ_π(q) v`. -/
  rep_continuous : ∀ v : V, Continuous (fun q : EffectiveGroup M.G => rep q v)
  /-- Irreducibility: every `G_eff`-invariant subspace of `V_π` is `⊥` or `⊤`. -/
  irreducible : ∀ W : Submodule ℂ V, (∀ q, ∀ v ∈ W, rep q v ∈ W) → W = ⊥ ∨ W = ⊤

attribute [instance] EffectiveIrrep.normedV EffectiveIrrep.innerV EffectiveIrrep.finDimV
  EffectiveIrrep.nontrivialV

/-- An irreducible representation `π` of `G_eff` is nontrivial iff some `q ∈ G_eff` acts
non-identically on `V_π`. -/
def EffectiveIrrep.IsNontrivial {M : PCMGroupRep} (π : EffectiveIrrep M) : Prop :=
  ∃ (q : EffectiveGroup M.G) (v : π.V), π.rep q v ≠ v

/-- Actual product Haar `L²` norm squared `∫_{G^k} ‖f(u)‖² dg^{\otimes k}` (§5.3, Lemma 5.2). -/
noncomputable def haarL2Sq (M : PCMGroupRep) {k : ℕ} (f : (Fin k → M.G) → ℂ) : ℝ :=
  ∫ u : Fin k → M.G, ‖f u‖ ^ 2 ∂(M.productHaar (Fin k))

/-- Matrix-entry polynomial `*-subalgebra` of `C(Fin k → M.G, ℂ)` generated by the coordinate
matrix entries `u ↦ M.ρ (u i) a b`. Every element is smooth on the Lie group `G^k` and
chord-Lipschitz in `M.chordDist`. -/
noncomputable def matrixPolySubalgebra (M : PCMGroupRep) (k : ℕ) :
    StarSubalgebra ℂ C(Fin k → M.G, ℂ) :=
  let gen : Set C(Fin k → M.G, ℂ) :=
    {f : C(Fin k → M.G, ℂ) |
      ∃ (i : Fin k) (a b : Fin M.repDim),
        (∀ u, f u = M.ρ (u i) a b) ∨ (∀ u, f u = star (M.ρ (u i) a b))}
  { toSubalgebra := Algebra.adjoin ℂ gen
    star_mem' := by
      intro x hx
      refine Algebra.adjoin_induction
        (p := fun y _ => star y ∈ Algebra.adjoin ℂ gen)
        ?_ ?_ ?_ ?_ hx
      · rintro f ⟨i, a, b, h | h⟩
        · refine Algebra.subset_adjoin ⟨i, a, b, Or.inr fun u => ?_⟩
          simp [h u]
        · refine Algebra.subset_adjoin ⟨i, a, b, Or.inl fun u => ?_⟩
          simp [h u]
      · intro r
        have h1 : star (algebraMap ℂ C(Fin k → M.G, ℂ) r) =
            algebraMap ℂ C(Fin k → M.G, ℂ) (star r) := by
          ext u; rfl
        rw [h1]
        exact Subalgebra.algebraMap_mem _ _
      · intro a b _ _ ha hb
        rw [star_add]
        exact Subalgebra.add_mem _ ha hb
      · intro a b _ _ ha hb
        rw [star_mul, mul_comm]
        exact Subalgebra.mul_mem _ ha hb }

/-- Exact type realization predicate for Lemma 5.2: `f : G^k → ℂ` lies in the image of a
`G_eff`-equivariant intertwiner `Φ : π.V →ₗ[ℂ] C(Fin k → M.G, ℂ)` landing in the smooth
matrix-entry polynomial algebra `matrixPolySubalgebra M k`. -/
def TransformsAsType (M : PCMGroupRep) {k : ℕ} (π : EffectiveIrrep M)
    (f : (Fin k → M.G) → ℂ) : Prop :=
  ∃ (Φ : π.V →ₗ[ℂ] C(Fin k → M.G, ℂ)) (v₀ : π.V),
    (∀ u, f u = Φ v₀ u) ∧
    (∀ v, Φ v ∈ matrixPolySubalgebra M k) ∧
    (∀ q v u, Φ (π.rep q v) u = Φ v (fun i => effectiveAct q⁻¹ (u i)))

/-- Concrete normalized realization of an irreducible type `π` of `G_eff` on `G^k`
(§5.3, Lemma 5.2), with actual `EffectiveGroup` intertwiner and actual product Haar `L²` norm `1`. -/
structure TypeRealization (M : PCMGroupRep) (π : EffectiveIrrep M) where
  /-- Number of separated copies `k ≥ 1` of `G`. -/
  k : ℕ
  hk : 1 ≤ k
  /-- Smooth matrix-entry polynomial function `f : G^k → ℂ`. -/
  f : (Fin k → M.G) → ℂ
  /-- Pointwise supremum bound `supNorm ≥ 1` (`‖f(u)‖ ≤ supNorm`). -/
  supNorm : ℝ
  hsup : 1 ≤ supNorm
  hbound : ∀ u : Fin k → M.G, ‖f u‖ ≤ supNorm
  /-- Chord Lipschitz constant `L_f ≥ 0` on `G^k`. -/
  lipConst : ℝ
  hlip_nonneg : 0 ≤ lipConst
  hlip : ∀ u v : Fin k → M.G,
    ‖f u - f v‖ ≤ lipConst * ∑ i : Fin k, M.chordDist (u i) (v i)
  /-- Actual unit normalized product Haar `L²` norm `∫_{G^k} ‖f‖² dg^{\otimes k} = 1`. -/
  hhaar : haarL2Sq M f = 1
  /-- Genuine `G_eff`-intertwiner realization in `matrixPolySubalgebra M k`. -/
  htype : TransformsAsType M π f

/-! ### Square lattice `ℤ²`, finite-volume Boltzmann measures, and DLR Gibbs states (§2, §5) -/

/-- Sites of the two-dimensional square lattice `ℤ²`. -/
abbrev LatticeSite := ℤ × ℤ

/-- Microscopic `ℓ^∞` distance `dist(x, y) = max(|x₁ - y₁|, |x₂ - y₂|)` on `ℤ²` (§2). -/
def latticeDist (x y : LatticeSite) : ℕ :=
  max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

/-- Distance separation predicate: every `x ∈ A` and `y ∈ B` satisfy `r ≤ dist(x, y)`. -/
def SetsSeparatedBy (A B : Finset LatticeSite) (r : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, r ≤ latticeDist x y

/-- Lattice translation `(dx, dy)` on configurations `(shiftLattice dx dy ω)(x) = ω(x + (dx, dy))`. -/
def shiftLattice {G : Type*} (dx dy : ℤ) (ω : LatticeSite → G) : LatticeSite → G :=
  fun x => ω (x.1 + dx, x.2 + dy)

/-- Site reflection across the `x₁ = 0` time slice: `(θ ω)(x₁, x₂) = ω(-x₁, x₂)`. -/
def siteReflect {G : Type*} (ω : LatticeSite → G) : LatticeSite → G :=
  fun x => ω (-x.1, x.2)

/-- A spin configuration on `ℤ²` taking values in `G`. -/
abbrev LatticeConfig (G : Type) := LatticeSite → G

/-- A complex-valued observable on `ℤ²` spin configurations. -/
abbrev LocalObs (G : Type) := LatticeConfig G → ℂ

/-- Observable `F` depends only on spins in the finite subset `A ⊂ ℤ²`. -/
def SupportedOn {G : Type} (A : Finset LatticeSite) (F : LocalObs G) : Prop :=
  ∀ ω₁ ω₂ : LatticeConfig G, (∀ x ∈ A, ω₁ x = ω₂ x) → F ω₁ = F ω₂

/-- Observable `H` depends only on spins outside `Λ` (on `Λᶜ`). -/
def SupportedOutside {G : Type} (Λ : Finset LatticeSite) (H : LocalObs G) : Prop :=
  ∀ ω₁ ω₂ : LatticeConfig G, (∀ x, x ∉ Λ → ω₁ x = ω₂ x) → H ω₁ = H ω₂

/-- Pointwise supremum bound `‖F(ω)‖ ≤ M` for all configurations `ω`. -/
def BoundedObs {G : Type} (M : ℝ) (F : LocalObs G) : Prop :=
  ∀ ω : LatticeConfig G, ‖F ω‖ ≤ M

/-- Simultaneous left translation `(L_g ω)(x) = g * ω(x)` on `ℤ²`. -/
def shiftLeftConfig {G : Type} [Group G] (g : G) (ω : LatticeConfig G) : LatticeConfig G :=
  fun x => g * ω x

/-- Simultaneous right translation `(R_g ω)(x) = ω(x) * g⁻¹` on `ℤ²`. -/
def shiftRightConfig {G : Type} [Group G] (g : G) (ω : LatticeConfig G) : LatticeConfig G :=
  fun x => ω x * g⁻¹

/-- Concrete zero left Haar average: `∫_G F(L_g ω) dg = 0` for every configuration `ω` (§2). -/
def HasZeroLeftAvg (M : PCMGroupRep) (F : LocalObs M.G) : Prop :=
  ∀ ω : LatticeConfig M.G, ∫ g : M.G, F (shiftLeftConfig g ω) ∂M.haarProb = 0

/-- Concrete zero right Haar average: `∫_G F(R_g ω) dg = 0` for every configuration `ω` (§2). -/
def HasZeroRightAvg (M : PCMGroupRep) (F : LocalObs M.G) : Prop :=
  ∀ ω : LatticeConfig M.G, ∫ g : M.G, F (shiftRightConfig g ω) ∂M.haarProb = 0

/-- Concrete zero left-or-right Haar average (`§2`, Proposition 2.1, Corollary 2.2). -/
def HasZeroLeftOrRightAvg (M : PCMGroupRep) (F : LocalObs M.G) : Prop :=
  HasZeroLeftAvg M F ∨ HasZeroRightAvg M F

/-- Finite square-lattice subgraph `Λ` with arbitrary pin set `P`, arbitrary pin values
`pinValues : LatticeSite → M.G`, and signed nearest-neighbor edge couplings `|β_e| ≤ β`
(`§2`, Proposition 2.1). -/
structure FiniteSubgraphData (M : PCMGroupRep) (β : ℝ) where
  /-- Finite set of lattice sites. -/
  sites : Finset LatticeSite
  /-- Arbitrary subset of pinned sites. -/
  pins : Finset LatticeSite
  /-- Boundary / pin spin assignment on pinned sites. -/
  pinValues : LatticeSite → M.G
  /-- Signed nearest-neighbor edge couplings `β_e` of modulus at most `β`. -/
  edgeCoupling : LatticeSite → LatticeSite → ℝ
  /-- Coupling modulus bound `|β_e(x, y)| ≤ β`. -/
  coupling_bound : ∀ x y, |edgeCoupling x y| ≤ β

/-- Unpinned sites `Λ \ P` of a finite subgraph `G_sub`. -/
def FiniteSubgraphData.unpinned {M : PCMGroupRep} {β : ℝ}
    (G_sub : FiniteSubgraphData M β) : Finset LatticeSite :=
  G_sub.sites \ G_sub.pins

/-- Extend an unpinned spin assignment `η : (Λ \ P) → G` by `G_sub.pinValues` outside `Λ \ P`. -/
def FiniteSubgraphData.extendConfig {M : PCMGroupRep} {β : ℝ}
    (G_sub : FiniteSubgraphData M β) (η : {x // x ∈ G_sub.unpinned} → M.G) : LatticeConfig M.G :=
  fun x => if hx : x ∈ G_sub.unpinned then η ⟨x, hx⟩ else G_sub.pinValues x

/-- Concrete nearest-neighbor Boltzmann weight `exp(∑_{⟨x,y⟩ ⊂ Λ} β_e Φ(ω_x, ω_y))` on a finite
subgraph `G_sub`, counting each positively oriented horizontal and vertical edge inside `sites`
once (`§2`). -/
noncomputable def finVolBoltzmann (M : PCMGroupRep) {β : ℝ}
    (G_sub : FiniteSubgraphData M β) (η : {x // x ∈ G_sub.unpinned} → M.G) : ℝ :=
  let ω := G_sub.extendConfig η
  Real.exp (∑ x ∈ G_sub.sites,
    ((if (x.1 + 1, x.2) ∈ G_sub.sites then
        G_sub.edgeCoupling x (x.1 + 1, x.2) * M.interaction (ω x) (ω (x.1 + 1, x.2))
      else 0) +
     (if (x.1, x.2 + 1) ∈ G_sub.sites then
        G_sub.edgeCoupling x (x.1, x.2 + 1) * M.interaction (ω x) (ω (x.1, x.2 + 1))
      else 0)))

/-- Concrete finite-volume partition function `Z_{Λ, P, β_e} = ∫ exp(H) dλ_{Λ\P}` (`§2`). -/
noncomputable def finVolZ (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β) : ℝ :=
  ∫ η : {x // x ∈ G_sub.unpinned} → M.G,
    finVolBoltzmann M G_sub η ∂(M.productHaar {x // x ∈ G_sub.unpinned})

/-- Concrete finite-volume Boltzmann expectation `E_{Λ, P, β_e}[F]` (`§2`, Proposition 2.1). -/
noncomputable def finVolExpect (M : PCMGroupRep) {β : ℝ}
    (G_sub : FiniteSubgraphData M β) (F : LocalObs M.G) : ℂ :=
  ((finVolZ M G_sub : ℝ) : ℂ)⁻¹ *
    ∫ η : {x // x ∈ G_sub.unpinned} → M.G,
      ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * F (G_sub.extendConfig η)
      ∂(M.productHaar {x // x ∈ G_sub.unpinned})

/-- Exterior nearest-neighbor boundary `∂Λ = {y ∉ Λ | ∃ x ∈ Λ, dist_1(x, y) = 1}` of `Λ ⊂ ℤ²`. -/
def latticeBoundary (Λ : Finset LatticeSite) : Finset LatticeSite :=
  (Λ.biUnion fun x => {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}) \ Λ

/-- Standard nearest-neighbor DLR finite subgraph on `Λ ∪ ∂Λ` pinned by `ω` on `∂Λ` with uniform
coupling `β ≥ 0`. -/
def dlrSubgraph (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset LatticeSite) (ω : LatticeConfig M.G) : FiniteSubgraphData M β where
  sites := Λ ∪ latticeBoundary Λ
  pins := latticeBoundary Λ
  pinValues := ω
  edgeCoupling := fun _ _ => β
  coupling_bound := fun _ _ => by rw [abs_of_nonneg hβ]

/-- Concrete infinite-volume DLR Gibbs state at inverse temperature `β ≥ 0`: a probability
measure `μ` on `LatticeConfig M.G` satisfying the exact finite-volume nearest-neighbor
conditional Boltzmann specification for every finite region `Λ ⊂ ℤ²` (`§2`, Corollary 2.2). -/
structure IsGibbsState (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    (μ : Measure (LatticeConfig M.G)) : Prop where
  isProb : IsProbabilityMeasure μ
  dlr_eq : ∀ (Λ : Finset LatticeSite) (F H : LocalObs M.G) (normF normH : ℝ),
    Measurable F → Measurable H →
    BoundedObs normF F → BoundedObs normH H →
    SupportedOutside Λ H →
    ∫ ω, F ω * H ω ∂μ = ∫ ω, finVolExpect M (dlrSubgraph M hβ Λ ω) F * H ω ∂μ

/-- Translation invariance of a lattice probability measure `μ` under `ℤ²` shifts. -/
def IsTranslationInvariant (M : PCMGroupRep) (μ : Measure (LatticeConfig M.G)) : Prop :=
  ∀ (dx dy : ℤ), Measure.map (shiftLattice dx dy) μ = μ

/-- `G_eff`-invariance of a lattice probability measure `μ`: for every `q ∈ G_eff`,
`μ` is invariant under the simultaneous diagonal action `ω ↦ effectiveActConfig q ω` (§1, §5.2). -/
def IsGeffInvariant (M : PCMGroupRep) (μ : Measure (LatticeConfig M.G)) : Prop :=
  ∀ (q : EffectiveGroup M.G) (A : Finset LatticeSite) (F : LocalObs M.G) (normF : ℝ),
    Measurable F → SupportedOn A F → BoundedObs normF F →
    ∫ ω, F (effectiveActConfig q ω) ∂μ = ∫ ω, F ω ∂μ

/-- Coordinate directions on `ℤ²` (`e₁` = time, `e₂` = space, used in Lemma 5.1). -/
inductive CoordDir
  | time
  | space
  deriving DecidableEq

/-! ### Ordered second-derivative duality algebraic setting (§2.3) -/

/-- Commutative algebra with an additive map `E`, two derivations `Df`, `Dg` that satisfy integration by parts
against the scores `Zf`, `Zg`, and a further map `Du` without any law. No commutation relation is assumed. -/
structure OrderedDerivationSystem (A : Type*) [CommRing A] where
  E : A →+ ℂ
  Df : A → A
  Dg : A → A
  Du : A → A
  Df_add : ∀ x y, Df (x + y) = Df x + Df y
  Df_neg : ∀ x, Df (-x) = -Df x
  Df_mul : ∀ x y, Df (x * y) = Df x * y + x * Df y
  Dg_add : ∀ x y, Dg (x + y) = Dg x + Dg y
  Dg_neg : ∀ x, Dg (-x) = -Dg x
  Dg_mul : ∀ x y, Dg (x * y) = Dg x * y + x * Dg y
  Zf : A
  Zg : A
  ibp_f : ∀ F, E (Df F) = E (Zf * F)
  ibp_g : ∀ F, E (Dg F) = E (Zg * F)

/-- Higher-frequency dual test `s_i = Z(f) Z(g) - D_f Z(g)` (§2.3). -/
def OrderedDerivationSystem.si {A : Type*} [CommRing A] (S : OrderedDerivationSystem A) : A :=
  S.Zf * S.Zg - S.Df S.Zg

/-- Lower-frequency dual test `s_j = Z(u) Z(w) - D_u Z(w)` (§2.3). -/
def OrderedDerivationSystem.sj {A : Type*} [CommRing A] (S : OrderedDerivationSystem A)
    (Zu Zw : A) : A :=
  Zu * Zw - S.Du Zw

/-! ### Finite `m × m` discrete torus, Boltzmann measure, pinned `Z(n, β)`, Green function (§3, §4) -/

/-- Sites of the discrete `m × m` torus `(ℤ / mℤ)²`. -/
abbrev TorusSite (m : ℕ) := ZMod m × ZMod m

/-- Positive horizontal unit step `e₁ = (1, 0)` on `(ℤ / mℤ)²`. -/
def stepX (m : ℕ) : TorusSite m := (1, 0)

/-- Positive vertical unit step `e₂ = (0, 1)` on `(ℤ / mℤ)²`. -/
def stepY (m : ℕ) : TorusSite m := (0, 1)

/-- Group-valued spin configuration `V : (ℤ / mℤ)² → G` on an `m × m` torus (§3). -/
abbrev TorusConfig (M : PCMGroupRep) (m : ℕ) := TorusSite m → M.G

/-- Bond chord length `r_e(V) = ‖ρ(V_{x+s}) - ρ(V_x)‖_HS` on the `m × m` torus. -/
noncomputable def torusEdgeChord (M : PCMGroupRep) {m : ℕ} (V : TorusConfig M m)
    (x s : TorusSite m) : ℝ :=
  M.chordDist (V x) (V (x + s))

/-- Total bare squared-chord energy `∑_e r_e(V)²` on the `m × m` torus. -/
noncomputable def torusSqChordEnergy (M : PCMGroupRep) {m : ℕ} [NeZero m]
    (V : TorusConfig M m) : ℝ :=
  ∑ x : TorusSite m,
    (torusEdgeChord M V x (stepX m) ^ 2 + torusEdgeChord M V x (stepY m) ^ 2)

/-- Concrete bare torus Boltzmann weight `exp(-(β/2) ∑_e r_e(V)²)` on `(ℤ / mℤ)²` (§3, §4, §5.1). -/
noncomputable def torusBoltzmannWeight (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (β : ℝ) (V : TorusConfig M m) : ℝ :=
  Real.exp (-(β / 2) * torusSqChordEnergy M V)

/-- Concrete unpinned torus partition function `Z_per(m, β) = ∫ exp(-(β/2) ∑ r_e²) dλ_m`. -/
noncomputable def torusZ (M : PCMGroupRep) (m : ℕ) [NeZero m] (β : ℝ) : ℝ :=
  ∫ V : TorusConfig M m, torusBoltzmannWeight M m β V ∂(M.productHaar (TorusSite m))

/-- Concrete periodic torus Gibbs probability measure on `(ℤ / mℤ)²` (§3, §5.1). -/
noncomputable def torusGibbsMeasure (M : PCMGroupRep) (m : ℕ) [NeZero m] (β : ℝ) :
    Measure (TorusConfig M m) :=
  (M.productHaar (TorusSite m)).withDensity
    (fun V => ENNReal.ofReal (torusBoltzmannWeight M m β V / torusZ M m β))

/-- Concrete pinned-at-origin torus partition function
`Z(n, β) = ∫_{G^{n² - 1}} exp(-(β/2) ∑ r_e²) dλ_{n² - 1}` with `V(0) = 1` (§4, Lemma 4.1). -/
noncomputable def pinnedTorusZ (M : PCMGroupRep) (n : ℕ) [NeZero n] (β : ℝ) : ℝ :=
  ∫ V : {x : TorusSite n // x ≠ 0} → M.G,
    torusBoltzmannWeight M n β (fun x => if hx : x = 0 then 1 else V ⟨x, hx⟩)
    ∂(M.productHaar {x : TorusSite n // x ≠ 0})

/-- Sum of capped chord energies `∑_e min(r_e², t r_e)` over all positively oriented bonds
of the `m × m` torus (`§3`, Corollary 3.2). -/
noncomputable def torusCappedChordSum (M : PCMGroupRep) {m : ℕ} [NeZero m] (t : ℝ)
    (V : TorusConfig M m) : ℝ :=
  ∑ x : TorusSite m,
    (min (torusEdgeChord M V x (stepX m) ^ 2) (t * torusEdgeChord M V x (stepX m)) +
     min (torusEdgeChord M V x (stepY m) ^ 2) (t * torusEdgeChord M V x (stepY m)))

/-- Maximum chord distance `max_X ‖ρ(V_X) - I‖_HS` from the identity on the `m × m` torus. -/
noncomputable def torusMaxDistId (M : PCMGroupRep) {m : ℕ} [NeZero m]
    (V : TorusConfig M m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : TorusSite m => M.chordDist (V x) 1)

/-- Retained block density `W_m(V) = exp(-b E_{h, t}(V) - R(V)) Ξ(V)` (`eq:block-density`, §3). -/
noncomputable def retainedDensityWeight {M : PCMGroupRep} {m : ℕ}
    (b : ℝ) (E_ret R_err Xi_factor : TorusConfig M m → ℝ) (V : TorusConfig M m) : ℝ :=
  Real.exp (-b * E_ret V - R_err V) * Xi_factor V

/-- Restriction of a lattice configuration `ω : ℤ² → G` to the `n × n` square `[0, n)²`
identified with `TorusSite n = (ℤ / nℤ)²` (`§5.1`). -/
def restrictToTorus (M : PCMGroupRep) (n : ℕ) (ω : LatticeConfig M.G) : TorusConfig M n :=
  fun x => ω ((x.1.val : ℤ), (x.2.val : ℤ))

/-- Marginal of a lattice probability measure `μ` on the `n × n` square `[0, n)²` (`§5.1`). -/
noncomputable def squareMarginal (M : PCMGroupRep) (n : ℕ) (μ : Measure (LatticeConfig M.G)) :
    Measure (TorusConfig M n) :=
  Measure.map (restrictToTorus M n) μ

/-- Positive unnormalized square-lattice Laplacian on `(ℤ / nℤ)²`. -/
noncomputable def discreteLaplacian {n : ℕ} (f : TorusSite n → ℝ) (x : TorusSite n) : ℝ :=
  4 * f x - f (x + stepX n) - f (x - stepX n) - f (x + stepY n) - f (x - stepY n)

/-- Bond variance parameter `r_n = (1 - n⁻²) / 2` on the `n × n` torus (§4, Lemma 4.1). -/
noncomputable def torusRN (n : ℕ) : ℝ :=
  (1 - 1 / ((n : ℝ) ^ 2)) / 2

/-- Mean-zero symmetric Green function `𝒢_n` of the positive unnormalized square-lattice
Laplacian on `(ℤ / nℤ)²` (`n ≥ 4`). -/
structure TorusGreenData (n : ℕ) [NeZero n] where
  hn : 4 ≤ n
  G : TorusSite n → ℝ
  even : ∀ x, G (-x) = G x
  mean_zero : ∑ x : TorusSite n, G x = 0
  poisson : ∀ x, discreteLaplacian G x = (if x = 0 then (1 : ℝ) else 0) - 1 / ((n : ℝ) ^ 2)
  axis_symm : G (stepX n) = G (stepY n)

/-- Pinned-at-origin Gaussian covariance `C_{xy} = 𝒢_n(x - y) - 𝒢_n(x) - 𝒢_n(y) + 𝒢_n(0)`. -/
noncomputable def TorusGreenData.cov {n : ℕ} [NeZero n] (T : TorusGreenData n)
    (x y : TorusSite n) : ℝ :=
  T.G (x - y) - T.G x - T.G y + T.G 0

/-- Torus bracket-minus-Haar covariance combination
`∑_{⟨x,y⟩} (C_{xx} C_{yy} - C_{xy}²) - ∑_x C_{xx}` counting each positive bond once. -/
noncomputable def TorusGreenData.bracketHaarSum {n : ℕ} [NeZero n] (T : TorusGreenData n) : ℝ :=
  (∑ x : TorusSite n,
      ((T.cov x x * T.cov (x + stepX n) (x + stepX n) - T.cov x (x + stepX n) ^ 2) +
       (T.cov x x * T.cov (x + stepY n) (x + stepY n) - T.cov x (x + stepY n) ^ 2))) -
  ∑ x : TorusSite n, T.cov x x

/-- Formula for the coefficient of `t⁴` in `‖exp(t X) - exp(t Y)‖_HS²` for skew-Hermitian `X, Y`. It is not derived
in Lean. -/
noncomputable def chordFourthCoeff {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (1 / 4 : ℝ) * frobInner (X ^ 2 - Y ^ 2) (X ^ 2 - Y ^ 2) +
  (1 / 6 : ℝ) * frobInner (X - Y) (X ^ 3 - Y ^ 3) +
  (1 / 6 : ℝ) * frobInner (X ^ 3 - Y ^ 3) (X - Y)

/-! ### Hilbert-space transfer operator, spectral gap, and uniform limits (§1, §5) -/

/-- Operator norm `‖T|_K‖` of a bounded operator `T : ℋ →L[ℂ] ℋ` restricted to a subspace `K`. -/
noncomputable def restrictedOpNorm {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (T : ℋ →L[ℂ] ℋ) (K : Submodule ℂ ℋ) : ℝ :=
  ‖T.comp K.subtypeL‖

/-- Spectral gap `m = -log r` for an operator norm `r`. All main statements establish
`0 < r < 1` separately so `0 < spectralGap r < ∞` is genuine and finite. -/
noncomputable def spectralGap (opNorm : ℝ) : ℝ :=
  -Real.log opNorm

/-- Uniform convergence of `f β s` to `L` as `β → ∞`, with threshold `β₀` independent of `s`. -/
def TendstoUniformlyAtTop {State : ℝ → Type*} (f : ∀ β, State β → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀, ∀ s : State β, |f β s - L| < ε

end PCMMassGap
