-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-!
# Inversion exchanges the left and the right action

The sitewise inversion `ω ↦ (x ↦ (ω x)⁻¹)` preserves the product Haar measure and the interaction
`Re Tr(ρ(x)ᴴ ρ(y))`, and it exchanges simultaneous left and right translations (Section 2.1,
TeX 202). It sends a finite subgraph with pins to the same subgraph with inverted pin values and the
same couplings. So a decay bound for all observables of zero left average gives the same bound,
with the same constants, for all observables of zero right average. This is the step from the
one-sided theorem of `[Liu]` to Proposition 2.1 (TeX 147 to 161 and 824 to 825).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Haar measure and inversion -/

/-- The normalized Haar measure of a compact group is invariant under right translation. -/
lemma haarProb_isMulRightInvariant (M : PCMGroupRep) : M.haarProb.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hinv : (Measure.map (· * g) M.haarProb).IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g)]
    have heq : ((fun x : M.G => h * x) ∘ (fun x : M.G => x * g)) =
        ((fun x : M.G => x * g) ∘ (fun x : M.G => h * x)) :=
      funext fun x => (mul_assoc h x g).symm
    rw [heq, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h),
      MeasureTheory.map_mul_left_eq_self]
  have hfin : IsFiniteMeasure (Measure.map (· * g) M.haarProb) :=
    Measure.isFiniteMeasure_map M.haarProb (· * g)
  have hsmul := Measure.isMulLeftInvariant_eq_smul
    (Measure.map (· * g) M.haarProb) M.haarProb
  have huniv : (Measure.map (· * g) M.haarProb) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hc : Measure.haarScalarFactor (Measure.map (· * g) M.haarProb) M.haarProb = 1 := by
    have h1 := congrArg (fun ν : Measure M.G => ν Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul,
      mul_one] at h1
    exact_mod_cast h1.symm
  rw [hsmul, hc, one_smul]

/-- The normalized Haar measure of a compact group is invariant under inversion. -/
lemma haarProb_isInvInvariant (M : PCMGroupRep) : M.haarProb.IsInvInvariant := by
  have : M.haarProb.IsMulRightInvariant := haarProb_isMulRightInvariant M
  refine ⟨?_⟩
  have hleft : (Measure.map Inv.inv M.haarProb).IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (measurable_const_mul h) measurable_inv]
    have heq : ((fun x : M.G => h * x) ∘ Inv.inv) = (Inv.inv ∘ (fun x : M.G => x * h⁻¹)) :=
      funext fun x => by simp
    rw [heq, ← Measure.map_map measurable_inv (measurable_mul_const h⁻¹),
      MeasureTheory.map_mul_right_eq_self]
  have hfin : IsFiniteMeasure (Measure.map Inv.inv M.haarProb) :=
    Measure.isFiniteMeasure_map M.haarProb Inv.inv
  have hsmul := Measure.isMulLeftInvariant_eq_smul
    (Measure.map Inv.inv M.haarProb) M.haarProb
  have huniv : (Measure.map Inv.inv M.haarProb) Set.univ = 1 := by
    rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc : Measure.haarScalarFactor (Measure.map Inv.inv M.haarProb) M.haarProb = 1 := by
    have h1 := congrArg (fun ν : Measure M.G => ν Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul,
      mul_one] at h1
    exact_mod_cast h1.symm
  rw [Measure.inv_def, hsmul, hc, one_smul]

/-- Sitewise inversion preserves integrals against the product Haar measure. -/
lemma integral_productHaar_inv (M : PCMGroupRep) {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → M.G) → E) :
    ∫ η : ι → M.G, f η⁻¹ ∂(M.productHaar ι) = ∫ η : ι → M.G, f η ∂(M.productHaar ι) := by
  have : M.haarProb.IsInvInvariant := haarProb_isInvInvariant M
  have : (M.productHaar ι).IsInvInvariant := by
    unfold PCMGroupRep.productHaar
    infer_instance
  exact integral_inv_eq_self f (M.productHaar ι)

/-! ### The interaction and inversion -/

/-- The representation sends the inverse to the adjoint matrix. -/
lemma rho_inv_eq_conjTranspose (M : PCMGroupRep) (g : M.G) : M.ρ g⁻¹ = (M.ρ g)ᴴ := by
  have hright : M.ρ g * M.ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc M.ρ g⁻¹ = ((M.ρ g)ᴴ * M.ρ g) * M.ρ g⁻¹ := by rw [M.ρ_unitary g, one_mul]
    _ = (M.ρ g)ᴴ := by rw [mul_assoc, hright, mul_one]

/-- Inversion preserves the interaction `Re Tr(ρ(x)ᴴ ρ(y))` (TeX 202). -/
lemma interaction_inv_inv (M : PCMGroupRep) (x y : M.G) :
    M.interaction x⁻¹ y⁻¹ = M.interaction x y := by
  unfold PCMGroupRep.interaction frobInner
  rw [rho_inv_eq_conjTranspose, rho_inv_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm]
  have hadj : (M.ρ y)ᴴ * M.ρ x = ((M.ρ x)ᴴ * M.ρ y)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hadj, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-! ### Inverted observables -/

/-- Sitewise inversion `(x ↦ (ω x)⁻¹)` of a spin configuration. -/
def invConfig {G : Type} [Group G] (ω : LatticeConfig G) : LatticeConfig G :=
  fun x => (ω x)⁻¹

/-- The observable `F` evaluated at the inverted configuration. -/
def invObs {G : Type} [Group G] (F : LocalObs G) : LocalObs G :=
  fun ω => F (invConfig ω)

/-- Inverting an observable keeps it measurable. -/
lemma measurable_invObs (M : PCMGroupRep) {F : LocalObs M.G} (hF : Measurable F) :
    Measurable (invObs F) :=
  hF.comp (Measurable.of_eval fun x => (measurable_pi_apply x).inv)

/-- Inverting an observable keeps its support. -/
lemma supportedOn_invObs {G : Type} [Group G] {A : Finset LatticeSite} {F : LocalObs G}
    (hF : SupportedOn A F) : SupportedOn A (invObs F) :=
  fun _ _ heq => hF _ _ fun x hx => congrArg Inv.inv (heq x hx)

/-- Inverting an observable keeps its supremum bound. -/
lemma boundedObs_invObs {G : Type} [Group G] {normF : ℝ} {F : LocalObs G}
    (hF : BoundedObs normF F) : BoundedObs normF (invObs F) :=
  fun ω => hF (invConfig ω)

/-- Inversion turns simultaneous left translation into simultaneous right translation. -/
lemma invConfig_shiftLeftConfig {G : Type} [Group G] (g : G) (ω : LatticeConfig G) :
    invConfig (shiftLeftConfig g ω) = shiftRightConfig g (invConfig ω) :=
  funext fun x => mul_inv_rev g (ω x)

/-- If `F` has zero right average, then the inverted observable has zero left average. -/
lemma hasZeroLeftAvg_invObs (M : PCMGroupRep) {F : LocalObs M.G}
    (hF : HasZeroRightAvg M F) : HasZeroLeftAvg M (invObs F) := by
  intro ω
  have hzero := hF (invConfig ω)
  simpa only [invObs, invConfig_shiftLeftConfig] using hzero

/-! ### Inverted pins and the finite-volume expectation -/

/-- The same finite subgraph, pin set and couplings, with every pin value inverted. -/
def FiniteSubgraphData.invPins {M : PCMGroupRep} {β : ℝ} (G_sub : FiniteSubgraphData M β) :
    FiniteSubgraphData M β where
  sites := G_sub.sites
  pins := G_sub.pins
  pinValues := fun x => (G_sub.pinValues x)⁻¹
  edgeCoupling := G_sub.edgeCoupling
  coupling_bound := G_sub.coupling_bound

/-- Extending inverted free spins by inverted pins gives the inverted extended configuration. -/
lemma extendConfig_invPins {M : PCMGroupRep} {β : ℝ} (G_sub : FiniteSubgraphData M β)
    (η : {x // x ∈ G_sub.unpinned} → M.G) :
    G_sub.invPins.extendConfig (η⁻¹ : {x // x ∈ G_sub.unpinned} → M.G) =
      invConfig (G_sub.extendConfig η) := by
  funext x
  change (if hx : x ∈ G_sub.unpinned then (η ⟨x, hx⟩)⁻¹ else (G_sub.pinValues x)⁻¹) =
    (if hx : x ∈ G_sub.unpinned then η ⟨x, hx⟩ else G_sub.pinValues x)⁻¹
  split_ifs <;> rfl

/-- The Boltzmann weight is unchanged when free spins and pins are inverted together. -/
lemma finVolBoltzmann_invPins (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β)
    (η : {x // x ∈ G_sub.unpinned} → M.G) :
    finVolBoltzmann M G_sub.invPins (η⁻¹ : {x // x ∈ G_sub.unpinned} → M.G) =
      finVolBoltzmann M G_sub η := by
  unfold finVolBoltzmann
  rw [extendConfig_invPins]
  simp only [invConfig, interaction_inv_inv]
  rfl

/-- The partition function is unchanged when the pins are inverted. -/
lemma finVolZ_invPins (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β) :
    finVolZ M G_sub.invPins = finVolZ M G_sub := by
  have hinv := integral_productHaar_inv M (ι := {x // x ∈ G_sub.unpinned})
    (fun η => finVolBoltzmann M G_sub.invPins η)
  simp only [finVolBoltzmann_invPins] at hinv
  exact hinv.symm

/-- The expectation of the inverted observable with inverted pins equals the original
expectation. -/
lemma finVolExpect_invPins (M : PCMGroupRep) {β : ℝ} (G_sub : FiniteSubgraphData M β)
    (F : LocalObs M.G) :
    finVolExpect M G_sub.invPins (invObs F) = finVolExpect M G_sub F := by
  have hinv := integral_productHaar_inv M (ι := {x // x ∈ G_sub.unpinned})
    (fun η => ((finVolBoltzmann M G_sub.invPins η : ℝ) : ℂ) *
      invObs F (G_sub.invPins.extendConfig η))
  have hobs : ∀ ω : LatticeConfig M.G, invObs F (invConfig ω) = F ω := fun ω =>
    congrArg F (funext fun x => inv_inv (ω x))
  simp only [finVolBoltzmann_invPins, extendConfig_invPins, hobs] at hinv
  unfold finVolExpect
  rw [finVolZ_invPins]
  exact congrArg (((finVolZ M G_sub : ℝ) : ℂ)⁻¹ * ·) hinv.symm

/-! ### From the left average to both averages -/

/-- If the decay bound holds with constants `C` and `a` for all finite subgraphs, pins and
couplings and all bounded observables of zero left average, then it holds with the same constants
for all bounded observables of zero right average (TeX 202 and 824 to 825). -/
theorem decay_zeroRightAvg_of_zeroLeftAvg (M : PCMGroupRep) {β C a : ℝ}
    (hleft : ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
      (F : LocalObs M.G) (normF : ℝ),
      A ⊆ G_sub.sites → SetsSeparatedBy A G_sub.pins r →
      Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
      HasZeroLeftAvg M F →
      ‖finVolExpect M G_sub F‖ ≤ C * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ))) :
    ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
      (F : LocalObs M.G) (normF : ℝ),
      A ⊆ G_sub.sites → SetsSeparatedBy A G_sub.pins r →
      Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
      HasZeroRightAvg M F →
      ‖finVolExpect M G_sub F‖ ≤ C * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ)) := by
  intro G_sub A r F normF hA hsep hmeas hsupp hbd hnorm hright
  have hbound := hleft G_sub.invPins A r (invObs F) normF hA hsep (measurable_invObs M hmeas)
    (supportedOn_invObs hsupp) (boundedObs_invObs hbd) hnorm (hasZeroLeftAvg_invObs M hright)
  rwa [finVolExpect_invPins] at hbound

/-- If the decay bound holds with constants `C` and `a` for all bounded observables of zero left
average, then it holds with the same constants for all bounded observables of zero left or zero
right average, as in Proposition 2.1 (TeX 152 to 161). -/
theorem decay_zeroLeftOrRightAvg_of_zeroLeftAvg (M : PCMGroupRep) {β C a : ℝ}
    (hleft : ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
      (F : LocalObs M.G) (normF : ℝ),
      A ⊆ G_sub.sites → SetsSeparatedBy A G_sub.pins r →
      Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
      HasZeroLeftAvg M F →
      ‖finVolExpect M G_sub F‖ ≤ C * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ))) :
    ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
      (F : LocalObs M.G) (normF : ℝ),
      A ⊆ G_sub.sites → SetsSeparatedBy A G_sub.pins r →
      Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
      HasZeroLeftOrRightAvg M F →
      ‖finVolExpect M G_sub F‖ ≤ C * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ)) := by
  intro G_sub A r F normF hA hsep hmeas hsupp hbd hnorm havg
  rcases havg with hzero | hzero
  · exact hleft G_sub A r F normF hA hsep hmeas hsupp hbd hnorm hzero
  · exact decay_zeroRightAvg_of_zeroLeftAvg M hleft G_sub A r F normF hA hsep hmeas hsupp hbd
      hnorm hzero

end PCMMassGap
