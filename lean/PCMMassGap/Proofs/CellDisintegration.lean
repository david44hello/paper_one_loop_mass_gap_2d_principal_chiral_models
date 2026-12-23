-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.PinnedCellExternalDefs
public import PCMMassGap.Proofs.PinnedCellHessian
public import PCMMassGap.Proofs.BlockEdgeMarginal
public import PCMMassGap.Proofs.CellSubcellDecomp

/-!
# Section 2.1 Exact Fubini Disintegration & `[Liu, (6.3)]` Law of Total Variance on Pinned Cells

Proves directly in Lean, with ZERO external assumptions, the exact measure-preserving
disintegration of the concrete `(R * L) × (R * L)` pinned-cell Boltzmann measure
(`pinnedCellBoltzmann M C`) onto the concrete coarse-ring marginal `ringExpect M C`
and conditional product of `L²` independent `R × R` subcell Boltzmann measures:
1. **`measurePreserving_combineRingSubcellsEquiv`**: `combineRingSubcells R L` is measure-preserving
   from `(M.productHaar {x // x ∈ ringSites R L}).prod (subcellProdHaar M R L)`
   to `M.productHaar {x // x ∈ cellInterior (R * L)}`.
2. **`pinnedCellZ_eq_integral_ringWeight`**: `pinnedCellZ M C = ∫ ω_ring, ∏ c, pinnedCellZ M (restrictSubcell C ω_ring c) dω_ring`.
3. **`pinnedCellHessian_eq_subcell_avg_sub_var_j` (`[Liu, (6.3)]`)**:
   `pinnedCellHessian M C A₁ A₂ = E_ring[L⁻² ∑_c H_c(A, A)] - Var_ring(L⁻¹ ∑_c E_c[X_c(A)])`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Exact Bijection & Measure Preservation of `combineRingSubcells` -/

/-- Subtype of `cellInterior (R * L)` lying in the coarse rings (`x.1 ∈ ringSites R L`). -/
private abbrev RingSub (R L : ℕ) :=
  {x : {y // y ∈ cellInterior (R * L)} // x.1 ∈ ringSites R L}

/-- Subtype of `cellInterior (R * L)` lying in the subcell interiors (`x.1 ∉ ringSites R L`). -/
private abbrev NonRingSub (R L : ℕ) :=
  {x : {y // y ∈ cellInterior (R * L)} // ¬ (x.1 ∈ ringSites R L)}

private def ringSubEquiv (R L : ℕ) : {x // x ∈ ringSites R L} ≃ RingSub R L where
  toFun := fun x => ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, x.2⟩
  invFun := fun x => ⟨x.1.1, x.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private noncomputable def nonRingSubEquiv (R L : ℕ) :
    (Σ _ : Fin L × Fin L, {q // q ∈ cellInterior R}) ≃ NonRingSub R L where
  toFun := fun ⟨c, q⟩ =>
    ⟨⟨subcellShiftSite R c q.1, subcellInterior_subset c (Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩)⟩,
      by
        unfold ringSites
        rw [Finset.mem_sdiff]
        rintro ⟨_, hnot⟩
        exact hnot (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩)⟩
  invFun := fun x =>
    let hmem : x.1.1 ∈ Finset.univ.biUnion (subcellInterior R L) := by
      have h1 := x.1.2
      have hx := x.2
      unfold ringSites at hx
      rw [Finset.mem_sdiff] at hx
      by_contra hnot
      exact hx ⟨h1, hnot⟩
    let c := (Finset.mem_biUnion.mp hmem).choose
    let hc := (Finset.mem_biUnion.mp hmem).choose_spec.2
    let q := (Finset.mem_map.mp hc).choose
    let hq := (Finset.mem_map.mp hc).choose_spec.1
    ⟨c, ⟨q, hq⟩⟩
  left_inv := by
    rintro ⟨c, ⟨q, hq⟩⟩
    have hp_sub : subcellShiftSite R c q ∈ subcellInterior R L c :=
      Finset.mem_map.mpr ⟨q, hq, rfl⟩
    have hchoose : ∀ (hmem : subcellShiftSite R c q ∈ Finset.univ.biUnion (subcellInterior R L)),
        (⟨(Finset.mem_biUnion.mp hmem).choose,
          ⟨(Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose,
           (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose_spec.1⟩⟩ :
          Σ _ : Fin L × Fin L, {q // q ∈ cellInterior R}) = ⟨c, ⟨q, hq⟩⟩ := by
      intro hmem
      have hcc : (Finset.mem_biUnion.mp hmem).choose = c := by
        by_contra hne
        exact Finset.disjoint_left.mp (subcellInterior_disjoint hne)
          (Finset.mem_biUnion.mp hmem).choose_spec.2 hp_sub
      have hq'_eq : subcellShiftSite R c
          (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose =
          subcellShiftSite R c q := by
        have h := (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose_spec.2
        dsimp only [Function.Embedding.coeFn_mk] at h
        calc subcellShiftSite R c _ =
              subcellShiftSite R (Finset.mem_biUnion.mp hmem).choose _ :=
              congrArg (fun d => subcellShiftSite R d _) hcc.symm
          _ = subcellShiftSite R c q := h
      have hqq : (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose = q :=
        subcellShiftSite_injective R c hq'_eq
      have hsub : (⟨(Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose,
          (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose_spec.1⟩ :
          {x // x ∈ cellInterior R}) = ⟨q, hq⟩ := Subtype.ext hqq
      exact Sigma.ext hcc (heq_of_eq hsub)
    exact hchoose (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hp_sub⟩)
  right_inv := by
    intro ⟨⟨x, hx⟩, hring⟩
    apply Subtype.ext
    apply Subtype.ext
    have hchoose : ∀ (hmem : x ∈ Finset.univ.biUnion (subcellInterior R L)),
        subcellShiftSite R (Finset.mem_biUnion.mp hmem).choose
          (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose = x := by
      intro hmem
      have h := (Finset.mem_map.mp (Finset.mem_biUnion.mp hmem).choose_spec.2).choose_spec.2
      simpa only [Function.Embedding.coeFn_mk] using h
    have hmem : x ∈ Finset.univ.biUnion (subcellInterior R L) := by
      unfold ringSites at hring
      rw [Finset.mem_sdiff] at hring
      by_contra hnot
      exact hring ⟨hx, hnot⟩
    exact hchoose hmem

/-- Product Haar measure on the `L²` independent subcell interiors `(c : Fin L × Fin L) → cellInterior R → M.G`. -/
noncomputable def subcellProdHaar (M : PCMGroupRep) (R L : ℕ) :
    Measure ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) :=
  Measure.pi (fun _ : Fin L × Fin L => M.productHaar {q // q ∈ cellInterior R})

instance subcellProdHaar_isProb (M : PCMGroupRep) (R L : ℕ) :
    IsProbabilityMeasure (subcellProdHaar M R L) := by
  unfold subcellProdHaar
  infer_instance

/-- Exact `MeasurableEquiv` realization of `combineRingSubcells R L`. -/
private noncomputable def combineRingSubcellsEquiv (M : PCMGroupRep) (R L : ℕ) :
    (({x // x ∈ ringSites R L} → M.G) ×
      ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G)) ≃ᵐ
      ({x // x ∈ cellInterior (R * L)} → M.G) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : RingSub R L => M.G) (ringSubEquiv R L)).prodCongr
    ((MeasurableEquiv.piCurry (fun (_ : Fin L × Fin L) (_ : {q // q ∈ cellInterior R}) => M.G)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : NonRingSub R L => M.G) (nonRingSubEquiv R L)))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : {x // x ∈ cellInterior (R * L)} => M.G) (fun x => x.1 ∈ ringSites R L)).symm

private lemma combineRingSubcellsEquiv_apply (M : PCMGroupRep) (R L : ℕ)
    (p : ({x // x ∈ ringSites R L} → M.G) ×
      ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G)) :
    combineRingSubcellsEquiv M R L p = combineRingSubcells R L p.1 p.2 := by
  funext ⟨x, hx⟩
  simp only [combineRingSubcellsEquiv, MeasurableEquiv.trans_apply, combineRingSubcells]
  change (Equiv.piEquivPiSubtypeProd (fun x : {y // y ∈ cellInterior (R * L)} => x.1 ∈ ringSites R L)
      (fun _ => M.G)).symm
    ((MeasurableEquiv.piCongrLeft (fun _ : RingSub R L => M.G) (ringSubEquiv R L)) p.1,
     (MeasurableEquiv.piCongrLeft (fun _ : NonRingSub R L => M.G) (nonRingSubEquiv R L))
       ((MeasurableEquiv.piCurry (fun (_ : Fin L × Fin L) (_ : {q // q ∈ cellInterior R}) => M.G)).symm p.2))
    ⟨x, hx⟩ = _
  by_cases hring : x ∈ ringSites R L
  · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hring, ↓reduceDIte]
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, ringSubEquiv]
  · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hring, ↓reduceDIte]
    set b : NonRingSub R L := ⟨⟨x, hx⟩, hring⟩
    set a := (nonRingSubEquiv R L).symm b
    have hb : b = nonRingSubEquiv R L a := ((nonRingSubEquiv R L).apply_symm_apply b).symm
    rw [hb]
    change Equiv.piCongrLeft (fun _ : NonRingSub R L => M.G) (nonRingSubEquiv R L)
      ((Equiv.piCurry (fun (_ : Fin L × Fin L) (_ : {q // q ∈ cellInterior R}) => M.G)).symm p.2)
      (nonRingSubEquiv R L a) = _
    rw [Equiv.piCongrLeft_apply_apply]
    rfl

/-- Exact measure preservation of `combineRingSubcellsEquiv M R L` from the product of the Haar measure on the ring and `subcellProdHaar`
to `M.productHaar {x // x ∈ cellInterior (R * L)}`. -/
private theorem measurePreserving_combineRingSubcellsEquiv (M : PCMGroupRep) (R L : ℕ) :
    MeasurePreserving (combineRingSubcellsEquiv M R L)
      ((M.productHaar {x // x ∈ ringSites R L}).prod (subcellProdHaar M R L))
      (M.productHaar {x // x ∈ cellInterior (R * L)}) := by
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : RingSub R L => M.G) (ringSubEquiv R L))
      (M.productHaar {x // x ∈ ringSites R L})
      (M.productHaar (RingSub R L)) := by
    unfold PCMGroupRep.productHaar
    exact measurePreserving_piCongrLeft (fun _ : RingSub R L => M.haarProb) (ringSubEquiv R L)
  have hmp_curry : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (_ : Fin L × Fin L) (_ : {q // q ∈ cellInterior R}) => M.G)).symm
      (subcellProdHaar M R L)
      (M.productHaar (Σ _ : Fin L × Fin L, {q // q ∈ cellInterior R})) :=
    (measurePreserving_piCurry_prob
      (fun (_ : Fin L × Fin L) (_ : {q // q ∈ cellInterior R}) => M.haarProb)).symm _
  have hmp2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : NonRingSub R L => M.G) (nonRingSubEquiv R L))
      (M.productHaar (Σ _ : Fin L × Fin L, {q // q ∈ cellInterior R}))
      (M.productHaar (NonRingSub R L)) := by
    unfold PCMGroupRep.productHaar
    exact measurePreserving_piCongrLeft (fun _ : NonRingSub R L => M.haarProb) (nonRingSubEquiv R L)
  have hmp_sub : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : {x // x ∈ cellInterior (R * L)} => M.G) (fun x => x.1 ∈ ringSites R L)).symm
      ((M.productHaar (RingSub R L)).prod (M.productHaar (NonRingSub R L)))
      (M.productHaar {x // x ∈ cellInterior (R * L)}) := by
    unfold PCMGroupRep.productHaar
    exact (measurePreserving_piEquivPiSubtypeProd
      (fun _ : {x // x ∈ cellInterior (R * L)} => M.haarProb) (fun x => x.1 ∈ ringSites R L)).symm _
  convert hmp_sub.comp (hmp1.prod (hmp2.comp hmp_curry)) using 1
  funext p; rfl

/-! ### 2. Fast Continuity Helpers (Zero Heartbeat Overhead) -/

private lemma continuous_mat_trace_re (M : PCMGroupRep)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun p : M.G × M.G => ((M.ρ p.1)ᴴ * A * M.ρ p.2).trace.re) := by
  have hentry : ∀ i j : Fin M.repDim, Continuous (fun g : M.G => M.ρ g i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp M.ρ_continuous)
  have hrew : (fun p : M.G × M.G => ((M.ρ p.1)ᴴ * A * M.ρ p.2).trace.re) =
      fun p => ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ∑ k : Fin M.repDim,
        (star (M.ρ p.1 j i) * A j k * M.ρ p.2 k i).re := by
    funext ⟨g, h⟩
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
      Complex.re_sum]
    rw [Finset.sum_comm]
  rw [hrew]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => ?_
  exact Complex.continuous_re.comp
    (((continuous_star.comp ((hentry j i).comp continuous_fst)).mul continuous_const).mul
      ((hentry k i).comp continuous_snd))

private lemma continuous_interaction_local (M : PCMGroupRep) :
    Continuous (fun p : M.G × M.G => M.interaction p.1 p.2) := by
  have hrew : (fun p : M.G × M.G => M.interaction p.1 p.2) =
      fun p => ((M.ρ p.1)ᴴ * (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) * M.ρ p.2).trace.re := by
    funext ⟨g, h⟩; unfold PCMGroupRep.interaction frobInner; simp
  rw [hrew]
  exact continuous_mat_trace_re M 1

private lemma continuous_comp_pair {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : Y → Y → Z) (hf : Continuous (fun p : Y × Y => f p.1 p.2))
    {a b : X → Y} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => f (a x) (b x)) :=
  hf.comp (ha.prodMk hb)

private lemma continuous_uncurry_left {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y → Z) (hf : Continuous (fun p : X × Y => f p.1 p.2)) (x : X) :
    Continuous (fun y => f x y) :=
  hf.comp ((continuous_const (y := x)).prodMk continuous_id)

private lemma continuous_comp_apply {ι Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z]
    (i : ι) (f : Y → Z) (hf : Continuous f) :
    Continuous (fun g : ι → Y => f (g i)) :=
  hf.comp (continuous_apply i)

public lemma continuous_pinnedCellBoltzmann_of_ext {X : Type*} [TopologicalSpace X]
    (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C_of : X → PinnedCellData M β R)
    (η_of : X → {q // q ∈ cellInterior R} → M.G)
    (hC_h : ∀ e, Continuous (fun x => (C_of x).horizCoupling e))
    (hC_v : ∀ e, Continuous (fun x => (C_of x).vertCoupling e))
    (hext : ∀ q, Continuous (fun x => (C_of x).extendConfig (η_of x) q)) :
    Continuous (fun x => pinnedCellBoltzmann M (C_of x) (η_of x)) := by
  unfold pinnedCellBoltzmann
  dsimp only
  refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun e _ => ?_
    exact ((continuous_const (y := horizEdgeWeight R e)).mul (hC_h e)).mul
      (continuous_comp_pair M.interaction (continuous_interaction_local M) (hext e) (hext (e.1 + 1, e.2)))
  · refine continuous_finsetSum _ fun e _ => ?_
    exact ((continuous_const (y := vertEdgeWeight R e)).mul (hC_v e)).mul
      (continuous_comp_pair M.interaction (continuous_interaction_local M) (hext e) (hext (e.1, e.2 + 1)))

private lemma continuous_pinnedCellCurrent_of_ext {X : Type*} [TopologicalSpace X]
    (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C_of : X → PinnedCellData M β R)
    (η_of : X → {q // q ∈ cellInterior R} → M.G)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hC_h : ∀ e, Continuous (fun x => (C_of x).horizCoupling e))
    (hC_v : ∀ e, Continuous (fun x => (C_of x).vertCoupling e))
    (hext : ∀ q, Continuous (fun x => (C_of x).extendConfig (η_of x) q)) :
    Continuous (fun x => pinnedCellCurrent M (C_of x) A₁ A₂ ((C_of x).extendConfig (η_of x))) := by
  unfold pinnedCellCurrent
  refine (continuous_const (y := -((1 : ℝ) / (R : ℝ)))).mul (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun e _ => ?_
    exact ((continuous_const (y := horizEdgeWeight R e)).mul (hC_h e)).mul
      (continuous_comp_pair (fun g h => ((M.ρ g)ᴴ * A₁ * M.ρ h).trace.re)
        (continuous_mat_trace_re M A₁) (hext e) (hext (e.1 + 1, e.2)))
  · refine continuous_finsetSum _ fun e _ => ?_
    exact ((continuous_const (y := vertEdgeWeight R e)).mul (hC_v e)).mul
      (continuous_comp_pair (fun g h => ((M.ρ g)ᴴ * A₂ * M.ρ h).trace.re)
        (continuous_mat_trace_re M A₂) (hext e) (hext (e.1, e.2 + 1)))

private lemma continuous_pinnedCellContact_of_ext {X : Type*} [TopologicalSpace X]
    (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C_of : X → PinnedCellData M β R)
    (η_of : X → {q // q ∈ cellInterior R} → M.G)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hC_h : ∀ e, Continuous (fun x => (C_of x).horizCoupling e))
    (hC_v : ∀ e, Continuous (fun x => (C_of x).vertCoupling e))
    (hext : ∀ q, Continuous (fun x => (C_of x).extendConfig (η_of x) q)) :
    Continuous (fun x => pinnedCellContact M (C_of x) A₁ A₂ ((C_of x).extendConfig (η_of x))) := by
  unfold pinnedCellContact
  refine (continuous_const (y := -((1 : ℝ) / ((R : ℝ) ^ 2)))).mul (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun e _ => ?_
    exact ((continuous_const (y := horizEdgeWeight R e)).mul (hC_h e)).mul
      (continuous_comp_pair (fun g h => ((M.ρ g)ᴴ * (A₁ * A₁) * M.ρ h).trace.re)
        (continuous_mat_trace_re M (A₁ * A₁)) (hext e) (hext (e.1 + 1, e.2)))
  · refine continuous_finsetSum _ fun e _ => ?_
    exact ((continuous_const (y := vertEdgeWeight R e)).mul (hC_v e)).mul
      (continuous_comp_pair (fun g h => ((M.ρ g)ᴴ * (A₂ * A₂) * M.ρ h).trace.re)
        (continuous_mat_trace_re M (A₂ * A₂)) (hext e) (hext (e.1, e.2 + 1)))

private lemma continuous_extend_joint (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (x : LatticeSite) :
    Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) ×
        ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) =>
      C.extendConfig (combineRingSubcells R L p.1 p.2) x) := by
  unfold PinnedCellData.extendConfig
  by_cases hx : x ∈ cellInterior (R * L)
  · simp only [hx, ↓reduceDIte]
    unfold combineRingSubcells
    by_cases hring : x ∈ ringSites R L
    · simp only [hring, ↓reduceDIte]
      exact (continuous_apply (⟨x, hring⟩ : {y // y ∈ ringSites R L})).comp continuous_fst
    · simp only [hring, ↓reduceDIte]
      exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
  · simp only [hx, ↓reduceDIte]
    exact continuous_const

public lemma continuous_extend_subcell_joint (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L) (q : LatticeSite) :
    Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      (restrictSubcell C p.1 c).extendConfig p.2 q) := by
  unfold PinnedCellData.extendConfig
  by_cases hq : q ∈ cellInterior R
  · simp only [hq, ↓reduceDIte]
    exact (continuous_apply (⟨q, hq⟩ : {y // y ∈ cellInterior R})).comp continuous_snd
  · simp only [hq, ↓reduceDIte]
    unfold restrictSubcell ringExtendConfig
    dsimp only
    by_cases hring : subcellShiftSite R c q ∈ ringSites R L
    · simp only [hring, ↓reduceDIte]
      exact (continuous_apply (⟨subcellShiftSite R c q, hring⟩ : {y // y ∈ ringSites R L})).comp
        continuous_fst
    · simp only [hring, ↓reduceDIte]
      exact continuous_const

/-- Boundedness and `AEStronglyMeasurable` of `x ↦ ∫ y, g (x, y) ∂μ` for continuous `g` on
compact `X × Y`, avoiding any `FirstCountableTopology` assumption. -/
public lemma bounded_measurable_integral_compact_prod
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure X) [IsProbabilityMeasure ν] (μ : Measure Y) [IsProbabilityMeasure μ]
    (g : X → Y → ℝ) (hg : Continuous (fun p : X × Y => g p.1 p.2)) :
    AEStronglyMeasurable (fun x : X => ∫ y : Y, g x y ∂μ) ν ∧
      ∃ C : ℝ, ∀ x : X, ‖∫ y : Y, g x y ∂μ‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hmeas : AEStronglyMeasurable (fun p : X × Y => g p.1 p.2) (ν.prod μ) := hg.measurable.aestronglyMeasurable
  have hint : AEStronglyMeasurable (fun x : X => ∫ y : Y, g x y ∂μ) ν :=
    hmeas.integral_prod_right'
  refine ⟨hint, |C|, fun x => ?_⟩
  have hle := norm_integral_le_of_norm_le (g := fun _ : Y => |C|) (integrable_const (μ := μ) |C|)
    (Filter.Eventually.of_forall fun y => le_trans (hC (x, y) (Set.mem_univ _)) (le_abs_self C))
  simpa using hle

/-! ### 3. Coarse-Ring Weight, Partition Function, and `[Liu, (6.3)]` Law of Total Variance -/

/-- Concrete coarse-ring Boltzmann variance `Var_ring(g) = E_ring[(g - E_ring[g])²]`. -/
noncomputable def ringVar (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (g : ({x // x ∈ ringSites R L} → M.G) → ℝ) : ℝ :=
  let m := ringExpect M C g
  ringExpect M C (fun ω_ring => (g ω_ring - m) ^ 2)

/-- Positivity of `pinnedCellZ` for every permitted pinned cell `C`. -/
public lemma pinnedCellZ_pos (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C : PinnedCellData M β R) :
    0 < pinnedCellZ M C := by
  have hcont : Continuous (fun η : {x // x ∈ cellInterior R} → M.G => pinnedCellBoltzmann M C η) :=
    continuous_pinnedCellBoltzmann_of_ext M (fun _ => C) id
      (fun _ => continuous_const) (fun _ => continuous_const) (fun q => by
        unfold PinnedCellData.extendConfig
        by_cases hq : q ∈ cellInterior R
        · simp only [hq, ↓reduceDIte]; exact continuous_apply (⟨q, hq⟩ : {x // x ∈ cellInterior R})
        · simp only [hq, ↓reduceDIte]; exact continuous_const)
  have hne : (Set.univ : Set ({x // x ∈ cellInterior R} → M.G)).Nonempty :=
    ⟨fun _ => 1, Set.mem_univ _⟩
  obtain ⟨η₀, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hcont.continuousOn
  have hm_pos : 0 < pinnedCellBoltzmann M C η₀ := Real.exp_pos _
  have hle : pinnedCellBoltzmann M C η₀ ≤ pinnedCellZ M C := by
    unfold pinnedCellZ
    calc pinnedCellBoltzmann M C η₀
        = ∫ _η : {x // x ∈ cellInterior R} → M.G, pinnedCellBoltzmann M C η₀
            ∂(M.productHaar {x // x ∈ cellInterior R}) := by simp
      _ ≤ ∫ η : {x // x ∈ cellInterior R} → M.G, pinnedCellBoltzmann M C η
            ∂(M.productHaar {x // x ∈ cellInterior R}) :=
          integral_mono (integrable_const _) (hcont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (fun η => hmin (Set.mem_univ η))
  linarith

/-- Exact Fubini integral reduction for ANY continuous observable `F` on `cellInterior (R * L) → M.G`. -/
public theorem integral_cellInterior_eq_iterated (M : PCMGroupRep) (R L : ℕ)
    (F : ({x // x ∈ cellInterior (R * L)} → M.G) → ℝ)
    (hF_cont : Continuous (fun p : ({x // x ∈ ringSites R L} → M.G) ×
        ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) =>
      F (combineRingSubcells R L p.1 p.2))) :
    (∫ η : {x // x ∈ cellInterior (R * L)} → M.G, F η
      ∂(M.productHaar {x // x ∈ cellInterior (R * L)})) =
    ∫ ω_ring : {x // x ∈ ringSites R L} → M.G,
      (∫ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
        F (combineRingSubcells R L ω_ring η_sub)
        ∂(subcellProdHaar M R L))
      ∂(M.productHaar {x // x ∈ ringSites R L}) := by
  have hmp_eq := measurePreserving_combineRingSubcellsEquiv M R L
  have hrew : (∫ η : {x // x ∈ cellInterior (R * L)} → M.G, F η
        ∂(M.productHaar {x // x ∈ cellInterior (R * L)})) =
      ∫ p : ({x // x ∈ ringSites R L} → M.G) ×
          ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G),
        F (combineRingSubcells R L p.1 p.2)
        ∂((M.productHaar {x // x ∈ ringSites R L}).prod (subcellProdHaar M R L)) := by
    rw [← hmp_eq.integral_comp' (g := F)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
      dsimp only [Function.comp_apply]; rw [combineRingSubcellsEquiv_apply])
  have hint : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) ×
      ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) =>
      F (combineRingSubcells R L p.1 p.2))
      ((M.productHaar {x // x ∈ ringSites R L}).prod (subcellProdHaar M R L)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hrew, integral_prod _ hint]

/-- Exact partition-function disintegration `Z_{R L} = ∫ ringWeight dω_ring`! -/
public theorem pinnedCellZ_eq_integral_ringWeight
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) :
    pinnedCellZ M C =
      ∫ ω_ring : {x // x ∈ ringSites R L} → M.G,
        ringWeight M C ω_ring
        ∂(M.productHaar {x // x ∈ ringSites R L}) := by
  unfold pinnedCellZ
  have hcontB := continuous_pinnedCellBoltzmann_of_ext M (fun _ => C)
    (fun p : ({y // y ∈ ringSites R L} → M.G) × ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) =>
      combineRingSubcells R L p.1 p.2)
    (fun _ => continuous_const) (fun _ => continuous_const) (continuous_extend_joint M C)
  rw [integral_cellInterior_eq_iterated M R L (pinnedCellBoltzmann M C) hcontB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω_ring => ?_)
  simp_rw [pinnedCellBoltzmann_subcell_factor M hR hL C ω_ring]
  unfold ringWeight subcellProdHaar pinnedCellZ
  exact integral_fintype_prod_eq_prod
    (fun c η_c => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c)

private lemma subcell_prod_integral_sum
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (f : (Fin L × Fin L) → ({q // q ∈ cellInterior R} → M.G) → ℝ)
    (hf_cont : ∀ c, Continuous (f c)) :
    (∫ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
      (∏ c : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) (η_sub c)) *
        (∑ c : Fin L × Fin L, f c (η_sub c))
      ∂(subcellProdHaar M R L)) =
    ringWeight M C ω_ring *
      ∑ c : Fin L × Fin L,
        (pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ *
          ∫ η_c : {q // q ∈ cellInterior R} → M.G,
            pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c * f c η_c
            ∂(M.productHaar {q // q ∈ cellInterior R}) := by
  have hW_cont : ∀ c : Fin L × Fin L,
      Continuous (fun η_c : {q // q ∈ cellInterior R} → M.G =>
        pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c) := fun c =>
    continuous_uncurry_left (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η)
      (continuous_pinnedCellBoltzmann_of_ext M
        (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
          restrictSubcell C p.1 c)
        Prod.snd (fun _ => continuous_const) (fun _ => continuous_const)
        (continuous_extend_subcell_joint M C c)) ω_ring
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun c _ => by
    have hcont : Continuous (fun η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G =>
        (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
          f c (η_sub c)) :=
      (continuous_finsetProd _ fun d _ =>
        continuous_comp_apply d _ (hW_cont d)).mul
        (continuous_comp_apply c (f c) (hf_cont c))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hprod_rew : ∀ η_sub : (d : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
      (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) * f c (η_sub c) =
      ∏ d : Fin L × Fin L,
        if d = c then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) * f c (η_sub d)
        else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) := by
    intro η_sub
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    simp only [↓reduceIte]
    have hrest : (∏ d ∈ Finset.univ.erase c,
          if d = c then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) * f c (η_sub d)
          else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) =
        ∏ d ∈ Finset.univ.erase c, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) := by
      refine Finset.prod_congr rfl fun d hd => ?_
      have hne : d ≠ c := (Finset.mem_erase.mp hd).1
      simp [hne]
    rw [hrest]; ring
  simp_rw [hprod_rew]
  unfold subcellProdHaar
  rw [integral_fintype_prod_eq_prod
    (f := fun d η_d => if d = c then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d * f c η_d
      else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
  simp only [↓reduceIte]
  have hrest_int : (∏ d ∈ Finset.univ.erase c,
        ∫ η_d : {q // q ∈ cellInterior R} → M.G,
          (if d = c then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d * f c η_d
           else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d)
          ∂(M.productHaar {q // q ∈ cellInterior R})) =
      ∏ d ∈ Finset.univ.erase c, pinnedCellZ M (restrictSubcell C ω_ring d) := by
    refine Finset.prod_congr rfl fun d hd => ?_
    have hne : d ≠ c := (Finset.mem_erase.mp hd).1
    simp [hne, pinnedCellZ]
  rw [hrest_int]
  unfold ringWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
  have hZc_ne : pinnedCellZ M (restrictSubcell C ω_ring c) ≠ 0 :=
    (pinnedCellZ_pos M (restrictSubcell C ω_ring c)).ne'
  field_simp [hZc_ne]

private lemma subcell_prod_integral_pair_ne
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    {c₁ c₂ : Fin L × Fin L} (hne : c₁ ≠ c₂)
    (f₁ f₂ : ({q // q ∈ cellInterior R} → M.G) → ℝ) :
    (∫ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
      (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
        (f₁ (η_sub c₁) * f₂ (η_sub c₂))
      ∂(subcellProdHaar M R L)) =
    ringWeight M C ω_ring *
      ((pinnedCellZ M (restrictSubcell C ω_ring c₁))⁻¹ *
        ∫ η₁, pinnedCellBoltzmann M (restrictSubcell C ω_ring c₁) η₁ * f₁ η₁
          ∂(M.productHaar {q // q ∈ cellInterior R})) *
      ((pinnedCellZ M (restrictSubcell C ω_ring c₂))⁻¹ *
        ∫ η₂, pinnedCellBoltzmann M (restrictSubcell C ω_ring c₂) η₂ * f₂ η₂
          ∂(M.productHaar {q // q ∈ cellInterior R})) := by
  have hc2_mem : c₂ ∈ (Finset.univ : Finset (Fin L × Fin L)).erase c₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩
  have hprod_rew : ∀ η_sub : (d : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
      (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
        (f₁ (η_sub c₁) * f₂ (η_sub c₂)) =
      ∏ d : Fin L × Fin L,
        if d = c₁ then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) * f₁ (η_sub d)
        else if d = c₂ then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) * f₂ (η_sub d)
        else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) := by
    intro η_sub
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₁),
      ← Finset.mul_prod_erase (Finset.univ.erase c₁) _ hc2_mem]
    conv_rhs =>
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₁),
        ← Finset.mul_prod_erase (Finset.univ.erase c₁) _ hc2_mem]
    simp only [↓reduceIte, hne.symm]
    have hrest : (∏ d ∈ (Finset.univ.erase c₁).erase c₂,
          if d = c₁ then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) * f₁ (η_sub d)
          else if d = c₂ then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) * f₂ (η_sub d)
          else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) =
        ∏ d ∈ (Finset.univ.erase c₁).erase c₂,
          pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) := by
      refine Finset.prod_congr rfl fun d hd => ?_
      have hd2 : d ≠ c₂ := (Finset.mem_erase.mp hd).1
      have hd1 : d ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      simp [hd1, hd2]
    rw [hrest]; ring
  simp_rw [hprod_rew]
  unfold subcellProdHaar
  rw [integral_fintype_prod_eq_prod
    (f := fun d η_d =>
      if d = c₁ then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d * f₁ η_d
      else if d = c₂ then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d * f₂ η_d
      else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₁),
    ← Finset.mul_prod_erase (Finset.univ.erase c₁) _ hc2_mem]
  simp only [↓reduceIte, hne.symm]
  have hrest_int : (∏ d ∈ (Finset.univ.erase c₁).erase c₂,
        ∫ η_d : {q // q ∈ cellInterior R} → M.G,
          (if d = c₁ then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d * f₁ η_d
           else if d = c₂ then pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d * f₂ η_d
           else pinnedCellBoltzmann M (restrictSubcell C ω_ring d) η_d)
          ∂(M.productHaar {q // q ∈ cellInterior R})) =
      ∏ d ∈ (Finset.univ.erase c₁).erase c₂, pinnedCellZ M (restrictSubcell C ω_ring d) := by
    refine Finset.prod_congr rfl fun d hd => ?_
    have hd2 : d ≠ c₂ := (Finset.mem_erase.mp hd).1
    have hd1 : d ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    simp [hd1, hd2, pinnedCellZ]
  rw [hrest_int]
  unfold ringWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₁),
    ← Finset.mul_prod_erase (Finset.univ.erase c₁) _ hc2_mem]
  have hZ1_ne : pinnedCellZ M (restrictSubcell C ω_ring c₁) ≠ 0 :=
    (pinnedCellZ_pos M (restrictSubcell C ω_ring c₁)).ne'
  have hZ2_ne : pinnedCellZ M (restrictSubcell C ω_ring c₂) ≠ 0 :=
    (pinnedCellZ_pos M (restrictSubcell C ω_ring c₂)).ne'
  field_simp [hZ1_ne, hZ2_ne]

/-- Pointwise subcell disintegration of the centered squared current integral at fixed `ω_ring`. -/
private lemma subcell_var_inner_eq
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (mX : ℝ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (hcontB_joint : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) ×
        ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) =>
      pinnedCellBoltzmann M C (combineRingSubcells R L p.1 p.2)))
    (hcont_subB_joint : ∀ c : Fin L × Fin L,
      Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        pinnedCellBoltzmann M (restrictSubcell C p.1 c) p.2))
    (hcont_subX_joint : ∀ c : Fin L × Fin L,
      Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        pinnedCellCurrent M (restrictSubcell C p.1 c) A₁ A₂ ((restrictSubcell C p.1 c).extendConfig p.2))) :
    let j_A_val : ℝ := (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
    (∫ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
      pinnedCellBoltzmann M C (combineRingSubcells R L ω_ring η_sub) *
        (pinnedCellCurrent M C A₁ A₂ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)) - mX) ^ 2
      ∂(subcellProdHaar M R L)) =
    ringWeight M C ω_ring *
      (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        let mc := pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω - mc) ^ 2)) +
    ringWeight M C ω_ring * (j_A_val - mX) ^ 2 := by
  intro j_A_val
  let mc : (Fin L × Fin L) → ℝ := fun c =>
    pinnedCellExpect M (restrictSubcell C ω_ring c)
      (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
  let δX : (Fin L × Fin L) → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun c η_c =>
    pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
      ((restrictSubcell C ω_ring c).extendConfig η_c) - mc c
  have hδX_cont : ∀ c, Continuous (δX c) := fun c =>
    (continuous_uncurry_left (fun ω η => pinnedCellCurrent M (restrictSubcell C ω c) A₁ A₂ ((restrictSubcell C ω c).extendConfig η)) (hcont_subX_joint c) ω_ring).sub continuous_const
  have hδX_mean : ∀ c,
      (pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ *
        ∫ η_c : {q // q ∈ cellInterior R} → M.G,
          pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c * δX c η_c
          ∂(M.productHaar {q // q ∈ cellInterior R}) = 0 := by
    intro c
    have hWc : Continuous (fun η_c => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c) :=
      continuous_uncurry_left (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η) (hcont_subB_joint c) ω_ring
    have hW_int : Integrable (fun η_c => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c)
        (M.productHaar {q // q ∈ cellInterior R}) :=
      hWc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hWX_int : Integrable (fun η_c =>
        pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c))
        (M.productHaar {q // q ∈ cellInterior R}) :=
      (hWc.mul (continuous_uncurry_left (fun ω η => pinnedCellCurrent M (restrictSubcell C ω c) A₁ A₂ ((restrictSubcell C ω c).extendConfig η)) (hcont_subX_joint c) ω_ring)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsplit : (fun η_c =>
        pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c * δX c η_c) =
        fun η_c => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c) -
          pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c * mc c := by
      funext η_c; dsimp only [δX]; ring
    rw [hsplit, integral_sub hWX_int (hW_int.mul_const (mc c)), integral_mul_const]
    change (pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ *
      ((∫ η_c, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c)
          ∂(M.productHaar {q // q ∈ cellInterior R})) -
        pinnedCellZ M (restrictSubcell C ω_ring c) * mc c) = 0
    have hZc_ne : pinnedCellZ M (restrictSubcell C ω_ring c) ≠ 0 :=
      (pinnedCellZ_pos M (restrictSubcell C ω_ring c)).ne'
    dsimp only [mc, pinnedCellExpect]
    field_simp [hZc_ne]
    ring
  have hexp : ∀ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
      pinnedCellBoltzmann M C (combineRingSubcells R L ω_ring η_sub) *
        (pinnedCellCurrent M C A₁ A₂ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)) - mX) ^ 2 =
      ((L : ℝ) ^ 2)⁻¹ *
        ((∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
          (∑ c : Fin L × Fin L, (δX c (η_sub c)) ^ 2)) +
      ((L : ℝ) ^ 2)⁻¹ *
        (∑ c₁ : Fin L × Fin L, ∑ c₂ : Fin L × Fin L,
          if c₁ = c₂ then (0 : ℝ)
          else (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
            (δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂))) +
      (2 * (j_A_val - mX) * (L : ℝ)⁻¹) *
        ((∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
          (∑ c : Fin L × Fin L, δX c (η_sub c))) +
      ((j_A_val - mX) ^ 2) *
        (∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) := by
    intro η_sub
    rw [pinnedCellBoltzmann_subcell_factor M hR hL C ω_ring η_sub,
      pinnedCellCurrent_subcell_avg M hR hL C A₁ A₂ ω_ring η_sub]
    have hdiff : (L : ℝ)⁻¹ * (∑ c : Fin L × Fin L,
          pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig (η_sub c))) - mX =
        (L : ℝ)⁻¹ * (∑ c : Fin L × Fin L, δX c (η_sub c)) + (j_A_val - mX) := by
      dsimp only [j_A_val, δX, mc]
      rw [Finset.sum_sub_distrib, mul_sub]
      ring
    rw [hdiff]
    have hsq_sum : (∑ c : Fin L × Fin L, δX c (η_sub c)) ^ 2 =
        (∑ c : Fin L × Fin L, (δX c (η_sub c)) ^ 2) +
        ∑ c₁ : Fin L × Fin L, ∑ c₂ : Fin L × Fin L,
          if c₁ = c₂ then (0 : ℝ) else δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂) := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hsplit2 : ∀ c₁ : Fin L × Fin L,
          (∑ c₂ : Fin L × Fin L, δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂)) =
          (δX c₁ (η_sub c₁)) ^ 2 +
          ∑ c₂ : Fin L × Fin L,
            if c₁ = c₂ then (0 : ℝ) else δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂) := by
        intro c₁
        have hpt : ∀ c₂ : Fin L × Fin L,
            δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂) =
            (if c₁ = c₂ then (δX c₁ (η_sub c₁)) ^ 2 else 0) +
            (if c₁ = c₂ then (0 : ℝ) else δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂)) := by
          intro c₂; by_cases h : c₁ = c₂
          · subst h; simp [sq]
          · simp [h]
        rw [Finset.sum_congr rfl (fun c₂ _ => hpt c₂), Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      simp_rw [hsplit2, Finset.sum_add_distrib]
    set W := ∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)
    have hW_off : W * (∑ c₁ : Fin L × Fin L, ∑ c₂ : Fin L × Fin L,
          if c₁ = c₂ then (0 : ℝ) else δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂)) =
        ∑ c₁ : Fin L × Fin L, ∑ c₂ : Fin L × Fin L,
          if c₁ = c₂ then (0 : ℝ) else W * (δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => by split_ifs <;> ring
    calc W * ((L : ℝ)⁻¹ * (∑ c, δX c (η_sub c)) + (j_A_val - mX)) ^ 2
        = ((L : ℝ) ^ 2)⁻¹ * (W * (∑ c, δX c (η_sub c)) ^ 2) +
          (2 * (j_A_val - mX) * (L : ℝ)⁻¹) * (W * ∑ c, δX c (η_sub c)) +
          (j_A_val - mX) ^ 2 * W := by ring
      _ = ((L : ℝ) ^ 2)⁻¹ * (W * (∑ c, (δX c (η_sub c)) ^ 2)) +
          ((L : ℝ) ^ 2)⁻¹ * (W * ∑ c₁, ∑ c₂, if c₁ = c₂ then 0 else δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂)) +
          (2 * (j_A_val - mX) * (L : ℝ)⁻¹) * (W * ∑ c, δX c (η_sub c)) +
          (j_A_val - mX) ^ 2 * W := by rw [hsq_sum]; ring
      _ = _ := by rw [hW_off]
  simp_rw [hexp]
  have hW_cont_prod : Continuous (fun η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G =>
      ∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) := by
    have h1 := continuous_uncurry_left (fun ω η => pinnedCellBoltzmann M C (combineRingSubcells R L ω η)) hcontB_joint ω_ring
    have heq : (fun η_sub => pinnedCellBoltzmann M C (combineRingSubcells R L ω_ring η_sub)) =
        fun η_sub => ∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d) :=
      funext (pinnedCellBoltzmann_subcell_factor M hR hL C ω_ring)
    rwa [← heq]
  have hδX_apply : ∀ c : Fin L × Fin L,
      Continuous (fun η_sub : (d : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G =>
        δX c (η_sub c)) := fun c =>
    continuous_comp_apply c (δX c) (hδX_cont c)
  let f1 : ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) → ℝ := fun η_sub =>
    ((L : ℝ) ^ 2)⁻¹ *
      ((∏ d, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
        (∑ c, (δX c (η_sub c)) ^ 2))
  let f2 : ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) → ℝ := fun η_sub =>
    ((L : ℝ) ^ 2)⁻¹ *
      (∑ c₁, ∑ c₂, if c₁ = c₂ then (0 : ℝ)
        else (∏ d, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
          (δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂)))
  let f3 : ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) → ℝ := fun η_sub =>
    (2 * (j_A_val - mX) * (L : ℝ)⁻¹) *
      ((∏ d, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
        (∑ c, δX c (η_sub c)))
  let f4 : ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G) → ℝ := fun η_sub =>
    ((j_A_val - mX) ^ 2) *
      (∏ d, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d))
  have hI1 : Integrable f1 (subcellProdHaar M R L) :=
    ((continuous_const (y := ((L : ℝ) ^ 2)⁻¹)).mul (hW_cont_prod.mul (continuous_finsetSum _ fun c _ =>
      (hδX_apply c).pow 2))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hI2 : Integrable f2 (subcellProdHaar M R L) :=
    ((continuous_const (y := ((L : ℝ) ^ 2)⁻¹)).mul (continuous_finsetSum _ fun c₁ _ => continuous_finsetSum _ fun c₂ _ => by
      by_cases h : c₁ = c₂
      · simp only [h, ↓reduceIte]; exact continuous_const (y := (0 : ℝ))
      · simp only [h, ↓reduceIte]
        exact hW_cont_prod.mul ((hδX_apply c₁).mul (hδX_apply c₂)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
  have hI3 : Integrable f3 (subcellProdHaar M R L) :=
    ((continuous_const (y := 2 * (j_A_val - mX) * (L : ℝ)⁻¹)).mul (hW_cont_prod.mul (continuous_finsetSum _ fun c _ =>
      hδX_apply c))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hI4 : Integrable f4 (subcellProdHaar M R L) :=
    ((continuous_const (y := (j_A_val - mX) ^ 2)).mul hW_cont_prod).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI12 : Integrable (fun η_sub => f1 η_sub + f2 η_sub) (subcellProdHaar M R L) := hI1.add hI2
  have hI123 : Integrable (fun η_sub => f1 η_sub + f2 η_sub + f3 η_sub) (subcellProdHaar M R L) := hI12.add hI3
  change (∫ η_sub, f1 η_sub + f2 η_sub + f3 η_sub + f4 η_sub ∂(subcellProdHaar M R L)) = _
  rw [integral_add hI123 hI4, integral_add hI12 hI3, integral_add hI1 hI2]
  dsimp only [f1, f2, f3, f4]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [subcell_prod_integral_sum M C ω_ring (fun c η_c => (δX c η_c) ^ 2) (fun c => (hδX_cont c).pow 2)]
  have hTerm2 : (∫ η_sub, ∑ c₁ : Fin L × Fin L, ∑ c₂ : Fin L × Fin L,
        (if c₁ = c₂ then (0 : ℝ)
         else (∏ d, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
           (δX c₁ (η_sub c₁) * δX c₂ (η_sub c₂)))
        ∂(subcellProdHaar M R L)) = 0 := by
    rw [integral_finsetSum Finset.univ (fun c₁ _ =>
      (continuous_finsetSum _ fun c₂ _ => by
        by_cases h : c₁ = c₂
        · simp only [h, ↓reduceIte]; exact continuous_const
        · simp only [h, ↓reduceIte]
          exact hW_cont_prod.mul ((hδX_apply c₁).mul (hδX_apply c₂))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_eq_zero fun c₁ _ => ?_
    rw [integral_finsetSum Finset.univ (fun c₂ _ => by
      by_cases h : c₁ = c₂
      · simp only [h, ↓reduceIte]; exact continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · simp only [h, ↓reduceIte]
        exact (hW_cont_prod.mul ((hδX_apply c₁).mul (hδX_apply c₂))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_eq_zero fun c₂ _ => ?_
    by_cases h : c₁ = c₂
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [subcell_prod_integral_pair_ne M C ω_ring h (δX c₁) (δX c₂), hδX_mean c₁]
      ring
  have hTerm3 : (∫ η_sub,
        (∏ d, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)) *
          (∑ c, δX c (η_sub c))
        ∂(subcellProdHaar M R L)) = 0 := by
    rw [subcell_prod_integral_sum M C ω_ring δX hδX_cont]
    have hzero : (∑ c : Fin L × Fin L,
        (pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ *
          ∫ η_c, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c * δX c η_c
            ∂(M.productHaar {q // q ∈ cellInterior R})) = 0 :=
      Finset.sum_eq_zero fun c _ => hδX_mean c
    rw [hzero, mul_zero]
  have hTerm4 : (∫ η_sub,
        ∏ d : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring d) (η_sub d)
        ∂(subcellProdHaar M R L)) = ringWeight M C ω_ring := by
    unfold ringWeight subcellProdHaar pinnedCellZ
    exact integral_fintype_prod_eq_prod
      (fun c η_c => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c)
  rw [hTerm2, hTerm3, hTerm4]
  dsimp only [pinnedCellExpect, δX, mc]
  ring

private lemma exists_min_uncurry {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : Continuous (fun p : X × Y => f p.1 p.2)) :
    ∃ x₀ : X, ∃ y₀ : Y, ∀ x y, f x₀ y₀ ≤ f x y := by
  obtain ⟨⟨x₀, y₀⟩, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  exact ⟨x₀, y₀, fun x y => hmin (Set.mem_univ (x, y))⟩

/-- Measurability, uniform upper bound, and uniform positive lower bound of subcell `Z_c(ω_ring)`. -/
public lemma subcell_Z_bm
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L) :
    AEStronglyMeasurable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
      pinnedCellZ M (restrictSubcell C ω_ring c)) (M.productHaar {x // x ∈ ringSites R L}) ∧
    (∃ C_hi : ℝ, ∀ ω_ring, ‖pinnedCellZ M (restrictSubcell C ω_ring c)‖ ≤ C_hi) ∧
    (∃ c_lo > 0, ∀ ω_ring, c_lo ≤ pinnedCellZ M (restrictSubcell C ω_ring c)) := by
  have hcont_subB : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellBoltzmann M (restrictSubcell C p.1 c) p.2) :=
    continuous_pinnedCellBoltzmann_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hbm := bounded_measurable_integral_compact_prod
    (M.productHaar {x // x ∈ ringSites R L}) (M.productHaar {q // q ∈ cellInterior R})
    (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η) hcont_subB
  have : Nonempty ({y // y ∈ ringSites R L} → M.G) := ⟨fun _ => 1⟩
  have : Nonempty ({y // y ∈ cellInterior R} → M.G) := ⟨fun _ => 1⟩
  obtain ⟨ω₀, η₀, hmin⟩ := exists_min_uncurry
    (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η) hcont_subB
  have hlo : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
      pinnedCellBoltzmann M (restrictSubcell C ω₀ c) η₀ ≤ pinnedCellZ M (restrictSubcell C ω_ring c) := by
    intro ω_ring
    unfold pinnedCellZ
    have hconst : (∫ _η_c : {q // q ∈ cellInterior R} → M.G,
          pinnedCellBoltzmann M (restrictSubcell C ω₀ c) η₀
          ∂(M.productHaar {q // q ∈ cellInterior R})) =
        pinnedCellBoltzmann M (restrictSubcell C ω₀ c) η₀ := by
      simp [integral_const]
    rw [← hconst]
    exact integral_mono (integrable_const (μ := M.productHaar {q // q ∈ cellInterior R}) _)
      ((continuous_uncurry_left (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η) hcont_subB ω_ring).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun η_c => hmin ω_ring η_c)
  exact ⟨hbm.1, hbm.2, pinnedCellBoltzmann M (restrictSubcell C ω₀ c) η₀, Real.exp_pos _, hlo⟩

/-- Measurability and uniform boundedness of `ringWeight M C` on `M.productHaar (ringSites R L)`. -/
public lemma ringWeight_bm
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) :
    AEStronglyMeasurable (ringWeight M C) (M.productHaar {x // x ∈ ringSites R L}) ∧
    ∃ C_W : ℝ, ∀ ω_ring, ‖ringWeight M C ω_ring‖ ≤ C_W := by
  unfold ringWeight
  refine ⟨Finset.aestronglyMeasurable_fun_prod _ fun c _ => (subcell_Z_bm M C c).1, ?_⟩
  choose C_hi hC_hi using fun c => (subcell_Z_bm M C c).2.1
  refine ⟨∏ c : Fin L × Fin L, max 0 (C_hi c), fun ω_ring => ?_⟩
  rw [Real.norm_eq_abs, Finset.abs_prod]
  gcongr with c _
  exact le_trans (by simpa [Real.norm_eq_abs] using hC_hi c ω_ring) (le_max_right _ _)

/-- Measurability and uniform boundedness of subcell current expectation as a function of `ω_ring`. -/
public lemma subcell_current_expect_bm
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (c : Fin L × Fin L) :
    AEStronglyMeasurable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂))
      (M.productHaar {x // x ∈ ringSites R L}) ∧
    ∃ C_m : ℝ, ∀ ω_ring, ‖pinnedCellExpect M (restrictSubcell C ω_ring c)
      (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)‖ ≤ C_m := by
  let μR := M.productHaar {x // x ∈ ringSites R L}
  have hcont_subB : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellBoltzmann M (restrictSubcell C p.1 c) p.2) :=
    continuous_pinnedCellBoltzmann_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hcont_subX : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellCurrent M (restrictSubcell C p.1 c) A₁ A₂ ((restrictSubcell C p.1 c).extendConfig p.2)) :=
    continuous_pinnedCellCurrent_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd A₁ A₂
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hbm_Z := subcell_Z_bm M C c
  have hnum := bounded_measurable_integral_compact_prod μR (M.productHaar {q // q ∈ cellInterior R})
    (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
      pinnedCellCurrent M (restrictSubcell C ω c) A₁ A₂ ((restrictSubcell C ω c).extendConfig η))
    (hcont_subB.mul hcont_subX)
  obtain ⟨c_lo, hc_lo_pos, hc_lo⟩ := hbm_Z.2.2
  obtain ⟨C_num, hC_num⟩ := hnum.2
  refine ⟨hbm_Z.1.aemeasurable.inv.aestronglyMeasurable.mul hnum.1, c_lo⁻¹ * max 0 C_num, fun ω_ring => ?_⟩
  unfold pinnedCellExpect
  rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (pinnedCellZ_pos M _)]
  exact mul_le_mul (inv_anti₀ hc_lo_pos (hc_lo ω_ring))
    (le_trans (hC_num ω_ring) (le_max_right _ _)) (norm_nonneg _) (by positivity)

/-- Measurability and uniform boundedness of subcell current variance as a function of `ω_ring`. -/
private lemma subcell_var_bm
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (c : Fin L × Fin L)
    (hcont_subB : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellBoltzmann M (restrictSubcell C p.1 c) p.2))
    (hcont_subX : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellCurrent M (restrictSubcell C p.1 c) A₁ A₂ ((restrictSubcell C p.1 c).extendConfig p.2)))
    (hbm_mc : AEStronglyMeasurable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) (M.productHaar {x // x ∈ ringSites R L}) ∧
      ∃ C_m : ℝ, ∀ ω_ring, ‖pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)‖ ≤ C_m) :
    AEStronglyMeasurable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω -
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) ^ 2))
      (M.productHaar {x // x ∈ ringSites R L}) ∧
    ∃ C_v : ℝ, ∀ ω_ring, ‖pinnedCellExpect M (restrictSubcell C ω_ring c)
      (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω -
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) ^ 2)‖ ≤ C_v := by
  let μR := M.productHaar {x // x ∈ ringSites R L}
  have hbm_Z := subcell_Z_bm M C c
  have hX2 := bounded_measurable_integral_compact_prod μR (M.productHaar {q // q ∈ cellInterior R})
    (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
      (pinnedCellCurrent M (restrictSubcell C ω c) A₁ A₂ ((restrictSubcell C ω c).extendConfig η)) ^ 2)
    (hcont_subB.mul (hcont_subX.pow 2))
  obtain ⟨c_lo, hc_lo_pos, hc_lo⟩ := hbm_Z.2.2
  obtain ⟨C_X2, hC_X2⟩ := hX2.2
  obtain ⟨C_m, hC_m⟩ := hbm_mc.2
  have hvar_eq_sub : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
      (let mc := pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω - mc) ^ 2)) =
      (pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ *
        (∫ η_c, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c)) ^ 2
          ∂(M.productHaar {q // q ∈ cellInterior R})) -
      (pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) ^ 2 := by
    intro ω_ring
    set mc := pinnedCellExpect M (restrictSubcell C ω_ring c)
      (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
    have hWc : Continuous (fun η_c => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c) :=
      continuous_uncurry_left (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η) hcont_subB ω_ring
    have hXc : Continuous (fun η_c => pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
        ((restrictSubcell C ω_ring c).extendConfig η_c)) :=
      continuous_uncurry_left (fun ω η => pinnedCellCurrent M (restrictSubcell C ω c) A₁ A₂ ((restrictSubcell C ω c).extendConfig η)) hcont_subX ω_ring
    have hI_W : Integrable (fun η_c : {q // q ∈ cellInterior R} → M.G =>
        pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c) (M.productHaar {q // q ∈ cellInterior R}) :=
      hWc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI_WX : Integrable (fun η_c : {q // q ∈ cellInterior R} → M.G =>
        pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c)) (M.productHaar {q // q ∈ cellInterior R}) :=
      (hWc.mul hXc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI_WX2 : Integrable (fun η_c : {q // q ∈ cellInterior R} → M.G =>
        pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c)) ^ 2) (M.productHaar {q // q ∈ cellInterior R}) :=
      (hWc.mul (hXc.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI_sub : Integrable (fun η_c : {q // q ∈ cellInterior R} → M.G =>
        pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c)) ^ 2 -
        (2 * mc) * (pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c))) (M.productHaar {q // q ∈ cellInterior R}) :=
      hI_WX2.sub (hI_WX.const_mul (2 * mc))
    have hrew : (fun η_c => pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c) - mc) ^ 2) =
        fun η_c => (pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c)) ^ 2 -
          (2 * mc) * (pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
            pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
              ((restrictSubcell C ω_ring c).extendConfig η_c))) +
          mc ^ 2 * pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c := by
      funext η_c; ring
    unfold pinnedCellExpect
    dsimp only
    rw [hrew, integral_add hI_sub (hI_W.const_mul (mc ^ 2)),
      integral_sub hI_WX2 (hI_WX.const_mul (2 * mc)), integral_const_mul, integral_const_mul]
    have hZc_ne : pinnedCellZ M (restrictSubcell C ω_ring c) ≠ 0 := (pinnedCellZ_pos M _).ne'
    have hmc_def : (∫ η_c, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
          pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
            ((restrictSubcell C ω_ring c).extendConfig η_c)
          ∂(M.productHaar {q // q ∈ cellInterior R})) =
        pinnedCellZ M (restrictSubcell C ω_ring c) * mc := by
      dsimp only [mc, pinnedCellExpect]; field_simp [hZc_ne]
    have hZ_def : (∫ η_c, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c
          ∂(M.productHaar {q // q ∈ cellInterior R})) =
        pinnedCellZ M (restrictSubcell C ω_ring c) := rfl
    rw [hmc_def, hZ_def]
    field_simp [hZc_ne]
    ring
  have hfun_eq : (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
      let mc := pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω - mc) ^ 2)) =
      fun ω_ring =>
        (pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ *
          (∫ η_c, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
              ((restrictSubcell C ω_ring c).extendConfig η_c)) ^ 2
            ∂(M.productHaar {q // q ∈ cellInterior R})) -
        (pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) ^ 2 :=
    funext hvar_eq_sub
  rw [hfun_eq]
  refine ⟨(hbm_Z.1.aemeasurable.inv.aestronglyMeasurable.mul hX2.1).sub (hbm_mc.1.pow 2),
    c_lo⁻¹ * max 0 C_X2 + (max 0 C_m) ^ 2, fun ω_ring => ?_⟩
  rw [hvar_eq_sub ω_ring]
  calc ‖(pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ *
          (∫ η_c, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) η_c *
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
              ((restrictSubcell C ω_ring c).extendConfig η_c)) ^ 2
            ∂(M.productHaar {q // q ∈ cellInterior R})) -
        (pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) ^ 2‖
      ≤ ‖(pinnedCellZ M (restrictSubcell C ω_ring c))⁻¹ * _‖ +
        ‖(pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)) ^ 2‖ := norm_sub_le _ _
    _ ≤ c_lo⁻¹ * max 0 C_X2 + (max 0 C_m) ^ 2 := by
        refine add_le_add ?_ ?_
        · rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (pinnedCellZ_pos M _)]
          exact mul_le_mul (inv_anti₀ hc_lo_pos (hc_lo ω_ring))
            (le_trans (hC_X2 ω_ring) (le_max_right _ _)) (norm_nonneg _) (by positivity)
        · rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hC_m ω_ring) (le_max_right _ _)) 2

/-- Measurability and uniform boundedness of `ω_ring ↦ pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂`. -/
public lemma subcell_hessian_bm
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (c : Fin L × Fin L) :
    AEStronglyMeasurable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
      pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂)
      (M.productHaar {x // x ∈ ringSites R L}) ∧
    ∃ C_h : ℝ, ∀ ω_ring, ‖pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂‖ ≤ C_h := by
  let μR := M.productHaar {x // x ∈ ringSites R L}
  have hcont_subB : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellBoltzmann M (restrictSubcell C p.1 c) p.2) :=
    continuous_pinnedCellBoltzmann_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hcont_subX : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellCurrent M (restrictSubcell C p.1 c) A₁ A₂ ((restrictSubcell C p.1 c).extendConfig p.2)) :=
    continuous_pinnedCellCurrent_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd A₁ A₂
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hcont_subK : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
      pinnedCellContact M (restrictSubcell C p.1 c) A₁ A₂ ((restrictSubcell C p.1 c).extendConfig p.2)) :=
    continuous_pinnedCellContact_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd A₁ A₂
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hbm_Z := subcell_Z_bm M C c
  have hnumK := bounded_measurable_integral_compact_prod μR (M.productHaar {q // q ∈ cellInterior R})
    (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
      pinnedCellContact M (restrictSubcell C ω c) A₁ A₂ ((restrictSubcell C ω c).extendConfig η))
    (hcont_subB.mul hcont_subK)
  obtain ⟨c_lo, hc_lo_pos, hc_lo⟩ := hbm_Z.2.2
  obtain ⟨C_K, hC_K⟩ := hnumK.2
  have hbm_K : AEStronglyMeasurable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂)) μR ∧
      ∃ C_k : ℝ, ∀ ω_ring, ‖pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂)‖ ≤ C_k := by
    refine ⟨hbm_Z.1.aemeasurable.inv.aestronglyMeasurable.mul hnumK.1, c_lo⁻¹ * max 0 C_K, fun ω_ring => ?_⟩
    unfold pinnedCellExpect
    rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (pinnedCellZ_pos M _)]
    exact mul_le_mul (inv_anti₀ hc_lo_pos (hc_lo ω_ring))
      (le_trans (hC_K ω_ring) (le_max_right _ _)) (norm_nonneg _) (by positivity)
  have hbm_V := subcell_var_bm M C A₁ A₂ c hcont_subB hcont_subX (subcell_current_expect_bm M C A₁ A₂ c)
  obtain ⟨Ck, hCk⟩ := hbm_K.2
  obtain ⟨Cv, hCv⟩ := hbm_V.2
  refine ⟨hbm_K.1.sub hbm_V.1, max 0 Ck + max 0 Cv, fun ω_ring => ?_⟩
  unfold pinnedCellHessian
  exact le_trans (norm_sub_le _ _)
    (add_le_add (le_trans (hCk ω_ring) (le_max_right _ _))
      (le_trans (hCv ω_ring) (le_max_right _ _)))

/-- Exact `[Liu, (6.3)]` Law of Total Variance on the concrete `(R * L) × (R * L)` pinned square
cell `C` and its concrete coarse-ring marginal `ringExpect M C` / `ringVar M C`:
`pinnedCellHessian M C A₁ A₂ = E_ring[L⁻² ∑_c H_c(A, A)] - Var_ring(L⁻¹ ∑_c E_c[X_c(A)])`!
Proved directly in Lean with ZERO external assumptions! -/
public theorem pinnedCellHessian_eq_subcell_avg_sub_var_j
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    let j_A : ({x // x ∈ ringSites R L} → M.G) → ℝ := fun ω_ring =>
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
    pinnedCellHessian M C A₁ A₂ =
      ringExpect M C (fun ω_ring =>
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) -
      ringVar M C j_A := by
  intro j_A
  -- Shared continuity & bounded-measurability facts (proved ONCE, zero duplication)
  let PType := ({y // y ∈ ringSites R L} → M.G) ×
    ((c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G)
  have hcontB_joint : Continuous (fun p : PType =>
      pinnedCellBoltzmann M C (combineRingSubcells R L p.1 p.2)) :=
    continuous_pinnedCellBoltzmann_of_ext M (fun _ => C)
      (fun p : PType => combineRingSubcells R L p.1 p.2)
      (fun e => continuous_const (y := C.horizCoupling e))
      (fun e => continuous_const (y := C.vertCoupling e))
      (continuous_extend_joint M C)
  have hcontX_joint : Continuous (fun p : PType =>
      pinnedCellCurrent M C A₁ A₂ (C.extendConfig (combineRingSubcells R L p.1 p.2))) :=
    continuous_pinnedCellCurrent_of_ext M (fun _ => C)
      (fun p : PType => combineRingSubcells R L p.1 p.2) A₁ A₂
      (fun e => continuous_const (y := C.horizCoupling e))
      (fun e => continuous_const (y := C.vertCoupling e))
      (continuous_extend_joint M C)
  have hcontK_joint : Continuous (fun p : PType =>
      pinnedCellContact M C A₁ A₂ (C.extendConfig (combineRingSubcells R L p.1 p.2))) :=
    continuous_pinnedCellContact_of_ext M (fun _ => C)
      (fun p : PType => combineRingSubcells R L p.1 p.2) A₁ A₂
      (fun e => continuous_const (y := C.horizCoupling e))
      (fun e => continuous_const (y := C.vertCoupling e))
      (continuous_extend_joint M C)
  have hcont_subB_joint : ∀ c : Fin L × Fin L,
      Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        pinnedCellBoltzmann M (restrictSubcell C p.1 c) p.2) := fun c =>
    continuous_pinnedCellBoltzmann_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hcont_subX_joint : ∀ c : Fin L × Fin L,
      Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        pinnedCellCurrent M (restrictSubcell C p.1 c) A₁ A₂ ((restrictSubcell C p.1 c).extendConfig p.2)) := fun c =>
    continuous_pinnedCellCurrent_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd A₁ A₂
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  have hcont_subK_joint : ∀ c : Fin L × Fin L,
      Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        pinnedCellContact M (restrictSubcell C p.1 c) A₁ A₂ ((restrictSubcell C p.1 c).extendConfig p.2)) := fun c =>
    continuous_pinnedCellContact_of_ext
      (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
      M (fun p => restrictSubcell C p.1 c) Prod.snd A₁ A₂
      (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
      (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
      (continuous_extend_subcell_joint M C c)
  let μR := M.productHaar {x // x ∈ ringSites R L}
  have hbm_Z := subcell_Z_bm M C
  have hbm_ringW := ringWeight_bm M C
  have hbm_mc := subcell_current_expect_bm M C A₁ A₂
  have hbm_kc : ∀ c : Fin L × Fin L,
      AEStronglyMeasurable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂)) μR ∧
      ∃ C_k : ℝ, ∀ ω_ring, ‖pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂)‖ ≤ C_k := by
    intro c
    have hnum := bounded_measurable_integral_compact_prod μR (M.productHaar {q // q ∈ cellInterior R})
      (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
        pinnedCellContact M (restrictSubcell C ω c) A₁ A₂ ((restrictSubcell C ω c).extendConfig η))
      ((hcont_subB_joint c).mul (hcont_subK_joint c))
    obtain ⟨c_lo, hc_lo_pos, hc_lo⟩ := (hbm_Z c).2.2
    obtain ⟨C_num, hC_num⟩ := hnum.2
    refine ⟨(hbm_Z c).1.aemeasurable.inv.aestronglyMeasurable.mul hnum.1, c_lo⁻¹ * max 0 C_num, fun ω_ring => ?_⟩
    unfold pinnedCellExpect
    rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (pinnedCellZ_pos M _)]
    exact mul_le_mul (inv_anti₀ hc_lo_pos (hc_lo ω_ring))
      (le_trans (hC_num ω_ring) (le_max_right _ _)) (norm_nonneg _) (by positivity)
  have hbm_vc := fun c =>
    subcell_var_bm M C A₁ A₂ c (hcont_subB_joint c) (hcont_subX_joint c) (hbm_mc c)
  have hbm_jA : AEStronglyMeasurable j_A μR ∧ ∃ C_j : ℝ, ∀ ω_ring, ‖j_A ω_ring‖ ≤ C_j := by
    dsimp only [j_A]
    choose C_m hC_m using fun c => (hbm_mc c).2
    refine ⟨(Finset.aestronglyMeasurable_fun_sum _ fun c _ => (hbm_mc c).1).const_mul _,
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L, max 0 (C_m c), fun ω_ring => ?_⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => le_trans (hC_m c ω_ring) (le_max_right _ _))
  -- Step 1: Disintegrate `E[X_{RL}] = ringExpect M C j_A`
  have hmX_eq : pinnedCellExpect M C (pinnedCellCurrent M C A₁ A₂) = ringExpect M C j_A := by
    unfold pinnedCellExpect ringExpect
    congr 1
    rw [integral_cellInterior_eq_iterated M R L _ (hcontB_joint.mul hcontX_joint)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω_ring => ?_)
    simp_rw [pinnedCellBoltzmann_subcell_factor M hR hL C ω_ring,
      pinnedCellCurrent_subcell_avg M hR hL C A₁ A₂ ω_ring]
    have hpull : (∫ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
          (∏ c : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) (η_sub c)) *
            ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
              pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
                ((restrictSubcell C ω_ring c).extendConfig (η_sub c)))
          ∂(subcellProdHaar M R L)) =
        (L : ℝ)⁻¹ * ∫ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
          (∏ c : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) (η_sub c)) *
            (∑ c : Fin L × Fin L,
              pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂
                ((restrictSubcell C ω_ring c).extendConfig (η_sub c)))
          ∂(subcellProdHaar M R L) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    rw [hpull, subcell_prod_integral_sum M C ω_ring _
      (fun c => continuous_uncurry_left (fun ω η => pinnedCellCurrent M (restrictSubcell C ω c) A₁ A₂ ((restrictSubcell C ω c).extendConfig η)) (hcont_subX_joint c) ω_ring)]
    dsimp only [j_A, pinnedCellExpect]
    ring
  -- Step 2: Disintegrate `E[K_{RL}] = ringExpect M C (L⁻² ∑_c E_c[K_c])`
  have hK_eq : pinnedCellExpect M C (pinnedCellContact M C A₁ A₂) =
      ringExpect M C (fun ω_ring =>
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂)) := by
    unfold pinnedCellExpect ringExpect
    congr 1
    rw [integral_cellInterior_eq_iterated M R L _ (hcontB_joint.mul hcontK_joint)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω_ring => ?_)
    simp_rw [pinnedCellBoltzmann_subcell_factor M hR hL C ω_ring,
      pinnedCellContact_subcell_avg M hR hL C A₁ A₂ ω_ring]
    have hpull : (∫ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
          (∏ c : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) (η_sub c)) *
            (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂
                ((restrictSubcell C ω_ring c).extendConfig (η_sub c)))
          ∂(subcellProdHaar M R L)) =
        ((L : ℝ) ^ 2)⁻¹ * ∫ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
          (∏ c : Fin L × Fin L, pinnedCellBoltzmann M (restrictSubcell C ω_ring c) (η_sub c)) *
            (∑ c : Fin L × Fin L,
              pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂
                ((restrictSubcell C ω_ring c).extendConfig (η_sub c)))
          ∂(subcellProdHaar M R L) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    rw [hpull, subcell_prod_integral_sum M C ω_ring _
      (fun c => continuous_uncurry_left (fun ω η => pinnedCellContact M (restrictSubcell C ω c) A₁ A₂ ((restrictSubcell C ω c).extendConfig η)) (hcont_subK_joint c) ω_ring)]
    ring
  -- Step 3: Disintegrate `Var(X_{RL}) = ringExpect M C (L⁻² ∑_c Var_c(X_c)) + ringVar M C j_A`
  set mX := pinnedCellExpect M C (pinnedCellCurrent M C A₁ A₂)
  have hVar_eq :
      pinnedCellExpect M C (fun ω => (pinnedCellCurrent M C A₁ A₂ ω - mX) ^ 2) =
      ringExpect M C (fun ω_ring =>
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          let mc := pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω - mc) ^ 2)) +
      ringVar M C j_A := by
    have hringVar_rew : ringVar M C j_A =
        ringExpect M C (fun ω_ring => (j_A ω_ring - mX) ^ 2) := by
      unfold ringVar; dsimp only; rw [← hmX_eq]
    rw [hringVar_rew]
    unfold pinnedCellExpect ringExpect
    rw [← mul_add]
    congr 1
    rw [integral_cellInterior_eq_iterated M R L _
      (hcontB_joint.mul ((hcontX_joint.sub (continuous_const (y := mX))).pow 2))]
    have hinner : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
        (∫ η_sub : (c : Fin L × Fin L) → {q // q ∈ cellInterior R} → M.G,
          pinnedCellBoltzmann M C (combineRingSubcells R L ω_ring η_sub) *
            (pinnedCellCurrent M C A₁ A₂ (C.extendConfig (combineRingSubcells R L ω_ring η_sub)) - mX) ^ 2
          ∂(subcellProdHaar M R L)) =
        ringWeight M C ω_ring *
          (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            let mc := pinnedCellExpect M (restrictSubcell C ω_ring c)
              (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
            pinnedCellExpect M (restrictSubcell C ω_ring c)
              (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω - mc) ^ 2)) +
        ringWeight M C ω_ring * (j_A ω_ring - mX) ^ 2 := fun ω_ring =>
      subcell_var_inner_eq M hR hL C A₁ A₂ mX ω_ring hcontB_joint hcont_subB_joint hcont_subX_joint
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
    obtain ⟨C_W, hC_W⟩ := hbm_ringW.2
    choose C_v hC_v using fun c => (hbm_vc c).2
    obtain ⟨C_j, hC_j⟩ := hbm_jA.2
    have hint_A : Integrable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
        ringWeight M C ω_ring *
          (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            let mc := pinnedCellExpect M (restrictSubcell C ω_ring c)
              (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
            pinnedCellExpect M (restrictSubcell C ω_ring c)
              (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω - mc) ^ 2)))
        μR := by
      refine Integrable.of_bound
        (hbm_ringW.1.mul ((Finset.aestronglyMeasurable_fun_sum _ fun c _ => (hbm_vc c).1).const_mul _))
        (max 0 C_W * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, max 0 (C_v c)))
        (Filter.Eventually.of_forall fun ω_ring => ?_)
      rw [norm_mul, norm_mul]
      have hL2 : ‖((L : ℝ) ^ 2)⁻¹‖ = ((L : ℝ) ^ 2)⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hL2]
      refine mul_le_mul (le_trans (hC_W ω_ring) (le_max_right _ _)) ?_ (by positivity) (le_max_left _ _)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => le_trans (hC_v c ω_ring) (le_max_right _ _))
    have hint_B : Integrable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
        ringWeight M C ω_ring * (j_A ω_ring - mX) ^ 2)
        μR := by
      refine Integrable.of_bound
        (hbm_ringW.1.mul ((hbm_jA.1.sub aestronglyMeasurable_const).pow 2))
        (max 0 C_W * (max 0 C_j + |mX|) ^ 2)
        (Filter.Eventually.of_forall fun ω_ring => ?_)
      rw [norm_mul, norm_pow]
      refine mul_le_mul (le_trans (hC_W ω_ring) (le_max_right _ _)) ?_ (by positivity) (le_max_left _ _)
      exact pow_le_pow_left₀ (norm_nonneg _)
        (le_trans (norm_sub_le _ _) (add_le_add (le_trans (hC_j ω_ring) (le_max_right _ _))
          (by rw [Real.norm_eq_abs]))) 2
    exact integral_add hint_A hint_B
  -- Step 4: Combine `H_{RL} = E[K_{RL}] - Var(X_{RL})`
  conv_lhs => unfold pinnedCellHessian
  change pinnedCellExpect M C (pinnedCellContact M C A₁ A₂) -
      pinnedCellExpect M C (fun ω => (pinnedCellCurrent M C A₁ A₂ ω - mX) ^ 2) = _
  rw [hK_eq, hVar_eq]
  obtain ⟨C_W, hC_W⟩ := hbm_ringW.2
  choose C_k hC_k using fun c => (hbm_kc c).2
  choose C_v hC_v using fun c => (hbm_vc c).2
  have hint_K : Integrable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
      ringWeight M C ω_ring *
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂)))
      μR := by
    refine Integrable.of_bound
      (hbm_ringW.1.mul ((Finset.aestronglyMeasurable_fun_sum _ fun c _ => (hbm_kc c).1).const_mul _))
      (max 0 C_W * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, max 0 (C_k c)))
      (Filter.Eventually.of_forall fun ω_ring => ?_)
    rw [norm_mul, norm_mul]
    have hL2 : ‖((L : ℝ) ^ 2)⁻¹‖ = ((L : ℝ) ^ 2)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hL2]
    refine mul_le_mul (le_trans (hC_W ω_ring) (le_max_right _ _)) ?_ (by positivity) (le_max_left _ _)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => le_trans (hC_k c ω_ring) (le_max_right _ _))
  have hint_V : Integrable (fun ω_ring : {x // x ∈ ringSites R L} → M.G =>
      ringWeight M C ω_ring *
        (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          let mc := pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω - mc) ^ 2)))
      μR := by
    refine Integrable.of_bound
      (hbm_ringW.1.mul ((Finset.aestronglyMeasurable_fun_sum _ fun c _ => (hbm_vc c).1).const_mul _))
      (max 0 C_W * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, max 0 (C_v c)))
      (Filter.Eventually.of_forall fun ω_ring => ?_)
    rw [norm_mul, norm_mul]
    have hL2 : ‖((L : ℝ) ^ 2)⁻¹‖ = ((L : ℝ) ^ 2)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hL2]
    refine mul_le_mul (le_trans (hC_W ω_ring) (le_max_right _ _)) ?_ (by positivity) (le_max_left _ _)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => le_trans (hC_v c ω_ring) (le_max_right _ _))
  have hsub_ring :
      ringExpect M C (fun ω_ring =>
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellContact M (restrictSubcell C ω_ring c) A₁ A₂)) -
      ringExpect M C (fun ω_ring =>
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          let mc := pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (fun ω => (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂ ω - mc) ^ 2)) =
      ringExpect M C (fun ω_ring =>
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) := by
    unfold ringExpect
    rw [← mul_sub, ← integral_sub hint_K hint_V]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω_ring => ?_)
    dsimp only [pinnedCellHessian]
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  linarith only [hsub_ring]

end PCMMassGap
