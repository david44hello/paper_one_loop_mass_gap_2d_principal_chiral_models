-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.TorusBlockKernels
public import PCMMassGap.Proofs.AncestralBlockKernels

/-!
# Exact Product-Measure Factorization & Disjoint-Block Edge Marginal (§5.1, §5.3)

Proves the exact measure-theoretic factorization lemmas connecting iterated torus block
observation (`iterateBlockKernelsTraj` of `oneStepTorusObsKernel`) to the single-block
ancestral kernel (`ancestralBlockKernel`):
1. `lintegral_pi_finset_prod`: Tonelli product of independent marginals on `Measure.pi`
   for any `s : Finset κ` (`∫⁻ v, ∏ j ∈ s, f j (v j) ∂(Measure.pi μ) = ∏ j ∈ s, ∫⁻ x, f j x ∂(μ j)`).
2. `measurePreserving_piCurry_prob`: exact measure preservation of currying a product measure
   over `Σ j : κ, σ j` into `Measure.pi (fun j => Measure.pi (fun s => μ ⟨j, s⟩))`.
3. `measure_pi_bind_disjoint`: binding `Measure.pi μ` against a product of disjoint-block
   Markov kernels factors as `Measure.pi (fun j => (Measure.pi (μ|_j)).bind (K j))`.
4. `integral_pi_two_coords`: for distinct coordinates `x ≠ y` of a finite product probability
   measure `Measure.pi ν`, `∫ V, φ (V x) (V y) ∂(Measure.pi ν) = ∫ u, ∫ v, φ u v ∂(ν y) ∂(ν x)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### 1. Tonelli product of independent marginals on `Measure.pi` -/

/-- Exact Tonelli product formula on a finite product of probability measures for any subset
`s : Finset κ` of coordinates. -/
public lemma lintegral_pi_finset_prod
    {κ : Type*} [Fintype κ] [DecidableEq κ] {α : κ → Type*} [∀ j, MeasurableSpace (α j)]
    (μ : ∀ j, Measure (α j)) [∀ j, IsProbabilityMeasure (μ j)]
    (f : ∀ j, α j → ENNReal) (hf : ∀ j, Measurable (f j)) :
    ∀ s : Finset κ,
      (∫⁻ v : (∀ j, α j), ∏ j ∈ s, f j (v j) ∂Measure.pi μ) =
        ∏ j ∈ s, ∫⁻ x : α j, f j x ∂(μ j) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp [measure_univ]
  | insert a s ha ih =>
    let hsplit := measurePreserving_piEquivPiSubtypeProd μ (fun j => j = a)
    let eval_a : ((i : {j // j = a}) → α i.1) → α a := fun f => f ⟨a, rfl⟩
    have huniq : MeasurePreserving eval_a
        (@Measure.pi {j // j = a} (fun i => α i.1) (Subtype.fintype fun j => j = a) _
          (fun i => μ i.1))
        (μ a) := by
      refine ⟨measurable_pi_apply (⟨a, rfl⟩ : {j // j = a}), ?_⟩
      refine Measure.ext fun t ht => ?_
      rw [Measure.map_apply (measurable_pi_apply (⟨a, rfl⟩ : {j // j = a})) ht]
      let rect : (i : {j // j = a}) → Set (α i.1) := fun i => by
        cases i with
        | mk j hj => subst hj; exact t
      have hpre : eval_a ⁻¹' t = Set.univ.pi rect := by
        ext f
        simp only [Set.mem_preimage, Set.mem_univ_pi, eval_a]
        constructor
        · rintro hf ⟨j, hj⟩; subst hj; exact hf
        · intro hf; exact hf ⟨a, rfl⟩
      rw [hpre, @Measure.pi_pi {j // j = a} (fun i => α i.1) (Subtype.fintype fun j => j = a) _ _ _]
      have huniv_eq : (@Finset.univ {j // j = a} (Subtype.fintype fun j => j = a)) = {⟨a, rfl⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact hj
      rw [huniv_eq, Finset.prod_singleton]
    let Φ : (∀ j, α j) → α a × (∀ i : {j // j ≠ a}, α i.1) :=
      fun v => (v a, fun i => v i.1)
    have hΦ_eq : Φ =
        (Prod.map eval_a id) ∘ (MeasurableEquiv.piEquivPiSubtypeProd α (fun j => j = a)) := by
      funext v; rfl
    have hΦ_mp : MeasurePreserving Φ (Measure.pi μ)
        ((μ a).prod (Measure.pi fun i : {j // j ≠ a} => μ i.1)) := by
      rw [hΦ_eq]
      exact (huniq.prod (MeasurePreserving.id _)).comp hsplit
    let g_rest : (∀ i : {j // j ≠ a}, α i.1) → ENNReal :=
      fun w => ∏ j ∈ s, if h : j = a then 1 else f j (w ⟨j, h⟩)
    have hg_meas : Measurable g_rest := by
      refine Finset.measurable_prod s fun j _ => ?_
      by_cases hj : j = a
      · simp only [hj, ↓reduceDIte]; exact measurable_const
      · simp only [hj, ↓reduceDIte]
        exact (hf j).comp (measurable_pi_apply (⟨j, hj⟩ : {j // j ≠ a}))
    have hfg_eq : ∀ v : (∀ j, α j),
        (∏ j ∈ insert a s, f j (v j)) = f a (Φ v).1 * g_rest (Φ v).2 := by
      intro v
      rw [Finset.prod_insert ha]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ a := fun heq => ha (heq ▸ hj)
      simp [Φ, hne]
    simp_rw [hfg_eq]
    have hmeas_prod : Measurable (fun p : α a × (∀ i : {j // j ≠ a}, α i.1) =>
        f a p.1 * g_rest p.2) :=
      ((hf a).comp measurable_fst).mul (hg_meas.comp measurable_snd)
    rw [← lintegral_map hmeas_prod hΦ_mp.measurable, hΦ_mp.map_eq,
      lintegral_prod _ hmeas_prod.aemeasurable]
    simp_rw [lintegral_const_mul _ hg_meas]
    rw [lintegral_mul_const _ (hf a)]
    have hrest_eq :
        (∫⁻ w : (∀ i : {j // j ≠ a}, α i.1), g_rest w
          ∂Measure.pi fun i : {j // j ≠ a} => μ i.1) =
        ∫⁻ v : (∀ j, α j), ∏ j ∈ s, f j (v j) ∂Measure.pi μ := by
      have hsnd_mp : MeasurePreserving (fun v : (∀ j, α j) => (Φ v).2)
          (Measure.pi μ) (Measure.pi fun i : {j // j ≠ a} => μ i.1) :=
        measurePreserving_snd.comp hΦ_mp
      rw [← hsnd_mp.map_eq, lintegral_map hg_meas hsnd_mp.measurable]
      refine lintegral_congr fun v => ?_
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ a := fun heq => ha (heq ▸ hj)
      simp [Φ, hne]
    rw [hrest_eq, ih, Finset.prod_insert ha]

/-! ### 2. Currying preservation `Measure.pi (Σ j, σ j) → Measure.pi (j ↦ Measure.pi (σ j))` -/

/-- Exact measure preservation of currying a finite product of probability measures over a
sigma type `Σ j : κ, σ j` into a nested product `Measure.pi (fun j => Measure.pi (μ j))`. -/
public lemma measurePreserving_piCurry_prob
    {κ : Type*} [Fintype κ] [DecidableEq κ] {σ : κ → Type*} [∀ j, Fintype (σ j)]
    {α : Type*} [MeasurableSpace α]
    (μ : ∀ j : κ, σ j → Measure α) [∀ j s, IsProbabilityMeasure (μ j s)] :
    MeasurePreserving
      (MeasurableEquiv.piCurry (fun (j : κ) (_ : σ j) => α))
      (Measure.pi (fun p : Σ j : κ, σ j => μ p.1 p.2))
      (Measure.pi (fun j : κ => Measure.pi (fun s : σ j => μ j s))) := by
  let e_c := MeasurableEquiv.piCurry (fun (j : κ) (_ : σ j) => α)
  refine ⟨e_c.measurable, ?_⟩
  -- Prove both probability measures assign the same measure to every measurable set by checking
  -- on measurable rectangles `Set.univ.pi S` (Wait: each `S j : Set (σ j → α)` can be any
  -- measurable set, so we test `S j` by `MeasurableSpace.pi_eq_generateFrom` on rectangles of rectangles!)
  let C : ∀ j : κ, Set (Set (σ j → α)) :=
    fun j => Set.pi Set.univ '' Set.pi Set.univ (fun _ : σ j => {t : Set α | MeasurableSet t})
  have hC_gen : ∀ j : κ, MeasurableSpace.generateFrom (C j) = MeasurableSpace.pi := by
    intro j
    simpa [C, Set.mem_ofPred_eq] using
      (generateFrom_eq_pi
        (C := fun _ : σ j => {t : Set α | MeasurableSet t})
        (fun _ => MeasurableSpace.generateFrom_measurableSet)
        (fun _ => ⟨fun _ : ℕ => Set.univ, fun _ => MeasurableSet.univ, Set.iUnion_const _⟩))
  have hC_pi : ∀ j : κ, IsPiSystem (C j) :=
    fun j => IsPiSystem.pi (fun _ => fun _ hs _ ht _ => hs.inter ht)
  have hC_span : ∀ j : κ, (Measure.pi (fun s : σ j => μ j s)).FiniteSpanningSetsIn (C j) := by
    intro j
    refine
      { set := fun _ => Set.univ
        set_mem := fun _ => ⟨fun _ => Set.univ, fun _ _ => MeasurableSet.univ, by simp⟩
        finite := fun _ => by simp
        spanning := Set.iUnion_const _ }
  symm
  refine Measure.pi_eq_generateFrom hC_gen hC_pi hC_span ?_
  intro S hS
  choose t ht hSt using hS
  rw [Measure.map_apply e_c.measurable (MeasurableSet.univ_pi fun j => by
    rw [← hSt j]
    exact MeasurableSet.univ_pi fun s => ht j s (Set.mem_univ s))]
  have hpre : e_c ⁻¹' Set.univ.pi S =
      Set.univ.pi (fun p : Σ j : κ, σ j => t p.1 p.2) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hw ⟨j, s⟩
      have hj := hw j
      rw [← hSt j] at hj
      exact hj s (Set.mem_univ s)
    · intro hw j
      rw [← hSt j]
      intro s _
      exact hw ⟨j, s⟩
  rw [hpre, Measure.pi_pi]
  have hprod :
      (∏ p : Σ j : κ, σ j, μ p.1 p.2 (t p.1 p.2)) =
        ∏ j : κ, ∏ s : σ j, μ j s (t j s) :=
    Fintype.prod_sigma (fun p : Σ j : κ, σ j => μ p.1 p.2 (t p.1 p.2))
  rw [hprod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hSt j, Measure.pi_pi]

/-! ### 3. Exact Product-Measure Disjoint-Block Bind Factorization -/

/-- Exact product-measure factorization for disjoint blocks: given a bijection
`e : (Σ j : κ, σ j) ≃ ι` partitioning a finite index set `ι` into blocks `σ j`, binding
`Measure.pi μ` against `w ↦ Measure.pi (fun j => K j (fun s => w (e ⟨j, s⟩)))` yields the
exact product measure `Measure.pi (fun j => (Measure.pi (fun s => μ (e ⟨j, s⟩))).bind (K j))`. -/
public theorem measure_pi_bind_disjoint
    {ι κ α β : Type*} {σ : κ → Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [∀ j, Fintype (σ j)]
    [MeasurableSpace α] [MeasurableSpace β]
    (e : (Σ j : κ, σ j) ≃ ι)
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (K : ∀ j : κ, Kernel (σ j → α) β) [∀ j, IsMarkovKernel (K j)] :
    (Measure.pi μ).bind
        (fun w : ι → α => Measure.pi (fun j : κ => K j (fun s : σ j => w (e ⟨j, s⟩)))) =
      Measure.pi (fun j : κ => (Measure.pi (fun s : σ j => μ (e ⟨j, s⟩))).bind (K j)) := by
  have hmeas_slice : ∀ j : κ, Measurable (fun w : ι → α => fun s : σ j => w (e ⟨j, s⟩)) :=
    fun j => Measurable.of_eval fun s => measurable_pi_apply (e ⟨j, s⟩)
  have hmeas_rhs_ker :
      Measurable (fun w : ι → α => Measure.pi (fun j : κ => K j (fun s : σ j => w (e ⟨j, s⟩)))) :=
    measurable_measure_pi (fun j => (K j).comap _ (hmeas_slice j))
  have hprob_comp : ∀ j : κ,
      IsProbabilityMeasure ((Measure.pi (fun s : σ j => μ (e ⟨j, s⟩))).bind (K j)) := by
    intro j
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (K j).measurable.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi ht) hmeas_rhs_ker.aemeasurable]
  have hrect : ∀ w : ι → α,
      Measure.pi (fun j : κ => K j (fun s : σ j => w (e ⟨j, s⟩))) (Set.univ.pi t) =
        ∏ j : κ, K j (fun s : σ j => w (e ⟨j, s⟩)) (t j) :=
    fun w => Measure.pi_pi _ _
  simp_rw [hrect]
  let f_j : ∀ j : κ, (σ j → α) → ENNReal := fun j u => K j u (t j)
  have hf_meas : ∀ j : κ, Measurable (f_j j) :=
    fun j => (Measure.measurable_coe (ht j)).comp (K j).measurable
  let e_left : (ι → α) ≃ᵐ ((Σ j : κ, σ j) → α) :=
    MeasurableEquiv.piCongrLeft (fun _ : Σ j : κ, σ j => α) e.symm
  let e_curry : ((Σ j : κ, σ j) → α) ≃ᵐ (∀ j : κ, σ j → α) :=
    MeasurableEquiv.piCurry (fun (j : κ) (_ : σ j) => α)
  let e_pi : (ι → α) ≃ᵐ (∀ j : κ, σ j → α) := e_left.trans e_curry
  have hmp_left : MeasurePreserving e_left (Measure.pi μ)
      (Measure.pi (fun p : Σ j : κ, σ j => μ (e p))) := by
    have h1 := measurePreserving_piCongrLeft (fun p : Σ j : κ, σ j => μ (e p)) e.symm
    have heq : (fun i : ι => μ (e (e.symm i))) = μ := funext fun i => by simp
    simpa [e_left, heq] using h1
  have hmp_curry : MeasurePreserving e_curry
      (Measure.pi (fun p : Σ j : κ, σ j => μ (e p)))
      (Measure.pi (fun j : κ => Measure.pi (fun s : σ j => μ (e ⟨j, s⟩)))) :=
    measurePreserving_piCurry_prob (fun j s => μ (e ⟨j, s⟩))
  have hmp : MeasurePreserving e_pi (Measure.pi μ)
      (Measure.pi (fun j : κ => Measure.pi (fun s : σ j => μ (e ⟨j, s⟩)))) :=
    hmp_curry.comp hmp_left
  have hmeas_prod_f : Measurable (fun v : (∀ j : κ, σ j → α) => ∏ j : κ, f_j j (v j)) :=
    Finset.measurable_prod _ fun j _ => (hf_meas j).comp (measurable_pi_apply j)
  have hlint :
      (∫⁻ w, ∏ j : κ, f_j j (fun s : σ j => w (e ⟨j, s⟩)) ∂Measure.pi μ) =
      ∫⁻ v : (∀ j : κ, σ j → α), ∏ j : κ, f_j j (v j)
        ∂Measure.pi (fun j : κ => Measure.pi (fun s : σ j => μ (e ⟨j, s⟩))) := by
    rw [← hmp.map_eq, lintegral_map hmeas_prod_f e_pi.measurable]
    refine lintegral_congr fun w => ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    funext s
    simp [e_pi, e_left, e_curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Sigma.curry]
  rw [hlint, lintegral_pi_finset_prod _ f_j hf_meas Finset.univ]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (Measure.bind_apply (ht j) (K j).measurable.aemeasurable).symm

/-! ### 4. Two-Coordinate Marginal Integral on a Finite Product Probability Space -/

/-- Exact two-coordinate marginalization on a finite product probability space `Measure.pi ν`:
for distinct indices `x ≠ y` and any bounded measurable `φ : α → α → ℝ`,
`∫ V, φ (V x) (V y) ∂(Measure.pi ν) = ∫ u, ∫ v, φ u v ∂(ν y) ∂(ν x)`. -/
public theorem integral_pi_two_coords
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (ν : ι → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    {x y : ι} (hxy : x ≠ y)
    (φ : α → α → ℝ) (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_bdd : ∃ C, ∀ u v, |φ u v| ≤ C) :
    (∫ V : ι → α, φ (V x) (V y) ∂Measure.pi ν) =
      ∫ u : α, ∫ v : α, φ u v ∂(ν y) ∂(ν x) := by
  -- Map `V ↦ (V x, V y)` preserves `Measure.pi ν` into `(ν x).prod (ν y)`
  have hmp_pair : MeasurePreserving (fun V : ι → α => (V x, V y))
      (Measure.pi ν) ((ν x).prod (ν y)) := by
    refine ⟨(measurable_pi_apply x).prodMk (measurable_pi_apply y), ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply ((measurable_pi_apply x).prodMk (measurable_pi_apply y)) (hs.prod ht)]
    let rect : ι → Set α := fun i => if i = x then s else if i = y then t else Set.univ
    have hpre : (fun V : ι → α => (V x, V y)) ⁻¹' (s ×ˢ t) = Set.univ.pi rect := by
      ext V
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · rintro ⟨hx, hy⟩ i
        dsimp only [rect]
        split_ifs with hix hiy
        · subst hix; exact hx
        · subst hiy; exact hy
        · trivial
      · intro h
        refine ⟨?_, ?_⟩
        · have := h x; simpa [rect] using this
        · have := h y; simpa [rect, hxy.symm] using this
    rw [hpre, Measure.pi_pi]
    have hprod : (∏ i : ι, ν i (rect i)) = ν x s * ν y t := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
      have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase x) _ hy_mem]
      have hrest : ∏ i ∈ (Finset.univ.erase x).erase y, ν i (rect i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hiy : i ≠ y := (Finset.mem_erase.mp hi).1
        have hix : i ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [rect, hix, hiy]
      rw [hrest, mul_one]
      simp [rect, hxy.symm]
    exact hprod
  have hmap_int :
      (∫ V : ι → α, φ (V x) (V y) ∂Measure.pi ν) =
        ∫ p : α × α, Function.uncurry φ p ∂((ν x).prod (ν y)) := by
    rw [← hmp_pair.map_eq, integral_map hmp_pair.measurable.aemeasurable hφ_meas.aestronglyMeasurable]
    rfl
  rw [hmap_int]
  rcases hφ_bdd with ⟨C, hC⟩
  have hint : Integrable (Function.uncurry φ) ((ν x).prod (ν y)) :=
    (integrable_const C).mono' hφ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        simpa [Real.norm_eq_abs, Function.uncurry] using hC p.1 p.2)
  exact integral_prod (Function.uncurry φ) hint

end PCMMassGap
