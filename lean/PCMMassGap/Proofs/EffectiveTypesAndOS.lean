-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.Hilbert
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.PhysicalFoundations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Proofs: Effective Types & Osterwalder–Schrader Transfer Operator

Complete proofs of:
1. `lemma_5_2_effective_types_proof` (Lemma 5.2: constructing a normalized `TypeRealization M π`
   for every continuous irreducible unitary representation `π : EffectiveIrrep M` by building
   the concrete finite-dimensional faithful self-dual unitary representation `MatrixEntrySpace M`
   on matrix entries of `M.ρ` with Haar `L²` inner product, invoking the abstract compact-group
   tensor-power theorem `ET.brauer_burnside_tensor_power`, realizing `W^{\otimes k}` inside
   `matrixPolySubalgebra M k ⊆ C(G^k, ℂ)` via `PiTensorProduct.lift` with injectivity proved by
   Fubini + `stdOrthonormalBasis`, normalizing via `IsOpenPosMeasure`, and proving supremum and
   chord-Lipschitz bounds via `Algebra.adjoin_induction`);
2. `os_contraction_and_spectral_bounds_proof` (§5.2–5.3: symmetry, positivity, and contraction
   of `transferOp M μ` on `ReflectionHilbert M μ`, dense-subspace even-moment passage to
   `‖T|_K‖ ≤ e^{-a}`, and separated-block spectral gap upper bound).
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. `lemma_5_2_effective_types_proof` (Lemma 5.2) -/

private lemma matrix_entry_norm_le_one_of_unitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) (a b : Fin N) : ‖U a b‖ ≤ 1 := by
  have hbb : (Uᴴ * U) b b = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply] at hbb
  have hre := congrArg Complex.re hbb
  rw [Complex.one_re, Complex.re_sum] at hre
  have hsingle : ((Uᴴ b a * U a b).re) ≤ ∑ k : Fin N, ((Uᴴ b k * U k b).re) :=
    Finset.single_le_sum
      (f := fun k : Fin N => (Uᴴ b k * U k b).re)
      (fun k _ => by
        simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
                   Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg (U k b).re, sq_nonneg (U k b).im])
      (Finset.mem_univ a)
  have heq : (Uᴴ b a * U a b).re = ‖U a b‖ ^ 2 := by
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
               Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : ‖U a b‖ ^ 2 ≤ 1 := by linarith
  nlinarith [norm_nonneg (U a b)]

private lemma matrix_entry_norm_le_frob' {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    ‖A a b‖ ≤ Real.sqrt (frobNormSq A) := by
  have hterm : ‖A a b‖ ^ 2 = (A a b).re ^ 2 + (A a b).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsum : frobNormSq A = ∑ k : Fin N, ∑ l : Fin N, ((A l k).re ^ 2 + (A l k).im ^ 2) := by
    unfold frobNormSq frobInner
    change (∑ k : Fin N, (Aᴴ * A) k k).re = _
    rw [Complex.re_sum]
    congr 1; ext k
    rw [Matrix.mul_apply, Complex.re_sum]
    congr 1; ext l
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
               Complex.conj_re, Complex.conj_im]
    ring
  have hle : ‖A a b‖ ^ 2 ≤ frobNormSq A := by
    rw [hsum, hterm]
    have hinner : (A a b).re ^ 2 + (A a b).im ^ 2 ≤
        ∑ l : Fin N, ((A l b).re ^ 2 + (A l b).im ^ 2) :=
      Finset.single_le_sum (f := fun l : Fin N => (A l b).re ^ 2 + (A l b).im ^ 2)
        (fun l _ => by positivity) (Finset.mem_univ a)
    exact le_trans hinner
      (Finset.single_le_sum
        (f := fun k : Fin N => ∑ l : Fin N, ((A l k).re ^ 2 + (A l k).im ^ 2))
        (fun k _ => Finset.sum_nonneg fun l _ => by positivity)
        (Finset.mem_univ b))
  rw [← Real.sqrt_sq (norm_nonneg (A a b))]
  exact Real.sqrt_le_sqrt hle

private lemma matrixPolySubalgebra_bdd_and_lip (M : PCMGroupRep) (k : ℕ)
    (g : C(Fin k → M.G, ℂ)) (hg : g ∈ matrixPolySubalgebra M k) :
    ∃ (C L : ℝ), 0 ≤ C ∧ 0 ≤ L ∧
      (∀ u : Fin k → M.G, ‖g u‖ ≤ C) ∧
      (∀ u v : Fin k → M.G, ‖g u - g v‖ ≤ L * ∑ i : Fin k, M.chordDist (u i) (v i)) := by
  let gen : Set C(Fin k → M.G, ℂ) :=
    {f : C(Fin k → M.G, ℂ) |
      ∃ (i : Fin k) (a b : Fin M.repDim),
        (∀ u, f u = M.ρ (u i) a b) ∨ (∀ u, f u = star (M.ρ (u i) a b))}
  have hmem : g ∈ Algebra.adjoin ℂ gen := hg
  refine Algebra.adjoin_induction
    (p := fun f _ => ∃ (C L : ℝ), 0 ≤ C ∧ 0 ≤ L ∧
      (∀ u : Fin k → M.G, ‖f u‖ ≤ C) ∧
      (∀ u v : Fin k → M.G, ‖f u - f v‖ ≤ L * ∑ i : Fin k, M.chordDist (u i) (v i)))
    ?_ ?_ ?_ ?_ hmem
  · -- Generators
    rintro f ⟨i, a, b, hf | hf⟩
    · refine ⟨1, 1, zero_le_one, zero_le_one, fun u => ?_, fun u v => ?_⟩
      · rw [hf u]
        exact matrix_entry_norm_le_one_of_unitary (M.ρ (u i)) (M.ρ_unitary (u i)) a b
      · rw [hf u, hf v, one_mul]
        have h1 : ‖M.ρ (u i) a b - M.ρ (v i) a b‖ ≤ M.chordDist (u i) (v i) := by
          change ‖(M.ρ (u i) - M.ρ (v i)) a b‖ ≤ Real.sqrt (frobNormSq (M.ρ (u i) - M.ρ (v i)))
          exact matrix_entry_norm_le_frob' (M.ρ (u i) - M.ρ (v i)) a b
        have h2 : M.chordDist (u i) (v i) ≤ ∑ j : Fin k, M.chordDist (u j) (v j) :=
          Finset.single_le_sum (f := fun j : Fin k => M.chordDist (u j) (v j))
            (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
        exact le_trans h1 h2
    · refine ⟨1, 1, zero_le_one, zero_le_one, fun u => ?_, fun u v => ?_⟩
      · rw [hf u, norm_star]
        exact matrix_entry_norm_le_one_of_unitary (M.ρ (u i)) (M.ρ_unitary (u i)) a b
      · rw [hf u, hf v, ← star_sub, norm_star, one_mul]
        have h1 : ‖M.ρ (u i) a b - M.ρ (v i) a b‖ ≤ M.chordDist (u i) (v i) := by
          change ‖(M.ρ (u i) - M.ρ (v i)) a b‖ ≤ Real.sqrt (frobNormSq (M.ρ (u i) - M.ρ (v i)))
          exact matrix_entry_norm_le_frob' (M.ρ (u i) - M.ρ (v i)) a b
        have h2 : M.chordDist (u i) (v i) ≤ ∑ j : Fin k, M.chordDist (u j) (v j) :=
          Finset.single_le_sum (f := fun j : Fin k => M.chordDist (u j) (v j))
            (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
        exact le_trans h1 h2
  · -- Scalars
    intro r
    refine ⟨‖r‖, 0, norm_nonneg r, le_rfl, fun _ => le_rfl, fun _ _ => ?_⟩
    simp
  · -- Addition
    rintro f₁ f₂ _ _ ⟨C₁, L₁, hC₁, hL₁, hb₁, hl₁⟩ ⟨C₂, L₂, hC₂, hL₂, hb₂, hl₂⟩
    refine ⟨C₁ + C₂, L₁ + L₂, add_nonneg hC₁ hC₂, add_nonneg hL₁ hL₂, fun u => ?_, fun u v => ?_⟩
    · exact le_trans (norm_add_le _ _) (add_le_add (hb₁ u) (hb₂ u))
    · have hrew : (f₁ + f₂) u - (f₁ + f₂) v = (f₁ u - f₁ v) + (f₂ u - f₂ v) := by
        simp [ContinuousMap.add_apply]; ring
      rw [hrew]
      calc ‖(f₁ u - f₁ v) + (f₂ u - f₂ v)‖
          ≤ ‖f₁ u - f₁ v‖ + ‖f₂ u - f₂ v‖ := norm_add_le _ _
        _ ≤ L₁ * ∑ i : Fin k, M.chordDist (u i) (v i) +
            L₂ * ∑ i : Fin k, M.chordDist (u i) (v i) := add_le_add (hl₁ u v) (hl₂ u v)
        _ = (L₁ + L₂) * ∑ i : Fin k, M.chordDist (u i) (v i) := by ring
  · -- Multiplication
    rintro f₁ f₂ _ _ ⟨C₁, L₁, hC₁, hL₁, hb₁, hl₁⟩ ⟨C₂, L₂, hC₂, hL₂, hb₂, hl₂⟩
    refine ⟨C₁ * C₂, C₁ * L₂ + L₁ * C₂, mul_nonneg hC₁ hC₂, by positivity,
            fun u => ?_, fun u v => ?_⟩
    · change ‖f₁ u * f₂ u‖ ≤ C₁ * C₂
      rw [norm_mul]
      exact mul_le_mul (hb₁ u) (hb₂ u) (norm_nonneg _) hC₁
    · have hrew : (f₁ * f₂) u - (f₁ * f₂) v =
          f₁ u * (f₂ u - f₂ v) + (f₁ u - f₁ v) * f₂ v := by
        simp [ContinuousMap.mul_apply]; ring
      rw [hrew]
      have h1 : ‖f₁ u * (f₂ u - f₂ v)‖ ≤ C₁ * (L₂ * ∑ i : Fin k, M.chordDist (u i) (v i)) := by
        rw [norm_mul]
        exact mul_le_mul (hb₁ u) (hl₂ u v) (norm_nonneg _) hC₁
      have h2 : ‖(f₁ u - f₁ v) * f₂ v‖ ≤ (L₁ * ∑ i : Fin k, M.chordDist (u i) (v i)) * C₂ := by
        rw [norm_mul]
        exact mul_le_mul (hl₁ u v) (hb₂ v) (norm_nonneg _) (by
          exact mul_nonneg hL₁ (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _))
      calc ‖f₁ u * (f₂ u - f₂ v) + (f₁ u - f₁ v) * f₂ v‖
          ≤ ‖f₁ u * (f₂ u - f₂ v)‖ + ‖(f₁ u - f₁ v) * f₂ v‖ := norm_add_le _ _
        _ ≤ C₁ * (L₂ * ∑ i : Fin k, M.chordDist (u i) (v i)) +
            (L₁ * ∑ i : Fin k, M.chordDist (u i) (v i)) * C₂ := add_le_add h1 h2
        _ = (C₁ * L₂ + L₁ * C₂) * ∑ i : Fin k, M.chordDist (u i) (v i) := by ring

private lemma haarL2Sq_pos_of_continuous_ne_zero (M : PCMGroupRep) (k : ℕ)
    (g : C(Fin k → M.G, ℂ)) (hne : ∃ u : Fin k → M.G, g u ≠ 0) :
    0 < haarL2Sq M g := by
  rcases hne with ⟨u₀, hu₀⟩
  set c : ℝ := ‖g u₀‖ ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
  let V : Set (Fin k → M.G) := {u | c / 2 < ‖g u‖ ^ 2}
  have hcont : Continuous (fun u : Fin k → M.G => ‖g u‖ ^ 2) := (g.continuous.norm).pow 2
  have hV_open : IsOpen V := isOpen_lt continuous_const hcont
  have hV_ne : V.Nonempty := ⟨u₀, by dsimp [V, c]; linarith⟩
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have hopenPos : Measure.IsOpenPosMeasure (M.productHaar (Fin k)) := by
    unfold PCMGroupRep.productHaar
    infer_instance
  have hV_pos : (M.productHaar (Fin k)) V ≠ 0 := hV_open.measure_ne_zero _ hV_ne
  have hV_fin : (M.productHaar (Fin k)) V ≠ ⊤ := measure_ne_top _ _
  have hV_toReal_pos : 0 < ((M.productHaar (Fin k)) V).toReal :=
    ENNReal.toReal_pos hV_pos hV_fin
  have hg_int : Integrable (fun u : Fin k → M.G => ‖g u‖ ^ 2) (M.productHaar (Fin k)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_int : Integrable (V.indicator (fun _ => c / 2)) (M.productHaar (Fin k)) :=
    (integrable_const (c / 2)).indicator hV_meas
  have hle : ∀ u : Fin k → M.G, V.indicator (fun _ => c / 2) u ≤ ‖g u‖ ^ 2 := by
    intro u
    by_cases hu : u ∈ V
    · rw [Set.indicator_of_mem hu]
      exact le_of_lt hu
    · rw [Set.indicator_of_notMem hu]
      exact sq_nonneg _
  have hint_le := integral_mono hind_int hg_int hle
  have hint_ind : ∫ u, V.indicator (fun _ => c / 2) u ∂(M.productHaar (Fin k)) =
      ((M.productHaar (Fin k)) V).toReal * (c / 2) := by
    rw [integral_indicator hV_meas, setIntegral_const, smul_eq_mul]
    rfl
  unfold haarL2Sq
  have hprod_pos : 0 < ((M.productHaar (Fin k)) V).toReal * (c / 2) := by positivity
  linarith

private lemma single_haarL2Sq_pos_of_continuous_ne_zero (M : PCMGroupRep)
    (g : C(M.G, ℂ)) (hne : ∃ u : M.G, g u ≠ 0) :
    0 < ∫ u : M.G, ‖g u‖ ^ 2 ∂M.haarProb := by
  rcases hne with ⟨u₀, hu₀⟩
  set c : ℝ := ‖g u₀‖ ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
  let V : Set M.G := {u | c / 2 < ‖g u‖ ^ 2}
  have hcont : Continuous (fun u : M.G => ‖g u‖ ^ 2) := (g.continuous.norm).pow 2
  have hV_open : IsOpen V := isOpen_lt continuous_const hcont
  have hV_ne : V.Nonempty := ⟨u₀, by dsimp [V, c]; linarith⟩
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have hV_pos : M.haarProb V ≠ 0 := hV_open.measure_ne_zero M.haarProb hV_ne
  have hV_fin : M.haarProb V ≠ ⊤ := measure_ne_top _ _
  have hV_toReal_pos : 0 < (M.haarProb V).toReal := ENNReal.toReal_pos hV_pos hV_fin
  have hg_int : Integrable (fun u : M.G => ‖g u‖ ^ 2) M.haarProb :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_int : Integrable (V.indicator (fun _ => c / 2)) M.haarProb :=
    (integrable_const (c / 2)).indicator hV_meas
  have hle : ∀ u : M.G, V.indicator (fun _ => c / 2) u ≤ ‖g u‖ ^ 2 := by
    intro u
    by_cases hu : u ∈ V
    · rw [Set.indicator_of_mem hu]; exact le_of_lt hu
    · rw [Set.indicator_of_notMem hu]; exact sq_nonneg _
  have hint_le := integral_mono hind_int hg_int hle
  have hint_ind : ∫ u, V.indicator (fun _ => c / 2) u ∂M.haarProb =
      (M.haarProb V).toReal * (c / 2) := by
    rw [integral_indicator hV_meas, setIntegral_const, smul_eq_mul]
    rfl
  have hprod_pos : 0 < (M.haarProb V).toReal * (c / 2) := by positivity
  linarith

private lemma continuous_effectiveAct (M : PCMGroupRep) (q : EffectiveGroup M.G) :
    Continuous (effectiveAct q) := by
  induction q using QuotientGroup.induction_on with
  | H p =>
    change Continuous (fun u : M.G => p.1 * u * p.2⁻¹)
    exact (continuous_const.mul continuous_id).mul continuous_const

private lemma effectiveAct_one {G : Type*} [Group G] (u : G) :
    effectiveAct (1 : EffectiveGroup G) u = u := by
  change (1 : G) * u * (1 : G)⁻¹ = u
  simp

private lemma effectiveAct_mul {G : Type*} [Group G] (q₁ q₂ : EffectiveGroup G) (u : G) :
    effectiveAct (q₁ * q₂) u = effectiveAct q₁ (effectiveAct q₂ u) := by
  induction q₁ using QuotientGroup.induction_on with
  | H p₁ =>
    induction q₂ using QuotientGroup.induction_on with
    | H p₂ =>
      change (p₁.1 * p₂.1) * u * (p₁.2 * p₂.2)⁻¹ = p₁.1 * (p₂.1 * u * p₂.2⁻¹) * p₁.2⁻¹
      simp [mul_assoc]

private lemma haar_integral_mul_right_eq_self (M : PCMGroupRep) (b : M.G)
    {φ : M.G → ℝ} (hφ : Continuous φ) :
    ∫ u : M.G, φ (u * b) ∂M.haarProb = ∫ u : M.G, φ u ∂M.haarProb := by
  have hmeas_rb : Measurable (fun u : M.G => u * b) := (continuous_id.mul continuous_const).measurable
  let μ' : Measure M.G := Measure.map (fun u : M.G => u * b) M.haarProb
  have hμ'_prob : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hmeas_rb MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ'_left : μ'.IsMulLeftInvariant := by
    constructor
    intro g
    dsimp only [μ']
    have hmeas_lg : Measurable (fun x : M.G => g * x) :=
      (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hmeas_lg hmeas_rb]
    have hcomm : (fun u : M.G => g * u) ∘ (fun u : M.G => u * b) =
        (fun u : M.G => u * b) ∘ (fun u : M.G => g * u) := by
      funext u; simp [mul_assoc]
    rw [hcomm, ← Measure.map_map hmeas_rb hmeas_lg, MeasureTheory.map_mul_left_eq_self]
  have hfac : Measure.haarScalarFactor μ' M.haarProb = 1 := by
    have h1 := Measure.haarScalarFactor_eq_integral_div μ' M.haarProb
      (f := fun _ : M.G => (1 : ℝ)) continuous_const (HasCompactSupport.of_compactSpace _)
      (by simp)
    have h2 : ((Measure.haarScalarFactor μ' M.haarProb : NNReal) : ℝ) = 1 := by
      simpa using h1
    exact_mod_cast h2
  have heq := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ' M.haarProb
    hφ (HasCompactSupport.of_compactSpace _)
  rw [hfac, one_smul] at heq
  have hmap : ∫ u : M.G, φ u ∂μ' = ∫ u : M.G, φ (u * b) ∂M.haarProb :=
    integral_map hmeas_rb.aemeasurable hφ.aestronglyMeasurable
  linarith

private lemma haar_integral_effectiveAct_eq (M : PCMGroupRep) (q : EffectiveGroup M.G)
    {φ : M.G → ℝ} (hφ : Continuous φ) :
    ∫ u : M.G, φ (effectiveAct q u) ∂M.haarProb = ∫ u : M.G, φ u ∂M.haarProb := by
  induction q using QuotientGroup.induction_on with
  | H p =>
    change ∫ u : M.G, φ (p.1 * u * p.2⁻¹) ∂M.haarProb = ∫ u : M.G, φ u ∂M.haarProb
    have h1 : ∫ u : M.G, φ (p.1 * u * p.2⁻¹) ∂M.haarProb =
        ∫ u : M.G, φ (p.1 * (u * p.2⁻¹)) ∂M.haarProb := by
      congr 1; funext u; rw [mul_assoc]
    rw [h1]
    have h2 : ∫ u : M.G, φ (p.1 * (u * p.2⁻¹)) ∂M.haarProb =
        ∫ u : M.G, φ (p.1 * u) ∂M.haarProb :=
      haar_integral_mul_right_eq_self M p.2⁻¹ (hφ.comp (continuous_const.mul continuous_id))
    rw [h2]
    exact MeasureTheory.integral_mul_left_eq_self φ p.1

/-! ### Finite-dimensional faithful self-dual unitary matrix-entry space `W` -/

private noncomputable def matEntryFun (M : PCMGroupRep) (a b : Fin M.repDim) : C(M.G, ℂ) :=
  ⟨fun u => M.ρ u a b,
    (continuous_apply b).comp ((continuous_apply a).comp M.ρ_continuous)⟩

private noncomputable def matEntryConjFun (M : PCMGroupRep) (a b : Fin M.repDim) : C(M.G, ℂ) :=
  ⟨fun u => star (M.ρ u a b),
    continuous_star.comp (matEntryFun M a b).continuous⟩

private noncomputable def matEntryGen (M : PCMGroupRep) :
    (Fin M.repDim × Fin M.repDim ⊕ Fin M.repDim × Fin M.repDim) → C(M.G, ℂ)
  | Sum.inl (a, b) => matEntryFun M a b
  | Sum.inr (a, b) => matEntryConjFun M a b

private noncomputable def matrixEntrySubmodule (M : PCMGroupRep) : Submodule ℂ C(M.G, ℂ) :=
  Submodule.span ℂ (Set.range (matEntryGen M))

private lemma matrixEntrySubmodule_star_mem (M : PCMGroupRep) {f : C(M.G, ℂ)}
    (hf : f ∈ matrixEntrySubmodule M) : star f ∈ matrixEntrySubmodule M := by
  refine Submodule.span_induction
    (p := fun g _ => star g ∈ matrixEntrySubmodule M) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    rcases idx with ⟨a, b⟩ | ⟨a, b⟩
    · have heq : star (matEntryGen M (Sum.inl (a, b))) = matEntryGen M (Sum.inr (a, b)) := by
        ext u; rfl
      rw [heq]
      exact Submodule.subset_span ⟨Sum.inr (a, b), rfl⟩
    · have heq : star (matEntryGen M (Sum.inr (a, b))) = matEntryGen M (Sum.inl (a, b)) := by
        ext u; change star (star (M.ρ u a b)) = M.ρ u a b; exact star_star _
      rw [heq]
      exact Submodule.subset_span ⟨Sum.inl (a, b), rfl⟩
  · rw [star_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [star_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [star_smul]; exact Submodule.smul_mem _ _ hx

private noncomputable def geffPullback (M : PCMGroupRep) (q : EffectiveGroup M.G) :
    C(M.G, ℂ) →ₗ[ℂ] C(M.G, ℂ) where
  toFun f := ⟨fun u => f (effectiveAct q⁻¹ u), f.continuous.comp (continuous_effectiveAct M q⁻¹)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma matrixEntrySubmodule_geff_mem (M : PCMGroupRep) (q : EffectiveGroup M.G)
    {f : C(M.G, ℂ)} (hf : f ∈ matrixEntrySubmodule M) :
    geffPullback M q f ∈ matrixEntrySubmodule M := by
  have hgen_inl : ∀ a b : Fin M.repDim,
      geffPullback M q (matEntryFun M a b) ∈ matrixEntrySubmodule M := by
    intro a b
    rcases QuotientGroup.mk_surjective q⁻¹ with ⟨⟨g₁, g₂⟩, hqp⟩
    have hexp : geffPullback M q (matEntryFun M a b) =
        ∑ c : Fin M.repDim, ∑ d : Fin M.repDim,
          (M.ρ g₁ a c * M.ρ g₂⁻¹ d b) • matEntryFun M c d := by
      ext u
      simp only [geffPullback, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
                 matEntryFun, ← hqp, ContinuousMap.coe_sum, Finset.sum_apply,
                 ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      change (M.ρ (g₁ * u * g₂⁻¹)) a b = _
      rw [map_mul, map_mul, Matrix.mul_apply]
      conv_lhs =>
        arg 2; ext d
        rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hexp]
    refine Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun d _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (c, d), rfl⟩)
  refine Submodule.span_induction
    (p := fun g _ => geffPullback M q g ∈ matrixEntrySubmodule M) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    rcases idx with ⟨a, b⟩ | ⟨a, b⟩
    · exact hgen_inl a b
    · have hstar : geffPullback M q (matEntryConjFun M a b) =
          star (geffPullback M q (matEntryFun M a b)) := by
        ext u; rfl
      change geffPullback M q (matEntryConjFun M a b) ∈ matrixEntrySubmodule M
      rw [hstar]
      exact matrixEntrySubmodule_star_mem M (hgen_inl a b)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- Wrapper equipping `matrixEntrySubmodule M` with the Haar `L²` inner product. -/
private structure MatrixEntrySpace (M : PCMGroupRep) where
  val : matrixEntrySubmodule M

private lemma MatrixEntrySpace.ext {M : PCMGroupRep} {x y : MatrixEntrySpace M}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private noncomputable instance MatrixEntrySpace.instZero (M : PCMGroupRep) :
    Zero (MatrixEntrySpace M) := ⟨⟨0⟩⟩

private noncomputable instance MatrixEntrySpace.instAdd (M : PCMGroupRep) :
    Add (MatrixEntrySpace M) := ⟨fun x y => ⟨x.val + y.val⟩⟩

private noncomputable instance MatrixEntrySpace.instNeg (M : PCMGroupRep) :
    Neg (MatrixEntrySpace M) := ⟨fun x => ⟨-x.val⟩⟩

private noncomputable instance MatrixEntrySpace.instSub (M : PCMGroupRep) :
    Sub (MatrixEntrySpace M) := ⟨fun x y => ⟨x.val - y.val⟩⟩

private noncomputable instance MatrixEntrySpace.instAddCommGroup (M : PCMGroupRep) :
    AddCommGroup (MatrixEntrySpace M) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := MatrixEntrySpace.ext (add_assoc _ _ _)
  zero_add _ := MatrixEntrySpace.ext (zero_add _)
  add_zero _ := MatrixEntrySpace.ext (add_zero _)
  neg_add_cancel _ := MatrixEntrySpace.ext (neg_add_cancel _)
  add_comm _ _ := MatrixEntrySpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := MatrixEntrySpace.ext (sub_eq_add_neg _ _)

private noncomputable instance MatrixEntrySpace.instModule (M : PCMGroupRep) :
    Module ℂ (MatrixEntrySpace M) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := MatrixEntrySpace.ext (one_smul _ _)
  mul_smul _ _ _ := MatrixEntrySpace.ext (mul_smul _ _ _)
  smul_zero _ := MatrixEntrySpace.ext (smul_zero _)
  smul_add _ _ _ := MatrixEntrySpace.ext (smul_add _ _ _)
  add_smul _ _ _ := MatrixEntrySpace.ext (add_smul _ _ _)
  zero_smul _ := MatrixEntrySpace.ext (zero_smul _ _)

private noncomputable def MatrixEntrySpace.linearEquiv (M : PCMGroupRep) :
    MatrixEntrySpace M ≃ₗ[ℂ] matrixEntrySubmodule M where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance MatrixEntrySpace.instFiniteDimensional (M : PCMGroupRep) :
    FiniteDimensional ℂ (MatrixEntrySpace M) := by
  have : FiniteDimensional ℂ (matrixEntrySubmodule M) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range (matEntryGen M))
  exact (MatrixEntrySpace.linearEquiv M).symm.finiteDimensional

@[instance_reducible]
private noncomputable def matrixEntryCore (M : PCMGroupRep) :
    InnerProductSpace.Core ℂ (MatrixEntrySpace M) where
  inner x y := ∫ u : M.G, star (x.val.1 u) * y.val.1 u ∂M.haarProb
  conj_inner_symm x y := by
    have hint : Integrable (fun u : M.G => star (y.val.1 u) * x.val.1 u) M.haarProb :=
      ((continuous_star.comp y.val.1.continuous).mul x.val.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint
    change Complex.conjCLE.toContinuousLinearMap (∫ u, star (y.val.1 u) * x.val.1 u ∂M.haarProb) = _
    rw [← hcomm]
    congr 1; funext u
    change starRingEnd ℂ (star (y.val.1 u) * x.val.1 u) = star (x.val.1 u) * y.val.1 u
    rw [map_mul]
    simp [mul_comm]
  re_inner_nonneg x := by
    have hint : Integrable (fun u : M.G => star (x.val.1 u) * x.val.1 u) M.haarProb :=
      ((continuous_star.comp x.val.1.continuous).mul x.val.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre : (∫ u : M.G, star (x.val.1 u) * x.val.1 u ∂M.haarProb).re =
        ∫ u : M.G, ‖x.val.1 u‖ ^ 2 ∂M.haarProb := by
      have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint
      change Complex.reCLM (∫ u, star (x.val.1 u) * x.val.1 u ∂M.haarProb) = _
      rw [← hcomm]
      congr 1; funext u
      change (star (x.val.1 u) * x.val.1 u).re = ‖x.val.1 u‖ ^ 2
      simp [Complex.sq_norm, Complex.normSq_apply]
    change 0 ≤ (∫ u : M.G, star (x.val.1 u) * x.val.1 u ∂M.haarProb).re
    rw [hre]
    exact integral_nonneg fun u => sq_nonneg _
  definite x hx := by
    have hint : Integrable (fun u : M.G => star (x.val.1 u) * x.val.1 u) M.haarProb :=
      ((continuous_star.comp x.val.1.continuous).mul x.val.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre : ∫ u : M.G, ‖x.val.1 u‖ ^ 2 ∂M.haarProb = 0 := by
      have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint
      have h1 : (∫ u : M.G, star (x.val.1 u) * x.val.1 u ∂M.haarProb).re = 0 := by
        rw [hx]; simp
      have h2 : (∫ u : M.G, star (x.val.1 u) * x.val.1 u ∂M.haarProb).re =
          ∫ u : M.G, ‖x.val.1 u‖ ^ 2 ∂M.haarProb := by
        change Complex.reCLM (∫ u, star (x.val.1 u) * x.val.1 u ∂M.haarProb) = _
        rw [← hcomm]
        congr 1; funext u
        change (star (x.val.1 u) * x.val.1 u).re = ‖x.val.1 u‖ ^ 2
        simp [Complex.sq_norm, Complex.normSq_apply]
      linarith
    apply MatrixEntrySpace.ext
    apply Subtype.ext
    ext u
    by_contra hne
    have hpos := single_haarL2Sq_pos_of_continuous_ne_zero M x.val.1 ⟨u, hne⟩
    linarith
  add_left x y z := by
    have hint1 : Integrable (fun u : M.G => star (x.val.1 u) * z.val.1 u) M.haarProb :=
      ((continuous_star.comp x.val.1.continuous).mul z.val.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun u : M.G => star (y.val.1 u) * z.val.1 u) M.haarProb :=
      ((continuous_star.comp y.val.1.continuous).mul z.val.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfun : (fun u : M.G => star ((x + y).val.1 u) * z.val.1 u) =
        fun u : M.G => star (x.val.1 u) * z.val.1 u + star (y.val.1 u) * z.val.1 u := by
      funext u
      change star (x.val.1 u + y.val.1 u) * z.val.1 u = _
      rw [star_add, add_mul]
    rw [hfun, integral_add hint1 hint2]
  smul_left x y r := by
    have hfun : (fun u : M.G => star ((r • x).val.1 u) * y.val.1 u) =
        fun u : M.G => starRingEnd ℂ r * (star (x.val.1 u) * y.val.1 u) := by
      funext u
      change star (r * x.val.1 u) * y.val.1 u = _
      rw [star_mul', mul_assoc]; rfl
    rw [hfun, integral_const_mul]

private noncomputable instance MatrixEntrySpace.instNormedAddCommGroup (M : PCMGroupRep) :
    NormedAddCommGroup (MatrixEntrySpace M) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (MatrixEntrySpace M) _ _ _ (matrixEntryCore M)

private noncomputable instance MatrixEntrySpace.instInnerProductSpace (M : PCMGroupRep) :
    InnerProductSpace ℂ (MatrixEntrySpace M) :=
  InnerProductSpace.ofCore (matrixEntryCore M).toCore

private lemma matrixEntrySpace_norm_sq (M : PCMGroupRep) (x : MatrixEntrySpace M) :
    ‖x‖ ^ 2 = ∫ u : M.G, ‖x.val.1 u‖ ^ 2 ∂M.haarProb := by
  have h1 : inner ℂ x x = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
  have hre := congrArg Complex.re h1
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  have hint : Integrable (fun u : M.G => star (x.val.1 u) * x.val.1 u) M.haarProb :=
    ((continuous_star.comp x.val.1.continuous).mul x.val.1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : (inner ℂ x x).re = ∫ u : M.G, ‖x.val.1 u‖ ^ 2 ∂M.haarProb := by
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint
    change Complex.reCLM (∫ u, star (x.val.1 u) * x.val.1 u ∂M.haarProb) = _
    rw [← hcomm]
    congr 1; funext u
    change (star (x.val.1 u) * x.val.1 u).re = ‖x.val.1 u‖ ^ 2
    simp [Complex.sq_norm, Complex.normSq_apply]
  linarith

private noncomputable def matEntryActLI (M : PCMGroupRep) (q : EffectiveGroup M.G) :
    MatrixEntrySpace M →ₗᵢ[ℂ] MatrixEntrySpace M where
  toFun x := ⟨⟨geffPullback M q x.val.1, matrixEntrySubmodule_geff_mem M q x.val.2⟩⟩
  map_add' _ _ := MatrixEntrySpace.ext (Subtype.ext rfl)
  map_smul' _ _ := MatrixEntrySpace.ext (Subtype.ext rfl)
  norm_map' x := by
    change ‖(⟨⟨geffPullback M q x.val.1,
        matrixEntrySubmodule_geff_mem M q x.val.2⟩⟩ : MatrixEntrySpace M)‖ = ‖x‖
    have hsq : ‖(⟨⟨geffPullback M q x.val.1,
        matrixEntrySubmodule_geff_mem M q x.val.2⟩⟩ : MatrixEntrySpace M)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [matrixEntrySpace_norm_sq, matrixEntrySpace_norm_sq]
      exact haar_integral_effectiveAct_eq M q⁻¹ ((x.val.1.continuous.norm).pow 2)
    have hnn1 : 0 ≤ ‖(⟨⟨geffPullback M q x.val.1,
        matrixEntrySubmodule_geff_mem M q x.val.2⟩⟩ : MatrixEntrySpace M)‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

private noncomputable def matEntryRep (M : PCMGroupRep) :
    EffectiveGroup M.G →* (MatrixEntrySpace M →ₗᵢ[ℂ] MatrixEntrySpace M) where
  toFun q := matEntryActLI M q
  map_one' := by
    ext x
    apply MatrixEntrySpace.ext
    apply Subtype.ext
    ext u
    change x.val.1 (effectiveAct (1 : EffectiveGroup M.G)⁻¹ u) = x.val.1 u
    rw [inv_one, effectiveAct_one]
  map_mul' q₁ q₂ := by
    ext x
    apply MatrixEntrySpace.ext
    apply Subtype.ext
    ext u
    change x.val.1 (effectiveAct (q₁ * q₂)⁻¹ u) =
      x.val.1 (effectiveAct q₂⁻¹ (effectiveAct q₁⁻¹ u))
    rw [mul_inv_rev, effectiveAct_mul]

private noncomputable def matEntryConj (M : PCMGroupRep) (x : MatrixEntrySpace M) :
    MatrixEntrySpace M :=
  ⟨⟨star x.val.1, matrixEntrySubmodule_star_mem M x.val.2⟩⟩

private lemma matEntryRep_continuous (M : PCMGroupRep) (w : MatrixEntrySpace M) :
    Continuous (fun q : EffectiveGroup M.G => matEntryRep M q w) := by
  have hquot : Topology.IsQuotientMap (QuotientGroup.mk : M.G × M.G → EffectiveGroup M.G) :=
    isQuotientMap_quotient_mk'
  rw [hquot.continuous_iff]
  change Continuous (fun p : M.G × M.G => matEntryRep M (QuotientGroup.mk p) w)
  have hcont_sub : ∀ (f : C(M.G, ℂ)) (hf : f ∈ matrixEntrySubmodule M),
      Continuous (fun p : M.G × M.G => matEntryRep M (QuotientGroup.mk p) ⟨⟨f, hf⟩⟩) := by
    intro f hf
    refine Submodule.span_induction
      (p := fun g hg =>
        Continuous (fun p : M.G × M.G => matEntryRep M (QuotientGroup.mk p) ⟨⟨g, hg⟩⟩))
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨idx, rfl⟩
      rcases idx with ⟨a, b⟩ | ⟨a, b⟩
      · have hfun :
            (fun p : M.G × M.G =>
              matEntryRep M (QuotientGroup.mk p)
                ⟨⟨matEntryGen M (Sum.inl (a, b)),
                  Submodule.subset_span ⟨Sum.inl (a, b), rfl⟩⟩⟩) =
            fun p : M.G × M.G =>
              ∑ c : Fin M.repDim, ∑ d : Fin M.repDim,
                (M.ρ p.1⁻¹ a c * M.ρ p.2 d b) •
                  (⟨⟨matEntryFun M c d, Submodule.subset_span ⟨Sum.inl (c, d), rfl⟩⟩⟩ :
                    MatrixEntrySpace M) := by
          funext p
          apply MatrixEntrySpace.ext
          apply Subtype.ext
          ext u
          have hsum_val :
              (∑ c : Fin M.repDim, ∑ d : Fin M.repDim,
                (M.ρ p.1⁻¹ a c * M.ρ p.2 d b) •
                  (⟨⟨matEntryFun M c d, Submodule.subset_span ⟨Sum.inl (c, d), rfl⟩⟩⟩ :
                    MatrixEntrySpace M)).val.1 u =
              ∑ c : Fin M.repDim, ∑ d : Fin M.repDim,
                (M.ρ p.1⁻¹ a c * M.ρ p.2 d b) * M.ρ u c d := by
            have hlin := map_sum (MatrixEntrySpace.linearEquiv M)
              (fun c : Fin M.repDim => ∑ d : Fin M.repDim,
                (M.ρ p.1⁻¹ a c * M.ρ p.2 d b) •
                  (⟨⟨matEntryFun M c d, Submodule.subset_span ⟨Sum.inl (c, d), rfl⟩⟩⟩ :
                    MatrixEntrySpace M)) Finset.univ
            change ((MatrixEntrySpace.linearEquiv M _ : matrixEntrySubmodule M) : C(M.G, ℂ)) u = _
            rw [hlin]
            simp only [Submodule.coe_sum, ContinuousMap.coe_sum, Finset.sum_apply,
                       map_sum, map_smul, Submodule.coe_smul, ContinuousMap.coe_smul,
                       Pi.smul_apply, smul_eq_mul, MatrixEntrySpace.linearEquiv,
                       LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, matEntryFun,
                       ContinuousMap.coe_mk]
          rw [hsum_val]
          have hqinv : (QuotientGroup.mk p : EffectiveGroup M.G)⁻¹ =
              QuotientGroup.mk (p.1⁻¹, p.2⁻¹) := rfl
          change M.ρ (effectiveAct (QuotientGroup.mk p : EffectiveGroup M.G)⁻¹ u) a b = _
          rw [hqinv]
          change M.ρ (p.1⁻¹ * u * (p.2⁻¹)⁻¹) a b = _
          rw [inv_inv, map_mul, map_mul, Matrix.mul_apply]
          conv_lhs =>
            arg 2; ext d
            rw [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        rw [hfun]
        refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => ?_
        have hc1 : Continuous (fun p : M.G × M.G => M.ρ p.1⁻¹ a c) :=
          (continuous_apply c).comp ((continuous_apply a).comp
            (M.ρ_continuous.comp (continuous_inv.comp continuous_fst)))
        have hc2 : Continuous (fun p : M.G × M.G => M.ρ p.2 d b) :=
          (continuous_apply b).comp ((continuous_apply d).comp
            (M.ρ_continuous.comp continuous_snd))
        exact (hc1.mul hc2).smul continuous_const
      · have hfun :
            (fun p : M.G × M.G =>
              matEntryRep M (QuotientGroup.mk p)
                ⟨⟨matEntryGen M (Sum.inr (a, b)),
                  Submodule.subset_span ⟨Sum.inr (a, b), rfl⟩⟩⟩) =
            fun p : M.G × M.G =>
              ∑ c : Fin M.repDim, ∑ d : Fin M.repDim,
                star (M.ρ p.1⁻¹ a c * M.ρ p.2 d b) •
                  (⟨⟨matEntryConjFun M c d, Submodule.subset_span ⟨Sum.inr (c, d), rfl⟩⟩⟩ :
                    MatrixEntrySpace M) := by
          funext p
          apply MatrixEntrySpace.ext
          apply Subtype.ext
          ext u
          have hsum_val :
              (∑ c : Fin M.repDim, ∑ d : Fin M.repDim,
                star (M.ρ p.1⁻¹ a c * M.ρ p.2 d b) •
                  (⟨⟨matEntryConjFun M c d, Submodule.subset_span ⟨Sum.inr (c, d), rfl⟩⟩⟩ :
                    MatrixEntrySpace M)).val.1 u =
              ∑ c : Fin M.repDim, ∑ d : Fin M.repDim,
                star (M.ρ p.1⁻¹ a c * M.ρ p.2 d b) * star (M.ρ u c d) := by
            have hlin := map_sum (MatrixEntrySpace.linearEquiv M)
              (fun c : Fin M.repDim => ∑ d : Fin M.repDim,
                star (M.ρ p.1⁻¹ a c * M.ρ p.2 d b) •
                  (⟨⟨matEntryConjFun M c d, Submodule.subset_span ⟨Sum.inr (c, d), rfl⟩⟩⟩ :
                    MatrixEntrySpace M)) Finset.univ
            change ((MatrixEntrySpace.linearEquiv M _ : matrixEntrySubmodule M) : C(M.G, ℂ)) u = _
            rw [hlin]
            simp only [Submodule.coe_sum, ContinuousMap.coe_sum, Finset.sum_apply,
                       map_sum, map_smul, Submodule.coe_smul, ContinuousMap.coe_smul,
                       Pi.smul_apply, smul_eq_mul, MatrixEntrySpace.linearEquiv,
                       LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, matEntryConjFun,
                       ContinuousMap.coe_mk]
          rw [hsum_val]
          have hqinv : (QuotientGroup.mk p : EffectiveGroup M.G)⁻¹ =
              QuotientGroup.mk (p.1⁻¹, p.2⁻¹) := rfl
          change star (M.ρ (effectiveAct (QuotientGroup.mk p : EffectiveGroup M.G)⁻¹ u) a b) = _
          rw [hqinv]
          change star (M.ρ (p.1⁻¹ * u * (p.2⁻¹)⁻¹) a b) = _
          rw [inv_inv, map_mul, map_mul, Matrix.mul_apply, star_sum]
          conv_lhs =>
            arg 2; ext d
            rw [Matrix.mul_apply, Finset.sum_mul, star_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          rw [star_mul, star_mul, star_mul]
          ring
        rw [hfun]
        refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => ?_
        have hc1 : Continuous (fun p : M.G × M.G => M.ρ p.1⁻¹ a c) :=
          (continuous_apply c).comp ((continuous_apply a).comp
            (M.ρ_continuous.comp (continuous_inv.comp continuous_fst)))
        have hc2 : Continuous (fun p : M.G × M.G => M.ρ p.2 d b) :=
          (continuous_apply b).comp ((continuous_apply d).comp
            (M.ρ_continuous.comp continuous_snd))
        exact (continuous_star.comp (hc1.mul hc2)).smul continuous_const
    · have hzero : (fun p : M.G × M.G =>
          matEntryRep M (QuotientGroup.mk p)
            ⟨⟨0, Submodule.zero_mem _⟩⟩) = fun _ => 0 := by
        funext p
        exact map_zero (matEntryRep M (QuotientGroup.mk p))
      rw [hzero]
      exact continuous_const
    · intro x y hx hy hcx hcy
      have hadd : (fun p : M.G × M.G =>
          matEntryRep M (QuotientGroup.mk p) ⟨⟨x + y, Submodule.add_mem _ hx hy⟩⟩) =
          fun p : M.G × M.G =>
            matEntryRep M (QuotientGroup.mk p) ⟨⟨x, hx⟩⟩ +
            matEntryRep M (QuotientGroup.mk p) ⟨⟨y, hy⟩⟩ := by
        funext p
        exact map_add (matEntryRep M (QuotientGroup.mk p)) ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩
      rw [hadd]
      exact hcx.add hcy
    · intro c x hx hcx
      have hsmul : (fun p : M.G × M.G =>
          matEntryRep M (QuotientGroup.mk p) ⟨⟨c • x, Submodule.smul_mem _ c hx⟩⟩) =
          fun p : M.G × M.G =>
            c • matEntryRep M (QuotientGroup.mk p) ⟨⟨x, hx⟩⟩ := by
        funext p
        exact map_smul (matEntryRep M (QuotientGroup.mk p)) c ⟨⟨x, hx⟩⟩
      rw [hsmul]
      exact (continuous_const (y := c)).smul hcx
  exact hcont_sub w.val.1 w.val.2

/-! ### Separate-variable tensor-power map `W^{\otimes k} →ₗ[ℂ] C(G^k, ℂ)` -/

private noncomputable def sepVarMap (M : PCMGroupRep) (k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin k => MatrixEntrySpace M) C(Fin k → M.G, ℂ) where
  toFun f :=
    ⟨fun u => ∏ i : Fin k, (f i).val.1 (u i),
      continuous_finsetProd _ fun i _ => (f i).val.1.continuous.comp (continuous_apply i)⟩
  map_update_add' f i x y := by
    classical
    ext u
    change (∏ j : Fin k, (Function.update f i (x + y) j).val.1 (u j)) =
      (∏ j : Fin k, (Function.update f i x j).val.1 (u j)) +
      (∏ j : Fin k, (Function.update f i y j).val.1 (u j))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∀ z : MatrixEntrySpace M,
        ∏ j ∈ Finset.univ.erase i, (Function.update f i z j).val.1 (u j) =
        ∏ j ∈ Finset.univ.erase i, (f j).val.1 (u j) := fun z =>
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest (x + y), hrest x, hrest y, Function.update_self, Function.update_self,
        Function.update_self]
    change (x.val.1 (u i) + y.val.1 (u i)) * _ = _
    ring
  map_update_smul' f i c x := by
    classical
    ext u
    change (∏ j : Fin k, (Function.update f i (c • x) j).val.1 (u j)) =
      c * (∏ j : Fin k, (Function.update f i x j).val.1 (u j))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∀ z : MatrixEntrySpace M,
        ∏ j ∈ Finset.univ.erase i, (Function.update f i z j).val.1 (u j) =
        ∏ j ∈ Finset.univ.erase i, (f j).val.1 (u j) := fun z =>
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest (c • x), hrest x, Function.update_self, Function.update_self]
    change (c * x.val.1 (u i)) * _ = _
    ring

private noncomputable def sepVarLift (M : PCMGroupRep) (k : ℕ) :
    PiTensorProduct ℂ (fun _ : Fin k => MatrixEntrySpace M) →ₗ[ℂ] C(Fin k → M.G, ℂ) :=
  PiTensorProduct.lift (sepVarMap M k)

private lemma matrixEntry_comp_coord_mem_poly (M : PCMGroupRep) (k : ℕ) (i : Fin k)
    {f : C(M.G, ℂ)} (hf : f ∈ matrixEntrySubmodule M) :
    (⟨fun u : Fin k → M.G => f (u i), f.continuous.comp (continuous_apply i)⟩ :
      C(Fin k → M.G, ℂ)) ∈ matrixPolySubalgebra M k := by
  let gen : Set C(Fin k → M.G, ℂ) :=
    {g : C(Fin k → M.G, ℂ) |
      ∃ (j : Fin k) (a b : Fin M.repDim),
        (∀ u, g u = M.ρ (u j) a b) ∨ (∀ u, g u = star (M.ρ (u j) a b))}
  refine Submodule.span_induction
    (p := fun f _ =>
      (⟨fun u : Fin k → M.G => f (u i), f.continuous.comp (continuous_apply i)⟩ :
        C(Fin k → M.G, ℂ)) ∈ matrixPolySubalgebra M k) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    rcases idx with ⟨a, b⟩ | ⟨a, b⟩
    · exact Algebra.subset_adjoin ⟨i, a, b, Or.inl fun _ => rfl⟩
    · exact Algebra.subset_adjoin ⟨i, a, b, Or.inr fun _ => rfl⟩
  · exact Subalgebra.zero_mem _
  · intro x y _ _ hx hy
    exact Subalgebra.add_mem _ hx hy
  · intro c x _ hx
    exact Subalgebra.smul_mem _ hx c

private lemma sepVarLift_mem_poly (M : PCMGroupRep) (k : ℕ)
    (t : PiTensorProduct ℂ (fun _ : Fin k => MatrixEntrySpace M)) :
    sepVarLift M k t ∈ matrixPolySubalgebra M k := by
  refine PiTensorProduct.induction_on t ?_ ?_
  · intro r f
    rw [map_smul]
    apply Subalgebra.smul_mem
    have hprod : sepVarLift M k (PiTensorProduct.tprod ℂ f) =
        ∏ i : Fin k, (⟨fun u : Fin k → M.G => (f i).val.1 (u i),
          (f i).val.1.continuous.comp (continuous_apply i)⟩ : C(Fin k → M.G, ℂ)) := by
      ext u
      simp [sepVarLift, sepVarMap]
    rw [hprod]
    exact Subalgebra.prod_mem _ fun i _ => matrixEntry_comp_coord_mem_poly M k i (f i).val.2
  · intro x y hx hy
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy

private lemma sepVarLift_equivariant (M : PCMGroupRep) (k : ℕ) (q : EffectiveGroup M.G)
    (t : PiTensorProduct ℂ (fun _ : Fin k => MatrixEntrySpace M)) (u : Fin k → M.G) :
    sepVarLift M k (PiTensorProduct.map (fun _ : Fin k => (matEntryRep M q).toLinearMap) t) u =
      sepVarLift M k t (fun i => effectiveAct q⁻¹ (u i)) := by
  refine PiTensorProduct.induction_on t ?_ ?_
  · intro r f
    rw [map_smul, map_smul, map_smul]
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [PiTensorProduct.map_tprod]
    simp only [sepVarLift, PiTensorProduct.lift.tprod, sepVarMap, MultilinearMap.coe_mk,
               ContinuousMap.coe_mk]
    rfl
  · intro x y hx hy
    rw [map_add, map_add, map_add]
    simp only [ContinuousMap.add_apply]
    rw [hx, hy]

private lemma piTensorProduct_expand_basis {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (b : OrthonormalBasis α ℂ W)
    (t : PiTensorProduct ℂ (fun _ : ι => W)) :
    ∃ c : (ι → α) → ℂ,
      t = ∑ φ : ι → α, c φ • PiTensorProduct.tprod ℂ (fun i => b (φ i)) := by
  refine PiTensorProduct.induction_on t ?_ ?_
  · intro r f
    refine ⟨fun φ => r * ∏ i : ι, inner ℂ (b (φ i)) (f i), ?_⟩
    have hf_eq : f = fun i => ∑ a ∈ (Finset.univ : Finset α), inner ℂ (b a) (f i) • b a := by
      funext i
      exact (b.sum_repr' (f i)).symm
    conv_lhs => rw [hf_eq]
    rw [MultilinearMap.map_sum_finset (PiTensorProduct.tprod ℂ)
          (fun i a => inner ℂ (b a) (f i) • b a) (fun _ => Finset.univ),
        Fintype.piFinset_univ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℂ), smul_smul]
  · rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨fun φ => cx φ + cy φ, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [add_smul]

private lemma sepVarLift_injective (M : PCMGroupRep) (k : ℕ) :
    Function.Injective (sepVarLift M k) := by
  intro t₁ t₂ hEq
  have hsub : sepVarLift M k (t₁ - t₂) = 0 := by rw [map_sub, hEq, sub_self]
  suffices hzero : t₁ - t₂ = 0 from sub_eq_zero.mp hzero
  set t := t₁ - t₂
  set b := stdOrthonormalBasis ℂ (MatrixEntrySpace M)
  obtain ⟨c, ht⟩ := piTensorProduct_expand_basis b t
  have hc_zero : ∀ α : Fin k → Fin (Module.finrank ℂ (MatrixEntrySpace M)), c α = 0 := by
    intro α
    let gα : C(Fin k → M.G, ℂ) :=
      ⟨fun u => ∏ i : Fin k, (b (α i)).val.1 (u i),
        continuous_finsetProd _ fun i _ => (b (α i)).val.1.continuous.comp (continuous_apply i)⟩
    have hzero_int :
        ∫ u : Fin k → M.G, star (gα u) * (sepVarLift M k t) u ∂(M.productHaar (Fin k)) = 0 := by
      rw [hsub]; simp
    have hlin : (sepVarLift M k t) =
        ∑ φ : Fin k → Fin (Module.finrank ℂ (MatrixEntrySpace M)),
          c φ • sepVarLift M k (PiTensorProduct.tprod ℂ (fun i => b (φ i))) := by
      conv_lhs => rw [ht]
      rw [map_sum]
      refine Finset.sum_congr rfl fun φ _ => map_smul _ _ _
    have hfun : (fun u : Fin k → M.G => star (gα u) * (sepVarLift M k t) u) =
        fun u => ∑ φ : Fin k → Fin (Module.finrank ℂ (MatrixEntrySpace M)),
          c φ * (star (gα u) * ∏ i : Fin k, (b (φ i)).val.1 (u i)) := by
      funext u
      rw [hlin, ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, sepVarLift,
                 PiTensorProduct.lift.tprod, sepVarMap, MultilinearMap.coe_mk,
                 ContinuousMap.coe_mk]
      ring
    rw [hfun] at hzero_int
    have hint_term : ∀ φ : Fin k → Fin (Module.finrank ℂ (MatrixEntrySpace M)),
        Integrable (fun u : Fin k → M.G =>
          c φ * (star (gα u) * ∏ i : Fin k, (b (φ i)).val.1 (u i))) (M.productHaar (Fin k)) := by
      intro φ
      have hcont : Continuous (fun u : Fin k → M.G =>
          c φ * (star (gα u) * ∏ i : Fin k, (b (φ i)).val.1 (u i))) :=
        continuous_const.mul ((continuous_star.comp gα.continuous).mul
          (continuous_finsetProd _ fun i _ =>
            (b (φ i)).val.1.continuous.comp (continuous_apply i)))
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ (fun φ _ => hint_term φ)] at hzero_int
    have hprod_eval : ∀ φ : Fin k → Fin (Module.finrank ℂ (MatrixEntrySpace M)),
        ∫ u : Fin k → M.G, c φ * (star (gα u) * ∏ i : Fin k, (b (φ i)).val.1 (u i))
          ∂(M.productHaar (Fin k)) = if φ = α then c α else 0 := by
      intro φ
      rw [integral_const_mul]
      have hprod_eq : (fun u : Fin k → M.G => star (gα u) * ∏ i : Fin k, (b (φ i)).val.1 (u i)) =
          fun u : Fin k → M.G => ∏ i : Fin k, (star ((b (α i)).val.1 (u i)) * (b (φ i)).val.1 (u i)) := by
        funext u
        change star (∏ i : Fin k, (b (α i)).val.1 (u i)) * ∏ i : Fin k, (b (φ i)).val.1 (u i) = _
        rw [star_prod, ← Finset.prod_mul_distrib]
      rw [hprod_eq]
      unfold PCMGroupRep.productHaar
      rw [MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun i g => star ((b (α i)).val.1 g) * (b (φ i)).val.1 g)]
      have hinner_eq : ∀ i : Fin k,
          ∫ g : M.G, star ((b (α i)).val.1 g) * (b (φ i)).val.1 g ∂M.haarProb =
            if α i = φ i then (1 : ℂ) else 0 := by
        intro i
        change inner ℂ (b (α i)) (b (φ i)) = _
        rw [orthonormal_iff_ite.mp b.orthonormal (α i) (φ i)]
      simp_rw [hinner_eq]
      by_cases hφα : φ = α
      · subst hφα
        simp
      · rw [ite_eq_right_iff.mpr fun h => (hφα h).elim]
        have hex : ∃ i : Fin k, α i ≠ φ i := by
          by_contra hall
          push Not at hall
          exact hφα (funext fun i => (hall i).symm)
        rcases hex with ⟨i₀, hi₀⟩
        have hprod0 : ∏ i : Fin k, (if α i = φ i then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h => (hi₀ h).elim)
        rw [hprod0, mul_zero]
    simp_rw [hprod_eval] at hzero_int
    simpa using hzero_int
  rw [ht]
  exact Finset.sum_eq_zero fun α _ => by rw [hc_zero α, zero_smul]

public theorem lemma_5_2_effective_types_proof (M : PCMGroupRep)
    (ET : EffectiveTypesExternalInputs M) :
    ∀ π : EffectiveIrrep M, Nonempty (TypeRealization M π) := by
  intro π
  have hfaith : ∀ q : EffectiveGroup M.G, (∀ w : MatrixEntrySpace M, matEntryRep M q w = w) → q = 1 := by
    intro q hq
    have hqinv : q⁻¹ = 1 := by
      apply effective_matrix_entries_separate M q⁻¹
      intro u a b
      let w : MatrixEntrySpace M :=
        ⟨⟨matEntryFun M a b, Submodule.subset_span ⟨Sum.inl (a, b), rfl⟩⟩⟩
      have hw := congrArg (fun x : MatrixEntrySpace M => x.val.1 u) (hq w)
      exact hw
    exact inv_eq_one.mp hqinv
  have hJ_add : ∀ w₁ w₂ : MatrixEntrySpace M,
      matEntryConj M (w₁ + w₂) = matEntryConj M w₁ + matEntryConj M w₂ := fun _ _ =>
    MatrixEntrySpace.ext (Subtype.ext (star_add _ _))
  have hJ_smul : ∀ (c : ℂ) (w : MatrixEntrySpace M),
      matEntryConj M (c • w) = starRingEnd ℂ c • matEntryConj M w := fun _ _ =>
    MatrixEntrySpace.ext (Subtype.ext (star_smul _ _))
  have hJ_inv : ∀ w : MatrixEntrySpace M, matEntryConj M (matEntryConj M w) = w := fun _ =>
    MatrixEntrySpace.ext (Subtype.ext (star_star _))
  have hJ_equiv : ∀ q w, matEntryConj M (matEntryRep M q w) = matEntryRep M q (matEntryConj M w) :=
    fun _ _ => MatrixEntrySpace.ext (Subtype.ext (by ext u; rfl))
  obtain ⟨k, hk, Ψ, ⟨v₀, hv₀⟩, hequivΨ⟩ :=
    ET.brauer_burnside_tensor_power (MatrixEntrySpace M) (matEntryRep M) (matEntryConj M)
      (matEntryRep_continuous M) hfaith hJ_add hJ_smul hJ_inv hJ_equiv π
  let Φ : π.V →ₗ[ℂ] C(Fin k → M.G, ℂ) := (sepVarLift M k).comp Ψ
  have hΦ_ne : Φ v₀ ≠ 0 := by
    intro h0
    apply hv₀
    apply sepVarLift_injective M k
    rw [map_zero]
    exact h0
  have hne : ∃ u : Fin k → M.G, Φ v₀ u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hΦ_ne (by ext u; exact hall u)
  have hpoly : ∀ v : π.V, Φ v ∈ matrixPolySubalgebra M k := fun v => sepVarLift_mem_poly M k (Ψ v)
  have hequiv : ∀ q v u, Φ (π.rep q v) u = Φ v (fun i => effectiveAct q⁻¹ (u i)) := by
    intro q v u
    change sepVarLift M k (Ψ (π.rep q v)) u = _
    rw [hequivΨ q v]
    exact sepVarLift_equivariant M k q (Ψ v) u
  have hL2_pos : 0 < haarL2Sq M (Φ v₀) :=
    haarL2Sq_pos_of_continuous_ne_zero M k (Φ v₀) hne
  set s : ℝ := Real.sqrt (haarL2Sq M (Φ v₀))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hL2_pos
  have hs_sq : s ^ 2 = haarL2Sq M (Φ v₀) := Real.sq_sqrt (le_of_lt hL2_pos)
  set v₁ : π.V := ((s⁻¹ : ℝ) : ℂ) • v₀
  have hv₁_poly : Φ v₁ ∈ matrixPolySubalgebra M k := hpoly v₁
  obtain ⟨C, L, hC, hL, hC_bd, hL_bd⟩ := matrixPolySubalgebra_bdd_and_lip M k (Φ v₁) hv₁_poly
  have hhaar1 : haarL2Sq M (fun u => Φ v₁ u) = 1 := by
    unfold haarL2Sq
    have hfun : (fun u : Fin k → M.G => ‖Φ v₁ u‖ ^ 2) =
        fun u : Fin k → M.G => (s ^ 2)⁻¹ * ‖Φ v₀ u‖ ^ 2 := by
      funext u
      have hsmul : Φ v₁ u = ((s⁻¹ : ℝ) : ℂ) * Φ v₀ u := by
        dsimp only [v₁]
        rw [LinearMap.map_smul Φ ((s⁻¹ : ℝ) : ℂ) v₀]
        rfl
      rw [hsmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)),
          mul_pow, inv_pow]
    rw [hfun, integral_const_mul]
    change (s ^ 2)⁻¹ * haarL2Sq M (Φ v₀) = 1
    rw [hs_sq, inv_mul_cancel₀ (ne_of_gt hL2_pos)]
  refine ⟨{
    k := k
    hk := hk
    f := fun u => Φ v₁ u
    supNorm := max 1 C
    hsup := le_max_left 1 C
    hbound := fun u => le_trans (hC_bd u) (le_max_right 1 C)
    lipConst := L
    hlip_nonneg := hL
    hlip := hL_bd
    hhaar := hhaar1
    htype := ⟨Φ, v₁, fun _ => rfl, hpoly, hequiv⟩
  }⟩

/-! ### 2. `os_contraction_and_spectral_bounds_proof` (§5.2–5.3) -/

private lemma denseRange_embedPosObs (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    DenseRange (embedPosObs M μ) := by
  intro x
  have hEq : Set.range (embedPosObs M μ) =
      Set.range (UniformSpace.Completion.coe' :
        SeparationQuotient (PosObsSpace M μ) → ReflectionHilbert M μ) := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨SeparationQuotient.mk u, rfl⟩
    · rintro ⟨q, rfl⟩
      rcases SeparationQuotient.surjective_mk q with ⟨u, rfl⟩
      exact ⟨u, rfl⟩
  rw [hEq]
  exact UniformSpace.Completion.denseRange_coe x

private lemma bernoulli_add_one_le {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    1 + (n : ℝ) * d ≤ (1 + d) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have h1 : 0 ≤ (k : ℝ) * d ^ 2 := by positivity
    nlinarith

private lemma os_log_convex_contraction (a : ℕ → ℝ) (M : ℝ)
    (ha_nn : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ M)
    (hlogconv : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2)) :
    a 1 ≤ a 0 := by
  by_cases h0 : a 0 = 0
  · have h1 := hlogconv 0
    rw [h0, zero_mul] at h1
    have hsq0 : a 1 ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
    have ha1 : a 1 = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · have ha0 : 0 < a 0 := lt_of_le_of_ne (ha_nn 0) (Ne.symm h0)
    by_contra hgt
    push Not at hgt
    have hratio : ∀ k, 0 < a k ∧ a 1 * a k ≤ a 0 * a (k + 1) := by
      intro k
      induction k with
      | zero => exact ⟨ha0, by linarith⟩
      | succ m ih =>
        obtain ⟨ham_pos, ham_rat⟩ := ih
        have ham1_pos : 0 < a (m + 1) := by
          have h1 : 0 < a 1 * a m := mul_pos (lt_trans ha0 hgt) ham_pos
          nlinarith
        refine ⟨ham1_pos, ?_⟩
        have h1 : a 1 * a m * a (m + 1) ≤ a 0 * a (m + 1) ^ 2 := by
          have := mul_le_mul_of_nonneg_right ham_rat (le_of_lt ham1_pos)
          linarith
        have h2 : a 0 * a (m + 1) ^ 2 ≤ a 0 * (a m * a (m + 2)) :=
          mul_le_mul_of_nonneg_left (hlogconv m) (le_of_lt ha0)
        have h3 : (a 1 * a (m + 1)) * a m ≤ (a 0 * a (m + 2)) * a m := by linarith
        exact le_of_mul_le_mul_right h3 ham_pos
    set q := a 1 / a 0
    have hq_gt1 : 1 < q := (one_lt_div ha0).mpr hgt
    have hgeom : ∀ k, a 0 * q ^ k ≤ a k := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have h1 : a 0 * (q ^ m * q) = (a 0 * q ^ m) * q := by ring
        rw [h1]
        have h2 : (a 0 * q ^ m) * q ≤ a m * q :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have h3 : a m * q ≤ a (m + 1) := by
          dsimp [q]
          rw [mul_div_assoc', div_le_iff₀ ha0]
          have := (hratio m).2
          linarith
        exact le_trans h2 h3
    set d := q - 1
    have hd : 0 < d := by linarith
    let n : ℕ := Nat.floor (max 0 (M / a 0) / d) + 1
    have hn_gt : max 0 (M / a 0) / d < (n : ℝ) := by
      have hfl := Nat.lt_floor_add_one (max 0 (M / a 0) / d)
      push_cast [n]; exact hfl
    have hbern : 1 + (n : ℝ) * d ≤ q ^ n := by
      have hrew : q = 1 + d := by dsimp [d]; ring
      rw [hrew]
      exact bernoulli_add_one_le (le_of_lt hd) n
    have hnd : max 0 (M / a 0) < (n : ℝ) * d := by
      have := mul_lt_mul_of_pos_right hn_gt hd
      rwa [div_mul_cancel₀ _ (ne_of_gt hd)] at this
    have hqn : M / a 0 < q ^ n := by
      have : M / a 0 ≤ max 0 (M / a 0) := le_max_right _ _
      linarith
    have hcontra : M < a 0 * q ^ n := by
      have := mul_lt_mul_of_pos_left hqn ha0
      rwa [mul_div_cancel₀ _ (ne_of_gt ha0)] at this
    linarith [hgeom n, ha_le n]

private lemma dense_even_moments_to_opNorm
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (T : ℋ →L[ℂ] ℋ) (K : Submodule ℂ ℋ) (D_dense : Set ℋ) (a : ℝ)
    (hTsymm : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (_ha : 0 < a)
    (_hDK : D_dense ⊆ (K : Set ℋ))
    (hKcl : (K : Set ℋ) ⊆ closure D_dense)
    (hmom : ∀ v ∈ D_dense, ∃ Cv > 0, ∀ n : ℕ, 1 ≤ n →
      ‖(T ^ n) v‖ ^ 2 ≤ Cv * Real.exp (-2 * (n : ℝ) * a)) :
    restrictedOpNorm T K ≤ Real.exp (-a) := by
  have hpoint_dense : ∀ v ∈ D_dense, ‖T v‖ ≤ Real.exp (-a) * ‖v‖ := by
    intro v hv
    obtain ⟨Cv, hCv, hvn⟩ := hmom v hv
    let b : ℕ → ℝ := fun k => ‖(T ^ k) v‖ * Real.exp ((k : ℝ) * a)
    have hb_nn : ∀ k, 0 ≤ b k := fun k => mul_nonneg (norm_nonneg _) (le_of_lt (Real.exp_pos _))
    have hb_le : ∀ k, b k ≤ max ‖v‖ (Real.sqrt Cv) := by
      intro k
      cases k with
      | zero => dsimp [b]; simp
      | succ m =>
        refine le_trans ?_ (le_max_right _ _)
        dsimp [b]
        have hk1 : 1 ≤ m + 1 := Nat.succ_pos m
        have h1 := hvn (m + 1) hk1
        have h2 : ‖(T ^ (m + 1)) v‖ ≤ Real.sqrt Cv * Real.exp (-(((m + 1 : ℕ) : ℝ) * a)) := by
          have hrhs_nn : 0 ≤ Real.sqrt Cv * Real.exp (-(((m + 1 : ℕ) : ℝ) * a)) := by positivity
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
          apply Real.sqrt_le_sqrt
          have hsq : (Real.sqrt Cv * Real.exp (-(((m + 1 : ℕ) : ℝ) * a))) ^ 2 =
              Cv * Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * a) := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hCv), ← Real.exp_nat_mul]
            congr 2; push_cast; ring
          rw [hsq]
          exact h1
        have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (((m + 1 : ℕ) : ℝ) * a)))
        have hcancel : Real.exp (-(((m + 1 : ℕ) : ℝ) * a)) * Real.exp (((m + 1 : ℕ) : ℝ) * a) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc ‖(T ^ (m + 1)) v‖ * Real.exp (((m + 1 : ℕ) : ℝ) * a)
            ≤ Real.sqrt Cv * Real.exp (-(((m + 1 : ℕ) : ℝ) * a)) *
                Real.exp (((m + 1 : ℕ) : ℝ) * a) := hmul
          _ = Real.sqrt Cv * (Real.exp (-(((m + 1 : ℕ) : ℝ) * a)) *
                Real.exp (((m + 1 : ℕ) : ℝ) * a)) := by ring
          _ = Real.sqrt Cv := by rw [hcancel, mul_one]
    have hb_conv : ∀ k, b (k + 1) ^ 2 ≤ b k * b (k + 2) := by
      intro k
      have hpow_succ : ∀ m : ℕ, (T ^ (m + 1)) v = T ((T ^ m) v) := by
        intro m; rw [pow_succ']; rfl
      have hinner_eq : inner ℂ ((T ^ (k + 1)) v) ((T ^ (k + 1)) v) =
          inner ℂ ((T ^ k) v) ((T ^ (k + 2)) v) := by
        calc inner ℂ ((T ^ (k + 1)) v) ((T ^ (k + 1)) v)
            = inner ℂ (T ((T ^ k) v)) ((T ^ (k + 1)) v) := by rw [hpow_succ k]
          _ = inner ℂ ((T ^ k) v) (T ((T ^ (k + 1)) v)) := hTsymm ((T ^ k) v) ((T ^ (k + 1)) v)
          _ = inner ℂ ((T ^ k) v) ((T ^ (k + 2)) v) := by rw [← hpow_succ (k + 1)]
      have hnorm_sq : ‖(T ^ (k + 1)) v‖ ^ 2 ≤ ‖(T ^ k) v‖ * ‖(T ^ (k + 2)) v‖ := by
        have hself : ‖inner ℂ ((T ^ (k + 1)) v) ((T ^ (k + 1)) v)‖ = ‖(T ^ (k + 1)) v‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
              abs_of_nonneg (norm_nonneg _)]
        rw [← hself, hinner_eq]
        exact norm_inner_le_norm _ _
      have hexp_eq :
          Real.exp (((k + 1 : ℕ) : ℝ) * a) ^ 2 =
          Real.exp ((k : ℝ) * a) * Real.exp (((k + 2 : ℕ) : ℝ) * a) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring
      dsimp [b]
      calc (‖(T ^ (k + 1)) v‖ * Real.exp (((k + 1 : ℕ) : ℝ) * a)) ^ 2
          = ‖(T ^ (k + 1)) v‖ ^ 2 * Real.exp (((k + 1 : ℕ) : ℝ) * a) ^ 2 := mul_pow _ _ 2
        _ ≤ (‖(T ^ k) v‖ * ‖(T ^ (k + 2)) v‖) * Real.exp (((k + 1 : ℕ) : ℝ) * a) ^ 2 :=
            mul_le_mul_of_nonneg_right hnorm_sq (sq_nonneg _)
        _ = (‖(T ^ k) v‖ * ‖(T ^ (k + 2)) v‖) *
              (Real.exp ((k : ℝ) * a) * Real.exp (((k + 2 : ℕ) : ℝ) * a)) := by rw [hexp_eq]
        _ = (‖(T ^ k) v‖ * Real.exp ((k : ℝ) * a)) *
              (‖(T ^ (k + 2)) v‖ * Real.exp (((k + 2 : ℕ) : ℝ) * a)) := by ring
    have hb10 : b 1 ≤ b 0 := os_log_convex_contraction b (max ‖v‖ (Real.sqrt Cv)) hb_nn hb_le hb_conv
    have h1 : ‖T v‖ * Real.exp a ≤ ‖v‖ := by dsimp [b] at hb10; simpa using hb10
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-a)))
    have hcancel : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ‖T v‖ = ‖T v‖ * (Real.exp a * Real.exp (-a)) := by rw [hcancel, mul_one]
      _ = (‖T v‖ * Real.exp a) * Real.exp (-a) := by ring
      _ ≤ ‖v‖ * Real.exp (-a) := hmul
      _ = Real.exp (-a) * ‖v‖ := mul_comm _ _
  have hclosed : IsClosed {x : ℋ | ‖T x‖ ≤ Real.exp (-a) * ‖x‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  have hsub : closure D_dense ⊆ {x : ℋ | ‖T x‖ ≤ Real.exp (-a) * ‖x‖} :=
    closure_minimal hpoint_dense hclosed
  unfold restrictedOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt (Real.exp_pos (-a))) fun x => ?_
  exact hsub (hKcl x.2)

public theorem os_contraction_and_spectral_bounds_proof :
    (∀ (M : PCMGroupRep) (β : ℝ) (μ : RPState M β),
      (∀ x y : ReflectionHilbert M μ,
        inner ℂ (transferOp M μ x) y = inner ℂ x (transferOp M μ y)) ∧
      (∀ x : ReflectionHilbert M μ, 0 ≤ (inner ℂ x (transferOp M μ x)).re) ∧
      (∀ x : ReflectionHilbert M μ, ‖transferOp M μ x‖ ≤ ‖x‖)) ∧
    (∀ {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
      (T : ℋ →L[ℂ] ℋ) (K : Submodule ℂ ℋ) (D_dense : Set ℋ) (a : ℝ),
      (∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) →
      0 < a →
      D_dense ⊆ (K : Set ℋ) →
      (K : Set ℋ) ⊆ closure D_dense →
      (∀ v ∈ D_dense, ∃ Cv > 0, ∀ n : ℕ, 1 ≤ n → ‖(T ^ n) v‖ ^ 2 ≤ Cv * Real.exp (-2 * (n : ℝ) * a)) →
      restrictedOpNorm T K ≤ Real.exp (-a)) ∧
    (∀ (r supNorm : ℝ) (ℓ : ℕ), 0 ≤ r → r ≤ 1 → 1 ≤ supNorm → 1 ≤ ℓ →
      (1 / 2 : ℝ) ≤ supNorm ^ 2 * r ^ (2 * ℓ + 1) →
      0 < r ∧ spectralGap r ≤ Real.log (2 * supNorm ^ 2) / (2 * (ℓ : ℝ) + 1)) := by
  refine ⟨?_, fun T K D a hsymm ha hDK hKcl hmom =>
    dense_even_moments_to_opNorm T K D a hsymm ha hDK hKcl hmom, ?_⟩
  · -- Symmetry, positivity, and contraction of `transferOp M μ` on `ReflectionHilbert M μ`
    intro M β μ
    set T := transferOp M μ
    have hdense : DenseRange (embedPosObs M μ) := denseRange_embedPosObs M μ
    have hsymm : ∀ x y : ReflectionHilbert M μ, inner ℂ (T x) y = inner ℂ x (T y) := by
      have hhalf : ∀ u : PosObsSpace M μ, ∀ y : ReflectionHilbert M μ,
          inner ℂ (T (embedPosObs M μ u)) y = inner ℂ (embedPosObs M μ u) (T y) := by
        intro u
        have hclosed : IsClosed {y : ReflectionHilbert M μ |
            inner ℂ (T (embedPosObs M μ u)) y = inner ℂ (embedPosObs M μ u) (T y)} :=
          isClosed_eq
            (Continuous.inner (𝕜 := ℂ) (f := fun _ : ReflectionHilbert M μ => T (embedPosObs M μ u))
              (g := id) continuous_const continuous_id)
            (Continuous.inner (𝕜 := ℂ) (f := fun _ : ReflectionHilbert M μ => embedPosObs M μ u)
              (g := T) continuous_const T.continuous)
        have hsub : Set.range (embedPosObs M μ) ⊆ {y : ReflectionHilbert M μ |
            inner ℂ (T (embedPosObs M μ u)) y = inner ℂ (embedPosObs M μ u) (T y)} := by
          rintro _ ⟨v, rfl⟩
          show inner ℂ (transferOp M μ (embedPosObs M μ u)) (embedPosObs M μ v) =
            inner ℂ (embedPosObs M μ u) (transferOp M μ (embedPosObs M μ v))
          rw [transferOp_embed, transferOp_embed, embedPosObs_inner, embedPosObs_inner]
          exact reflectionForm_shift_symm M μ u.toPosObs v.toPosObs
        intro y
        exact closure_minimal hsub hclosed (hdense y)
      intro x y
      have hclosed : IsClosed {z : ReflectionHilbert M μ | inner ℂ (T z) y = inner ℂ z (T y)} :=
        isClosed_eq
          (Continuous.inner (𝕜 := ℂ) (f := T) (g := fun _ : ReflectionHilbert M μ => y)
            T.continuous continuous_const)
          (Continuous.inner (𝕜 := ℂ) (f := id) (g := fun _ : ReflectionHilbert M μ => T y)
            continuous_id continuous_const)
      have hsub : Set.range (embedPosObs M μ) ⊆
          {z : ReflectionHilbert M μ | inner ℂ (T z) y = inner ℂ z (T y)} := by
        rintro _ ⟨u, rfl⟩
        exact hhalf u y
      exact closure_minimal hsub hclosed (hdense x)
    have hpos : ∀ x : ReflectionHilbert M μ, 0 ≤ (inner ℂ x (T x)).re := by
      have hclosed : IsClosed {z : ReflectionHilbert M μ | 0 ≤ (inner ℂ z (T z)).re} :=
        isClosed_le continuous_const
          (Complex.continuous_re.comp (Continuous.inner (𝕜 := ℂ) (f := id) (g := T)
            continuous_id T.continuous))
      have hsub : Set.range (embedPosObs M μ) ⊆
          {z : ReflectionHilbert M μ | 0 ≤ (inner ℂ z (T z)).re} := by
        rintro _ ⟨u, rfl⟩
        show 0 ≤ (inner ℂ (embedPosObs M μ u) (transferOp M μ (embedPosObs M μ u))).re
        rw [transferOp_embed, embedPosObs_inner]
        exact μ.bondRP u.toPosObs
      intro x
      exact closure_minimal hsub hclosed (hdense x)
    have hcontr : ∀ x : ReflectionHilbert M μ, ‖T x‖ ≤ ‖x‖ := by
      have hclosed : IsClosed {z : ReflectionHilbert M μ | ‖T z‖ ≤ ‖z‖} :=
        isClosed_le T.continuous.norm continuous_norm
      have hsub : Set.range (embedPosObs M μ) ⊆ {z : ReflectionHilbert M μ | ‖T z‖ ≤ ‖z‖} := by
        rintro _ ⟨u, rfl⟩
        show ‖transferOp M μ (embedPosObs M μ u)‖ ≤ ‖embedPosObs M μ u‖
        rw [transferOp_embed, embedPosObs_norm, embedPosObs_norm]
        exact shiftPosObs_contraction M μ u
      intro x
      exact closure_minimal hsub hclosed (hdense x)
    exact ⟨hsymm, hpos, hcontr⟩
  · -- Separated-block spectral gap upper bound
    intro r supNorm ℓ hr0 hr1 hsup hℓ hover
    have hr_pos : 0 < r := by
      by_contra hle
      push Not at hle
      have hr_eq : r = 0 := le_antisymm hle hr0
      rw [hr_eq, zero_pow (by omega : 2 * ℓ + 1 ≠ 0), mul_zero] at hover
      linarith
    refine ⟨hr_pos, ?_⟩
    have h1 : (1 : ℝ) ≤ (2 * supNorm ^ 2) * r ^ (2 * ℓ + 1) := by linarith
    have h2sup_pos : 0 < 2 * supNorm ^ 2 := by nlinarith
    have hrpow_pos : 0 < r ^ (2 * ℓ + 1) := pow_pos hr_pos _
    have hlog := Real.log_le_log zero_lt_one h1
    rw [Real.log_one, Real.log_mul (ne_of_gt h2sup_pos) (ne_of_gt hrpow_pos), Real.log_pow] at hlog
    have hden_pos : 0 < 2 * (ℓ : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    unfold spectralGap
    rw [le_div_iff₀ hden_pos]
    push_cast at hlog
    linarith

end PCMMassGap.Proofs
