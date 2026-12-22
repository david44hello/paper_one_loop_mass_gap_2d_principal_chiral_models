-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.AdjointCasimir

/-!
# Section 2.2–2.3 Concrete Annulus Symmetry, Ordered-Pair Reduction, and `L²(P)` Score Cauchy–Schwarz

Proves the concrete analytical and combinatorial deductions of Section 2.2–2.3 (§2.2–2.3)
directly in Lean:
1. `annulus_square_symmetry_casimir`: for ANY 90°-rotation-invariant finite 2D frequency annulus
   `𝒜 ⊂ ℤ² \ {0}`, any `IsSimpleNonAbelianModel M` with orthonormal Lie basis `{T_a}`, and any
   constant tangent field `(A₁, A₂) ∈ 𝔤²`, the angular Casimir sum evaluates EXACTLY to
   `∑_{k ∈ 𝒜} ∑_a |k|⁻² ‖[A k̂, T_a]‖_HS² = (M.cG / 2) · (‖A₁‖² + ‖A₂‖²) · ∑_{k ∈ 𝒜} |k|⁻²`.
2. `ordered_pair_symmetry_sum`: exact reduction of `∑_{i,j} M i j` for symmetric `M` to the
   ordered sum with weight `2` on `p_i > p_j` and weight `1` on `p_i = p_j` (`§2.2`).
3. `prob_zero_mean_cauchy_schwarz`: exact `L²(P)` Cauchy–Schwarz on any probability space `(Ω, P)`
   for any zero-mean `S₀ ∈ L²(P)` and any `J ∈ L²(P)`:
   `(E[S₀ J])² ≤ Var(J) · E[S₀²]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Exact 90°-Rotation Annulus Symmetry + Adjoint Casimir Sum (§2.2) -/

/-- Squared Euclidean norm `k₁² + k₂²` of a 2D integer frequency `k ∈ ℤ × ℤ`. -/
noncomputable def freqNormSq (k : ℤ × ℤ) : ℝ :=
  (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

/-- 90°-counterclockwise rotation `(k₁, k₂) ↦ (-k₂, k₁)` on `ℤ × ℤ`. -/
def rot90 (k : ℤ × ℤ) : ℤ × ℤ :=
  (-k.2, k.1)

private lemma freqNormSq_rot90 (k : ℤ × ℤ) : freqNormSq (rot90 k) = freqNormSq k := by
  unfold freqNormSq rot90; push_cast; ring

private lemma frobNormSq_linear_comb {N : ℕ} (c₁ c₂ : ℝ)
    (A₁ A₂ : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq ((c₁ : ℂ) • A₁ + (c₂ : ℂ) • A₂) =
      c₁ ^ 2 * frobNormSq A₁ + 2 * c₁ * c₂ * frobInner A₁ A₂ + c₂ ^ 2 * frobNormSq A₂ := by
  have haddL : ∀ X Y Z : Matrix (Fin N) (Fin N) ℂ,
      frobInner (X + Y) Z = frobInner X Z + frobInner Y Z := fun X Y Z => by
    unfold frobInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have haddR : ∀ X Y Z : Matrix (Fin N) (Fin N) ℂ,
      frobInner X (Y + Z) = frobInner X Y + frobInner X Z := fun X Y Z => by
    unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have hsmL : ∀ (t : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ),
      frobInner ((t : ℂ) • X) Y = t * frobInner X Y := fun t X Y => by
    unfold frobInner
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsmR : ∀ (t : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ),
      frobInner X ((t : ℂ) • Y) = t * frobInner X Y := fun t X Y => by
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcomm : ∀ X Y : Matrix (Fin N) (Fin N) ℂ, frobInner X Y = frobInner Y X := fun X Y => by
    unfold frobInner
    have h : ((Xᴴ * Y).trace) = star ((Yᴴ * X).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h, Complex.star_def, Complex.conj_re]
  unfold frobNormSq
  rw [haddL, haddR, haddR, hsmL, hsmR, hsmL, hsmR, hsmL, hsmR, hsmL, hsmR, hcomm A₂ A₁]
  ring

/-- Exact 90°-rotation symmetry of a finite 2D integer annulus `𝒜 ⊂ ℤ² \ {0}`:
`∑ |k|⁻⁴ k₁² = ∑ |k|⁻⁴ k₂² = (1 / 2) ∑ |k|⁻²` and `∑ |k|⁻⁴ k₁ k₂ = 0`. -/
public lemma annulus_rot90_identities (𝒜 : Finset (ℤ × ℤ))
    (hnonzero : ∀ k ∈ 𝒜, k ≠ 0)
    (hrot : ∀ k ∈ 𝒜, rot90 k ∈ 𝒜) :
    (∑ k ∈ 𝒜, (k.1 : ℝ) ^ 2 / freqNormSq k ^ 2) =
      (1 / 2 : ℝ) * ∑ k ∈ 𝒜, (freqNormSq k)⁻¹ ∧
    (∑ k ∈ 𝒜, (k.2 : ℝ) ^ 2 / freqNormSq k ^ 2) =
      (1 / 2 : ℝ) * ∑ k ∈ 𝒜, (freqNormSq k)⁻¹ ∧
    (∑ k ∈ 𝒜, ((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k ^ 2) = 0 := by
  have hrot_bij : ∀ f : (ℤ × ℤ) → ℝ, ∑ k ∈ 𝒜, f (rot90 k) = ∑ k ∈ 𝒜, f k := by
    intro f
    refine Finset.sum_nbij rot90 (fun k hk => hrot k hk) ?_ ?_ (fun _ _ => rfl)
    · intro k₁ _ k₂ _ heq
      unfold rot90 at heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      ext <;> omega
    · intro k hk
      refine ⟨(k.2, -k.1), ?_, ?_⟩
      · have h1 := hrot k hk
        have h2 := hrot (rot90 k) h1
        have h3 := hrot (rot90 (rot90 k)) h2
        have h3eq : rot90 (rot90 (rot90 k)) = (k.2, -k.1) := by
          unfold rot90; ext <;> simp
        rwa [← h3eq]
      · unfold rot90; ext <;> simp
  have hdiag_eq :
      (∑ k ∈ 𝒜, (k.1 : ℝ) ^ 2 / freqNormSq k ^ 2) =
        ∑ k ∈ 𝒜, (k.2 : ℝ) ^ 2 / freqNormSq k ^ 2 := by
    have h1 := hrot_bij (fun k => (k.1 : ℝ) ^ 2 / freqNormSq k ^ 2)
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [freqNormSq_rot90]
    unfold rot90
    push_cast
    ring
  have hdiag_sum :
      (∑ k ∈ 𝒜, (k.1 : ℝ) ^ 2 / freqNormSq k ^ 2) +
        (∑ k ∈ 𝒜, (k.2 : ℝ) ^ 2 / freqNormSq k ^ 2) =
      ∑ k ∈ 𝒜, (freqNormSq k)⁻¹ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hpos : 0 < freqNormSq k := by
      unfold freqNormSq
      have hne := hnonzero k hk
      by_cases h1 : k.1 = 0
      · have h2 : k.2 ≠ 0 := by intro hc; exact hne (Prod.ext h1 hc)
        have h2r : (k.2 : ℝ) ≠ 0 := by exact_mod_cast h2
        positivity
      · have h1r : (k.1 : ℝ) ≠ 0 := by exact_mod_cast h1
        positivity
    unfold freqNormSq at hpos ⊢
    field_simp [hpos.ne']
  have hcross : (∑ k ∈ 𝒜, ((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k ^ 2) = 0 := by
    have h1 := hrot_bij (fun k => ((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k ^ 2)
    have hneg :
        (∑ k ∈ 𝒜, ((rot90 k).1 : ℝ) * ((rot90 k).2 : ℝ) / freqNormSq (rot90 k) ^ 2) =
        -(∑ k ∈ 𝒜, ((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [freqNormSq_rot90]
      unfold rot90
      push_cast
      ring
    linarith
  refine ⟨by linarith, by linarith, hcross⟩

/-- Exact Section 2.2 angular Casimir sum over any 90°-rotation-invariant finite 2D annulus `𝒜`:
for any `IsSimpleNonAbelianModel M` and any `(A₁, A₂) ∈ 𝔤²`,
`∑_{k ∈ 𝒜} ∑_a |k|⁻² ‖[A k̂, T_a]‖_HS² = (M.cG / 2) · (‖A₁‖² + ‖A₂‖²) · ∑_{k ∈ 𝒜} |k|⁻²`. -/
public theorem annulus_square_symmetry_casimir
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (𝒜 : Finset (ℤ × ℤ)) (hnonzero : ∀ k ∈ 𝒜, k ≠ 0) (hrot : ∀ k ∈ 𝒜, rot90 k ∈ 𝒜) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
        X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        A₁ ∈ Submodule.span ℝ (Set.range T) →
        A₂ ∈ Submodule.span ℝ (Set.range T) →
        (∑ k ∈ 𝒜, ∑ a : Fin M.dim,
          (freqNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) =
          (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) *
            ∑ k ∈ 𝒜, (freqNormSq k)⁻¹) := by
  rcases adjoint_casimir_general M hM with ⟨T, hskew, horth, hspan, hcas⟩
  refine ⟨T, hskew, horth, hspan, fun A₁ A₂ hA₁ hA₂ => ?_⟩
  let gAlg := Submodule.span ℝ (Set.range T)
  have hrot_id := annulus_rot90_identities 𝒜 hnonzero hrot
  have hterm : ∀ k ∈ 𝒜,
      (∑ a : Fin M.dim,
        (freqNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
      M.cG * (
        ((k.1 : ℝ) ^ 2 / freqNormSq k ^ 2) * frobNormSq A₁ +
        2 * (((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k ^ 2) * frobInner A₁ A₂ +
        ((k.2 : ℝ) ^ 2 / freqNormSq k ^ 2) * frobNormSq A₂) := by
    intro k hk
    rw [← Finset.mul_sum]
    have hmem :
        ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
         (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂) ∈ gAlg :=
      gAlg.add_mem
        (gAlg.smul_mem ((k.1 : ℝ) / Real.sqrt (freqNormSq k)) hA₁)
        (gAlg.smul_mem ((k.2 : ℝ) / Real.sqrt (freqNormSq k)) hA₂)
    rw [hcas _ hmem, frobNormSq_linear_comb]
    have hpos : 0 < freqNormSq k := by
      unfold freqNormSq
      have hne := hnonzero k hk
      by_cases h1 : k.1 = 0
      · have h2 : k.2 ≠ 0 := by intro hc; exact hne (Prod.ext h1 hc)
        have h2r : (k.2 : ℝ) ≠ 0 := by exact_mod_cast h2
        positivity
      · have h1r : (k.1 : ℝ) ≠ 0 := by exact_mod_cast h1
        positivity
    have hsq : Real.sqrt (freqNormSq k) ^ 2 = freqNormSq k := Real.sq_sqrt hpos.le
    have hsqrt_ne : Real.sqrt (freqNormSq k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h1 : (freqNormSq k)⁻¹ * (M.cG * (
        ((k.1 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2 * frobNormSq A₁ +
        2 * ((k.1 : ℝ) / Real.sqrt (freqNormSq k)) * ((k.2 : ℝ) / Real.sqrt (freqNormSq k)) *
          frobInner A₁ A₂ +
        ((k.2 : ℝ) / Real.sqrt (freqNormSq k)) ^ 2 * frobNormSq A₂)) =
        M.cG * (
          ((k.1 : ℝ) ^ 2 / freqNormSq k ^ 2) * frobNormSq A₁ +
          2 * (((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k ^ 2) * frobInner A₁ A₂ +
          ((k.2 : ℝ) ^ 2 / freqNormSq k ^ 2) * frobNormSq A₂) := by
      rw [div_pow, div_pow, hsq]
      rw [mul_assoc 2 ((k.1 : ℝ) / Real.sqrt (freqNormSq k))]
      have hprod : ((k.1 : ℝ) / Real.sqrt (freqNormSq k)) * ((k.2 : ℝ) / Real.sqrt (freqNormSq k)) =
          ((k.1 : ℝ) * (k.2 : ℝ)) / freqNormSq k := by
        rw [div_mul_div_comm, ← sq, hsq]
      rw [hprod]
      field_simp [hpos.ne']
    exact h1
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hrot_id.1, hrot_id.2.1, hrot_id.2.2]
  ring

/-! ### 2. Exact Ordered-Pair Symmetry Reduction (§2.2) -/

/-- Exact Section 2.2 ordered-pair reduction: for any symmetric matrix `M i j = M j i` and
frequency scale `p : ι → ℝ`, the unrestricted double sum equals the ordered sum with weight
`2` for strict inequality `p j < p i` and weight `1` for equality `p i = p j`. -/
public theorem ordered_pair_symmetry_sum {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (M : ι → ι → ℝ) (hsymm : ∀ i j, M i j = M j i) :
    (∑ i ∈ s, ∑ j ∈ s, M i j) =
      ∑ i ∈ s, ∑ j ∈ s,
        (if p j < p i then 2 * M i j else if p i = p j then M i j else 0) := by
  have hsplit : ∀ i j : ι,
      M i j =
        (if p j < p i then M i j else 0) +
        (if p i = p j then M i j else 0) +
        (if p i < p j then M i j else 0) := by
    intro i j
    rcases lt_trichotomy (p i) (p j) with hlt | heq | hgt
    · have h1 : ¬ p j < p i := not_lt_of_gt hlt
      have h2 : p i ≠ p j := ne_of_lt hlt
      simp [hlt, h1, h2]
    · simp [heq]
    · have h1 : ¬ p i < p j := not_lt_of_gt hgt
      have h2 : p i ≠ p j := ne_of_gt hgt
      simp [hgt, h1, h2]
  have hswap :
      (∑ i ∈ s, ∑ j ∈ s, if p i < p j then M i j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, if p j < p i then M i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm j i]
  have hrhs :
      (∑ i ∈ s, ∑ j ∈ s,
        (if p j < p i then 2 * M i j else if p i = p j then M i j else 0)) =
      2 * (∑ i ∈ s, ∑ j ∈ s, if p j < p i then M i j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if p i = p j then M i j else 0) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : p j < p i
    · have h2 : p i ≠ p j := ne_of_gt h1
      simp [h1, h2]
    · by_cases h2 : p i = p j
      · simp [h2]
      · simp [h1, h2]
  calc (∑ i ∈ s, ∑ j ∈ s, M i j)
      = ∑ i ∈ s, ∑ j ∈ s,
          ((if p j < p i then M i j else 0) +
           (if p i = p j then M i j else 0) +
           (if p i < p j then M i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i ∈ s, ∑ j ∈ s, if p j < p i then M i j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if p i = p j then M i j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if p i < p j then M i j else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = 2 * (∑ i ∈ s, ∑ j ∈ s, if p j < p i then M i j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if p i = p j then M i j else 0) := by
        rw [hswap]; ring
    _ = ∑ i ∈ s, ∑ j ∈ s,
          (if p j < p i then 2 * M i j else if p i = p j then M i j else 0) := hrhs.symm

/-! ### 3. Exact `L²(P)` Cauchy–Schwarz for Zero-Mean Score `S₀` (§2.3) -/

/-- Exact `L²(P)` Cauchy–Schwarz on any probability space `(Ω, P)`:
if `S₀, J ∈ L²(P)` and `∫ S₀ dP = 0`, then `(∫ S₀ J dP)² ≤ Var(J) · ∫ S₀² dP`. -/
public theorem prob_zero_mean_cauchy_schwarz
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S₀ J : Ω → ℝ) (hS : MemLp S₀ 2 P) (hJ : MemLp J 2 P)
    (hmean0 : ∫ ω, S₀ ω ∂P = 0) :
    (∫ ω, S₀ ω * J ω ∂P) ^ 2 ≤
      (∫ ω, (J ω - ∫ ω', J ω' ∂P) ^ 2 ∂P) * (∫ ω, S₀ ω ^ 2 ∂P) := by
  let mJ : ℝ := ∫ ω', J ω' ∂P
  let Jc : Ω → ℝ := fun ω => J ω - mJ
  have hJc : MemLp Jc 2 P := hJ.sub (memLp_const mJ)
  have hint_S : Integrable S₀ P := hS.integrable one_le_two
  have hint_SJ : Integrable (fun ω => S₀ ω * J ω) P := hS.integrable_mul hJ
  have hint_SJc : Integrable (fun ω => S₀ ω * Jc ω) P := hS.integrable_mul hJc
  have hint_S2 : Integrable (fun ω => S₀ ω ^ 2) P :=
    (hS.integrable_mul hS).congr (Filter.Eventually.of_forall fun ω => (sq (S₀ ω)).symm)
  have hint_Jc2 : Integrable (fun ω => Jc ω ^ 2) P :=
    (hJc.integrable_mul hJc).congr (Filter.Eventually.of_forall fun ω => (sq (Jc ω)).symm)
  have hcov_eq : (∫ ω, S₀ ω * J ω ∂P) = ∫ ω, S₀ ω * Jc ω ∂P := by
    have hsub : (fun ω => S₀ ω * Jc ω) = (fun ω => S₀ ω * J ω - S₀ ω * mJ) := by
      funext ω; dsimp only [Jc]; ring
    rw [hsub, integral_sub hint_SJ (hint_S.mul_const mJ), integral_mul_const, hmean0, zero_mul,
      sub_zero]
  rw [hcov_eq]
  -- Nonnegativity of `∫ (t * S₀ + Jc)² dP` for every `t : ℝ` gives Cauchy–Schwarz in 8 lines!
  have hquad : ∀ t : ℝ,
      0 ≤ (∫ ω, S₀ ω ^ 2 ∂P) * t ^ 2 + 2 * (∫ ω, S₀ ω * Jc ω ∂P) * t +
        (∫ ω, Jc ω ^ 2 ∂P) := by
    intro t
    have hnn : 0 ≤ ∫ ω, (t * S₀ ω + Jc ω) ^ 2 ∂P :=
      integral_nonneg fun ω => sq_nonneg _
    have hexp : (fun ω => (t * S₀ ω + Jc ω) ^ 2) =
        (fun ω => (t ^ 2 * S₀ ω ^ 2 + 2 * t * (S₀ ω * Jc ω)) + Jc ω ^ 2) := by
      funext ω; ring
    have h1 : Integrable (fun ω => t ^ 2 * S₀ ω ^ 2) P := hint_S2.const_mul (t ^ 2)
    have h2 : Integrable (fun ω => 2 * t * (S₀ ω * Jc ω)) P := hint_SJc.const_mul (2 * t)
    have h12 : Integrable (fun ω => t ^ 2 * S₀ ω ^ 2 + 2 * t * (S₀ ω * Jc ω)) P := h1.add h2
    rw [hexp, integral_add h12 hint_Jc2, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hS2_nn : 0 ≤ ∫ ω, S₀ ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  by_cases hS2_zero : (∫ ω, S₀ ω ^ 2 ∂P) = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * (∫ ω, S₀ ω * Jc ω ∂P) * t + (∫ ω, Jc ω ^ 2 ∂P) := by
      intro t; have := hquad t; rw [hS2_zero] at this; linarith
    have hcov0 : (∫ ω, S₀ ω * Jc ω ∂P) = 0 := by
      by_contra hne
      have h1 := hlin (-((∫ ω, Jc ω ^ 2 ∂P) + 1) / (2 * (∫ ω, S₀ ω * Jc ω ∂P)))
      have h2 : 2 * (∫ ω, S₀ ω * Jc ω ∂P) *
          (-((∫ ω, Jc ω ^ 2 ∂P) + 1) / (2 * (∫ ω, S₀ ω * Jc ω ∂P))) =
          -((∫ ω, Jc ω ^ 2 ∂P) + 1) := by
        field_simp [hne]
      linarith
    rw [hcov0, hS2_zero]; norm_num
  · have hS2_pos : 0 < ∫ ω, S₀ ω ^ 2 ∂P := lt_of_le_of_ne hS2_nn (Ne.symm hS2_zero)
    have hmin := hquad (-(∫ ω, S₀ ω * Jc ω ∂P) / (∫ ω, S₀ ω ^ 2 ∂P))
    have hrew :
        (∫ ω, S₀ ω ^ 2 ∂P) * (-(∫ ω, S₀ ω * Jc ω ∂P) / (∫ ω, S₀ ω ^ 2 ∂P)) ^ 2 +
          2 * (∫ ω, S₀ ω * Jc ω ∂P) * (-(∫ ω, S₀ ω * Jc ω ∂P) / (∫ ω, S₀ ω ^ 2 ∂P)) +
          (∫ ω, Jc ω ^ 2 ∂P) =
        ((∫ ω, Jc ω ^ 2 ∂P) * (∫ ω, S₀ ω ^ 2 ∂P) - (∫ ω, S₀ ω * Jc ω ∂P) ^ 2) /
          (∫ ω, S₀ ω ^ 2 ∂P) := by
      field_simp [hS2_pos.ne']
      ring
    rw [hrew] at hmin
    have hnum := mul_nonneg hmin hS2_pos.le
    rw [div_mul_cancel₀ _ hS2_pos.ne'] at hnum
    linarith

end PCMMassGap
