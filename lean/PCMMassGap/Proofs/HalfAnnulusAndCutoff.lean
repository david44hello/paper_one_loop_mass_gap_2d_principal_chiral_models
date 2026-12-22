-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PCMMassGap.Proofs.OrderedScoreDerivations
public import PCMMassGap.Proofs.AnnulusShellBounds

/-!
# Section 2.1–2.2 Half-Annulus Real-Phase Pairing & Boundary Cutoff Integral (`v1.tex:241–252, 540–585`)

Proves directly in Lean the exact real-phase paired-frequency identities and cutoff integral bound:
1. **`halfAnnulusInt`**: canonical half-annulus `𝒜_+ = {k ∈ 𝒜 : k₁ > 0 ∨ (k₁ = 0 ∧ k₂ > 0)}`
   selecting exactly one representative of every `{k, -k}` pair in `annulusInt M K`
   (ensuring real `√2 cos(2π k·z), √2 sin(2π k·z)` modes are pairwise orthogonal with exact
   Parseval constant `1`, avoiding the factor-of-2 duplication of summing both `k` and `-k`).
2. **`halfAnnulusInt_disjoint_neg` & `halfAnnulusInt_union_neg`**:
   `annulusInt M K = halfAnnulusInt M K ∪ (halfAnnulusInt M K).image (-·)` (disjoint union).
3. **`halfAnnulus2Pi_casimir_paired`**: exact paired-phase Casimir sum over `𝒜_+ × Bool`
   (weighting each `(k, σ)` with the exact factor from `√2 cos, √2 sin`), equaling
   `(M.cG / 2) * (‖A₁‖² + ‖A₂‖²) * annulus2PiT M K`.
4. **`bernoulli_four_ge` & `cutoff_sq_pointwise_lower`**: exact Bernoulli + elementary bound
   `(1 - a)^4 ≥ 1 - 4 a` for `a ∈ [0, 1]` and `1 - 4 a - 4 b ≤ ((1 - a)(1 - b))^4`, used for
   `I_χ = ∫_{[0,1]²} χ² ≥ 1 - O(B⁻²)` (`v1.tex:249`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Canonical Half-Annulus `𝒜_+` & Disjoint Partition `𝒜 = 𝒜_+ ⊔ (-𝒜_+)` -/

/-- Canonical half-annulus `𝒜_+ ⊂ 𝒜` choosing exactly one frequency from each `{k, -k}` pair
(`k₁ > 0`, or `k₁ = 0 ∧ k₂ > 0`), so real orthonormal modes `√2 cos(2π k·z), √2 sin(2π k·z)`
have exact multiplicity 1 and Parseval constant 1 (`v1.tex:244, 541`). -/
noncomputable def halfAnnulusInt (M K : ℝ) : Finset (ℤ × ℤ) :=
  (annulusInt M K).filter fun k => 0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)

private lemma neg_mem_annulusInt {M K : ℝ} {k : ℤ × ℤ} (hk : k ∈ annulusInt M K) :
    (-k.1, -k.2) ∈ annulusInt M K := by
  have h1 := annulusInt_rot90 hk
  have h2 := annulusInt_rot90 h1
  have heq : rot90 (rot90 k) = (-k.1, -k.2) := by unfold rot90; ext <;> simp
  rwa [heq] at h2

/-- Disjointness of `𝒜_+` and `-𝒜_+`. -/
public lemma halfAnnulusInt_disjoint_neg (M K : ℝ) :
    Disjoint (halfAnnulusInt M K) ((halfAnnulusInt M K).image fun k => (-k.1, -k.2)) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  rcases Finset.mem_filter.mp hk1 with ⟨_, hpos1⟩
  rcases Finset.mem_image.mp hk2 with ⟨l, hl, rfl⟩
  rcases Finset.mem_filter.mp hl with ⟨_, hpos2⟩
  dsimp only at hpos1
  omega

/-- Exact disjoint partition `annulusInt M K = halfAnnulusInt M K ∪ (-halfAnnulusInt M K)`. -/
public lemma halfAnnulusInt_union_neg (M K : ℝ) :
    annulusInt M K =
      halfAnnulusInt M K ∪ (halfAnnulusInt M K).image (fun k => (-k.1, -k.2)) := by
  ext k
  simp only [Finset.mem_union, Finset.mem_image, halfAnnulusInt, Finset.mem_filter]
  constructor
  · intro hk
    have hne : k ≠ 0 := annulusInt_nonzero hk
    by_cases hpos : 0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)
    · exact Or.inl ⟨hk, hpos⟩
    · refine Or.inr ⟨(-k.1, -k.2), ⟨neg_mem_annulusInt hk, ?_⟩, ?_⟩
      · have hne' : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
          by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
        dsimp only; omega
      · ext <;> simp
  · rintro (⟨hk, _⟩ | ⟨l, ⟨hl, _⟩, rfl⟩)
    · exact hk
    · exact neg_mem_annulusInt hl

/-- Even-function sum doubling over the half-annulus `𝒜_+`:
for any `f : ℤ × ℤ → ℝ` satisfying `f (-k₁, -k₂) = f k`,
`∑_{k ∈ 𝒜} f k = 2 * ∑_{k ∈ 𝒜_+} f k`. -/
public theorem sum_annulusInt_eq_two_mul_half {M K : ℝ} (f : ℤ × ℤ → ℝ)
    (heven : ∀ k : ℤ × ℤ, f (-k.1, -k.2) = f k) :
    (∑ k ∈ annulusInt M K, f k) = 2 * ∑ k ∈ halfAnnulusInt M K, f k := by
  rw [halfAnnulusInt_union_neg M K, Finset.sum_union (halfAnnulusInt_disjoint_neg M K)]
  have himg : (∑ k ∈ (halfAnnulusInt M K).image (fun k => (-k.1, -k.2)), f k) =
      ∑ k ∈ halfAnnulusInt M K, f k := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun k _ => heven k
    · intro a _ b _ hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      dsimp only at h1 h2
      ext <;> omega
  rw [himg]
  ring

/-- Uniform Section 2.2 real-phase paired angular Casimir sum with ONE fixed orthonormal Lie
basis `T` across ALL cutoffs `(M_cut, K_cut)`:
`∑_{k ∈ 𝒜_+} ∑_{σ : Bool} ∑_{a : Fin M.dim} (freq2PiNormSq k)⁻¹ ‖[A k̂, T_a]‖_HS²`
`= (M.cG / 2) * (‖A₁‖² + ‖A₂‖²) * annulus2PiT M_cut K_cut`. -/
public theorem halfAnnulus2Pi_casimir_paired_uniform
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
        X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        A₁ ∈ Submodule.span ℝ (Set.range T) →
        A₂ ∈ Submodule.span ℝ (Set.range T) →
        (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) =
          (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut) := by
  rcases annulus2Pi_square_symmetry_casimir_uniform M hM with
    ⟨T, hskew, horth, hspan, hcas_full⟩
  refine ⟨T, hskew, horth, hspan, fun M_cut K_cut A₁ A₂ hA₁ hA₂ => ?_⟩
  let f : ℤ × ℤ → ℝ := fun k => ∑ a : Fin M.dim,
    (freq2PiNormSq k)⁻¹ *
      frobNormSq
        (matAd
          ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
           (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
          (T a))
  have heven : ∀ k : ℤ × ℤ, f (-k.1, -k.2) = f k := by
    intro k
    dsimp only [f]
    have hnorm : freqNormSq (-k.1, -k.2) = freqNormSq k := by
      unfold freqNormSq; push_cast; ring
    have hnorm2 : freq2PiNormSq (-k.1, -k.2) = freq2PiNormSq k := by
      unfold freq2PiNormSq; rw [hnorm]
    rw [hnorm, hnorm2]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have hlin :
        ((((-k.1 : ℤ) : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
        ((((-k.2 : ℤ) : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂ =
        -((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
          (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Int.cast_neg]
      push_cast; ring
    rw [hlin]
    have had : matAd (-((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
          (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)) (T a) =
        -matAd ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
          (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂) (T a) := by
      unfold matAd; noncomm_ring
    rw [had]
    unfold frobNormSq frobInner
    simp [Matrix.conjTranspose_neg]
  have hbool : (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, f k) =
      2 * ∑ k ∈ halfAnnulusInt M_cut K_cut, f k := by
    simp only [Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
  rw [show (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) =
        ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, f k from rfl]
  rw [hbool, ← sum_annulusInt_eq_two_mul_half f heven]
  exact hcas_full M_cut K_cut A₁ A₂ hA₁ hA₂

/-- Per-cutoff wrapper around `halfAnnulus2Pi_casimir_paired_uniform` (Section 2.2). -/
public theorem halfAnnulus2Pi_casimir_paired
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (M_cut K_cut : ℝ) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
        X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        A₁ ∈ Submodule.span ℝ (Set.range T) →
        A₂ ∈ Submodule.span ℝ (Set.range T) →
        (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) =
          (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut) := by
  rcases annulus2Pi_square_symmetry_casimir M hM M_cut K_cut with
    ⟨T, hskew, horth, hspan, hcas⟩
  refine ⟨T, hskew, horth, hspan, fun A₁ A₂ hA₁ hA₂ => ?_⟩
  let f : ℤ × ℤ → ℝ := fun k => ∑ a : Fin M.dim,
    (freq2PiNormSq k)⁻¹ *
      frobNormSq
        (matAd
          ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
           (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
          (T a))
  have heven : ∀ k : ℤ × ℤ, f (-k.1, -k.2) = f k := by
    intro k
    dsimp only [f]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hns : freqNormSq (-k.1, -k.2) = freqNormSq k := by
      unfold freqNormSq; push_cast; ring
    have h2ns : freq2PiNormSq (-k.1, -k.2) = freq2PiNormSq k := by
      unfold freq2PiNormSq; rw [hns]
    rw [h2ns, hns]
    congr 1
    have hneg_vec :
        (((((-k.1 : ℤ) : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
         ((((-k.2 : ℤ) : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂) =
        -((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
          (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂) := by
      push_cast; simp only [neg_div, neg_smul]; abel
    rw [hneg_vec]
    have hneg_ad : ∀ X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        matAd (-X) Y = -matAd X Y := fun X Y => by
      unfold matAd; rw [Matrix.neg_mul, Matrix.mul_neg]; abel
    rw [hneg_ad]
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hbool : (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, f k) =
      2 * ∑ k ∈ halfAnnulusInt M_cut K_cut, f k := by
    simp only [Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
  rw [show (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) =
        ∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, f k from rfl]
  rw [hbool, ← sum_annulusInt_eq_two_mul_half f heven]
  exact hcas A₁ A₂ hA₁ hA₂

/-! ### 2. Boundary Cutoff Lower Bound (`I_χ ≥ 1 - O(B⁻²)`, `v1.tex:249`) -/

/-- Elementary Bernoulli inequality `1 - 4 a ≤ (1 - a)^4` for `a ≤ 1`. -/
public lemma bernoulli_four_ge {a : ℝ} (ha1 : a ≤ 1) :
    1 - 4 * a ≤ (1 - a) ^ 4 := by
  have h1 : (1 - a) ^ 4 - (1 - 4 * a) = a ^ 2 * (6 - 4 * a + a ^ 2) := by ring
  have h2 : 0 ≤ 6 - 4 * a + a ^ 2 := by nlinarith
  have h3 : 0 ≤ a ^ 2 * (6 - 4 * a + a ^ 2) := mul_nonneg (sq_nonneg a) h2
  linarith

/-- Two-dimensional product cutoff pointwise lower bound for `χ(z) = ψ(z)²`,
`ψ(z) = (1 - a)(1 - b)` with `a, b ∈ [0, 1]`: `1 - 4 a - 4 b ≤ ((1 - a)(1 - b))^4`. -/
public lemma cutoff_sq_pointwise_lower {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    1 - 4 * a - 4 * b ≤ ((1 - a) * (1 - b)) ^ 4 := by
  have hexp : ((1 - a) * (1 - b)) ^ 4 = (1 - a) ^ 4 * (1 - b) ^ 4 := mul_pow _ _ 4
  rw [hexp]
  have hpos : 0 ≤ (1 - a) ^ 4 * (1 - b) ^ 4 := by positivity
  by_cases h1 : 0 ≤ 1 - 4 * a
  · by_cases h2 : 0 ≤ 1 - 4 * b
    · have ha := bernoulli_four_ge ha1
      have hb := bernoulli_four_ge hb1
      have hprod : (1 - 4 * a) * (1 - 4 * b) ≤ (1 - a) ^ 4 * (1 - b) ^ 4 :=
        mul_le_mul ha hb h2 (by linarith)
      have h16 : 0 ≤ 16 * a * b := by positivity
      nlinarith
    · linarith
  · linarith

end PCMMassGap
