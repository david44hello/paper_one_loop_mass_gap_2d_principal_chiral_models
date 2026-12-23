-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGrowth30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGeomRead30B
import Mathlib

/-!
# Section 3, families with seeds: Gaussian mean of the polynomial factors

* `see_tail_meas`: the polynomial and growth factor is measurable and at least one.
* `seew_poly_mean`: the mean of a power of a sum of squares of linear forms.
* `seew_covP_lower`, `seew_covP_upper`, `seew_inv_sq`, `seew_inv_lower`: the completed covariance and its inverse.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. The factor itself -/

/-- The polynomial and growth factor is continuous in the field. -/
lemma seew_tail_cont {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m] (Γ : Finset (Atom m 𝒟.L)) :
    Continuous (𝒟.seeTail m Γ) := by
  unfold GasData.seeTail GasData.seeFldOn GasData.seeScore GasData.seePrec GasData.seeGrowSum GasData.fieldSq
  fun_prop

lemma seew_growSum_nonneg {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m] (Γ : Finset (Atom m 𝒟.L))
    (Z : GasData.Field M m 𝒟.L) : 0 ≤ 𝒟.seeGrowSum m Γ Z :=
  Finset.sum_nonneg fun α _ => mul_nonneg (GasData.hit_growth_nonneg α)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The polynomial and growth factor is measurable and at least one. -/
lemma see_tail_meas {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m] (Γ : Finset (Atom m 𝒟.L)) :
    Measurable (𝒟.seeTail m Γ) ∧ ∀ Z, 1 ≤ 𝒟.seeTail m Γ Z := by
  refine ⟨(seew_tail_cont m Γ).measurable, fun Z => ?_⟩
  have h1 : 0 ≤ 𝒟.seeFldOn m (𝒟.hull m Γ) Z :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ 𝒟.seeScore m (patOf Γ) (𝒟.seeRd m Γ) Z :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 := seew_growSum_nonneg m Γ Z
  unfold GasData.seeTail
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (one_le_pow₀ (by linarith))) (Real.one_le_exp (by linarith))

/-! ### 2. A power of a sum of squares of linear forms -/

/-- A power against an exponential. -/
lemma seew_pow_exp {y a : ℝ} (hy : 0 ≤ y) (ha : 0 < a) (n : ℕ) :
    y ^ n ≤ (n.factorial : ℝ) * a ^ n * Real.exp (1 / a * y) := by
  have h1 := Real.pow_div_factorial_le_exp (x := 1 / a * y) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf] at h1
  calc y ^ n = a ^ n * (1 / a * y) ^ n := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ a ^ n * (Real.exp (1 / a * y) * n.factorial) := by gcongr
    _ = _ := by ring

/-- **Moments of a sum of squares of linear forms** with variances at most `v`. -/
lemma seew_poly_mean {ι J : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (s : Finset J) (w : J → ι → ℝ)
    {v : ℝ} (hv : 1 ≤ v) (hw : ∀ j ∈ s, w j ⬝ᵥ (S *ᵥ w j) ≤ v) {n k : ℕ} (hk : k = n + 1) :
    Integrable (fun Z : EuclideanSpace ℝ ι => (1 + ∑ j ∈ s, (∑ i, w j i * Z i) ^ 2) ^ k)
        (multivariateGaussian 0 S) ∧
      ∫ Z : EuclideanSpace ℝ ι, (1 + ∑ j ∈ s, (∑ i, w j i * Z i) ^ 2) ^ k ∂(multivariateGaussian 0 S) ≤
        2 ^ (k + 1) * ((k.factorial : ℝ) * (8 * v) ^ k) * (1 + (s.card : ℝ)) ^ k := by
  subst hk
  set Q : ℝ := ((n + 1).factorial : ℝ) * (8 * v) ^ (n + 1) with hQ
  have hv0 : 0 < v := by linarith
  have hf1 : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hf1 (one_le_pow₀ (by linarith))
  have hc0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have hgau : ∀ j ∈ s, Integrable (fun Z : EuclideanSpace ℝ ι => Real.exp (1 / (8 * v) * (∑ i, w j i * Z i) ^ 2))
      (multivariateGaussian 0 S) ∧
      ∫ Z : EuclideanSpace ℝ ι, Real.exp (1 / (8 * v) * (∑ i, w j i * Z i) ^ 2) ∂(multivariateGaussian 0 S) ≤ 2 := by
    intro j hj
    refine see_gauss_sq hS (w j) (by positivity) ?_
    calc 8 * (1 / (8 * v) * (w j ⬝ᵥ (S *ᵥ w j))) ≤ 8 * (1 / (8 * v) * v) := by have := hw j hj; gcongr
      _ = 1 := by field_simp
  have hI1 : Integrable (fun Z : EuclideanSpace ℝ ι => ∑ j ∈ s, Real.exp (1 / (8 * v) * (∑ i, w j i * Z i) ^ 2))
      (multivariateGaussian 0 S) := integrable_finsetSum _ fun j hj => (hgau j hj).1
  have hI : Integrable (fun Z : EuclideanSpace ℝ ι => 2 ^ n * (1 + (s.card : ℝ) ^ n * Q *
      ∑ j ∈ s, Real.exp (1 / (8 * v) * (∑ i, w j i * Z i) ^ 2))) (multivariateGaussian 0 S) :=
    ((integrable_const _).add (hI1.const_mul _)).const_mul _
  have hpt : ∀ Z : EuclideanSpace ℝ ι, (1 + ∑ j ∈ s, (∑ i, w j i * Z i) ^ 2) ^ (n + 1) ≤
      2 ^ n * (1 + (s.card : ℝ) ^ n * Q * ∑ j ∈ s, Real.exp (1 / (8 * v) * (∑ i, w j i * Z i) ^ 2)) := by
    intro Z
    have hy0 : ∀ j ∈ s, 0 ≤ (∑ i, w j i * Z i) ^ 2 := fun j _ => sq_nonneg _
    have h1 := add_pow_le zero_le_one (Finset.sum_nonneg hy0) (n + 1)
    rw [one_pow, Nat.add_sub_cancel] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
    have h2 : (∑ j ∈ s, (∑ i, w j i * Z i) ^ 2) ^ (n + 1) ≤
        (s.card : ℝ) ^ n * ∑ j ∈ s, ((∑ i, w j i * Z i) ^ 2) ^ (n + 1) := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · have hcard : (0 : ℝ) < (s.card : ℝ) ^ n := pow_pos (by exact_mod_cast hne.card_pos) n
        have h3 := pow_sum_div_card_le_sum_pow (s := s) hy0 n
        rw [div_le_iff₀ hcard] at h3
        linarith
    refine h2.trans ?_
    rw [mul_assoc, Finset.mul_sum (a := Q)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
    exact seew_pow_exp (hy0 j hj) (by positivity) (n + 1)
  refine ⟨hI.mono' (by fun_prop) (Filter.Eventually.of_forall fun Z => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => sq_nonneg _)) _)]
    exact hpt Z
  · refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun Z =>
      pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => sq_nonneg _)) _) hI
      (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) (hI1.const_mul _), integral_const_mul,
      integral_finsetSum _ fun j hj => (hgau j hj).1]
    have h4 : ∑ j ∈ s, ∫ Z : EuclideanSpace ℝ ι, Real.exp (1 / (8 * v) * (∑ i, w j i * Z i) ^ 2)
        ∂(multivariateGaussian 0 S) ≤ s.card * 2 := by
      rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun j hj => (hgau j hj).2
    have h5 : (s.card : ℝ) ^ (n + 1) ≤ (1 + (s.card : ℝ)) ^ (n + 1) := by gcongr; linarith
    have h6 : 1 ≤ (1 + (s.card : ℝ)) ^ (n + 1) := one_le_pow₀ (by linarith)
    simp only [integral_const, probReal_univ, one_smul]
    calc 2 ^ n * (1 + (s.card : ℝ) ^ n * Q * _) ≤ 2 ^ n * (1 + (s.card : ℝ) ^ n * Q * (s.card * 2)) := by gcongr
      _ = 2 ^ n * (1 + 2 * (Q * (s.card : ℝ) ^ (n + 1))) := by ring
      _ ≤ 2 ^ n * (Q * (1 + (s.card : ℝ)) ^ (n + 1) + 2 * (Q * (1 + (s.card : ℝ)) ^ (n + 1))) := by
          gcongr
          exact one_le_mul_of_one_le_of_one_le hQ1 h6
      _ ≤ 2 ^ (n + 1 + 1) * Q * (1 + (s.card : ℝ)) ^ (n + 1) := by
          have h7 : 0 ≤ 2 ^ n * (Q * (1 + (s.card : ℝ)) ^ (n + 1)) := by positivity
          have h8 : (2 : ℝ) ^ (n + 1 + 1) = 4 * 2 ^ n := by rw [pow_succ, pow_succ]; ring
          rw [h8]
          linarith

/-- Two means together. If `f² ≤ X E` and the means of `X` and `E` are at most `B` and `N`, then the mean of `f` is at most
`B N`. -/
lemma seew_two_means {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f X E : Ω → ℝ} {B N : ℝ} (hB : 1 ≤ B) (hN : 1 ≤ N)
    (hX : Integrable X μ) (hXB : ∫ ω, X ω ∂μ ≤ B) (hE : Integrable E μ) (hEN : ∫ ω, E ω ∂μ ≤ N)
    (hX0 : ∀ ω, 0 ≤ X ω) (hE0 : ∀ ω, 0 ≤ E ω) (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (h : ∀ ω, f ω ^ 2 ≤ X ω * E ω) : Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ B * N := by
  have hB0 : 0 < B := by linarith
  have hG : Integrable (fun ω => (B⁻¹ * X ω + B * E ω) / 2) μ :=
    ((hX.const_mul _).add (hE.const_mul _)).div_const 2
  have hpt : ∀ ω, f ω ≤ (B⁻¹ * X ω + B * E ω) / 2 := by
    intro ω
    have h1 := hX0 ω
    have h2 := hE0 ω
    refine le_of_sq_le_sq ((h ω).trans ?_) (by positivity)
    have h3 : ((B⁻¹ * X ω + B * E ω) / 2) ^ 2 - X ω * E ω = ((B⁻¹ * X ω - B * E ω) / 2) ^ 2 := by
      field_simp; ring
    linarith [sq_nonneg ((B⁻¹ * X ω - B * E ω) / 2)]
  refine ⟨hG.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (hf0 ω)]; exact hpt ω
  · refine (integral_mono_of_nonneg (Filter.Eventually.of_forall hf0) hG (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_div, integral_add (hX.const_mul _) (hE.const_mul _), integral_const_mul, integral_const_mul]
    have h7 : B⁻¹ * ∫ ω, X ω ∂μ ≤ 1 := by
      calc _ ≤ B⁻¹ * B := by gcongr
        _ = 1 := inv_mul_cancel₀ hB0.ne'
    have h8 : B * ∫ ω, E ω ∂μ ≤ B * N := by gcongr
    have h9 : 1 ≤ B * N := one_le_mul_of_one_le_of_one_le hB hN
    linarith

/-! ### 3. The inverse of a symmetric matrix between two numbers -/

section Inverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ} {κ : ℝ}

lemma seew_isUnit (hκ : 0 < κ) (h : ∀ w : ι → ℝ, κ * ∑ x, w x ^ 2 ≤ w ⬝ᵥ (C *ᵥ w)) : IsUnit C.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 := h u
  rw [hu, dotProduct_zero] at h1
  refine hu0 (funext fun x => ?_)
  have h2 : u x ^ 2 ≤ ∑ x, u x ^ 2 :=
    Finset.single_le_sum (f := fun x => u x ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ x)
  have h3 : ∑ x, u x ^ 2 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    linarith [mul_pos hκ hcon]
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h2.trans h3) (sq_nonneg _))

lemma seew_mul_inv (hκ : 0 < κ) (h : ∀ w : ι → ℝ, κ * ∑ x, w x ^ 2 ≤ w ⬝ᵥ (C *ᵥ w)) (z : ι → ℝ) :
    C *ᵥ (C⁻¹ *ᵥ z) = z := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (seew_isUnit hκ h), Matrix.one_mulVec]

omit [DecidableEq ι] in
lemma seew_dot_self (z : ι → ℝ) : z ⬝ᵥ z = ∑ x, z x ^ 2 := by
  unfold dotProduct; exact Finset.sum_congr rfl fun x _ => (sq _).symm

/-- The inverse has norm at most `κ⁻¹`. -/
lemma seew_inv_sq (hκ : 0 < κ) (h : ∀ w : ι → ℝ, κ * ∑ x, w x ^ 2 ≤ w ⬝ᵥ (C *ᵥ w)) (z : ι → ℝ) :
    κ ^ 2 * ∑ x, (C⁻¹ *ᵥ z) x ^ 2 ≤ ∑ x, z x ^ 2 := by
  set u := C⁻¹ *ᵥ z with hu
  have h1 := h u
  rw [hu, seew_mul_inv hκ h, ← hu] at h1
  have h2 : (u ⬝ᵥ z) ^ 2 ≤ (∑ x, u x ^ 2) * ∑ x, z x ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hu0 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hz0 : 0 ≤ ∑ x, z x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  rcases hu0.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero]; exact hz0
  · have h4 : (κ * ∑ x, u x ^ 2) ^ 2 ≤ (u ⬝ᵥ z) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    refine le_of_mul_le_mul_left ?_ h3
    calc (∑ x, u x ^ 2) * (κ ^ 2 * ∑ x, u x ^ 2) = (κ * ∑ x, u x ^ 2) ^ 2 := by ring
      _ ≤ _ := h4.trans h2

/-- The inverse is at least the inverse of an upper bound. -/
lemma seew_inv_lower (hs : C.IsSymm) (hκ : 0 < κ) (h : ∀ w : ι → ℝ, κ * ∑ x, w x ^ 2 ≤ w ⬝ᵥ (C *ᵥ w)) {Λ : ℝ}
    (hΛ : 0 < Λ) (hup : ∀ w : ι → ℝ, w ⬝ᵥ (C *ᵥ w) ≤ Λ * ∑ x, w x ^ 2) (z : ι → ℝ) :
    Λ⁻¹ * ∑ x, z x ^ 2 ≤ z ⬝ᵥ (C⁻¹ *ᵥ z) := by
  set u := C⁻¹ *ᵥ z with hu
  have hCu : C *ᵥ u = z := seew_mul_inv hκ h z
  have h1 : 0 ≤ (u - Λ⁻¹ • z) ⬝ᵥ (C *ᵥ (u - Λ⁻¹ • z)) :=
    le_trans (mul_nonneg hκ.le (Finset.sum_nonneg fun x _ => sq_nonneg _)) (h _)
  have h2 : u ⬝ᵥ (C *ᵥ z) = z ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq, hCu]
  have h3 : (u - Λ⁻¹ • z) ⬝ᵥ (C *ᵥ (u - Λ⁻¹ • z)) =
      z ⬝ᵥ u - 2 * Λ⁻¹ * (z ⬝ᵥ z) + Λ⁻¹ ^ 2 * (z ⬝ᵥ (C *ᵥ z)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hCu, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, h2, dotProduct_comm u z]
    simp only [smul_eq_mul]
    ring
  have h4 := mul_le_mul_of_nonneg_left (hup z) (sq_nonneg Λ⁻¹)
  have h5 : Λ⁻¹ ^ 2 * (Λ * ∑ x, z x ^ 2) = Λ⁻¹ * ∑ x, z x ^ 2 := by field_simp
  rw [h3, seew_dot_self] at h1
  linarith

end Inverse

/-! ### 4. The completed covariance -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] {Pt : Finset (Seed m 𝒟.L)}

lemma seew_covP_quad (w : TorusSite (m * 𝒟.L) → ℝ) : w ⬝ᵥ (𝒟.seeCovP m Pt *ᵥ w) =
    w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) + ∑ x ∈ 𝒟.hole m Pt, w x ^ 2 := by
  unfold seeCovP
  rw [Matrix.add_mulVec, dotProduct_add]
  congr 1
  unfold dotProduct
  simp only [Matrix.mulVec_diagonal]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ 𝒟.hole m Pt)]
  rw [Finset.sum_congr rfl (g := fun x => w x ^ 2) fun x hx => by
      rw [ite_eq_left (Finset.mem_filter.1 hx).2]; ring,
    Finset.sum_eq_zero (s := Finset.univ.filter fun x => ¬x ∈ 𝒟.hole m Pt) fun x hx => by
      rw [ite_eq_right (Finset.mem_filter.1 hx).2]; ring, add_zero]
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

lemma seew_covP_lower (hl : 1 ≤ 𝒟.ell) (hc : 𝒟.SeewCov m Pt) (w : TorusSite (m * 𝒟.L) → ℝ) :
    𝒟.ell⁻¹ * ∑ x, w x ^ 2 ≤ w ⬝ᵥ (𝒟.seeCovP m Pt *ᵥ w) := by
  rw [seew_covP_quad, ← Finset.sum_sdiff (Finset.subset_univ (𝒟.hole m Pt)), mul_add]
  have h5 : 𝒟.ell⁻¹ * ∑ x ∈ 𝒟.hole m Pt, w x ^ 2 ≤ ∑ x ∈ 𝒟.hole m Pt, w x ^ 2 :=
    mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_le_one_of_one_le₀ hl)
  linarith [(hc.quad w).1]

lemma seew_covP_upper (hl : 1 ≤ 𝒟.ell) (hc : 𝒟.SeewCov m Pt) (w : TorusSite (m * 𝒟.L) → ℝ) :
    w ⬝ᵥ (𝒟.seeCovP m Pt *ᵥ w) ≤ 2 * 𝒟.ell * ∑ x, w x ^ 2 := by
  rw [seew_covP_quad]
  have h1 : ∑ x ∈ 𝒟.hole m Pt, w x ^ 2 ≤ ∑ x, w x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ x, w x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h3 := (hc.quad w).2
  nlinarith

lemma seew_covP_symm (hc : 𝒟.SeewCov m Pt) : (𝒟.seeCovP m Pt).IsSymm := by
  unfold seeCovP; exact hc.symm.add (Matrix.isSymm_diagonal _)

/-- The rows of the inverse have norm at most `ell`. -/
lemma seew_covP_row (hl : 1 ≤ 𝒟.ell) (hc : 𝒟.SeewCov m Pt) (x : TorusSite (m * 𝒟.L)) :
    ∑ y, (𝒟.seeCovP m Pt)⁻¹ x y ^ 2 ≤ 𝒟.ell ^ 2 := by
  have hl0 : 0 < 𝒟.ell := by linarith
  have h1 := seew_inv_sq (inv_pos.2 hl0) (seew_covP_lower hl hc) (Pi.single x 1)
  have h2 : ∀ y, ((𝒟.seeCovP m Pt)⁻¹ *ᵥ Pi.single x 1) y = (𝒟.seeCovP m Pt)⁻¹ x y := fun y => by
    have h3 : ((𝒟.seeCovP m Pt)⁻¹)ᵀ = (𝒟.seeCovP m Pt)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, (seew_covP_symm hc).eq]
    rw [Matrix.mulVec_single_one]
    exact congrFun (congrFun h3 x) y
  have h4 : ∑ y, (Pi.single x (1 : ℝ) : TorusSite (m * 𝒟.L) → ℝ) y ^ 2 = 1 := by
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy]; ring)
      (fun h => absurd (Finset.mem_univ x) h), Pi.single_eq_same, one_pow]
  simp only [h2, h4] at h1
  rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at h1
  exact h1

end GasData

end PCMMassGap
