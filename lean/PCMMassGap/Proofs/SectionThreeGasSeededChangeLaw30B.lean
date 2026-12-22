-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededMeas30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGaussDens30B
import Mathlib

/-!
# Section 3, families with seeds: change of variables, part 3

Densities of the law of a pattern and of the reference law, with one variable in `Fin d → ℝ` for each site.

* `seex_law`: the law of a pattern on functions that do not read the frozen sites.
* `seex_ref`: the independent reference law.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Abstract Gaussian laws -/

/-- The Gaussian weight `exp (-β |y|²)`. -/
noncomputable def seexG {d : ℕ} (β : ℝ) (y : Fin d → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(β * ∑ a, y a ^ 2)))

lemma seex_G_meas {d : ℕ} (β : ℝ) : Measurable (seexG (d := d) β) := by
  unfold seexG; fun_prop

/-- The integral of the Gaussian weight is a positive number. -/
lemma seex_G_int {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    ∫⁻ y : Fin d → ℝ, seexG β y ≠ 0 ∧ ∫⁻ y : Fin d → ℝ, seexG β y ≠ ⊤ := by
  have h1 : ∀ y : Fin d → ℝ, seexG β y = ∏ a, ENNReal.ofReal (Real.exp (-β * y a ^ 2)) := fun y => by
    unfold seexG
    rw [← ENNReal.ofReal_prod_of_nonneg fun a _ => (Real.exp_pos _).le, ← Real.exp_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-β * x ^ 2)) := by fun_prop
  simp_rw [h1]
  rw [volume_pi, seeg_lintegral_pi_fin volume (fun _ => fun x : ℝ => ENNReal.ofReal (Real.exp (-β * x ^ 2))) fun _ => hm,
    Finset.prod_const]
  constructor
  · refine pow_ne_zero _ ?_
    refine ((lintegral_pos_iff_support hm).2 ?_).ne'
    have : Function.support (fun x : ℝ => ENNReal.ofReal (Real.exp (-β * x ^ 2))) = Set.univ := by
      ext x; simp [Real.exp_pos]
    rw [this]; simp
  · exact ENNReal.pow_ne_top (integrable_exp_neg_mul_sq hβ).lintegral_lt_top.ne

/-- One variable in `Fin d → ℝ` for each site, as a field. -/
noncomputable def seexF {ι : Type*} {d : ℕ} (W : ι → Fin d → ℝ) : EuclideanSpace ℝ (ι × Fin d) :=
  WithLp.toLp 2 fun p => W p.1 p.2

lemma seex_uncurry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun (W : ι → κ → ℝ) (p : ι × κ) => W p.1 p.2) (Measure.pi fun _ => volume) volume := by
  have h0 : Measurable (fun (W : ι → κ → ℝ) (p : ι × κ) => W p.1 p.2) := by fun_prop
  refine ⟨h0, ?_⟩
  symm
  rw [volume_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply h0 (MeasurableSet.univ_pi hs)]
  have h1 : (fun (W : ι → κ → ℝ) (p : ι × κ) => W p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun k => s (i, k) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
  rw [h1, Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => by rw [volume_pi, Measure.pi_pi]

/-- The identification of the fields preserves the volume. -/
lemma seex_F_pres {ι : Type*} [Fintype ι] {d : ℕ} : MeasurePreserving (seexF (ι := ι) (d := d))
    (Measure.pi fun _ => volume) volume := (PiLp.volume_preserving_toLp (ι × Fin d)).comp (seex_uncurry ι (Fin d))

/-- Frozen coordinates, for functions with values in `[0, ∞]`. -/
lemma seex_proj {I : Type*} [Fintype I] [DecidableEq I] {S D : Matrix I I ℝ} (P : I → ℝ)
    (hD : D.PosDef) (hS : S = Matrix.diagonal P * D * Matrix.diagonal P)
    {F : EuclideanSpace ℝ I → ℝ≥0∞} (hF : Measurable F)
    (hFP : ∀ x : I → ℝ, F (WithLp.toLp 2 fun i => P i * x i) = F (WithLp.toLp 2 x)) :
    ∫⁻ Z, F Z ∂(multivariateGaussian 0 S) = ∫⁻ Z, F Z ∂(multivariateGaussian 0 D) := by
  obtain ⟨B, rfl⟩ := seeg_root hD
  have hS' : S = (Matrix.diagonal P * B) * (Matrix.diagonal P * B)ᵀ := by
    rw [hS, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
  rw [hS', ← seeg_gauss_lin, ← seeg_gauss_lin]
  have h1 : Measurable fun x : I → ℝ => (WithLp.toLp 2 ((Matrix.diagonal P * B) *ᵥ x) : EuclideanSpace ℝ I) := by
    fun_prop
  have h2 : Measurable fun x : I → ℝ => (WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ I) := by fun_prop
  rw [lintegral_map hF h1, lintegral_map hF h2]
  refine lintegral_congr fun x => ?_
  rw [← hFP (B *ᵥ x)]
  congr 2
  funext i
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- The density of a law with frozen coordinates, for functions with values in `[0, ∞]`. -/
lemma seex_density {I : Type*} [Fintype I] [DecidableEq I] {S : Matrix I I ℝ} (Hl : I → Prop) [DecidablePred Hl]
    (h0 : ∀ i j, Hl i ∨ Hl j → S i j = 0)
    (hpos : (S + Matrix.diagonal fun i => if Hl i then (1 : ℝ) else 0).PosDef) :
    ∃ cst : ℝ, 0 < cst ∧ ∀ F : EuclideanSpace ℝ I → ℝ≥0∞, Measurable F →
      (∀ Z Z' : EuclideanSpace ℝ I, (∀ i, ¬Hl i → Z i = Z' i) → F Z = F Z') →
      ∫⁻ Z, F Z ∂(multivariateGaussian 0 S) = ENNReal.ofReal cst * ∫⁻ Z : EuclideanSpace ℝ I,
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ((Z : I → ℝ) ⬝ᵥ
          ((S + Matrix.diagonal fun i => if Hl i then (1 : ℝ) else 0)⁻¹ *ᵥ (Z : I → ℝ))))) * F Z := by
  obtain ⟨cst, hcst, hlaw⟩ := seeg_law_density hpos
  refine ⟨cst, hcst, fun F hF hFH => ?_⟩
  have hm : Measurable fun Z : EuclideanSpace ℝ I => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
      ((Z : I → ℝ) ⬝ᵥ ((S + Matrix.diagonal fun i => if Hl i then (1 : ℝ) else 0)⁻¹ *ᵥ (Z : I → ℝ))))) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  rw [seex_proj (S := S) (fun i => if Hl i then (0 : ℝ) else 1) hpos (by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hi : Hl i
    · simp [hi, h0 i j (Or.inl hi)]
    · by_cases hj : Hl j
      · simp [hj, h0 i j (Or.inr hj)]
      · by_cases hij : i = j <;> simp [hi, hj, hij]) hF fun x => hFH _ _ fun i hi => by simp [hi], hlaw]
  have hm' : Measurable fun Z : EuclideanSpace ℝ I => ENNReal.ofReal (cst * Real.exp (-(1 / 2 : ℝ) *
      ((Z : I → ℝ) ⬝ᵥ ((S + Matrix.diagonal fun i => if Hl i then (1 : ℝ) else 0)⁻¹ *ᵥ (Z : I → ℝ))))) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hm2 : Measurable fun Z : EuclideanSpace ℝ I => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ((Z : I → ℝ) ⬝ᵥ
      ((S + Matrix.diagonal fun i => if Hl i then (1 : ℝ) else 0)⁻¹ *ᵥ (Z : I → ℝ))))) * F Z := hm.mul hF
  rw [lintegral_withDensity_eq_lintegral_mul _ hm' hF, ← lintegral_const_mul _ hm2]
  exact lintegral_congr fun Z => by simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul hcst.le, mul_assoc]

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-! ### 2. The reference law -/

/-- The reference law has a Gaussian density at every site. -/
lemma seex_ref (hell : 0 < 𝒟.ell) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ F : Field M m 𝒟.L → ℝ≥0∞, Measurable F →
    ∫⁻ Z, F Z ∂(𝒟.seeRefLaw m) = C * ∫⁻ W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ,
      (∏ x, seexG (1 / (16 * 𝒟.ell)) (W x)) * F (seexF W) ∂(Measure.pi fun _ => volume) := by
  set w : NNReal := Real.toNNReal (8 * 𝒟.ell) with hw
  have hwv : (w : ℝ) = 8 * 𝒟.ell := Real.coe_toNNReal _ (by positivity)
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwv; simp at hwv; linarith
  set c1 : ℝ := (Real.sqrt (2 * Real.pi * w))⁻¹ with hc1
  have hc1p : 0 < c1 := by
    have : (0 : ℝ) < w := by rw [hwv]; positivity
    positivity
  refine ⟨∏ _x : TorusSite (m * 𝒟.L), ∏ _a : Fin M.dim, ENNReal.ofReal c1, ?_, ?_, fun F hF => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => (ENNReal.ofReal_pos.2 hc1p).ne'
  · exact ENNReal.prod_ne_top fun _ _ => ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hg : gaussianReal 0 w = (volume : Measure ℝ).withDensity (gaussianPDF 0 w) := gaussianReal_of_var_ne_zero 0 hw0
  have hsf : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 w)) := by
    rw [← hg]; infer_instance
  have hL : Measurable (WithLp.toLp 2 : (TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) → Field M m 𝒟.L) := by fun_prop
  have hpm : Measurable fun x : TorusSite (m * 𝒟.L) × Fin M.dim → ℝ => ∏ p, gaussianPDF 0 w (x p) :=
    Finset.measurable_fun_prod _ fun p _ => (measurable_gaussianPDF 0 w).comp (measurable_pi_apply p)
  have hGm : Measurable fun W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ =>
      (∏ x, seexG (1 / (16 * 𝒟.ell)) (W x)) * F (seexF W) :=
    (Finset.measurable_fun_prod _ fun x _ => (seex_G_meas _).comp (measurable_pi_apply x)).mul
      (hF.comp seex_F_pres.measurable)
  let Φ : (TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) → ℝ≥0∞ := fun x => (∏ p, gaussianPDF 0 w (x p)) * F (WithLp.toLp 2 x)
  have hΦ : Measurable Φ := hpm.mul (hF.comp hL)
  unfold seeRefLaw
  rw [lintegral_map hF hL, hg, seeg_pi_withDensity volume _ (measurable_gaussianPDF 0 w), ← volume_pi,
    lintegral_withDensity_eq_lintegral_mul _ hpm (show Measurable fun x => F (WithLp.toLp 2 x) from hF.comp hL)]
  change ∫⁻ x, Φ x ∂volume = _
  rw [← (seex_uncurry (TorusSite (m * 𝒟.L)) (Fin M.dim)).lintegral_comp hΦ, ← lintegral_const_mul _ hGm]
  refine lintegral_congr fun W => ?_
  simp only [Φ]
  rw [Fintype.prod_prod_type, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  unfold seexG
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun a _ => (Real.exp_pos _).le,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [gaussianPDF, gaussianPDFReal, ← ENNReal.ofReal_mul hc1p.le]
  congr 3
  rw [hwv, sub_zero]
  field_simp
  ring

/-! ### 3. The law of a pattern -/

/-- What the change of variables needs to know about the covariance of a pattern. -/
def SeexCov (Pt : Finset (Seed m 𝒟.L)) : Prop :=
  (𝒟.winCov m Pt).IsSymm ∧ (∀ x y, x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt → 𝒟.winCov m Pt x y = 0) ∧
    (𝒟.seeCovP m Pt).PosDef

/-- The completed covariance is positive definite. -/
lemma seex_cov_pos (hell : 0 < 𝒟.ell) (Pt : Finset (Seed m 𝒟.L)) (h1 : (𝒟.winCov m Pt).IsSymm)
    (h2 : ∀ x y, x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt → 𝒟.winCov m Pt x y = 0)
    (h3 : ∀ w : TorusSite (m * 𝒟.L) → ℝ, 𝒟.ell⁻¹ * ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 ≤
      w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w)) : 𝒟.SeexCov m Pt := by
  refine ⟨h1, h2, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_⟩
  · unfold seeCovP
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, h1.eq,
      Matrix.diagonal_transpose]
  · unfold seeCovP
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
    have h4 : w ⬝ᵥ ((Matrix.diagonal fun x => if x ∈ 𝒟.hole m Pt then (1 : ℝ) else 0) *ᵥ w) =
        ∑ x ∈ 𝒟.hole m Pt, w x ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ 𝒟.hole m Pt),
        Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ 𝒟.hole m Pt) fun x hx => by
          simp [(Finset.mem_filter.1 hx).2], add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun x hx => by simp [hx]; ring
    rw [h4]
    obtain ⟨x, hx⟩ : ∃ x, w x ≠ 0 := by
      by_contra hc; push Not at hc; exact hw (funext hc)
    have h5 := h3 w
    have h6 : 0 ≤ ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h7 : 0 ≤ ∑ x ∈ 𝒟.hole m Pt, w x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h8 : 0 < w x ^ 2 := by positivity
    by_cases hxh : x ∈ 𝒟.hole m Pt
    · have h9 := Finset.single_le_sum (f := fun x => w x ^ 2) (fun _ _ => sq_nonneg _) hxh
      have h10 : 0 ≤ 𝒟.ell⁻¹ * ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 := by positivity
      linarith
    · have h9 := Finset.single_le_sum (f := fun x => w x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxh⟩)
      have h10 : 0 < 𝒟.ell⁻¹ * ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 :=
        mul_pos (inv_pos.2 hell) (lt_of_lt_of_le h8 h9)
      linarith

/-- The matrix of the law, completed on the frozen sites, is a block matrix with one block for each color. -/
lemma seex_block (Pt : Finset (Seed m 𝒟.L)) :
    ((Matrix.of fun a a' : TorusSite (m * 𝒟.L) × Fin M.dim => if a.2 = a'.2 then 𝒟.winCov m Pt a.1 a'.1 else 0) +
      Matrix.diagonal fun i : TorusSite (m * 𝒟.L) × Fin M.dim => if i.1 ∈ 𝒟.hole m Pt then (1 : ℝ) else 0) =
      Matrix.blockDiagonal fun _ : Fin M.dim => 𝒟.seeCovP m Pt := by
  ext ⟨x, a⟩ ⟨y, a'⟩
  rw [Matrix.add_apply, Matrix.of_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
  unfold seeCovP
  rw [Matrix.add_apply, Matrix.diagonal_apply]
  by_cases h : a = a'
  · subst h; simp
  · simp [h]

lemma seex_block_dot (Q : Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ)
    (Z : TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) :
    Z ⬝ᵥ ((Matrix.blockDiagonal fun _ : Fin M.dim => Q) *ᵥ Z) =
      ∑ a, (fun x => Z (x, a)) ⬝ᵥ (Q *ᵥ fun x => Z (x, a)) := by
  have h1 : ∀ x a, ((Matrix.blockDiagonal fun _ : Fin M.dim => Q) *ᵥ Z) (x, a) = (Q *ᵥ fun x => Z (x, a)) x := by
    intro x a
    simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  have h2 : Z ⬝ᵥ ((Matrix.blockDiagonal fun _ : Fin M.dim => Q) *ᵥ Z) =
      ∑ x, ∑ a, Z (x, a) * (Q *ᵥ fun x => Z (x, a)) x := by
    rw [dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by rw [h1]
  rw [h2, Finset.sum_comm]
  rfl

/-- The frozen sites and the exterior are independent in the precision. -/
lemma seex_quad_split {Pt : Finset (Seed m 𝒟.L)} (h : 𝒟.SeexCov m Pt) (Z : Field M m 𝒟.L) :
    𝒟.seeQuad m Pt Z = 𝒟.seeQuad m Pt (𝒟.seeExt m Pt Z) + ∑ x ∈ 𝒟.hole m Pt, ∑ a, Z (x, a) ^ 2 := by
  obtain ⟨-, h2, h3⟩ := h
  have hu : IsUnit (𝒟.seeCovP m Pt).det := h3.det_pos.ne'.isUnit
  set Q := (𝒟.seeCovP m Pt)⁻¹ with hQ
  -- entries of the precision in the rows and columns of frozen sites
  have hcol : ∀ x y, y ∈ 𝒟.hole m Pt → Q x y = if x = y then 1 else 0 := by
    intro x y hy
    have h4 := congrFun (congrFun (Matrix.nonsing_inv_mul (𝒟.seeCovP m Pt) hu) x) y
    rw [Matrix.mul_apply, Finset.sum_eq_single y] at h4
    · rw [Matrix.one_apply] at h4
      rw [← h4]; simp [seeCovP, h2 y y (Or.inl hy), hy, hQ]
    · intro z _ hz; simp [seeCovP, h2 z y (Or.inr hy), hz]
    · simp
  have hrow : ∀ x y, x ∈ 𝒟.hole m Pt → Q x y = if x = y then 1 else 0 := by
    intro x y hx
    have h4 := congrFun (congrFun (Matrix.mul_nonsing_inv (𝒟.seeCovP m Pt) hu) x) y
    rw [Matrix.mul_apply, Finset.sum_eq_single x] at h4
    · rw [Matrix.one_apply] at h4
      rw [← h4]; simp [seeCovP, h2 x x (Or.inl hx), hx, hQ]
    · intro z _ hz; simp [seeCovP, h2 x z (Or.inl hx), Ne.symm hz]
    · simp
  have hprec : ∀ x a, 𝒟.seePrec m Pt Z x a = 𝒟.seePrec m Pt (𝒟.seeExt m Pt Z) x a +
      if x ∈ 𝒟.hole m Pt then Z (x, a) else 0 := by
    intro x a
    unfold seePrec
    rw [← hQ]
    have h5 : ∀ y, Q x y * Z (y, a) = Q x y * 𝒟.seeExt m Pt Z (y, a) +
        if y = x then (if x ∈ 𝒟.hole m Pt then Z (x, a) else 0) else 0 := by
      intro y
      by_cases hy : y ∈ 𝒟.hole m Pt
      · by_cases hyx : y = x
        · subst hyx; simp [seeExt, hcol _ _ hy, hy]
        · simp [seeExt, hcol _ _ hy, hy, hyx, Ne.symm hyx]
      · by_cases hyx : y = x
        · subst hyx; simp [seeExt, hy]
        · simp [seeExt, hy, hyx]
    rw [Finset.sum_congr rfl fun y _ => h5 y, Finset.sum_add_distrib]
    simp
  have hprec0 : ∀ x a, x ∈ 𝒟.hole m Pt → 𝒟.seePrec m Pt (𝒟.seeExt m Pt Z) x a = 0 := by
    intro x a hx
    unfold seePrec
    rw [← hQ]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hrow x y hx]
    by_cases hxy : x = y
    · subst hxy; simp [seeExt, hx]
    · simp [hxy]
  unfold seeQuad
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ 𝒟.hole m Pt),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ 𝒟.hole m Pt)
      (fun x => ∑ a, 𝒟.seeExt m Pt Z (x, a) * 𝒟.seePrec m Pt (𝒟.seeExt m Pt Z) x a),
    Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∈ 𝒟.hole m Pt)
      (f := fun x => ∑ a, 𝒟.seeExt m Pt Z (x, a) * 𝒟.seePrec m Pt (𝒟.seeExt m Pt Z) x a)
      fun x hx => Finset.sum_eq_zero fun a _ => by rw [hprec0 x a (Finset.mem_filter.1 hx).2, mul_zero], zero_add,
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a _ => ?_
    have hx' := (Finset.mem_filter.1 hx).2
    rw [hprec]
    simp [seeExt, hx']
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a _ => ?_
    rw [hprec, hprec0 x a hx]
    simp only [hx, ite_true]
    ring

/-- **The law of a pattern** on functions that do not read the frozen sites. The frozen sites are spectators with a
Gaussian weight. -/
lemma seex_law {Pt : Finset (Seed m 𝒟.L)} (hcov : 𝒟.SeexCov m Pt) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
    ∀ F : Field M m 𝒟.L → ℝ≥0∞, Measurable F →
      (∀ Z Z' : Field M m 𝒟.L, (∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) → F Z = F Z') →
      ∫⁻ Z, F Z ∂(𝒟.law m Pt) = C * ∫⁻ W : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ,
        (∏ x ∈ 𝒟.hole m Pt, seexG (1 / 2) (W x)) *
          (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * 𝒟.seeQuad m Pt (𝒟.seeExt m Pt (seexF W)))) * F (seexF W))
          ∂(Measure.pi fun _ => volume) := by
  obtain ⟨-, h2, h3⟩ := id hcov
  have hB := 𝒟.seex_block m Pt
  have hpos : (Matrix.blockDiagonal fun _ : Fin M.dim => 𝒟.seeCovP m Pt).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun Z hZ => ?_
    · rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
      congr 1; funext _; exact h3.isHermitian
    · rw [star_trivial, 𝒟.seex_block_dot m]
      obtain ⟨⟨x, a⟩, hx⟩ : ∃ p, Z p ≠ 0 := by
        by_contra hc; push Not at hc; exact hZ (funext hc)
      have h4 : ∀ a, 0 ≤ (fun x => Z (x, a)) ⬝ᵥ (𝒟.seeCovP m Pt *ᵥ fun x => Z (x, a)) := fun a => by
        simpa using h3.posSemidef.dotProduct_mulVec_nonneg fun x => Z (x, a)
      refine Finset.sum_pos' (fun a _ => h4 a) ⟨a, Finset.mem_univ a, ?_⟩
      simpa using h3.dotProduct_mulVec_pos (x := fun x => Z (x, a)) fun h => hx (congrFun h x)
  have hinv : (Matrix.blockDiagonal fun _ : Fin M.dim => 𝒟.seeCovP m Pt)⁻¹ =
      Matrix.blockDiagonal fun _ : Fin M.dim => (𝒟.seeCovP m Pt)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.blockDiagonal_mul, Matrix.mul_nonsing_inv _ h3.det_pos.ne'.isUnit]
    exact Matrix.blockDiagonal_one
  obtain ⟨cst, hcst, hd⟩ := seex_density
    (S := Matrix.of fun a a' : TorusSite (m * 𝒟.L) × Fin M.dim => if a.2 = a'.2 then 𝒟.winCov m Pt a.1 a'.1 else 0)
    (fun i => i.1 ∈ 𝒟.hole m Pt) (fun i j hij => by
      rw [Matrix.of_apply, h2 _ _ hij, ite_self]) (by rw [hB]; exact hpos)
  refine ⟨ENNReal.ofReal cst, (ENNReal.ofReal_pos.2 hcst).ne', ENNReal.ofReal_ne_top, fun F hF hFH => ?_⟩
  have h5 := hd F hF fun Z Z' hZ => hFH Z Z' fun x hx a => hZ (x, a) hx
  rw [hB, hinv] at h5
  unfold law
  rw [h5]
  congr 1
  have hm : Measurable fun Z : Field M m 𝒟.L => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ((Z : _ → ℝ) ⬝ᵥ
          ((Matrix.blockDiagonal fun _ : Fin M.dim => (𝒟.seeCovP m Pt)⁻¹) *ᵥ (Z : _ → ℝ))))) * F Z := by
    refine Measurable.mul ?_ hF
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  rw [← seex_F_pres.lintegral_comp hm]
  refine lintegral_congr fun W => ?_
  rw [← mul_assoc]
  congr 1
  rw [𝒟.seex_block_dot m]
  have h6 : ∑ a, (fun x => (seexF W : Field M m 𝒟.L) (x, a)) ⬝ᵥ ((𝒟.seeCovP m Pt)⁻¹ *ᵥ fun x => seexF W (x, a)) =
      𝒟.seeQuad m Pt (seexF W) := by
    unfold seeQuad seePrec
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.sum_comm
  rw [h6, 𝒟.seex_quad_split m hcov]
  unfold seexG
  rw [← ENNReal.ofReal_prod_of_nonneg fun x _ => (Real.exp_pos _).le, ← Real.exp_sum,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  change _ = -(1 / 2 * ∑ x ∈ 𝒟.hole m Pt, ∑ a, W x a ^ 2) + _
  have h7 : ∑ x ∈ 𝒟.hole m Pt, ∑ a, (seexF W : Field M m 𝒟.L) (x, a) ^ 2 = ∑ x ∈ 𝒟.hole m Pt, ∑ a, W x a ^ 2 := rfl
  rw [h7]
  ring

end GasData

end PCMMassGap
