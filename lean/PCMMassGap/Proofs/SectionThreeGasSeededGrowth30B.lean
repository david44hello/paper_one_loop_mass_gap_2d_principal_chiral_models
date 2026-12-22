-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededCovar30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGauss30B
public import PCMMassGap.Proofs.SectionThreeGasSeededMaj30B
public import PCMMassGap.Proofs.SectionThreeGasHitsDiam30B
import Mathlib

/-!
# Section 3, families with seeds: the mean of the growth factors

`v1.tex` lines 1115-1130. The growth exponent of a family is a diagonal quadratic form in the field. Its rate at one site is
small, and the sum of the rates is small against the number of letters with a growth factor.

* `SeewCov`: the bounds of the window covariance of one pattern.
* `seew_law_psd`, `seew_law_le`: the covariance matrix of the law of a pattern.
* `seew_rate_le`, `seew_rate_sum`: the rate at one site, and the total rate.
* `see_growth`: the mean of the growth factors.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. The covariance matrix of the law -/

/-- The quadratic form of a matrix that does not mix the colors. -/
lemma seew_block_quad {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (C : Matrix ι ι ℝ) (v : ι × κ → ℝ) :
    v ⬝ᵥ ((Matrix.of fun a a' : ι × κ => if a.2 = a'.2 then C a.1 a'.1 else 0) *ᵥ v) =
      ∑ a, (fun x => v (x, a)) ⬝ᵥ (C *ᵥ fun x => v (x, a)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ}

/-- Bounds of the window covariance of one pattern, the conclusion of `see_winCov_bounds`. -/
structure SeewCov (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) : Prop where
  symm : (𝒟.winCov m Pt).IsSymm
  zero : ∀ x y, x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt → 𝒟.winCov m Pt x y = 0
  quad : ∀ w : TorusSite (m * 𝒟.L) → ℝ, 𝒟.ell⁻¹ * ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 ≤
    w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ∧ w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ≤ 𝒟.ell * ∑ x, w x ^ 2

/-- The covariance matrix of the law of a pattern, sites and colors together. -/
noncomputable def seewMat (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) :
    Matrix (TorusSite (m * 𝒟.L) × Fin M.dim) (TorusSite (m * 𝒟.L) × Fin M.dim) ℝ :=
  Matrix.of fun a a' => if a.2 = a'.2 then 𝒟.winCov m Pt a.1 a'.1 else 0

/-- Rate of the growth exponent at one fine site. -/
noncomputable def seewRate (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Γ : Finset (Atom m 𝒟.L))
    (x : TorusSite (m * 𝒟.L)) : ℝ :=
  ∑ α ∈ Γ, if blockOfFine m 𝒟.L x ∈ 𝒟.supp m α then 𝒟.growth m α else 0

variable {K : O4Consts} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

lemma seew_law_le {Pt : Finset (Seed m 𝒟.L)} (hc : 𝒟.SeewCov m Pt) (v : TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) :
    v ⬝ᵥ (𝒟.seewMat m Pt *ᵥ v) ≤ 𝒟.ell * ∑ i, v i ^ 2 := by
  unfold seewMat
  rw [seew_block_quad, Fintype.sum_prod_type_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => (hc.quad fun x => v (x, a)).2

lemma seew_law_psd (hl : 0 < 𝒟.ell) {Pt : Finset (Seed m 𝒟.L)} (hc : 𝒟.SeewCov m Pt) :
    (𝒟.seewMat m Pt).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext a b
    have h := hc.symm.apply a.1 b.1
    simp only [Matrix.conjTranspose_apply, seewMat, Matrix.of_apply, star_trivial]
    by_cases hab : a.2 = b.2
    · rw [ite_eq_left hab.symm, ite_eq_left hab, h]
    · rw [ite_eq_right fun h1 => hab h1.symm, ite_eq_right hab]
  · rw [star_trivial]
    unfold seewMat
    rw [seew_block_quad]
    exact Finset.sum_nonneg fun a _ => le_trans (mul_nonneg (inv_pos.2 hl).le
      (Finset.sum_nonneg fun x _ => sq_nonneg _)) (hc.quad fun x => v (x, a)).1

/-! ### 2. The rates -/

lemma seew_rate_nonneg (Γ : Finset (Atom m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) : 0 ≤ 𝒟.seewRate m Γ x :=
  Finset.sum_nonneg fun α _ => by split_ifs; exacts [hit_growth_nonneg α, le_rfl]

/-- The growth exponent as a diagonal form. -/
lemma seew_growSum_eq (Γ : Finset (Atom m 𝒟.L)) (Z : Field M m 𝒟.L) :
    𝒟.seeGrowSum m Γ Z = ∑ i : TorusSite (m * 𝒟.L) × Fin M.dim, 𝒟.seewRate m Γ i.1 * Z i ^ 2 := by
  rw [Fintype.sum_prod_type]
  calc 𝒟.seeGrowSum m Γ Z
      = ∑ α ∈ Γ, ∑ x, (if blockOfFine m 𝒟.L x ∈ 𝒟.supp m α then 𝒟.growth m α else 0) * ∑ a, Z (x, a) ^ 2 := by
        unfold seeGrowSum
        refine Finset.sum_congr rfl fun α _ => ?_
        unfold fieldSq
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ = ∑ x, 𝒟.seewRate m Γ x * ∑ a, Z (x, a) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _

/-- **The rate at one site** is small against the bound of the covariance. -/
lemma seew_rate_le (h : SeeReg K 𝒟) (hm : 𝒟.Period m) (hf : 𝒟.HitFacts) (hb : 10 ^ 9 ≤ 𝒟.ell)
    {Γ : Finset (Atom m 𝒟.L)} (hΓ : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) (x : TorusSite (m * 𝒟.L)) :
    𝒟.seewRate m Γ x ≤ 1 / (32 * 𝒟.ell) := by
  have hl : 0 < 𝒟.ell := by linarith
  have hR0 : (0 : ℝ) < 𝒟.R := lt_of_lt_of_le (by positivity) h.R_lo
  have hR'0 := hf.R'_pos
  have hL0 := hf.L_pos
  have hR' : 𝒟.ell ^ 2 ≤ 2 * 𝒟.R' := h.R_lo.trans h.R'_lo
  have hRR : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast h.R'_hi
  have he4 : Real.exp 4 ≤ 55 := by
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 4
      _ ≤ 55 := by norm_num
  refine (hit_growth_site hf ⟨h.state, h.norms, h.level m hm⟩ (blockOfFine m 𝒟.L x) Γ hΓ
    (see_maj_nonneg h m)).trans ?_
  have h1 : (((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (64 * 𝒟.ell) := by
    rw [inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    nlinarith [hR', hR'0]
  have h2 : ((𝒟.R : ℝ) ^ 4)⁻¹ * (Real.exp 4 * (4 * 𝒟.hitLam)) ≤ 1 / (64 * 𝒟.ell) := by
    have h3 : (𝒟.L : ℝ) ^ 2 * (𝒟.R' : ℝ) ^ 2 ≤ 𝒟.ell ^ 2 * (𝒟.R : ℝ) ^ 2 := by
      have := h.L_le; gcongr
    have h4 : 22000 * 64 * 𝒟.ell ^ 3 ≤ (𝒟.R : ℝ) ^ 2 := by
      calc 22000 * 64 * 𝒟.ell ^ 3 ≤ 𝒟.ell * 𝒟.ell ^ 3 := by gcongr; linarith
        _ = (𝒟.ell ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h.R_lo 2
    have h5 : Real.exp 4 * (4 * 𝒟.hitLam) ≤ 22000 * (𝒟.ell ^ 2 * (𝒟.R : ℝ) ^ 2) := by
      calc _ ≤ 55 * (4 * 𝒟.hitLam) := mul_le_mul_of_nonneg_right he4 (by have := hf.lam_pos; positivity)
        _ = 22000 * ((𝒟.L : ℝ) ^ 2 * (𝒟.R' : ℝ) ^ 2) := by unfold hitLam; ring
        _ ≤ _ := by gcongr
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ ((𝒟.R : ℝ) ^ 4)⁻¹ * (22000 * (𝒟.ell ^ 2 * (𝒟.R : ℝ) ^ 2)) * (64 * 𝒟.ell) := by gcongr
      _ = ((𝒟.R : ℝ) ^ 4)⁻¹ * ((22000 * 64 * 𝒟.ell ^ 3) * (𝒟.R : ℝ) ^ 2) := by ring
      _ ≤ ((𝒟.R : ℝ) ^ 4)⁻¹ * ((𝒟.R : ℝ) ^ 2 * (𝒟.R : ℝ) ^ 2) := by gcongr
      _ = 1 := by field_simp
  calc _ ≤ 1 / (64 * 𝒟.ell) + 1 / (64 * 𝒟.ell) := add_le_add h1 h2
    _ = _ := by field_simp; norm_num

/-- **The total rate** against the number of letters with a growth factor. -/
lemma seew_rate_sum (h : SeeReg K 𝒟) (hf : 𝒟.HitFacts) (hb : 10 ^ 9 * ((M.dim : ℝ) + 1) ≤ 𝒟.ell)
    {Γ : Finset (Atom m 𝒟.L)} (hΓ : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) :
    2 * 𝒟.ell * ∑ i : TorusSite (m * 𝒟.L) × Fin M.dim, 4 * 𝒟.seewRate m Γ i.1 ≤ 𝒟.seeGrowNum m Γ * (1 / 2) := by
  have hd0 : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hl : 0 < 𝒟.ell := by nlinarith
  have hR0 : (0 : ℝ) < 𝒟.R := lt_of_lt_of_le (by positivity) h.R_lo
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by have := hf.R'_ge; have := hf.R'_le; exact_mod_cast (by omega : 1 ≤ 𝒟.R)
  have hRR : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast h.R'_hi
  have hg0 := fun α : Atom m 𝒟.L => hit_growth_nonneg α
  have h1 : ∑ i : TorusSite (m * 𝒟.L) × Fin M.dim, 4 * 𝒟.seewRate m Γ i.1 =
      4 * (M.dim * ∑ x, 𝒟.seewRate m Γ x) := by
    have h0 : ∑ i : TorusSite (m * 𝒟.L) × Fin M.dim, 𝒟.seewRate m Γ i.1 = M.dim * ∑ x, 𝒟.seewRate m Γ x := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp
    rw [← Finset.mul_sum, h0]
  set B : ℝ := (𝒟.L : ℝ) ^ 2 * (17 * 𝒟.R) ^ 2 * ((𝒟.R : ℝ) ^ 4)⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  have h2 : ∑ x, 𝒟.seewRate m Γ x ≤ 𝒟.seeGrowNum m Γ * B := by
    have h3 : ∑ x, 𝒟.seewRate m Γ x = ∑ α ∈ Γ, ∑ x : TorusSite (m * 𝒟.L),
        (if blockOfFine m 𝒟.L x ∈ 𝒟.supp m α then 𝒟.growth m α else 0) := Finset.sum_comm
    have h4 : (𝒟.seeGrowNum m Γ : ℝ) * B = ∑ α ∈ Γ, if 𝒟.growth m α ≠ 0 then B else 0 := by
      unfold seeGrowNum
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h3, h4]
    refine Finset.sum_le_sum fun α hα => ?_
    by_cases hα0 : 𝒟.growth m α = 0
    · rw [ite_eq_right (not_not.2 hα0), hα0]; simp
    · rw [ite_eq_left hα0]
      have h5 : ∑ x : TorusSite (m * 𝒟.L), (if blockOfFine m 𝒟.L x ∈ 𝒟.supp m α then 𝒟.growth m α else 0) ≤
          (𝒟.L : ℝ) ^ 2 * ∑ Y, if Y ∈ 𝒟.supp m α then 𝒟.growth m α else 0 :=
        hit_sum_fine (F := fun Y => if Y ∈ 𝒟.supp m α then 𝒟.growth m α else 0) fun Y => by
          split_ifs; exacts [hg0 α, le_rfl]
      have h6 : (∑ Y, if Y ∈ 𝒟.supp m α then 𝒟.growth m α else 0) = (𝒟.supp m α).card * 𝒟.growth m α := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 3
        ext Y; simp
      rw [h6] at h5
      have h7 : ((𝒟.supp m α).card : ℝ) ≤ ((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2 * (𝒟.load m α : ℝ) := by
        exact_mod_cast seeh_supp_card 𝒟 m α
      have h8 := hit_growth_load hf (hΓ α hα)
      have h9 := hg0 α
      calc _ ≤ (𝒟.L : ℝ) ^ 2 * ((𝒟.supp m α).card * 𝒟.growth m α) := h5
        _ ≤ (𝒟.L : ℝ) ^ 2 * (((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2 * (𝒟.load m α : ℝ) * 𝒟.growth m α) := by gcongr
        _ = (𝒟.L : ℝ) ^ 2 * ((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2 * (𝒟.growth m α * (𝒟.load m α : ℝ)) := by ring
        _ ≤ (𝒟.L : ℝ) ^ 2 * (17 * 𝒟.R) ^ 2 * ((𝒟.R : ℝ) ^ 4)⁻¹ := by
            refine mul_le_mul ?_ h8 (mul_nonneg h9 (Nat.cast_nonneg _)) (by positivity)
            push_cast; gcongr; linarith
  have h10 : 2 * 𝒟.ell * (4 * (M.dim * B)) ≤ 1 / 2 := by
    have h11 : B = 289 * (𝒟.L : ℝ) ^ 2 / (𝒟.R : ℝ) ^ 2 := by rw [hB]; field_simp; ring
    have h12 : (𝒟.L : ℝ) ^ 2 ≤ 𝒟.ell ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h.L_le 2
    have h13 : (𝒟.ell ^ 2) ^ 2 ≤ (𝒟.R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h.R_lo 2
    rw [h11]
    calc 2 * 𝒟.ell * (4 * (M.dim * (289 * (𝒟.L : ℝ) ^ 2 / (𝒟.R : ℝ) ^ 2)))
        ≤ 2 * 𝒟.ell * (4 * (M.dim * (289 * 𝒟.ell ^ 2 / (𝒟.ell ^ 2) ^ 2))) := by gcongr
      _ = 2312 * M.dim / 𝒟.ell := by field_simp; ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hl]; linarith
  have hn : (0 : ℝ) ≤ 𝒟.seeGrowNum m Γ := Nat.cast_nonneg _
  rw [h1]
  calc 2 * 𝒟.ell * (4 * (M.dim * ∑ x, 𝒟.seewRate m Γ x))
      ≤ 2 * 𝒟.ell * (4 * (M.dim * (𝒟.seeGrowNum m Γ * B))) := by gcongr
    _ = 𝒟.seeGrowNum m Γ * (2 * 𝒟.ell * (4 * (M.dim * B))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h10 hn

/-- The mean of the growth factors at one period. -/
lemma seew_growth (h : SeeReg K 𝒟) (hm : 𝒟.Period m) (hf : 𝒟.HitFacts)
    (hb : 10 ^ 9 * ((M.dim : ℝ) + 1) ≤ 𝒟.ell) {Pt : Finset (Seed m 𝒟.L)} (hc : 𝒟.SeewCov m Pt)
    {Γ : Finset (Atom m 𝒟.L)} (hΓ : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) :
    Integrable (fun Z => Real.exp (4 * 𝒟.seeGrowSum m Γ Z)) (𝒟.law m Pt) ∧
      ∫ Z, Real.exp (4 * 𝒟.seeGrowSum m Γ Z) ∂(𝒟.law m Pt) ≤ 2 ^ 𝒟.seeGrowNum m Γ := by
  have hd0 : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hb9 : (10 : ℝ) ^ 9 ≤ 𝒟.ell := by nlinarith
  have hl : 0 < 𝒟.ell := by linarith
  have hform : ∀ Z : Field M m 𝒟.L, 4 * 𝒟.seeGrowSum m Γ Z =
      ∑ i : TorusSite (m * 𝒟.L) × Fin M.dim, 4 * 𝒟.seewRate m Γ i.1 * Z i ^ 2 := fun Z => by
    rw [seew_growSum_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨h1, h2⟩ := see_gauss_exp (seew_law_psd hl hc) hl (seew_law_le hc)
    (l := fun i : TorusSite (m * 𝒟.L) × Fin M.dim => 4 * 𝒟.seewRate m Γ i.1)
    (fun i => mul_nonneg (by norm_num) (seew_rate_nonneg Γ i.1)) (fun i => by
      have h3 := seew_rate_le h hm hf hb9 hΓ i.1
      calc 4 * 𝒟.seewRate m Γ i.1 ≤ 4 * (1 / (32 * 𝒟.ell)) := by gcongr
        _ = 1 / (8 * 𝒟.ell) := by field_simp; norm_num)
  simp_rw [hform]
  refine ⟨h1, h2.trans ?_⟩
  calc _ ≤ Real.exp (𝒟.seeGrowNum m Γ * (1 / 2)) := Real.exp_le_exp.2 (seew_rate_sum h hf hb hΓ)
    _ = Real.exp (1 / 2) ^ 𝒟.seeGrowNum m Γ := Real.exp_nat_mul _ _
    _ ≤ _ := by
        refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
        have h9 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have h10 := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos (1 / 2)]

end GasData

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ}

include hT in
/-- The facts that the Gaussian means use, in the regime. -/
lemma seew_regime : GasRegime M hM T ch K d0 σ fun 𝒟 => SeeReg K 𝒟 ∧ 𝒟.HitFacts ∧
    10 ^ 9 * ((M.dim : ℝ) + 1) ≤ 𝒟.ell ∧ 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell ∧
    ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ Pt : Finset (Seed m 𝒟.L), 𝒟.SeewCov m Pt := by
  refine ((((see_reg hT).and (hit_facts M hM T ch K d0 σ)).and
    ((see_const (fun _ => 10 ^ 9 * ((M.dim : ℝ) + 1)) fun _ _ _ _ _ _ _ => rfl).and
      (see_const (fun 𝒟 => 𝒟.chart.r₀⁻¹) fun _ _ _ _ _ _ _ => rfl))).and
    (see_winCov_bounds M hM T hT ch K)).mono ?_
  rintro 𝒟 ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
  refine ⟨h1, h2, h3, h4, fun m _ hm Pt => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h5 m hm Pt
  exact ⟨e1, e2, e3⟩

include hT in
/-- **Mean of the growth factors.** The rates at one site have a small sum, since the graphs of the `quad` letters
are joined by steps of length `2 R`. -/
theorem see_growth : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ (Pt : Finset (Seed m 𝒟.L)) (Γ : Finset (Atom m 𝒟.L)), (∀ α ∈ Γ, 𝒟.maj m α ≠ 0) →
      Integrable (fun Z => Real.exp (4 * 𝒟.seeGrowSum m Γ Z)) (𝒟.law m Pt) ∧
        ∫ Z, Real.exp (4 * 𝒟.seeGrowSum m Γ Z) ∂(𝒟.law m Pt) ≤ 2 ^ 𝒟.seeGrowNum m Γ := by
  refine (seew_regime M hM T hT ch K).mono ?_
  rintro 𝒟 ⟨h1, h2, h3, -, h4⟩ m _ hm Pt Γ hΓ
  exact GasData.seew_growth h1 hm h2 h3 (h4 m hm Pt) hΓ

end

end PCMMassGap
