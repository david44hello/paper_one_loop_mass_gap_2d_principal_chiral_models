-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededMean30B
import Mathlib

/-!
# Section 3, families with seeds: the moments of the score

`v1.tex` lines 1115-1130, `[SharpO4, (5.28), Corollary D.2]`. The two polynomial factors are sums of squares of linear forms of the
field, whose variances and whose number are small.

* `seew_form_sum`, `seew_form_var`, `seew_form_card`: the linear forms.
* `see_moment`: the mean of the polynomial and growth factors.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] {Pt : Finset (Seed m 𝒟.L)}

/-! ### 1. The polynomial factors as linear forms -/

/-- The index set of the linear forms: the sites over the complete support and the sites of the score. -/
noncomputable def seewIdx (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Γ : Finset (Atom m 𝒟.L)) :
    Finset ((TorusSite (m * 𝒟.L) × Fin M.dim) ⊕ (TorusSite (m * 𝒟.L) × Fin M.dim)) :=
  ((Finset.univ.filter fun x => blockOfFine m 𝒟.L x ∈ 𝒟.hull m Γ) ×ˢ Finset.univ).disjSum
    (𝒟.seeRd m Γ ×ˢ Finset.univ)

/-- The linear forms: coordinates of the field, and coordinates of the score. -/
noncomputable def seewForm (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) :
    (TorusSite (m * 𝒟.L) × Fin M.dim) ⊕ (TorusSite (m * 𝒟.L) × Fin M.dim) → TorusSite (m * 𝒟.L) × Fin M.dim → ℝ
  | .inl i => Pi.single i 1
  | .inr i => fun j => if j.2 = i.2 then (if j.1 ∈ 𝒟.hole m Pt then 0 else (𝒟.seeCovP m Pt)⁻¹ i.1 j.1) else 0

/-- Both polynomial factors are bounded by the sum of the squares of the forms. -/
lemma seew_form_sum (Γ : Finset (Atom m 𝒟.L)) (Z : Field M m 𝒟.L) :
    𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeExt m (patOf Γ) Z) +
        𝒟.seeScore m (patOf Γ) (𝒟.seeRd m Γ) (𝒟.seeExt m (patOf Γ) Z) ≤
      ∑ j ∈ 𝒟.seewIdx m Γ, (∑ i, 𝒟.seewForm m (patOf Γ) j i * Z i) ^ 2 := by
  unfold seewIdx
  rw [Finset.sum_disjSum, Finset.sum_product, Finset.sum_product]
  refine add_le_add ?_ (le_of_eq ?_)
  · unfold seeFldOn
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => ?_
    have h1 : ∑ i, 𝒟.seewForm m (patOf Γ) (.inl (x, a)) i * Z i = Z (x, a) := by
      change ∑ i, (Pi.single (x, a) (1 : ℝ) : TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) i * Z i = _
      rw [Finset.sum_eq_single (x, a) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]
    rw [h1]
    change (if x ∈ 𝒟.hole m (patOf Γ) then (0 : ℝ) else Z (x, a)) ^ 2 ≤ _
    split_ifs
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    · exact le_rfl
  · unfold seeScore
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    suffices h2 : 𝒟.seePrec m (patOf Γ) (𝒟.seeExt m (patOf Γ) Z) x a =
        ∑ i, 𝒟.seewForm m (patOf Γ) (.inr (x, a)) i * Z i by rw [h2]
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    unfold seePrec
    refine Finset.sum_congr rfl fun y _ => ?_
    change (𝒟.seeCovP m (patOf Γ))⁻¹ x y * (if y ∈ 𝒟.hole m (patOf Γ) then (0 : ℝ) else Z (y, a)) =
      ∑ b, (if b = a then (if y ∈ 𝒟.hole m (patOf Γ) then 0 else (𝒟.seeCovP m (patOf Γ))⁻¹ x y) else 0) * Z (y, b)
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero]

/-- The variances of the forms. -/
lemma seew_form_var (hl : 1 ≤ 𝒟.ell) (hc : 𝒟.SeewCov m Pt)
    (j : (TorusSite (m * 𝒟.L) × Fin M.dim) ⊕ (TorusSite (m * 𝒟.L) × Fin M.dim)) :
    𝒟.seewForm m Pt j ⬝ᵥ (𝒟.seewMat m Pt *ᵥ 𝒟.seewForm m Pt j) ≤ 𝒟.ell ^ 3 := by
  have hl0 : 0 < 𝒟.ell := by linarith
  refine (seew_law_le hc _).trans ?_
  have key : ∑ i, 𝒟.seewForm m Pt j i ^ 2 ≤ 𝒟.ell ^ 2 := by
    cases j with
    | inl i =>
      change ∑ k, (Pi.single i (1 : ℝ) : TorusSite (m * 𝒟.L) × Fin M.dim → ℝ) k ^ 2 ≤ _
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; ring)
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_pow]
      exact one_le_pow₀ hl
    | inr i =>
      refine le_trans ?_ (seew_covP_row hl hc i.1)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun y _ => ?_
      change ∑ b, (if b = i.2 then (if y ∈ 𝒟.hole m Pt then 0 else (𝒟.seeCovP m Pt)⁻¹ i.1 y) else 0) ^ 2 ≤ _
      rw [Finset.sum_eq_single i.2 (fun b _ hb => by rw [ite_eq_right hb]; ring)
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      split_ifs
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      · exact le_rfl
  calc _ ≤ 𝒟.ell * 𝒟.ell ^ 2 := by gcongr
    _ = _ := by ring

/-- The number of the forms. -/
lemma seew_form_card (h : SeeReg K 𝒟) (hm : 𝒟.Period m) (hb : 10 ^ 9 * ((M.dim : ℝ) + 1) ≤ 𝒟.ell)
    (Γ : Finset (Atom m 𝒟.L)) : 1 + ((𝒟.seewIdx m Γ).card : ℝ) ≤ 𝒟.ell ^ 13 * (1 + 𝒟.loadOf m Γ) := by
  have hd0 : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hl : 1 ≤ 𝒟.ell := by nlinarith
  have hf := seeh_num h
  set s : ℝ := 1 + (𝒟.loadOf m Γ : ℝ) with hs
  have hs1 : 1 ≤ s := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  have h1 : ((Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x ∈ 𝒟.hull m Γ).card : ℝ) ≤
      (𝒟.R : ℝ) ^ 6 * s := by
    have hsub : (Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x ∈ 𝒟.hull m Γ) ⊆
        (𝒟.hull m Γ).biUnion fun Y => Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x = Y :=
      fun x hx => Finset.mem_biUnion.2 ⟨blockOfFine m 𝒟.L x, (Finset.mem_filter.1 hx).2,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have h2 : (Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x ∈ 𝒟.hull m Γ).card ≤
        (16 * 𝒟.R' + 1) ^ 2 * 𝒟.loadOf m Γ * 𝒟.L ^ 2 :=
      ((Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun Y _ => hit_block_card Y)).trans
        (Nat.mul_le_mul_right _ (see_hull_card 𝒟 m Γ))
    have hL : 𝒟.L ^ 2 ≤ 𝒟.R := by
      have h3 : (𝒟.L : ℝ) ^ 2 ≤ 𝒟.R := (pow_le_pow_left₀ (Nat.cast_nonneg _) h.L_le 2).trans h.R_lo
      exact_mod_cast h3
    have hR : 10 ^ 6 ≤ 𝒟.R := hf.R'_ge.trans hf.R'_le
    have h4 : (16 * 𝒟.R' + 1) ^ 2 ≤ 𝒟.R ^ 5 := by
      have h5 : 16 * 𝒟.R' + 1 ≤ 𝒟.R ^ 2 := by have := hf.R'_le; nlinarith
      calc (16 * 𝒟.R' + 1) ^ 2 ≤ (𝒟.R ^ 2) ^ 2 := Nat.pow_le_pow_left h5 2
        _ = 𝒟.R ^ 4 := by ring
        _ ≤ 𝒟.R ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h6 : (Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x ∈ 𝒟.hull m Γ).card ≤
        𝒟.R ^ 6 * (1 + 𝒟.loadOf m Γ) := by
      calc _ ≤ (16 * 𝒟.R' + 1) ^ 2 * 𝒟.loadOf m Γ * 𝒟.L ^ 2 := h2
        _ ≤ 𝒟.R ^ 5 * (1 + 𝒟.loadOf m Γ) * 𝒟.R :=
            Nat.mul_le_mul (Nat.mul_le_mul h4 (Nat.le_add_left _ _)) hL
        _ = _ := by ring
    rw [hs]; exact_mod_cast h6
  have h7 : ((𝒟.seeRd m Γ).card : ℝ) ≤ (𝒟.R : ℝ) ^ 6 * s := see_rd_card 𝒟 m h hm Γ
  have h8 : ((𝒟.seewIdx m Γ).card : ℝ) ≤ 2 * M.dim * ((𝒟.R : ℝ) ^ 6 * s) := by
    unfold seewIdx
    rw [Finset.card_disjSum, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    nlinarith
  have h9 : (𝒟.R : ℝ) ^ 6 ≤ 64 * 𝒟.ell ^ 12 := by
    calc (𝒟.R : ℝ) ^ 6 ≤ (2 * 𝒟.ell ^ 2) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) h.R_hi 6
      _ = _ := by ring
  have h10 : 1 ≤ 𝒟.ell ^ 12 * s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) hs1
  calc 1 + ((𝒟.seewIdx m Γ).card : ℝ) ≤ 𝒟.ell ^ 12 * s + 2 * M.dim * (64 * 𝒟.ell ^ 12 * s) := by
        refine add_le_add h10 (h8.trans ?_); gcongr
    _ = (1 + 128 * M.dim) * (𝒟.ell ^ 12 * s) := by ring
    _ ≤ 𝒟.ell * (𝒟.ell ^ 12 * s) := by gcongr; linarith
    _ = _ := by ring

/-! ### 2. The mean -/

/-- The growth exponent does not increase if the frozen sites are set to zero. -/
lemma seew_growSum_ext (Γ : Finset (Atom m 𝒟.L)) (Z : Field M m 𝒟.L) :
    𝒟.seeGrowSum m Γ (𝒟.seeExt m Pt Z) ≤ 𝒟.seeGrowSum m Γ Z := by
  unfold seeGrowSum fieldSq
  refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => ?_) (hit_growth_nonneg α)
  change (if x ∈ 𝒟.hole m Pt then (0 : ℝ) else Z (x, a)) ^ 2 ≤ _
  split_ifs
  · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  · exact le_rfl

/-- All constants and powers of `ell` are below a power of `exp p`. -/
lemma seew_const_exp (h : SeeReg K 𝒟) {s : ℝ} (hs : 1 ≤ s) :
    2 ^ (32 + 1) * (((32 : ℕ).factorial : ℝ) * (8 * 𝒟.ell ^ 3) ^ 32) * (𝒟.ell ^ 13 * s) ^ 32 ≤ (Real.exp 𝒟.p * s) ^ 32 := by
  have hl : 10 ^ 6 ≤ 𝒟.ell := h.ell_big
  have hl1 : 1 ≤ 𝒟.ell := by linarith
  have h1 : (2 : ℝ) ^ (32 + 1) * ((32 : ℕ).factorial : ℝ) * 8 ^ 32 ≤ 𝒟.ell ^ 13 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hl 13)
    norm_num [Nat.factorial]
  have h2 : 𝒟.ell ^ 100 ≤ Real.exp 𝒟.p := h.p_lo.trans (by linarith [Real.add_one_le_exp 𝒟.p])
  calc _ = (2 ^ (32 + 1) * ((32 : ℕ).factorial : ℝ) * 8 ^ 32) * 𝒟.ell ^ 512 * s ^ 32 := by ring
    _ ≤ 𝒟.ell ^ 13 * 𝒟.ell ^ 512 * s ^ 32 := by gcongr
    _ = 𝒟.ell ^ 525 * s ^ 32 := by ring
    _ ≤ 𝒟.ell ^ 3200 * s ^ 32 := by gcongr; norm_num
    _ = (𝒟.ell ^ 100) ^ 32 * s ^ 32 := by rw [← pow_mul]
    _ ≤ Real.exp 𝒟.p ^ 32 * s ^ 32 := by gcongr
    _ = _ := (mul_pow _ _ _).symm

/-- The square of the factor against the two integrands. -/
lemma seew_tail_sq (Γ : Finset (Atom m 𝒟.L)) (Z : Field M m 𝒟.L) :
    𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) Z) ^ 2 ≤
      (1 + ∑ j ∈ 𝒟.seewIdx m Γ, (∑ i, 𝒟.seewForm m (patOf Γ) j i * Z i) ^ 2) ^ 32 *
        Real.exp (4 * 𝒟.seeGrowSum m Γ Z) := by
  have hFS := seew_form_sum Γ Z
  have hg := seew_growSum_ext (Pt := patOf Γ) Γ Z
  have hF0 : 0 ≤ 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeExt m (patOf Γ) Z) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS0 : 0 ≤ 𝒟.seeScore m (patOf Γ) (𝒟.seeRd m Γ) (𝒟.seeExt m (patOf Γ) Z) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold seeTail
  generalize 𝒟.seeFldOn m (𝒟.hull m Γ) (𝒟.seeExt m (patOf Γ) Z) = F at *
  generalize 𝒟.seeScore m (patOf Γ) (𝒟.seeRd m Γ) (𝒟.seeExt m (patOf Γ) Z) = S at *
  generalize ∑ j ∈ 𝒟.seewIdx m Γ, (∑ i, 𝒟.seewForm m (patOf Γ) j i * Z i) ^ 2 = U at *
  generalize 𝒟.seeGrowSum m Γ (𝒟.seeExt m (patOf Γ) Z) = g' at *
  generalize 𝒟.seeGrowSum m Γ Z = g at *
  have h1 : Real.exp (2 * g') ≤ Real.exp (2 * g) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (4 * g) = Real.exp (2 * g) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2]
  calc ((1 + F) ^ 8 * (1 + S) ^ 8 * Real.exp (2 * g')) ^ 2
      ≤ ((1 + U) ^ 8 * (1 + U) ^ 8 * Real.exp (2 * g)) ^ 2 := by gcongr <;> linarith
    _ = _ := by ring

/-- The mean of the polynomial and growth factors at one period. -/
lemma seew_moment (h : SeeReg K 𝒟) (hm : 𝒟.Period m) (hf : 𝒟.HitFacts)
    (hb : 10 ^ 9 * ((M.dim : ℝ) + 1) ≤ 𝒟.ell) {Γ : Finset (Atom m 𝒟.L)} (hc : 𝒟.SeewCov m (patOf Γ))
    (hΓ : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) :
    Integrable (fun Z => 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) Z)) (𝒟.law m (patOf Γ)) ∧
      ∫ Z, 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) Z) ∂(𝒟.law m (patOf Γ)) ≤
        (Real.exp 𝒟.p * (1 + 𝒟.loadOf m Γ)) ^ 32 * 2 ^ 𝒟.seeGrowNum m Γ := by
  have hd0 : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hl : 1 ≤ 𝒟.ell := by nlinarith
  have hl0 : 0 < 𝒟.ell := by linarith
  have hs1 : 1 ≤ 1 + (𝒟.loadOf m Γ : ℝ) := by have := Nat.cast_nonneg (α := ℝ) (𝒟.loadOf m Γ); linarith
  have hp0 : 0 ≤ 𝒟.p := le_trans (by positivity) h.p_lo
  have hB1 : 1 ≤ (Real.exp 𝒟.p * (1 + 𝒟.loadOf m Γ)) ^ 32 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hp0) hs1)
  obtain ⟨hE1, hE2⟩ := seew_growth h hm hf hb hc hΓ
  obtain ⟨h1, h2⟩ := seew_poly_mean (seew_law_psd hl0 hc) (𝒟.seewIdx m Γ) (𝒟.seewForm m (patOf Γ))
    (v := 𝒟.ell ^ 3) (one_le_pow₀ hl) (fun j _ => seew_form_var hl hc j) (n := 31) (k := 32) rfl
  have h3 := seew_form_card h hm hb Γ
  have h4 : (0 : ℝ) ≤ (𝒟.seewIdx m Γ).card := Nat.cast_nonneg _
  have h5 := h2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h3 32) (by positivity)).trans
    (seew_const_exp h hs1))
  have hmeas : Measurable fun Z => 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) Z) := by
    refine (see_tail_meas m Γ).1.comp ?_
    unfold seeExt
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun xa => ?_)
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply xa).comp (WithLp.measurable_ofLp 2 _)
  exact seew_two_means hB1 (one_le_pow₀ (by norm_num)) h1 h5 hE1 hE2
    (fun Z => pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => sq_nonneg _)) _)
    (fun Z => (Real.exp_pos _).le) hmeas (fun Z => zero_le_one.trans ((see_tail_meas m Γ).2 _)) (seew_tail_sq Γ)

end GasData

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ}

include hT in
/-- **Moments.** The mean of the polynomial and growth factors is at most a power of `exp p` and of the load, times the
factors `2` for the letters with a growth factor. -/
theorem see_moment : ∃ k : ℕ, GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Γ : Finset (Atom m 𝒟.L), (∀ α ∈ Γ, 𝒟.maj m α ≠ 0) →
      Integrable (fun Z => 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) Z)) (𝒟.law m (patOf Γ)) ∧
        ∫ Z, 𝒟.seeTail m Γ (𝒟.seeExt m (patOf Γ) Z) ∂(𝒟.law m (patOf Γ)) ≤
          (Real.exp 𝒟.p * (1 + 𝒟.loadOf m Γ)) ^ k * 2 ^ 𝒟.seeGrowNum m Γ := by
  refine ⟨32, (seew_regime M hM T hT ch K).mono ?_⟩
  rintro 𝒟 ⟨h1, h2, h3, -, h4⟩ m _ hm Γ hΓ
  exact GasData.seew_moment h1 hm h2 h3 (h4 m hm (patOf Γ)) hΓ

end

end PCMMassGap
