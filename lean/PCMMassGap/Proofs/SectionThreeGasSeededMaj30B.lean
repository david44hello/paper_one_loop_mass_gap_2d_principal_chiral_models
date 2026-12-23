-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGeomFacts30B
public import PCMMassGap.Proofs.SectionThreeGasSeededTests30B
import Mathlib

/-!
# Section 3, families with seeds: envelopes, sizes and covering labels

* `see_maj_nonneg`: envelopes are nonnegative.
* `see_size_prod`: the sizes with the factors `2` of the growth, against the envelopes.
* `see_cov_val`: an old covering label is at most its envelope.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-- Envelopes are nonnegative. -/
lemma see_maj_nonneg {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    (α : Atom m 𝒟.L) : 0 ≤ 𝒟.maj m α := by
  have hH : 0 ≤ 𝒟.H := by rw [h.H_eq]; exact (Real.exp_pos _).le
  have hR : (0 : ℝ) ≤ (𝒟.R : ℝ) ^ 𝒟.D := by positivity
  have htiny : ∀ s, 0 ≤ 𝒟.tiny s := fun s => (Real.exp_pos _).le
  cases α with
  | seed s => exact (Real.exp_pos _).le
  | vac i => exact Real.rpow_nonneg hH _
  | defect E => exact htiny _
  | inTail f J far => exact htiny _
  | outTail E J far => exact htiny _
  | theta x => exact Real.rpow_nonneg hH _
  | oldB x X s => exact mul_nonneg (mul_nonneg hR (by positivity)) (h.norms.errB_nonneg _)
  | oldW x X =>
    exact mul_nonneg hR (tsum_nonneg fun s => mul_nonneg (by positivity) (h.norms.errW_nonneg _ _ _))
  | lin x => exact htiny _
  | quad J =>
    change 0 ≤ if 𝒟.hopConn m J then 𝒟.tiny J.card else 0
    split_ifs
    exacts [htiny _, le_rfl]
  | det J =>
    change 0 ≤ if 𝒟.hopConn m J then 𝒟.tiny J.card else 0
    split_ifs
    exacts [htiny _, le_rfl]
  | edge e => exact (Real.exp_pos _).le
  | noise Y => exact (Real.exp_pos _).le
  | chart x => exact (Real.exp_pos _).le
  | covB x X D s g => exact h.norms.covB_nonneg _
  | covW X D => exact tsum_nonneg fun s => h.norms.covW_nonneg _ _

/-- The seeds of a family are the letters of the form `seed s`. -/
lemma seeh_seed_card {m L : ℕ} [NeZero m] [NeZero L] (Γ : Finset (Atom m L)) :
    (Γ.filter fun α => ∃ s, α = .seed s).card = (patOf Γ).card := by
  have h1 : (Γ.filter fun α => ∃ s, α = .seed s) = (patOf Γ).image Atom.seed := by
    ext α
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hα, s, rfl⟩
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(Finset.mem_filter.1 hs).2, s, rfl⟩
  rw [h1]
  exact Finset.card_image_of_injective _ fun s s' h => Atom.seed.inj h

/-- The sizes of a family with the factors `2` from the Gaussian mean, against the product of the envelopes. A seed keeps
its factor `exp (-2 p)`. -/
lemma see_size_prod {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    (Γ : Finset (Atom m 𝒟.L)) : 2 ^ 𝒟.seeGrowNum m Γ * ∏ α ∈ Γ, 𝒟.seeSize m α ≤
      Real.exp (2 * 𝒟.p * (patOf Γ).card) * ∏ α ∈ Γ, 𝒟.maj m α := by
  have h1 : (2 : ℝ) ^ 𝒟.seeGrowNum m Γ = ∏ α ∈ Γ, if 𝒟.growth m α ≠ 0 then (2 : ℝ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
  have h2 : Real.exp (2 * 𝒟.p * (patOf Γ).card) =
      ∏ α ∈ Γ, if ∃ s, α = .seed s then Real.exp (2 * 𝒟.p) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, seeh_seed_card, ← Real.exp_nat_mul]
    congr 1; ring
  rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hnn := see_maj_nonneg h m
  have hsz : ∀ α, 0 ≤ 𝒟.seeSize m α := fun α => by
    have := hnn α
    unfold GasData.seeSize; split_ifs <;> linarith
  refine Finset.prod_le_prod₀ (fun α _ => mul_nonneg (by split_ifs <;> norm_num) (hsz α)) fun α _ => ?_
  have hα := hnn α
  by_cases hs : ∃ s, α = .seed s
  · obtain ⟨s, rfl⟩ := hs
    have h3 : ¬(Atom.seed s : Atom m 𝒟.L).IsCov := not_false
    have h4 : 𝒟.growth m (.seed s) = 0 := rfl
    have h5 : 𝒟.maj m (.seed s) = Real.exp (-(2 * 𝒟.p)) := rfl
    have h6 : 𝒟.seeSize m (.seed s) = 1 := by
      unfold GasData.seeSize
      rw [ite_eq_right h3, ite_eq_left ⟨s, rfl⟩]
    rw [h6, h5, ite_eq_right (not_not.2 h4), ite_eq_left ⟨s, rfl⟩, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one]
  · rw [ite_eq_right hs, one_mul]
    by_cases hc : α.IsCov
    · have h4 : 𝒟.growth m α = 0 := by cases α <;> first | rfl | exact absurd hc not_false
      have h6 : 𝒟.seeSize m α = 𝒟.maj m α := by unfold GasData.seeSize; rw [ite_eq_left hc]
      rw [h6, ite_eq_right (not_not.2 h4), one_mul]
    · have h6 : 𝒟.seeSize m α = 𝒟.maj m α / 2 := by
        unfold GasData.seeSize; rw [ite_eq_right hc, ite_eq_right hs]
      rw [h6]
      split_ifs <;> linarith

/-- The norms of the winding covering labels of one support and inventory are summable over the load. -/
lemma seeh_covW_summable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ)
    [NeZero m] (hper : LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)) (X : Finset (TorusSite (m * 𝒟.L)))
    (D : Finset (TorusBond (m * 𝒟.L))) : Summable fun s : ℕ => 𝒟.N.covW (m * 𝒟.L) ((X, D), s) := by
  have h0 := fun s : ℕ => h.norms.covW_nonneg (m * 𝒟.L) ((X, D), s)
  rcases X.eq_empty_or_nonempty with hX | ⟨x, hx⟩
  · have h1 : ∀ s : ℕ, 𝒟.N.covW (m * 𝒟.L) ((X, D), s) = 0 := fun s => by
      refine h.norms.covW_zero _ X D s ?_
      by_contra hne
      exact (h.state.cov_reg.wind_shape _ hper X D s hne).2.2.1.ne_empty hX
    simp only [h1]
    exact summable_zero
  · refine summable_of_sum_le (c := covCap 𝒟.P 𝒟.H) h0 fun Λ => ?_
    have h2 := h.norms.covW_sum _ hper x (Λ.image fun s => ((X, D), s))
    rw [Finset.filter_true_of_mem fun l hl => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hl; exact hx] at h2
    rw [Finset.sum_image fun s _ s' _ h => congrArg Prod.snd h] at h2
    refine (Finset.sum_le_sum fun s _ => ?_).trans h2
    refine le_mul_of_one_le_left (h0 s) (Real.one_le_exp (mul_nonneg ?_ (Nat.cast_nonneg s)))
    unfold classExponent; norm_num

/-- An old covering label is at most its envelope, if the fine torus is admitted at the input level. -/
lemma seeh_cov_val {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    (hper : LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)) {α : Atom m 𝒟.L} (hα : α.IsCov) (τ : ℝ)
    (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    |𝒟.atomVal m τ Pt V u tag Z α| ≤ 𝒟.maj m α := by
  have key : ∀ (B : Finset (TorusSite (m * 𝒟.L))) (v c : ℝ), |v| ≤ c →
      |𝒟.attach m Pt (𝒟.ang m Pt V u Z) B * v| ≤ c := by
    intro B v c hv
    obtain ⟨h1, h2⟩ := 𝒟.seeh_attach_unit m Pt (𝒟.ang m Pt V u Z) B
    rw [abs_mul, abs_of_nonneg h1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans hv
  cases α with
  | covB x X D s g =>
    refine key _ _ _ ?_
    have h1 := h.norms.covB_nonneg ((X.1, D.1), (s : ℕ))
    have h2 := h.norms.covB_bound X.1 D.1 s (anchoredCfg (𝒟.spins m Pt V u Z) x)
    change _ ≤ 𝒟.N.covB ((X.1, D.1), (s : ℕ))
    split_ifs
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    · rw [abs_zero]; exact h1
  | covW X D =>
    refine key _ _ _ ?_
    have hsum := seeh_covW_summable h m hper X D
    have hb := fun s : ℕ => h.norms.covW_bound (m * 𝒟.L) hper X D s (𝒟.spins m Pt V u Z)
    have h1 := tsum_of_norm_bounded hsum.hasSum fun s => (Real.norm_eq_abs _).trans_le (hb s)
    rwa [Real.norm_eq_abs] at h1
  | _ => exact absurd hα not_false

/-- An old covering label is at most its envelope. -/
lemma see_cov_val {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    (hm : 𝒟.Period m) {α : Atom m 𝒟.L} (hα : α.IsCov) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    |𝒟.atomVal m τ Pt V u tag Z α| ≤ 𝒟.maj m α :=
  seeh_cov_val h m (GasData.seeh_fine_period h hm) hα τ Pt V u tag Z

end PCMMassGap
