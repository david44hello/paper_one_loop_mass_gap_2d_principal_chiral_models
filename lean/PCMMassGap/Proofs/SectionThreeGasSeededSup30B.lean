-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededCore30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGauss30B
public import PCMMassGap.Proofs.SectionThreeGasSeededCovar30B
public import PCMMassGap.Proofs.SectionThreeGasSeededMaj30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGaps30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGrowth30B
import Mathlib

/-!
# Section 3, families with seeds: the sup bound

`v1.tex` lines 1115-1130, `[SharpO4, (5.26), Lemma D.1]` without derivatives. The core pays `exp (-c p²)` for each seed, the
letters their envelopes, and the factors `1/2` pay for the Gaussian mean of the growth factors.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hM hT hd0 hd0_lt hσ in
/-- **The integrand of a family, pointwise.** The core pays the seeds, the letters are at most their sizes times their
growth factors. -/
theorem see_point_sup : ∃ c : ℝ, 0 < c ∧ GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → ∀ τ : ℝ, τ = 𝒟.t' ∨ τ = 4 * 𝒟.t' →
      ∀ V : TorusConfig M m, (∀ e ∈ outInv Γ, τ < torusBondChord M m V e) →
        (∀ e, bondEnd1 e ∈ 𝒟.hull m Γ → bondEnd2 e ∈ 𝒟.hull m Γ → e ∉ outInv Γ → torusBondChord M m V e ≤ τ) →
        ∀ (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L),
          |𝒟.coreVal m τ (patOf Γ) (covBonds Γ) V ω.1 tag ω.2 *
              ∏ α ∈ Γ, 𝒟.atomVal m τ (patOf Γ) V ω.1 tag ω.2 α| ≤
            Real.exp (-(c * 𝒟.p ^ 2 * (patOf Γ).card)) * (∏ α ∈ Γ, 𝒟.seeSize m α) *
              Real.exp (4 * 𝒟.seeGrowSum m Γ ω.2) := by
  obtain ⟨c, hc, h1⟩ := see_core_sup M hM T hT ch K hd0 hd0_lt hσ
  refine ⟨c, hc, ((h1.and (letter_envelope M hM T hT ch K hd0 hd0_lt hσ)).and (see_reg hT)).mono ?_⟩
  rintro 𝒟 ⟨⟨hcore, hlet⟩, hreg⟩ m _ hm Γ hAdm τ hτ V hV1 hV2 tag ω
  obtain ⟨hout, hsup⟩ := see_outOk hreg m hm hV1 hV2
  have hmaj : ∀ α ∈ Γ, 0 ≤ 𝒟.maj m α := fun α _ => see_maj_nonneg hreg m α
  have hatom : ∀ α ∈ Γ, |𝒟.atomVal m τ (patOf Γ) V ω.1 tag ω.2 α| ≤
      𝒟.seeSize m α * Real.exp (𝒟.growth m α * 𝒟.fieldSq m α ω.2) := by
    intro α hα
    unfold GasData.seeSize
    split_ifs with h2 h3
    · have h4 : 𝒟.growth m α = 0 := by cases α <;> first | rfl | exact absurd h2 not_false
      rw [h4, zero_mul, Real.exp_zero, mul_one]
      exact see_cov_val hreg m hm h2 τ (patOf Γ) V ω.1 tag ω.2
    · obtain ⟨s, rfl⟩ := h3
      have h4 : 𝒟.atomVal m τ (patOf Γ) V ω.1 tag ω.2 (.seed s) = 1 := rfl
      have h5 : 𝒟.growth m (.seed s) = 0 := rfl
      rw [h4, h5]; simp
    · exact (hlet m hm α h2 (fun s hs => h3 ⟨s, hs⟩)).1 τ hτ (patOf Γ) (hAdm.1 α hα) V (hsup α hα) ω.1 tag ω.2
  have hsz : ∀ α ∈ Γ, 0 ≤ 𝒟.seeSize m α := fun α hα => by
    unfold GasData.seeSize; have := hmaj α hα; split_ifs <;> linarith
  have hgrow0 : 0 ≤ 𝒟.seeGrowSum m Γ ω.2 := Finset.sum_nonneg fun α _ => by
    refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    cases α <;> simp only [GasData.growth, le_refl] <;>
      first | exact (Real.exp_pos _).le | positivity
  rw [abs_mul, Finset.abs_prod]
  have h2 : ∏ α ∈ Γ, |𝒟.atomVal m τ (patOf Γ) V ω.1 tag ω.2 α| ≤
      (∏ α ∈ Γ, 𝒟.seeSize m α) * Real.exp (𝒟.seeGrowSum m Γ ω.2) := by
    unfold GasData.seeGrowSum
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact prod_le_prod_nonneg _ (fun α _ => abs_nonneg _) fun α hα => hatom α hα
  calc _ ≤ Real.exp (-(c * 𝒟.p ^ 2 * (patOf Γ).card)) *
        ((∏ α ∈ Γ, 𝒟.seeSize m α) * Real.exp (𝒟.seeGrowSum m Γ ω.2)) :=
        mul_le_mul (hcore m hm τ hτ (patOf Γ) (covBonds Γ) V hout ω.1 tag ω.2) h2
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-(c * 𝒟.p ^ 2 * (patOf Γ).card)) * (∏ α ∈ Γ, 𝒟.seeSize m α) *
        Real.exp (𝒟.seeGrowSum m Γ ω.2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg hsz))

/-- Sizes are nonnegative, and zero only for letters with envelope zero. -/
lemma see_size_nonneg {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    (α : Atom m 𝒟.L) : 0 ≤ 𝒟.seeSize m α := by
  have := see_maj_nonneg h m α
  unfold GasData.seeSize; split_ifs <;> linarith

/-- The size of a letter with envelope zero is zero. -/
lemma see_size_zero {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m] {α : Atom m 𝒟.L}
    (h0 : 𝒟.maj m α = 0) : 𝒟.seeSize m α = 0 := by
  have hns : ¬∃ s, α = .seed s := by
    rintro ⟨s, rfl⟩
    exact (Real.exp_pos _).ne' h0
  unfold GasData.seeSize
  rw [h0]; simp [hns]

include hM hT hd0 hd0_lt hσ in
/-- **The sup bound**, without the factor for the polynomial losses. -/
theorem see_sup_bound : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → patOf Γ ≠ ∅ → ∀ τ : ℝ, τ = 𝒟.t' ∨ τ = 4 * 𝒟.t' →
      ∀ V : TorusConfig M m, (∀ e ∈ outInv Γ, τ < torusBondChord M m V e) →
        (∀ e, bondEnd1 e ∈ 𝒟.hull m Γ → bondEnd2 e ∈ 𝒟.hull m Γ → e ∉ outInv Γ → torusBondChord M m V e ≤ τ) →
        |𝒟.phi m τ Γ V| ≤ ∏ α ∈ Γ, 𝒟.maj m α := by
  obtain ⟨c, hc, h1⟩ := see_point_sup M hM T hT ch K hd0 hd0_lt hσ
  refine ((h1.and (see_growth M hM T hT ch K)).and
    ((see_reg hT).and (see_const (fun _ => 2 / c) fun _ _ _ _ _ _ _ => rfl))).mono ?_
  rintro 𝒟 ⟨⟨hpt, hgr⟩, hreg, hcst⟩ m _ hm Γ hAdm hPt τ hτ V hV1 hV2
  have hprod0 : 0 ≤ ∏ α ∈ Γ, 𝒟.maj m α := Finset.prod_nonneg fun α _ => see_maj_nonneg hreg m α
  -- a family with a letter of envelope zero vanishes
  by_cases hlive : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0
  swap
  · push Not at hlive
    obtain ⟨α, hα, h0⟩ := hlive
    have hphi : 𝒟.phi m τ Γ V = 0 := by
      unfold GasData.phi
      rw [ite_eq_left hAdm]
      refine Finset.sum_eq_zero fun tag _ => ?_
      have h4 : ∀ ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L,
          𝒟.coreVal m τ (patOf Γ) (covBonds Γ) V ω.1 tag ω.2 *
            ∏ α ∈ Γ, 𝒟.atomVal m τ (patOf Γ) V ω.1 tag ω.2 α = 0 := fun ω => by
        have h5 := hpt m hm Γ hAdm τ hτ V hV1 hV2 tag ω
        rw [Finset.prod_eq_zero hα (see_size_zero m h0), mul_zero, zero_mul] at h5
        exact abs_eq_zero.mp (le_antisymm h5 (abs_nonneg _))
      simp_rw [h4]; simp
    rw [hphi, abs_zero]; exact hprod0
  obtain ⟨hint, hval⟩ := hgr m hm (patOf Γ) Γ hlive
  have hprob : IsProbabilityMeasure (𝒟.law m (patOf Γ)) := by unfold GasData.law; infer_instance
  set n : ℝ := ((patOf Γ).card : ℝ) with hn
  set A : ℝ := Real.exp (-(c * 𝒟.p ^ 2 * n)) * ∏ α ∈ Γ, 𝒟.seeSize m α with hA
  have hA0 : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun α _ => see_size_nonneg hreg m α)
  have hI : Integrable (fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L =>
      A * Real.exp (4 * 𝒟.seeGrowSum m Γ ω.2)) ((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m (patOf Γ))) :=
    (hint.comp_snd (M.productHaar (TorusSite (m * 𝒟.L)))).const_mul A
  have hone : ∀ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L,
      |∫ ω, 𝒟.coreVal m τ (patOf Γ) (covBonds Γ) V ω.1 tag ω.2 * ∏ α ∈ Γ, 𝒟.atomVal m τ (patOf Γ) V ω.1 tag ω.2 α
        ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m (patOf Γ)))| ≤ A * 2 ^ 𝒟.seeGrowNum m Γ := by
    intro tag
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hI (Filter.Eventually.of_forall
      (hpt m hm Γ hAdm τ hτ V hV1 hV2 tag))).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hA0
    rw [integral_fun_snd (f := fun Z => Real.exp (4 * 𝒟.seeGrowSum m Γ Z))]
    simpa using hval
  have hphi : |𝒟.phi m τ Γ V| ≤ A * 2 ^ 𝒟.seeGrowNum m Γ := by
    unfold GasData.phi
    rw [ite_eq_left hAdm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, (∏ Y, 𝒟.spec.b_wt (tag Y)) * (A * 2 ^ 𝒟.seeGrowNum m Γ) := by
          refine Finset.sum_le_sum fun tag _ => ?_
          rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun Y _ => 𝒟.spec.hb_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hone tag) (Finset.prod_nonneg fun Y _ => 𝒟.spec.hb_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, GasData.sum_tag_weights, one_mul]
  -- the reserve pays the seeds
  refine hphi.trans ?_
  have hell : 100 ≤ 𝒟.ell := hreg.ell_ge
  have hp1 : 𝒟.ell ≤ 𝒟.p := (le_self_pow₀ (by linarith) (by norm_num)).trans hreg.p_lo
  have hcp : 2 ≤ c * 𝒟.p := by
    have := (div_le_iff₀ hc).mp (hcst.trans hp1); linarith
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  calc A * 2 ^ 𝒟.seeGrowNum m Γ
      = Real.exp (-(c * 𝒟.p ^ 2 * n)) * (2 ^ 𝒟.seeGrowNum m Γ * ∏ α ∈ Γ, 𝒟.seeSize m α) := by rw [hA]; ring
    _ ≤ Real.exp (-(c * 𝒟.p ^ 2 * n)) * (Real.exp (2 * 𝒟.p * n) * ∏ α ∈ Γ, 𝒟.maj m α) :=
        mul_le_mul_of_nonneg_left (see_size_prod hreg m Γ) (Real.exp_pos _).le
    _ = Real.exp (-((c * 𝒟.p ^ 2 - 2 * 𝒟.p) * n)) * ∏ α ∈ Γ, 𝒟.maj m α := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * ∏ α ∈ Γ, 𝒟.maj m α := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr ?_) hprod0
        have : 0 ≤ (c * 𝒟.p ^ 2 - 2 * 𝒟.p) * n := mul_nonneg (by nlinarith) hn0
        linarith
    _ = _ := one_mul _

end

end PCMMassGap
