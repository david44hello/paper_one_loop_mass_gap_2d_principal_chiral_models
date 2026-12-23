-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactProb30B
public import PCMMassGap.Proofs.SectionThreeGasExactPos30B
public import PCMMassGap.Proofs.SectionThreeVacuumLaw30B
import Mathlib

/-!
# Section 3, the gas of one step: integrals over the frozen spins, the tags and the Gaussian field

* `exa_int_tr`: integrals of functions that read finitely many sites agree, if the covariances do.
* `exa_int_mul`: integrals of functions that read separated sites factor.
* `exa_tag_tr`, `exa_tag_mul`: the same for the sum over the tags.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory Classical

section Law

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Covariance of the field with its colors. -/
noncomputable def exa_colCov (Pt : Finset (Seed m 𝒟.L)) :
    Matrix (TorusSite (m * 𝒟.L) × Fin M.dim) (TorusSite (m * 𝒟.L) × Fin M.dim) ℝ :=
  Matrix.of fun a a' => if a.2 = a'.2 then 𝒟.winCov m Pt a.1 a'.1 else 0

lemma exa_law_eq (Pt : Finset (Seed m 𝒟.L)) : 𝒟.law m Pt = multivariateGaussian 0 (exa_colCov 𝒟 m Pt) := rfl

lemma exa_colCov_psd {Pt : Finset (Seed m 𝒟.L)} (h : (𝒟.winCov m Pt).PosSemidef) :
    (exa_colCov 𝒟 m Pt).PosSemidef := by
  have h1 := h.kronecker (Matrix.PosSemidef.one (n := Fin M.dim) (R := ℝ))
  convert h1 using 1
  ext a a'
  simp only [exa_colCov, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

instance exa_law_prob (Pt : Finset (Seed m 𝒟.L)) : IsProbabilityMeasure (𝒟.law m Pt) := by
  unfold GasData.law; infer_instance

/-- The law of the frozen spins and of the Gaussian field. -/
noncomputable def exa_nu (Pt : Finset (Seed m 𝒟.L)) :
    Measure (TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) :=
  (M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)

variable {𝒟 m} {κ : Type} [Fintype κ]

/-- Restriction to the sites `f k`. -/
def exa_res (f : κ → TorusSite (m * 𝒟.L)) (ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) :
    (κ → M.G) × (EuclideanSpace ℝ (κ × Fin M.dim)) :=
  (fun k => ω.1 (f k), WithLp.toLp 2 fun p => ω.2 (f p.1, p.2))

/-- Extension by constants. -/
noncomputable def exa_ext (f : κ → TorusSite (m * 𝒟.L)) (w : (κ → M.G) × (EuclideanSpace ℝ (κ × Fin M.dim))) :
    TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L :=
  (fun x => if h : ∃ k, f k = x then w.1 h.choose else 1,
    WithLp.toLp 2 fun p => if h : ∃ k, f k = p.1 then w.2 (h.choose, p.2) else 0)

lemma exa_res_meas (f : κ → TorusSite (m * 𝒟.L)) : Measurable (exa_res (M := M) f) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun k => (measurable_pi_apply (f k)).comp measurable_fst) ?_
  have h : Measurable fun Z : GasData.Field M m 𝒟.L =>
      (WithLp.toLp 2 fun p : κ × Fin M.dim => Z (f p.1, p.2) : EuclideanSpace ℝ (κ × Fin M.dim)) := by fun_prop
  exact h.comp measurable_snd

lemma exa_ext_meas (f : κ → TorusSite (m * 𝒟.L)) : Measurable (exa_ext (M := M) f) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) ?_
  · by_cases h : ∃ k, f k = x
    · simp only [h, dite_true]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [h, dite_false]; exact measurable_const
  · refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun p => ?_)
    by_cases h : ∃ k, f k = p.1
    · simp only [h, dite_true]
      have h2 : Measurable fun Z : EuclideanSpace ℝ (κ × Fin M.dim) => Z (h.choose, p.2) := by fun_prop
      exact h2.comp measurable_snd
    · simp only [h, dite_false]; exact measurable_const

lemma exa_ext_fst {f : κ → TorusSite (m * 𝒟.L)} (hf : Function.Injective f) (w) (k : κ) :
    (exa_ext (M := M) f w).1 (f k) = w.1 k := by
  have h : ∃ l, f l = f k := ⟨k, rfl⟩
  simp only [exa_ext, h, dite_true]
  rw [hf h.choose_spec]

lemma exa_ext_snd {f : κ → TorusSite (m * 𝒟.L)} (hf : Function.Injective f) (w) (k : κ) (a : Fin M.dim) :
    (exa_ext (M := M) f w).2 (f k, a) = w.2 (k, a) := by
  have h : ∃ l, f l = f k := ⟨k, rfl⟩
  simp only [exa_ext, h, dite_true]
  rw [hf h.choose_spec]

/-- Law of the restriction. -/
lemma exa_res_law {f : κ → TorusSite (m * 𝒟.L)} (hf : Function.Injective f) {Pt : Finset (Seed m 𝒟.L)}
    (h : (𝒟.winCov m Pt).PosSemidef) :
    (exa_nu 𝒟 m Pt).map (exa_res f) = (Measure.pi fun _ : κ => M.haarProb).prod
      (multivariateGaussian 0 (Matrix.of fun p p' : κ × Fin M.dim =>
        if p.2 = p'.2 then 𝒟.winCov m Pt (f p.1) (f p'.1) else 0)) := by
  have h1 := exa_pi_marginal M.haarProb hf
  have h2 := exa_gauss_marginal (exa_colCov_psd 𝒟 m h) (fun p : κ × Fin M.dim => (f p.1, p.2))
  have hm1 : Measurable fun (x : TorusSite (m * 𝒟.L) → M.G) k => x (f k) := by fun_prop
  have hm2 : Measurable fun Z : GasData.Field M m 𝒟.L =>
      (WithLp.toLp 2 fun p : κ × Fin M.dim => Z (f p.1, p.2) : EuclideanSpace ℝ (κ × Fin M.dim)) := by fun_prop
  have h3 := Measure.map_prod_map (M.productHaar (TorusSite (m * 𝒟.L))) (𝒟.law m Pt) hm1 hm2
  unfold exa_nu
  refine Eq.trans ?_ (h3.symm.trans ?_)
  · rfl
  · exact congrArg₂ Measure.prod h1 h2

/-- **Integrals that read marginals only.** -/
theorem exa_int_tr {m' : ℕ} [NeZero m'] {f : κ → TorusSite (m * 𝒟.L)} {f' : κ → TorusSite (m' * 𝒟.L)}
    (hf : Function.Injective f) (hf' : Function.Injective f') {Pt : Finset (Seed m 𝒟.L)} {Pt' : Finset (Seed m' 𝒟.L)}
    (h : (𝒟.winCov m Pt).PosSemidef) (h' : (𝒟.winCov m' Pt').PosSemidef)
    (hcov : ∀ k l, 𝒟.winCov m' Pt' (f' k) (f' l) = 𝒟.winCov m Pt (f k) (f l))
    {G : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L → ℝ}
    {G' : TorusConfig M (m' * 𝒟.L) × GasData.Field M m' 𝒟.L → ℝ} (hG : Measurable G)
    (hGG : ∀ ω ω', (∀ k, ω'.1 (f' k) = ω.1 (f k)) → (∀ k a, ω'.2 (f' k, a) = ω.2 (f k, a)) → G' ω' = G ω) :
    ∫ ω, G' ω ∂(exa_nu 𝒟 m' Pt') = ∫ ω, G ω ∂(exa_nu 𝒟 m Pt) := by
  symm
  refine exa_integral_law (exa_res_meas f) (exa_res_meas f') ?_ hG (exa_ext_meas f) (fun ω => ?_) (fun ω' => ?_)
  · rw [exa_res_law hf h, exa_res_law hf' h']
    simp only [hcov]
  · have h1 := hGG ω (exa_ext f' (exa_res f ω)) (fun k => exa_ext_fst hf' _ k) (fun k a => exa_ext_snd hf' _ k a)
    have h2 := hGG (exa_ext f (exa_res f ω)) (exa_ext f' (exa_res f ω))
      (fun k => (exa_ext_fst hf' _ k).trans (exa_ext_fst hf _ k).symm)
      (fun k a => (exa_ext_snd hf' _ k a).trans (exa_ext_snd hf _ k a).symm)
    exact h2.symm.trans h1
  · refine (hGG _ _ (fun k => ?_) (fun k a => ?_)).symm
    · rw [exa_ext_fst hf]; rfl
    · rw [exa_ext_snd hf]; rfl

/-- **Integrals over separated sites factor.** -/
theorem exa_int_mul {κ' : Type} [Fintype κ'] {f : κ → TorusSite (m * 𝒟.L)} {g : κ' → TorusSite (m * 𝒟.L)}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ k l, f k ≠ g l) {Pt : Finset (Seed m 𝒟.L)}
    (h : (𝒟.winCov m Pt).PosSemidef) (h0 : ∀ k l, 𝒟.winCov m Pt (f k) (g l) = 0)
    {G₁ G₂ : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L → ℝ} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂)
    (h₁ : ∀ ω ω', (∀ k, ω'.1 (f k) = ω.1 (f k)) → (∀ k a, ω'.2 (f k, a) = ω.2 (f k, a)) → G₁ ω' = G₁ ω)
    (h₂ : ∀ ω ω', (∀ k, ω'.1 (g k) = ω.1 (g k)) → (∀ k a, ω'.2 (g k, a) = ω.2 (g k, a)) → G₂ ω' = G₂ ω) :
    ∫ ω, G₁ ω * G₂ ω ∂(exa_nu 𝒟 m Pt) =
      (∫ ω, G₁ ω ∂(exa_nu 𝒟 m Pt)) * ∫ ω, G₂ ω ∂(exa_nu 𝒟 m Pt) := by
  have hψ : Measurable fun z : κ × Fin M.dim → ℝ => (WithLp.toLp 2 z : EuclideanSpace ℝ (κ × Fin M.dim)) :=
    WithLp.measurable_toLp 2 _
  have hψ' : Measurable fun z : κ' × Fin M.dim → ℝ => (WithLp.toLp 2 z : EuclideanSpace ℝ (κ' × Fin M.dim)) :=
    WithLp.measurable_toLp 2 _
  have hind1 := exa_pi_indep M.haarProb hfg
  have hind2 : IndepFun (fun (Z : GasData.Field M m 𝒟.L) (p : κ × Fin M.dim) => Z (f p.1, p.2))
      (fun Z (p : κ' × Fin M.dim) => Z (g p.1, p.2)) (𝒟.law m Pt) :=
    exa_gauss_indep (exa_colCov_psd 𝒟 m h) (f := fun p : κ × Fin M.dim => (f p.1, p.2))
      (g := fun p : κ' × Fin M.dim => (g p.1, p.2)) fun p p' => by simp [exa_colCov, h0]
  have hind := exa_prod_indep (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hind1 (hind2.comp hψ hψ')
  refine exa_integral_indep (r₁ := exa_res f) (r₂ := exa_res g) hind (exa_res_meas f) (exa_res_meas g) hG₁ hG₂
    (exa_ext_meas f) (exa_ext_meas g) (fun ω => ?_) (fun ω => ?_)
  · exact h₁ ω _ (fun k => exa_ext_fst hf _ k) (fun k a => exa_ext_snd hf _ k a)
  · exact h₂ ω _ (fun k => exa_ext_fst hg _ k) (fun k a => exa_ext_snd hg _ k a)

/-! ### Tags -/

section Tags

variable {L : ℕ} (w : Fin L × Fin L → ℝ) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)

/-- Law of one tag. -/
noncomputable def exa_tagLaw : Measure (Fin L × Fin L) := ∑ p, ENNReal.ofReal (w p) • Measure.dirac p

include hw0 in
lemma exa_tagLaw_single (p : Fin L × Fin L) : exa_tagLaw w {p} = ENNReal.ofReal (w p) := by
  unfold exa_tagLaw
  rw [Measure.finset_sum_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

include hw0 hw1 in
lemma exa_tagLaw_prob : IsProbabilityMeasure (exa_tagLaw w) := by
  refine ⟨?_⟩
  unfold exa_tagLaw
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => hw0 p, hw1, ENNReal.ofReal_one]

variable {A : Type*} [Fintype A] [DecidableEq A]

include hw0 hw1 in
/-- The weighted sum over the tags as an integral. -/
lemma exa_tag_int (I : (A → Fin L × Fin L) → ℝ) :
    ∑ tag, (∏ Y, w (tag Y)) * I tag = ∫ tag, I tag ∂(Measure.pi fun _ : A => exa_tagLaw w) := by
  have := exa_tagLaw_prob w hw0 hw1
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun tag _ => ?_
  rw [smul_eq_mul]
  congr 1
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun Y _ => by rw [exa_tagLaw_single w hw0, ENNReal.toReal_ofReal (hw0 _)]

include hw0 hw1 in
/-- Sums over the tags that read finitely many tags only. The offsets may be renamed by a permutation that
preserves the weights. -/
theorem exa_tag_tr {A' κ : Type*} [Fintype A'] [DecidableEq A'] [Fintype κ] {c : κ → A} {c' : κ → A'} (hc : Function.Injective c)
    (hc' : Function.Injective c') (β : Fin L × Fin L ≃ Fin L × Fin L) (hβ : ∀ p, w (β p) = w p)
    {I : (A → Fin L × Fin L) → ℝ} {I' : (A' → Fin L × Fin L) → ℝ}
    (h : ∀ t t', (∀ k, t' (c' k) = β (t (c k))) → I' t' = I t) :
    ∑ tag, (∏ Y, w (tag Y)) * I' tag = ∑ tag, (∏ Y, w (tag Y)) * I tag := by
  have hp := exa_tagLaw_prob w hw0 hw1
  have hβm : (exa_tagLaw w).map β = exa_tagLaw w := by
    refine Measure.ext_of_singleton fun p => ?_
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton p)]
    have : β ⁻¹' {p} = {β.symm p} := by ext q; simp [Equiv.eq_symm_apply]
    rw [this, exa_tagLaw_single w hw0, exa_tagLaw_single w hw0, ← hβ (β.symm p), β.apply_symm_apply]
  have hL : Nonempty (Fin L × Fin L) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp at hw1
  let p₀ : Fin L × Fin L := hL.some
  rw [exa_tag_int w hw0 hw1, exa_tag_int w hw0 hw1]
  symm
  refine exa_integral_law (W := κ → Fin L × Fin L) (r := fun t k => β (t (c k))) (r' := fun t k => t (c' k))
    (measurable_of_finite _) (measurable_of_finite _) ?_ (measurable_of_finite _)
    (e := fun s a => if h : ∃ k, c k = a then β.symm (s h.choose) else p₀) (measurable_of_finite _) (fun t => ?_)
    (fun t' => ?_)
  · have h1 := exa_pi_marginal (exa_tagLaw w) hc
    have h2 := exa_pi_marginal (exa_tagLaw w) hc'
    rw [h2]
    have h3 : (Measure.pi fun _ : A => exa_tagLaw w).map (fun t k => β (t (c k))) =
        ((Measure.pi fun _ : A => exa_tagLaw w).map (fun t k => t (c k))).map (fun s k => β (s k)) := by
      rw [Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]; rfl
    rw [h3, h1]
    have h4 := Measure.pi_map_pi (μ := fun _ : κ => exa_tagLaw w) (f := fun _ => β)
      (fun _ => (measurable_of_finite _).aemeasurable)
    rw [h4]
    simp only [hβm]
  · have key : ∀ k, (fun a => if h : ∃ k, c k = a then β.symm (β (t (c h.choose))) else p₀) (c k) = t (c k) := by
      intro k
      have hk : ∃ l, c l = c k := ⟨k, rfl⟩
      simp only [hk, dite_true, Equiv.symm_apply_apply]
      rw [hk.choose_spec]
    let t' : A' → Fin L × Fin L := fun a => if h : ∃ k, c' k = a then β (t (c h.choose)) else p₀
    have ht' : ∀ k, t' (c' k) = β (t (c k)) := by
      intro k
      have hk : ∃ l, c' l = c' k := ⟨k, rfl⟩
      simp only [t', hk, dite_true]
      rw [hc' hk.choose_spec]
    rw [← h t t' ht']
    exact (h _ t' fun k => (ht' k).trans (congrArg β (key k).symm)).symm
  · refine (h _ t' fun k => ?_).symm
    have hk : ∃ l, c l = c k := ⟨k, rfl⟩
    simp only [hk, dite_true, Equiv.apply_symm_apply]
    rw [hc hk.choose_spec]

include hw0 hw1 in
/-- Sums over the tags factor, if the factors read different tags. -/
theorem exa_tag_mul {κ κ' : Type*} [Fintype κ] [Fintype κ'] {c : κ → A} {d : κ' → A}
    (hcd : ∀ k l, c k ≠ d l) (hc : Function.Injective c) (hd : Function.Injective d)
    {I₁ I₂ : (A → Fin L × Fin L) → ℝ} (h₁ : ∀ t t', (∀ k, t' (c k) = t (c k)) → I₁ t' = I₁ t)
    (h₂ : ∀ t t', (∀ k, t' (d k) = t (d k)) → I₂ t' = I₂ t) :
    ∑ tag, (∏ Y, w (tag Y)) * (I₁ tag * I₂ tag) =
      (∑ tag, (∏ Y, w (tag Y)) * I₁ tag) * ∑ tag, (∏ Y, w (tag Y)) * I₂ tag := by
  have hp := exa_tagLaw_prob w hw0 hw1
  have hL : Nonempty (Fin L × Fin L) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp at hw1
  let p₀ : Fin L × Fin L := hL.some
  rw [exa_tag_int w hw0 hw1, exa_tag_int w hw0 hw1, exa_tag_int w hw0 hw1]
  refine exa_integral_indep (exa_pi_indep (exa_tagLaw w) hcd) (measurable_of_finite _) (measurable_of_finite _)
    (measurable_of_finite _) (measurable_of_finite _)
    (e₁ := fun s a => if h : ∃ k, c k = a then s h.choose else p₀)
    (e₂ := fun s a => if h : ∃ k, d k = a then s h.choose else p₀)
    (measurable_of_finite _) (measurable_of_finite _) (fun t => h₁ t _ fun k => ?_) (fun t => h₂ t _ fun k => ?_)
  · have hk : ∃ l, c l = c k := ⟨k, rfl⟩
    simp only [hk, dite_true]
    rw [hk.choose_spec]
  · have hk : ∃ l, d l = d k := ⟨k, rfl⟩
    simp only [hk, dite_true]
    rw [hk.choose_spec]

end Tags

end Law

end PCMMassGap
