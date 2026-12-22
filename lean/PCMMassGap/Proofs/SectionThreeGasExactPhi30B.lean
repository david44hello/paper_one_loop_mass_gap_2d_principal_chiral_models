-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactReg30B
public import PCMMassGap.Proofs.SectionThreeGasExactGood30B
public import PCMMassGap.Proofs.SectionThreeGasVac30B
import Mathlib

/-!
# Section 3, the gas of one step: integrals of families of atoms

* `exa_G`: the integrand of a family, with the core factor of a part of the pattern.
* `exa_G_same`: it reads only data near the raw supports.
* `exa_int_same`: its integral does not change if the pattern changes far away.
* `exa_val_deg`: atoms without support, and covering atoms with an inventory outside of their support, have the
  value zero.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

section Fam

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Integrand of a family. -/
noncomputable def exa_G (τ : ℝ) (P Cp : Finset (Seed m 𝒟.L)) (Γ : Finset (Atom m 𝒟.L))
    (cb : Finset (TorusBond (m * 𝒟.L))) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) : ℝ :=
  exa_core 𝒟 m τ P Cp cb V ω.1 tag ω.2 * ∏ α ∈ Γ, 𝒟.atomVal m τ P V ω.1 tag ω.2 α

/-- The weight of a family in terms of `exa_G`. -/
lemma exa_phi_eq (h : exa_Scales 𝒟) (τ : ℝ) (Γ : Finset (Atom m 𝒟.L)) (V : TorusConfig M m) :
    𝒟.phi m τ Γ V = if 𝒟.Adm m Γ then ∑ tag, (∏ Y, 𝒟.spec.b_wt (tag Y)) *
      ∫ ω, exa_G 𝒟 m τ (patOf Γ) (patOf Γ) Γ (covBonds Γ) V tag ω ∂(exa_nu 𝒟 m (patOf Γ)) else 0 := by
  unfold GasData.phi exa_G
  simp only [exa_core_self h]
  rfl

/-- Raw support of a family. -/
noncomputable def exa_raws (Γ : Finset (Atom m 𝒟.L)) : Finset (TorusSite m) := Γ.biUnion (𝒟.raw m)

variable {𝒟 m}

lemma exa_raw_sub {Γ : Finset (Atom m 𝒟.L)} {α : Atom m 𝒟.L} (h : α ∈ Γ) : 𝒟.raw m α ⊆ exa_raws 𝒟 m Γ :=
  Finset.subset_biUnion_of_mem (𝒟.raw m) h

lemma exa_mem_pat {Γ : Finset (Atom m 𝒟.L)} {s : Seed m 𝒟.L} : s ∈ patOf Γ ↔ Atom.seed s ∈ Γ := by
  simp [patOf]

lemma exa_pat_raw {Γ : Finset (Atom m 𝒟.L)} : ∀ s ∈ patOf Γ, ∀ z ∈ seedSites m 𝒟.L s,
    blockOfFine m 𝒟.L z ∈ exa_raws 𝒟 m Γ := fun _ hs _ hz =>
  exa_raw_sub (exa_mem_pat.1 hs) (Finset.mem_image_of_mem _ hz)

variable (hD : exa_Reg 𝒟) (hm : 𝒟.Period m)
include hD hm

lemma exa_reg_hyp : exa_MeasHyp 𝒟 m where
  proj := hD.proj
  err := hD.cls.err_reg.bulk_meas
  errW := hD.cls.err_reg.wind_meas _ (hD.period m hm)
  cov := hD.cls.cov_reg.bulk_meas
  covW := hD.cls.cov_reg.wind_meas _ (hD.period m hm)
  exp := 𝒟.chart.exp_cont

lemma exa_reg_wind : exa_WindLoc 𝒟 m where
  err := hD.cls.err_reg.wind_local _ (hD.period m hm)
  cov := hD.cls.cov_reg.wind_local _ (hD.period m hm)

lemma exa_G_meas (τ : ℝ) (P Cp : Finset (Seed m 𝒟.L)) (Γ : Finset (Atom m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) : Measurable fun p : TorusConfig M m ×
      (TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) => exa_G 𝒟 m τ P Cp Γ cb p.1 tag p.2 := by
  have hyp := exa_reg_hyp hD hm
  have h1 : ∀ Y, Measurable fun p : TorusConfig M m × (TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) => p.1 Y :=
    fun Y => (measurable_pi_apply Y).comp measurable_fst
  have h2 : ∀ x, Measurable fun p : TorusConfig M m × (TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) => p.2.1 x :=
    fun x => (measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)
  have h3 : ∀ a, Measurable fun p : TorusConfig M m × (TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L) => p.2.2 a := by
    intro a
    have h4 : Measurable fun Z : GasData.Field M m 𝒟.L => Z a := by fun_prop
    exact h4.comp (measurable_snd.comp measurable_snd)
  exact (exa_m_core h1 hyp h2 h3 P τ tag Cp cb).mul
    (Finset.measurable_prod _ fun α _ => exa_m_atomVal h1 hyp h2 h3 P τ tag α)

lemma exa_G_meas' (τ : ℝ) (P Cp : Finset (Seed m 𝒟.L)) (Γ : Finset (Atom m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
    (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    Measurable fun ω => exa_G 𝒟 m τ P Cp Γ cb V tag ω := by
  have h1 := exa_G_meas hD hm τ P Cp Γ cb tag
  have h2 : Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L => (V, ω) :=
    measurable_const.prodMk measurable_id
  generalize exa_G 𝒟 m τ P Cp Γ cb = G at h1 ⊢
  exact h1.comp h2

/-- **The integrand is local.** -/
lemma exa_G_same {B : Finset (TorusSite m)} {Rad : ℕ} (hRad : 12 * exa_e 𝒟 ≤ Rad) {τ τ' : ℝ}
    {P P' Cp : Finset (Seed m 𝒟.L)} {Γ : Finset (Atom m 𝒟.L)} {cb : Finset (TorusBond (m * 𝒟.L))}
    (hΓ : ∀ α ∈ Γ, 𝒟.raw m α ⊆ B) (hCp : ∀ s ∈ Cp, ∀ z ∈ seedSites m 𝒟.L s, blockOfFine m 𝒟.L z ∈ B)
    (hcb : ∀ e ∈ cb, 𝒟.inSeed m Cp e) {V V' : TorusConfig M m} {tag tag' : TorusSite m → Fin 𝒟.L × Fin 𝒟.L}
    {ω ω' : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L}
    (h : exa_Same B Rad P P' V V' ω.1 ω'.1 tag tag' ω.2 ω'.2)
    (hT : (exa_idSim hD.sc (hD.per m hm) B Rad).TauAg τ τ' V V') :
    exa_G 𝒟 m τ' P' Cp Γ cb V' tag' ω' = exa_G 𝒟 m τ P Cp Γ cb V tag ω := by
  unfold exa_G
  rw [exa_core_local hD.sc (hD.per m hm) hD.wt hD.inv hRad hCp h hT hcb]
  congr 1
  refine Finset.prod_congr rfl fun α hα => ?_
  exact exa_atom_local hD.sc (hD.per m hm) hD.wt hD.inv (exa_reg_wind hD hm) α (by omega) (hΓ α hα) h hT

/-- The covariance is local. -/
lemma exa_cov_same {B : Finset (TorusSite m)} {Rad : ℕ} {P P' : Finset (Seed m 𝒟.L)}
    (hP : ∀ s z, z ∈ seedSites m 𝒟.L s → exa_reg B (Rad + 4 * exa_e 𝒟) (blockOfFine m 𝒟.L z) → (s ∈ P' ↔ s ∈ P))
    {x y : TorusSite (m * 𝒟.L)} (hx : exa_reg B Rad (blockOfFine m 𝒟.L x)) (hy : exa_reg B Rad (blockOfFine m 𝒟.L y)) :
    𝒟.winCov m P' x y = 𝒟.winCov m P x y := by
  have hR : ∀ {Y}, exa_reg B Rad Y → (exa_idSim hD.sc (hD.per m hm) B (Rad + 4 * exa_e 𝒟)).In 4 Y := by
    rintro Y ⟨b, hb, h⟩
    exact ⟨b, hb, by omega⟩
  have hag : (exa_idSim hD.sc (hD.per m hm) B (Rad + 4 * exa_e 𝒟)).AgP P P' := fun s z hz hzD => by
    rw [exa_id_sd]
    exact hP s z hz (exa_id_zero.1 ((exa_idSim hD.sc (hD.per m hm) B _).exa_mono (Nat.zero_le _) hzD))
  exact exa_Sim.exa_winCov hag (hR hx) (hR hy)

/-- **The integral does not change, if the pattern changes far away.** -/
lemma exa_int_same {B : Finset (TorusSite m)} {Rad : ℕ} (hRad : 12 * exa_e 𝒟 ≤ Rad) {τ τ' : ℝ}
    {P P' Cp : Finset (Seed m 𝒟.L)} {Γ : Finset (Atom m 𝒟.L)} {cb : Finset (TorusBond (m * 𝒟.L))}
    (hΓ : ∀ α ∈ Γ, 𝒟.raw m α ⊆ B) (hCp : ∀ s ∈ Cp, ∀ z ∈ seedSites m 𝒟.L s, blockOfFine m 𝒟.L z ∈ B)
    (hcb : ∀ e ∈ cb, 𝒟.inSeed m Cp e) {V V' : TorusConfig M m} {tag tag' : TorusSite m → Fin 𝒟.L × Fin 𝒟.L}
    (hP : ∀ s z, z ∈ seedSites m 𝒟.L s → exa_reg B (Rad + 4 * exa_e 𝒟) (blockOfFine m 𝒟.L z) → (s ∈ P' ↔ s ∈ P))
    (hV : ∀ Y, exa_reg B Rad Y → V' Y = V Y) (ht : ∀ Y, exa_reg B Rad Y → tag' Y = tag Y)
    (hT : (exa_idSim hD.sc (hD.per m hm) B Rad).TauAg τ τ' V V') :
    ∫ ω, exa_G 𝒟 m τ' P' Cp Γ cb V' tag' ω ∂(exa_nu 𝒟 m P') =
      ∫ ω, exa_G 𝒟 m τ P Cp Γ cb V tag ω ∂(exa_nu 𝒟 m P) := by
  refine exa_int_tr (κ := {x : TorusSite (m * 𝒟.L) // exa_reg B Rad (blockOfFine m 𝒟.L x)})
    (f := Subtype.val) (f' := Subtype.val) Subtype.val_injective Subtype.val_injective (hD.psd m P) (hD.psd m P')
    (fun k l => exa_cov_same hD hm hP k.2 l.2) (exa_G_meas' hD hm τ P Cp Γ cb V tag) fun ω ω' h1 h2 => ?_
  refine exa_G_same hD hm hRad hΓ hCp hcb ⟨fun s z hz hzr => hP s z hz ?_, hV, fun x hx => h1 ⟨x, hx⟩, ht,
    fun x hx a => h2 ⟨x, hx⟩ a⟩ hT
  obtain ⟨b, hb, h⟩ := hzr
  exact ⟨b, hb, h.trans (Nat.le_add_right _ _)⟩

/-! ### Degenerate atoms -/

omit hD hm in
/-- An atom with a raw support, whose inventory lies in its fine support. -/
def exa_Ndeg (α : Atom m 𝒟.L) : Prop :=
  (𝒟.raw m α).Nonempty ∧ (α.IsCov → α.covSites.Nonempty) ∧
    ∀ e ∈ α.covInv, bondEnd1 e ∈ α.covSites ∧ bondEnd2 e ∈ α.covSites

omit hD hm in
lemma exa_moeb_empty {A : Type*} (f : Finset A → ℝ) : moeb f ∅ = f ∅ := by simp [moeb]

omit hD hm in
lemma exa_tip_place {n : ℕ} (x : TorusSite n) (e : LatticeBond) :
    bondEnd2 ((x + projTorus n e.1, e.2) : TorusBond n) = x + projTorus n (latBondTip e) := by
  rw [exa_step_eq]
  simp only
  rw [add_assoc]
  congr 1
  unfold exa_unit latBondTip
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp [projTorus]

/-- Degenerate atoms have the value zero. -/
lemma exa_val_deg {α : Atom m 𝒟.L} (h : ¬exa_Ndeg α) (τ : ℝ) (P : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) :
    𝒟.atomVal m τ P V u tag Z α = 0 := by
  have hper := hD.period m hm
  have triv : ∀ α : Atom m 𝒟.L, (𝒟.raw m α).Nonempty → ¬α.IsCov → α.covInv = ∅ → exa_Ndeg α := fun α h1 h2 h3 =>
    ⟨h1, fun h => absurd h h2, fun e he => by rw [h3] at he; exact absurd he (Finset.notMem_empty e)⟩
  cases α with
  | seed s =>
    exact absurd (triv (.seed s) ((exa_seedSites_nonempty (𝒟 := 𝒟) s).image _) (fun h => h) rfl) h
  | vac i => exact absurd (triv (.vac i) (Finset.singleton_nonempty _) (fun h => h) rfl) h
  | defect E => exact absurd (triv (.defect E) (Finset.singleton_nonempty _) (fun h => h) rfl) h
  | inTail f J far => exact absurd (triv (.inTail f J far) (Finset.insert_nonempty _ _) (fun h => h) rfl) h
  | outTail E J far => exact absurd (triv (.outTail E J far) (Finset.insert_nonempty _ _) (fun h => h) rfl) h
  | theta x => exact absurd (triv (.theta x) (Finset.singleton_nonempty _) (fun h => h) rfl) h
  | lin x => exact absurd (triv (.lin x) (Finset.singleton_nonempty _) (fun h => h) rfl) h
  | noise Y => exact absurd (triv (.noise Y) (Finset.singleton_nonempty _) (fun h => h) rfl) h
  | chart x => exact absurd (triv (.chart x) (Finset.singleton_nonempty _) (fun h => h) rfl) h
  | edge e =>
    exact absurd (triv (.edge e) ((exa_seedSites_nonempty (𝒟 := 𝒟) (.inl e)).image _) (fun h => h) rfl) h
  | oldB x X k =>
    have h0 : 𝒟.S.err.bulk X.1 k = 0 := by
      by_contra hne
      have h1 := (hD.cls.err_reg.bulk_shape _ _ hne).2.1
      exact h (triv (.oldB x X k) (Finset.Nonempty.image ⟨_, h1⟩ _) (fun h => h) rfl)
    simp only [GasData.atomVal, h0, Pi.zero_apply, mul_zero, ite_self, neg_zero, Real.exp_zero, sub_self]
  | oldW x X =>
    have h0 : ∀ k, 𝒟.S.err.wind (m * 𝒟.L) x X k = 0 := by
      intro k
      by_contra hne
      have h1 := (hD.cls.err_reg.wind_shape _ hper _ _ _ hne).2.2.1
      exact h (triv (.oldW x X) (Finset.Nonempty.image ⟨_, h1⟩ _) (fun h => h) rfl)
    simp only [GasData.atomVal, h0, Pi.zero_apply, tsum_zero, mul_zero, neg_zero, Real.exp_zero, sub_self]
  | quad J =>
    have hJ : J = ∅ := by
      by_contra hne
      exact h (triv (.quad J) ((Finset.nonempty_iff_ne_empty.2 hne).image _) (fun h => h) rfl)
    subst hJ
    have h0 : 𝒟.quadAt m P Z ∅ = 0 := by
      unfold GasData.quadAt
      simp only [exa_moeb_empty]
      have h1 : ∀ x y, 𝒟.ratioMat m P ∅ x y = 0 := fun x y => exa_ratio_zero P fun h => Finset.notMem_empty x h.1
      simp [h1]
    simp only [GasData.atomVal, h0, Real.exp_zero, sub_self]
  | det J =>
    have hJ : J = ∅ := by
      by_contra hne
      exact h (triv (.det J) ((Finset.nonempty_iff_ne_empty.2 hne).image _) (fun h => h) rfl)
    subst hJ
    have h1 : ∀ P : Finset (Seed m 𝒟.L), 𝒟.detRest m P ∅ = 0 := by
      intro P
      unfold GasData.detRest
      have h2 : ∀ u, (cutMat ∅ (𝒟.resWin m P u) *
          ((1 + cutMat ∅ ((𝒟.winCov m P + u • 𝒟.extId m P) * 𝒟.resWin m P u - 𝒟.extId m P))⁻¹ - 1)).trace = 0 := by
        intro u
        have h3 : cutMat (∅ : Finset (TorusSite (m * 𝒟.L))) (𝒟.resWin m P u) = 0 := by
          ext x y; simp [cutMat]
        rw [h3, zero_mul, Matrix.trace_zero]
      simp only [h2, integral_zero, neg_zero]
    simp only [GasData.atomVal, GasData.detAt, exa_moeb_empty, h1, sub_self, mul_zero, Real.exp_zero]
  | covB x X D k g =>
    have h0 : 𝒟.S.cov.bulk X.1 D.1 k = 0 := by
      by_contra hne
      obtain ⟨-, h1, -, h2, -⟩ := hD.cls.cov_reg.bulk_shape _ _ _ hne
      refine h ⟨Finset.Nonempty.image ⟨_, Finset.mem_union_left _ h1⟩ _,
        fun _ => Finset.Nonempty.image ⟨_, h1⟩ _, fun e he => ?_⟩
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
      refine ⟨Finset.mem_image_of_mem _ (h2 e₀ he₀).1, ?_⟩
      rw [exa_tip_place]
      exact Finset.mem_image_of_mem _ (h2 e₀ he₀).2
    simp only [GasData.atomVal, h0, Pi.zero_apply, zero_div, ite_self, mul_zero]
  | covW X D =>
    have h0 : ∀ k, 𝒟.S.cov.wind (m * 𝒟.L) X D k = 0 := by
      intro k
      by_contra hne
      obtain ⟨-, -, h1, -, h2, -⟩ := hD.cls.cov_reg.wind_shape _ hper _ _ _ hne
      obtain ⟨z, hz⟩ := h1
      exact h ⟨Finset.Nonempty.image ⟨z, Finset.mem_union_left _ hz⟩ _, fun _ => ⟨z, hz⟩, h2⟩
    simp only [GasData.atomVal, h0, Pi.zero_apply, tsum_zero, mul_zero]

/-- A family with a degenerate atom has weight zero. -/
lemma exa_phi_deg {Γ : Finset (Atom m 𝒟.L)} {α : Atom m 𝒟.L} (hα : α ∈ Γ) (h : ¬exa_Ndeg α) (τ : ℝ)
    (V : TorusConfig M m) : 𝒟.phi m τ Γ V = 0 := by
  have h1 : ∀ tag ω, exa_G 𝒟 m τ (patOf Γ) (patOf Γ) Γ (covBonds Γ) V tag ω = 0 := fun tag ω => by
    unfold exa_G
    rw [Finset.prod_eq_zero hα (exa_val_deg hD hm h _ _ _ _ _ _), mul_zero]
  rw [exa_phi_eq _ _ hD.sc]
  simp only [h1, integral_zero, mul_zero, Finset.sum_const_zero, ite_self]

end Fam

end PCMMassGap
