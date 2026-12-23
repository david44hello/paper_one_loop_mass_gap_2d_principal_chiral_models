-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactShape30B
import Mathlib

/-!
# Section 3, the gas of one step: the weight of a family as a function of the output spins

The weight of a family depends on the output spins of its complete support only (`exa_phi_loc`), it is measurable
(`exa_phi_meas`), and the loads of all families on one torus are bounded (`exa_load_fin`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- Largest load on one torus. -/
noncomputable def exa_maxLoad (𝒟 : GasData M σ) (m : ℕ) [NeZero m] : ℕ := ∑ α : Atom m 𝒟.L, 𝒟.load m α

lemma exa_load_fin (Γ : Finset (Atom m 𝒟.L)) : 𝒟.loadOf m Γ ≤ exa_maxLoad 𝒟 m :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ Γ)

lemma exa_fams_load {X : Finset (TorusSite m)} {s : ℕ} (hs : exa_maxLoad 𝒟 m < s) (Q : Finset (Atom m 𝒟.L) → Prop)
    (f : Finset (Atom m 𝒟.L) → ℝ) : ∑ Γ ∈ (𝒟.famsOf m X s).filter Q, f Γ = 0 := by
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  have h1 : 𝒟.loadOf m Γ = s := (Finset.mem_filter.1 (Finset.mem_filter.1 hΓ).1).2.2.2.2.2
  have h2 := exa_load_fin Γ
  omega

section Reg

variable (hD : exa_Reg 𝒟) (hm : 𝒟.Period m)
include hD hm

/-- **Locality of the weight of a family.** -/
theorem exa_phi_loc {τ : ℝ} (hτ : 𝒟.t' ≤ τ) (Γ : Finset (Atom m 𝒟.L)) {V V' : TorusConfig M m}
    (hV : ∀ Y ∈ 𝒟.hull m Γ, V Y = V' Y) : 𝒟.phi m τ Γ V = 𝒟.phi m τ Γ V' := by
  have h0 := exa_phi_eq 𝒟 m hD.sc τ Γ V
  have h1 := exa_phi_eq 𝒟 m hD.sc τ Γ V'
  by_cases hadm : 𝒟.Adm m Γ
  · rw [ite_eq_left hadm] at h0 h1
    refine h0.trans (Eq.trans (Finset.sum_congr rfl fun tag _ => ?_) h1.symm)
    have hreg : ∀ Y, exa_reg (exa_raws 𝒟 m Γ) (12 * exa_e 𝒟) Y → V Y = V' Y := by
      rintro Y ⟨b, hb, hd⟩
      obtain ⟨α, hα, hbα⟩ := Finset.mem_biUnion.1 hb
      refine hV Y (Finset.mem_biUnion.2 ⟨α, hα, Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hbα, ?_⟩⟩)
      have := hD.sc.budget; omega
    have h2 := exa_int_same hD hm (B := exa_raws 𝒟 m Γ) (Rad := 12 * exa_e 𝒟) le_rfl (τ := τ) (τ' := τ) (P := patOf Γ)
      (P' := patOf Γ) (Cp := patOf Γ) (Γ := Γ) (cb := covBonds Γ) (fun α hα => exa_raw_sub hα) exa_pat_raw
      hadm.2.2.2 (V := V') (V' := V) (tag := tag) (tag' := tag) (fun _ _ _ _ => Iff.rfl) hreg (fun _ _ => rfl)
      (exa_Sim.exa_tauAg hτ fun Y hY => hreg Y (exa_id_zero.1 hY))
    exact congrArg (fun r => (∏ Y, 𝒟.spec.b_wt (tag Y)) * r) h2
  · rw [ite_eq_right hadm] at h0 h1
    exact h0.trans h1.symm

omit hD hm in
lemma exa_nu_prob (P : Finset (Seed m 𝒟.L)) : IsProbabilityMeasure (exa_nu 𝒟 m P) := by
  unfold exa_nu
  have h1 : IsProbabilityMeasure (𝒟.law m P) := by unfold GasData.law; infer_instance
  have h2 : IsProbabilityMeasure (M.productHaar (TorusSite (m * 𝒟.L))) := by
    unfold PCMGroupRep.productHaar; infer_instance
  infer_instance

omit hD hm in
lemma exa_int_meas {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure B} [IsProbabilityMeasure μ]
    {G : A → B → ℝ} (hG : Measurable fun p : A × B => G p.1 p.2) : Measurable fun a => ∫ b, G a b ∂μ :=
  (StronglyMeasurable.integral_prod_right' (f := fun p : A × B => G p.1 p.2) hG.stronglyMeasurable).measurable

/-- **Measurability of the weight of a family.** -/
theorem exa_phi_meas (τ : ℝ) (Γ : Finset (Atom m 𝒟.L)) : Measurable (𝒟.phi m τ Γ) := by
  by_cases hadm : 𝒟.Adm m Γ
  · have h1 : 𝒟.phi m τ Γ = fun V => ∑ tag, (∏ Y, 𝒟.spec.b_wt (tag Y)) *
        ∫ ω, exa_G 𝒟 m τ (patOf Γ) (patOf Γ) Γ (covBonds Γ) V tag ω ∂(exa_nu 𝒟 m (patOf Γ)) := by
      funext V
      have h0 := exa_phi_eq 𝒟 m hD.sc τ Γ V
      rwa [ite_eq_left hadm] at h0
    rw [h1]
    refine Finset.measurable_sum _ fun tag _ => measurable_const.mul ?_
    have h2 := exa_nu_prob (𝒟 := 𝒟) (m := m) (patOf Γ)
    exact exa_int_meas (G := fun V ω => exa_G 𝒟 m τ (patOf Γ) (patOf Γ) Γ (covBonds Γ) V tag ω)
      (exa_G_meas hD hm τ (patOf Γ) (patOf Γ) Γ (covBonds Γ) tag)
  · have h1 : 𝒟.phi m τ Γ = fun _ => 0 := by
      funext V
      have h0 := exa_phi_eq 𝒟 m hD.sc τ Γ V
      rwa [ite_eq_right hadm] at h0
    rw [h1]
    exact measurable_const

/-! ### Sums over families -/

lemma exa_sum_loc {τ : ℝ} (hτ : 𝒟.t' ≤ τ) {X : Finset (TorusSite m)} {s : ℕ} (Q : Finset (Atom m 𝒟.L) → Prop)
    {V V' : TorusConfig M m} (hV : ∀ Y ∈ X, V Y = V' Y) :
    ∑ Γ ∈ (𝒟.famsOf m X s).filter Q, 𝒟.phi m τ Γ V = ∑ Γ ∈ (𝒟.famsOf m X s).filter Q, 𝒟.phi m τ Γ V' := by
  refine Finset.sum_congr rfl fun Γ hΓ => exa_phi_loc hD hm hτ Γ fun Y hY => hV Y ?_
  rwa [(Finset.mem_filter.1 (Finset.mem_filter.1 hΓ).1).2.2.2.2.1] at hY

lemma exa_sum_meas (τ : ℝ) (X : Finset (TorusSite m)) (s : ℕ) (Q : Finset (Atom m 𝒟.L) → Prop) :
    Measurable fun V => ∑ Γ ∈ (𝒟.famsOf m X s).filter Q, 𝒟.phi m τ Γ V :=
  Finset.measurable_sum _ fun Γ _ => exa_phi_meas hD hm τ Γ

lemma exa_sum_spin (hs : exa_Spin 𝒟) (hold : exa_OldSpin 𝒟) (τ : ℝ) {X : Finset (TorusSite m)} {s : ℕ}
    (hsh : IsShort m 𝒟.R' s) (Q : Finset (Atom m 𝒟.L) → Prop) (g h : M.G) (V : TorusConfig M m) :
    ∑ Γ ∈ (𝒟.famsOf m X s).filter Q, 𝒟.phi m τ Γ (fun x => g * V x * h) =
      ∑ Γ ∈ (𝒟.famsOf m X s).filter Q, 𝒟.phi m τ Γ V := by
  refine Finset.sum_congr rfl fun Γ hΓ => exa_phi_two hD hm hs hold τ (fun α hα => ?_) g h V
  have h1 : 𝒟.loadOf m Γ = s := (Finset.mem_filter.1 (Finset.mem_filter.1 hΓ).1).2.2.2.2.2
  exact exa_bulk_short hD hm (exa_short_le (exa_load_le hα) (by rw [h1]; exact hsh))

lemma exa_sum_shape (hop : exa_Hop 𝒟 m) {τ : ℝ} {X : Finset (TorusSite m)} {s : ℕ} {Q : Finset (Atom m 𝒟.L) → Prop}
    {V : TorusConfig M m} (hne : ∑ Γ ∈ (𝒟.famsOf m X s).filter Q, 𝒟.phi m τ Γ V ≠ 0) :
    1 ≤ s ∧ X.Nonempty ∧ (∀ O ∈ X, TorusConnected m O X) ∧ TorusRecord m 𝒟.R' X s ∧
      ∃ Γ, 𝒟.hull m Γ = X ∧ Q Γ ∧ 𝒟.phi m τ Γ V ≠ 0 := by
  obtain ⟨Γ, hΓ, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hΓ
  obtain ⟨-, h4, h5, -, h6, h7⟩ := Finset.mem_filter.1 h2
  obtain ⟨k1, k2, k3, k4⟩ := exa_fam_shape hD hm hop h1 h5 h4
  rw [h6, h7] at k1
  rw [h6] at k2 k3
  exact ⟨by omega, k3, k2, k1, Γ, h6, h3, h1⟩

/-- The anchor of an old error with a value lies in its complete support. -/
lemma exa_old_anchor {α : Atom m 𝒟.L} (hO : α.IsOld) {τ : ℝ} {P : Finset (Seed m 𝒟.L)} {V : TorusConfig M m}
    {u : TorusConfig M (m * 𝒟.L)} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {Z : GasData.Field M m 𝒟.L}
    (hv : 𝒟.atomVal m τ P V u tag Z α ≠ 0) : 𝒟.oldAnchor m α ∈ 𝒟.supp m α := by
  have key : 𝒟.oldAnchor m α ∈ 𝒟.raw m α := by
    cases α with
    | oldB x X k =>
      have h2 : 𝒟.S.err.bulk X.1 k ≠ 0 := fun h2 => hv (by
        simp only [GasData.atomVal, h2, Pi.zero_apply, mul_zero, ite_self, neg_zero, Real.exp_zero, sub_self])
      obtain ⟨-, h3, -⟩ := hD.cls.err_reg.bulk_shape _ _ h2
      refine Finset.mem_image.2 ⟨(0, 0), h3, ?_⟩
      rw [exa_proj_zero, add_zero]; rfl
    | oldW x X =>
      have h1 : ∃ k, 𝒟.S.err.wind (m * 𝒟.L) x X k ≠ 0 := by
        by_contra h2; push Not at h2
        exact hv (by simp only [GasData.atomVal, h2, Pi.zero_apply, tsum_zero, mul_zero, neg_zero, Real.exp_zero,
          sub_self])
      obtain ⟨k, hk⟩ := h1
      exact Finset.mem_image_of_mem _ (hD.cls.err_reg.wind_shape _ (hD.period m hm) _ _ _ hk).2.2.1
    | _ => exact hO.elim
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, key, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩

end Reg

end PCMMassGap
