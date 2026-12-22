-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactPhi30B
import Mathlib

/-!
# Section 3, the gas of one step: factorization over disjoint supports

`[SharpO4, Appendix C.4, C.5, Lemma C.2]`. Families with disjoint complete supports read separated sites. The
window covariance has a finite range, so their integrals factor (`exa_phi_mul`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

section Split

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

lemma exa_cell_blk {i : GasData.Row m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (hx : x ∈ GasData.rowCell i) :
    blockOfFine m 𝒟.L x = exa_site 𝒟 m i := by
  rcases i with f | o
  · rw [Finset.mem_singleton.1 hx]; rfl
  · exact exa_Sim.exa_mem_block.1 hx

lemma exa_pat_union (Γ₁ Γ₂ : Finset (Atom m 𝒟.L)) : patOf (Γ₁ ∪ Γ₂) = patOf Γ₁ ∪ patOf Γ₂ := by
  ext s; simp [patOf]

lemma exa_cov_union (Γ₁ Γ₂ : Finset (Atom m 𝒟.L)) : covBonds (Γ₁ ∪ Γ₂) = covBonds Γ₁ ∪ covBonds Γ₂ := by
  unfold covBonds; exact Finset.union_biUnion

/-- Raw supports of families with disjoint complete supports are far from each other. -/
lemma exa_far {Γ₁ Γ₂ : Finset (Atom m 𝒟.L)} (h : Disjoint (𝒟.hull m Γ₁) (𝒟.hull m Γ₂)) :
    ∀ a ∈ exa_raws 𝒟 m Γ₁, ∀ b ∈ exa_raws 𝒟 m Γ₂, 𝒟.R' < torusSiteDist m a b := by
  intro a ha b hb
  by_contra hd
  obtain ⟨α, hα, haα⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨β, hβ, hbβ⟩ := Finset.mem_biUnion.1 hb
  have h1 : b ∈ 𝒟.supp m α := Finset.mem_filter.2 ⟨Finset.mem_univ _, a, haα, not_lt.1 hd⟩
  have h2 : b ∈ 𝒟.supp m β :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hbβ, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩
  exact Finset.disjoint_left.1 h (Finset.mem_biUnion.2 ⟨α, hα, h1⟩) (Finset.mem_biUnion.2 ⟨β, hβ, h2⟩)

variable (h𝒟 : exa_Scales 𝒟) {B₁ B₂ : Finset (TorusSite m)}
  (hfar : ∀ a ∈ B₁, ∀ b ∈ B₂, 𝒟.R' < torusSiteDist m a b) {P₁ P₂ : Finset (Seed m 𝒟.L)}
  (hP₂ : ∀ s ∈ P₂, ∀ z ∈ seedSites m 𝒟.L s, blockOfFine m 𝒟.L z ∈ B₂)
include h𝒟 hfar hP₂

lemma exa_near_far {r : ℝ} (hr : r ≤ 40) {A : Finset (TorusSite (m * 𝒟.L))}
    (hA : ∀ x ∈ A, blockOfFine m 𝒟.L x ∈ B₁) : ¬𝒟.near m P₂ r A := by
  rintro ⟨s, hs, x, hx, z, hz, hd⟩
  have h1 := h𝒟.fine (exa_Sim.exa_dist_of hr hd)
  have h2 := hfar _ (hA x hx) _ (hP₂ s hs z hz)
  have h3 := h𝒟.budget
  omega

lemma exa_near_drop {r : ℝ} (hr : r ≤ 40) {A : Finset (TorusSite (m * 𝒟.L))}
    (hA : ∀ x ∈ A, blockOfFine m 𝒟.L x ∈ B₁) : 𝒟.near m (P₁ ∪ P₂) r A ↔ 𝒟.near m P₁ r A := by
  rw [exa_near_union]
  exact or_iff_left (exa_near_far h𝒟 hfar hP₂ hr hA)

/-- A far seed does not change which atoms are free. -/
lemma exa_free_union {α : Atom m 𝒟.L} (hα : 𝒟.raw m α ⊆ B₁) : 𝒟.Free m (P₁ ∪ P₂) α ↔ 𝒟.Free m P₁ α := by
  have hrow : ∀ (i : GasData.Row m 𝒟.L) (Y : TorusSite m), Y ∈ B₁ → exa_site 𝒟 m i = Y → ∀ r : ℝ, r ≤ 40 →
      (𝒟.near m (P₁ ∪ P₂) r (GasData.rowCell i) ↔ 𝒟.near m P₁ r (GasData.rowCell i)) := fun i Y hY hi r hr =>
    exa_near_drop h𝒟 hfar hP₂ hr fun x hx => by rw [exa_cell_blk hx, hi]; exact hY
  have hblock : ∀ Y ∈ B₁, ∀ r : ℝ, r ≤ 40 →
      (𝒟.near m (P₁ ∪ P₂) r (blockSites m 𝒟.L Y) ↔ 𝒟.near m P₁ r (blockSites m 𝒟.L Y)) := fun Y hY r hr =>
    exa_near_drop h𝒟 hfar hP₂ hr fun x hx => by rw [exa_Sim.exa_mem_block.1 hx]; exact hY
  have hone : ∀ x : TorusSite (m * 𝒟.L), blockOfFine m 𝒟.L x ∈ B₁ → ∀ r : ℝ, r ≤ 40 →
      (𝒟.near m (P₁ ∪ P₂) r {x} ↔ 𝒟.near m P₁ r {x}) := fun x hx r hr =>
    exa_near_drop h𝒟 hfar hP₂ hr fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hx
  have hhole : ∀ x : TorusSite (m * 𝒟.L), blockOfFine m 𝒟.L x ∈ B₁ →
      (x ∈ 𝒟.hole m (P₁ ∪ P₂) ↔ x ∈ 𝒟.hole m P₁) := fun x hx => by
    unfold GasData.hole
    rw [Finset.mem_filter, Finset.mem_filter, hone x hx 3 (by norm_num)]
  cases α with
  | vac i =>
    have h0 : StepModel.vacAnchor m i ∈ B₁ := hα (Finset.mem_singleton_self _)
    have hs : ∀ o : ObsRow m, exa_site 𝒟 m (.inr o) = blockOfFine m 𝒟.L (blockCorner m 𝒟.L (coarseTurn m o.1 o.2)) :=
      fun o => (vac_blockOf_corner _).symm
    rcases i with (i | E | i | x | x)
    · refine not_congr (hrow i _ h0 ?_ 5 (by norm_num))
      rcases i with f | o
      · rfl
      · exact hs o
    · refine not_congr (hblock _ ?_ 5 (by norm_num))
      have h1 : blockOfFine m 𝒟.L (blockCorner m 𝒟.L (coarseTurn m E.1 E.2.2)) ∈ B₁ := h0
      rwa [vac_blockOf_corner] at h1
    · refine not_congr (hrow i _ h0 ?_ 8 (by norm_num))
      rcases i with f | o
      · rfl
      · exact hs o
    · exact not_congr (hone x h0 14 (by norm_num))
    · exact not_congr (hhole x h0)
  | defect E => exact not_congr (hblock _ (hα (Finset.mem_singleton_self _)) 5 (by norm_num))
  | edge e =>
    exact not_congr (exa_near_drop h𝒟 hfar hP₂ (by norm_num) fun x hx => hα (Finset.mem_image_of_mem _ hx))
  | noise Y => exact not_congr (hblock _ (hα (Finset.mem_singleton_self _)) 14 (by norm_num))
  | chart x => exact not_congr (hhole x (hα (Finset.mem_singleton_self _)))
  | _ => exact Iff.rfl

omit hfar hP₂ in
/-- Coverings sites lie over the raw support. -/
lemma exa_cov_raw {α : Atom m 𝒟.L} (hα : α.IsCov) {x : TorusSite (m * 𝒟.L)} (hx : x ∈ α.covSites) :
    blockOfFine m 𝒟.L x ∈ 𝒟.raw m α := by
  cases α with
  | covB y X D k g =>
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hz)
  | covW X D => exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx)
  | _ => exact absurd hα fun h => h

end Split

section Mul

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

lemma exa_covInv_isCov {α : Atom m 𝒟.L} {e : TorusBond (m * 𝒟.L)} (he : e ∈ α.covInv) : α.IsCov := by
  cases α with
  | covB x X D k g => exact trivial
  | covW X D => exact trivial
  | _ => exact absurd he (Finset.notMem_empty e)

/-- One half of the admissibility of a union. -/
lemma exa_adm_half (h𝒟 : exa_Scales 𝒟) {Γ₁ Γ₂ : Finset (Atom m 𝒟.L)}
    (hfar : ∀ a ∈ exa_raws 𝒟 m Γ₁, ∀ b ∈ exa_raws 𝒟 m Γ₂, 𝒟.R' < torusSiteDist m a b)
    (h₁ : ∀ α ∈ Γ₁, exa_Ndeg α) (h : 𝒟.Adm m (Γ₁ ∪ Γ₂)) : 𝒟.Adm m Γ₁ := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨fun α hα => ?_, fun α hα => a2 α (Finset.mem_union_left _ hα),
    fun α hα β hβ => a3 α (Finset.mem_union_left _ hα) β (Finset.mem_union_left _ hβ), fun e he => ?_⟩
  · have h1 := a1 α (Finset.mem_union_left _ hα)
    rw [exa_pat_union] at h1
    exact (exa_free_union h𝒟 hfar exa_pat_raw (exa_raw_sub hα)).1 h1
  · have h1 := a4 e (by rw [exa_cov_union]; exact Finset.mem_union_left _ he)
    unfold GasData.inSeed at h1 ⊢
    rw [exa_pat_union, Finset.mem_union] at h1
    refine h1.resolve_right fun h2 => ?_
    obtain ⟨α, hα, heα⟩ := Finset.mem_biUnion.1 he
    have h3 := ((h₁ α hα).2.2 e heα).1
    have h4 := exa_raw_sub hα (exa_cov_raw h𝒟 (exa_covInv_isCov heα) h3)
    have h5 := exa_pat_raw _ h2 (bondEnd1 e) (Finset.mem_insert_self _ _)
    have h6 := hfar _ h4 _ h5
    rw [torusSiteDist_self] at h6
    omega

/-- Admissibility of a union of separated families. -/
lemma exa_adm_union (h𝒟 : exa_Scales 𝒟) {Γ₁ Γ₂ : Finset (Atom m 𝒟.L)}
    (hfar : ∀ a ∈ exa_raws 𝒟 m Γ₁, ∀ b ∈ exa_raws 𝒟 m Γ₂, 𝒟.R' < torusSiteDist m a b)
    (h₁ : ∀ α ∈ Γ₁, exa_Ndeg α) (h₂ : ∀ α ∈ Γ₂, exa_Ndeg α) :
    𝒟.Adm m (Γ₁ ∪ Γ₂) ↔ 𝒟.Adm m Γ₁ ∧ 𝒟.Adm m Γ₂ := by
  have hfar' : ∀ a ∈ exa_raws 𝒟 m Γ₂, ∀ b ∈ exa_raws 𝒟 m Γ₁, 𝒟.R' < torusSiteDist m a b := fun a ha b hb => by
    rw [torusSiteDist_symm]; exact hfar b hb a ha
  constructor
  · exact fun h => ⟨exa_adm_half h𝒟 hfar h₁ h, exa_adm_half h𝒟 hfar' h₂ (by rwa [Finset.union_comm])⟩
  · rintro ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩
    have hsites : ∀ α ∈ Γ₁, ∀ β ∈ Γ₂, α.IsCov → β.IsCov → Disjoint α.covSites β.covSites := by
      intro α hα β hβ hcα hcβ
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h1 := hfar _ (exa_raw_sub hα (exa_cov_raw h𝒟 hcα hx)) _ (exa_raw_sub hβ (exa_cov_raw h𝒟 hcβ hx'))
      rw [torusSiteDist_self] at h1
      omega
    have hinvd : ∀ α ∈ Γ₁, ∀ β ∈ Γ₂, α.IsCov → β.IsCov → Disjoint α.covInv β.covInv := by
      intro α hα β hβ hcα hcβ
      rw [Finset.disjoint_left]
      intro e he he'
      exact Finset.disjoint_left.1 (hsites α hα β hβ hcα hcβ) ((h₁ α hα).2.2 e he).1 ((h₂ β hβ).2.2 e he').1
    refine ⟨fun α hα => ?_, fun α hα => ?_, fun α hα β hβ hcα hcβ hne => ?_, fun e he => ?_⟩
    · rw [exa_pat_union]
      rcases Finset.mem_union.1 hα with hα | hα
      · exact (exa_free_union h𝒟 hfar exa_pat_raw (exa_raw_sub hα)).2 (a1 α hα)
      · rw [Finset.union_comm]
        exact (exa_free_union h𝒟 hfar' exa_pat_raw (exa_raw_sub hα)).2 (b1 α hα)
    · rcases Finset.mem_union.1 hα with hα | hα
      · exact a2 α hα
      · exact b2 α hα
    · rcases Finset.mem_union.1 hα with hα | hα <;> rcases Finset.mem_union.1 hβ with hβ | hβ
      · exact a3 α hα β hβ hcα hcβ hne
      · exact ⟨hsites α hα β hβ hcα hcβ, hinvd α hα β hβ hcα hcβ⟩
      · exact ⟨(hsites β hβ α hα hcβ hcα).symm, (hinvd β hβ α hα hcβ hcα).symm⟩
      · exact b3 α hα β hβ hcα hcβ hne
    · rw [exa_cov_union] at he
      unfold GasData.inSeed
      rw [exa_pat_union, Finset.mem_union]
      rcases Finset.mem_union.1 he with he | he
      · exact Or.inl (a4 e he)
      · exact Or.inr (b4 e he)

variable (hD : exa_Reg 𝒟) (hm : 𝒟.Period m)
include hD hm

lemma exa_tauAg_refl {B : Finset (TorusSite m)} {Rad : ℕ} {τ : ℝ} (hτ : 𝒟.t' ≤ τ) {V V' : TorusConfig M m}
    (hV : ∀ Y, exa_reg B Rad Y → V' Y = V Y) : (exa_idSim hD.sc (hD.per m hm) B Rad).TauAg τ τ V V' :=
  exa_Sim.exa_tauAg hτ fun Y hY => hV Y (exa_id_zero.1 hY)

/-- **Families with disjoint complete supports factor.** -/
theorem exa_phi_mul {τ : ℝ} (hτ : 𝒟.t' ≤ τ) {Γ₁ Γ₂ : Finset (Atom m 𝒟.L)}
    (hdis : Disjoint (𝒟.hull m Γ₁) (𝒟.hull m Γ₂)) (V : TorusConfig M m) :
    𝒟.phi m τ (Γ₁ ∪ Γ₂) V = 𝒟.phi m τ Γ₁ V * 𝒟.phi m τ Γ₂ V := by
  have h𝒟 := hD.sc
  have hbud := h𝒟.budget
  have he := h𝒟.e_pos
  by_cases h₁ : ∀ α ∈ Γ₁, exa_Ndeg α
  swap
  · push Not at h₁
    obtain ⟨α, hα, h⟩ := h₁
    rw [exa_phi_deg hD hm hα h, exa_phi_deg hD hm (Finset.mem_union_left _ hα) h, zero_mul]
  by_cases h₂ : ∀ α ∈ Γ₂, exa_Ndeg α
  swap
  · push Not at h₂
    obtain ⟨α, hα, h⟩ := h₂
    rw [exa_phi_deg hD hm hα h, exa_phi_deg hD hm (Finset.mem_union_right _ hα) h, mul_zero]
  have hfar := exa_far hdis
  have hfar' : ∀ a ∈ exa_raws 𝒟 m Γ₂, ∀ b ∈ exa_raws 𝒟 m Γ₁, 𝒟.R' < torusSiteDist m a b := fun a ha b hb => by
    rw [torusSiteDist_symm]; exact hfar b hb a ha
  have hadm := exa_adm_union h𝒟 hfar h₁ h₂
  rw [exa_phi_eq _ _ h𝒟, exa_phi_eq _ _ h𝒟, exa_phi_eq _ _ h𝒟]
  by_cases hA : 𝒟.Adm m Γ₁ ∧ 𝒟.Adm m Γ₂
  swap
  · rw [ite_eq_right (fun h => hA (hadm.1 h))]
    rcases not_and_or.1 hA with h | h
    · rw [ite_eq_right h, zero_mul]
    · rw [ite_eq_right h, mul_zero]
  rw [ite_eq_left (hadm.2 hA), ite_eq_left hA.1, ite_eq_left hA.2, exa_pat_union, exa_cov_union]
  set P₁ := patOf Γ₁ with hP₁
  set P₂ := patOf Γ₂ with hP₂
  set Rad := 12 * exa_e 𝒟 with hRad
  -- the two families have no common atom
  have hΓ : Disjoint Γ₁ Γ₂ := by
    rw [Finset.disjoint_left]
    intro α hα hα'
    obtain ⟨Y, hY⟩ := (h₁ α hα).1
    have h1 := hfar _ (exa_raw_sub hα hY) _ (exa_raw_sub hα' hY)
    rw [torusSiteDist_self] at h1
    omega
  have hsep : exa_Sep P₁ P₂ := by
    intro s₁ hs₁ s₂ hs₂ z₁ hz₁ z₂ hz₂
    by_contra hd
    have h1 := hfar _ (exa_pat_raw s₁ hs₁ z₁ hz₁) _ (exa_pat_raw s₂ hs₂ z₂ hz₂)
    have h2 := exa_block_dist z₁ z₂
    have h3 := h𝒟.step
    have hL : 0 < 𝒟.L := NeZero.pos _
    have h4 : torusSiteDist m (blockOfFine m 𝒟.L z₁) (blockOfFine m 𝒟.L z₂) ≤ 3 * exa_e 𝒟 := by
      refine Nat.le_of_mul_le_mul_right ?_ hL
      calc _ ≤ torusSiteDist (m * 𝒟.L) z₁ z₂ + 2 * 𝒟.L := h2
        _ ≤ 3 * (40 * 𝒟.R + 2 * 𝒟.L) := by omega
        _ ≤ 3 * (exa_e 𝒟 * 𝒟.L) := Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    omega
  have hG : ∀ tag ω, exa_G 𝒟 m τ (P₁ ∪ P₂) (P₁ ∪ P₂) (Γ₁ ∪ Γ₂) (covBonds Γ₁ ∪ covBonds Γ₂) V tag ω =
      exa_G 𝒟 m τ (P₁ ∪ P₂) P₁ Γ₁ (covBonds Γ₁) V tag ω * exa_G 𝒟 m τ (P₁ ∪ P₂) P₂ Γ₂ (covBonds Γ₂) V tag ω := by
    intro tag ω
    unfold exa_G
    rw [exa_core_union hsep h𝒟 hA.1.2.2.2 hA.2.2.2.2, Finset.prod_union hΓ]
    ring
  simp only [hG]
  -- the patterns agree with their parts near the supports
  have hpat₁ : ∀ s z, z ∈ seedSites m 𝒟.L s →
      exa_reg (exa_raws 𝒟 m Γ₁) (Rad + 4 * exa_e 𝒟) (blockOfFine m 𝒟.L z) → (s ∈ P₁ ∪ P₂ ↔ s ∈ P₁) := by
    rintro s z hz ⟨b, hb, hd⟩
    rw [Finset.mem_union]
    refine or_iff_left fun hs => ?_
    have := hfar b hb _ (exa_pat_raw s hs z hz)
    omega
  have hpat₂ : ∀ s z, z ∈ seedSites m 𝒟.L s →
      exa_reg (exa_raws 𝒟 m Γ₂) (Rad + 4 * exa_e 𝒟) (blockOfFine m 𝒟.L z) → (s ∈ P₁ ∪ P₂ ↔ s ∈ P₂) := by
    rintro s z hz ⟨b, hb, hd⟩
    rw [Finset.mem_union]
    refine or_iff_right fun hs => ?_
    have := hfar' b hb _ (exa_pat_raw s hs z hz)
    omega
  have hreg : ∀ Y Y', exa_reg (exa_raws 𝒟 m Γ₁) Rad Y → exa_reg (exa_raws 𝒟 m Γ₂) Rad Y' →
      exa_e 𝒟 < torusSiteDist m Y Y' := by
    rintro Y Y' ⟨b, hb, hd⟩ ⟨b', hb', hd'⟩
    have h1 := hfar b hb b' hb'
    have h2 := torusSiteDist_triangle m b Y b'
    have h3 := torusSiteDist_triangle m Y Y' b'
    rw [torusSiteDist_symm m Y' b'] at h3
    omega
  have hloc : ∀ (Γ : Finset (Atom m 𝒟.L)) (P : Finset (Seed m 𝒟.L)), 𝒟.Adm m Γ →
      ∀ tag tag' ω ω', (∀ Y, exa_reg (exa_raws 𝒟 m Γ) Rad Y → tag' Y = tag Y) →
      (∀ x, exa_reg (exa_raws 𝒟 m Γ) Rad (blockOfFine m 𝒟.L x) → ω'.1 x = ω.1 x) →
      (∀ x, exa_reg (exa_raws 𝒟 m Γ) Rad (blockOfFine m 𝒟.L x) → ∀ a, ω'.2 (x, a) = ω.2 (x, a)) →
      exa_G 𝒟 m τ P (patOf Γ) Γ (covBonds Γ) V tag' ω' = exa_G 𝒟 m τ P (patOf Γ) Γ (covBonds Γ) V tag ω := by
    intro Γ P hΓ tag tag' ω ω' h1 h2 h3
    exact exa_G_same hD hm le_rfl (fun α hα => exa_raw_sub hα) exa_pat_raw hΓ.2.2.2
      ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => rfl, h2, h1, h3⟩ (exa_tauAg_refl hD hm hτ fun _ _ => rfl)
  -- factorization for fixed tags
  have hint : ∀ tag, ∫ ω, exa_G 𝒟 m τ (P₁ ∪ P₂) P₁ Γ₁ (covBonds Γ₁) V tag ω *
        exa_G 𝒟 m τ (P₁ ∪ P₂) P₂ Γ₂ (covBonds Γ₂) V tag ω ∂(exa_nu 𝒟 m (P₁ ∪ P₂)) =
      (∫ ω, exa_G 𝒟 m τ P₁ P₁ Γ₁ (covBonds Γ₁) V tag ω ∂(exa_nu 𝒟 m P₁)) *
        ∫ ω, exa_G 𝒟 m τ P₂ P₂ Γ₂ (covBonds Γ₂) V tag ω ∂(exa_nu 𝒟 m P₂) := by
    intro tag
    rw [← exa_int_same hD hm (B := exa_raws 𝒟 m Γ₁) (Rad := Rad) le_rfl (P := P₁) (P' := P₁ ∪ P₂)
        (fun α hα => exa_raw_sub hα) exa_pat_raw hA.1.2.2.2 hpat₁ (fun _ _ => rfl) (fun _ _ => rfl)
        (exa_tauAg_refl hD hm hτ fun _ _ => rfl),
      ← exa_int_same hD hm (B := exa_raws 𝒟 m Γ₂) (Rad := Rad) le_rfl (P := P₂) (P' := P₁ ∪ P₂)
        (fun α hα => exa_raw_sub hα) exa_pat_raw hA.2.2.2.2 hpat₂ (fun _ _ => rfl) (fun _ _ => rfl)
        (exa_tauAg_refl hD hm hτ fun _ _ => rfl)]
    refine exa_int_mul (κ := {x : TorusSite (m * 𝒟.L) // exa_reg (exa_raws 𝒟 m Γ₁) Rad (blockOfFine m 𝒟.L x)})
      (κ' := {x : TorusSite (m * 𝒟.L) // exa_reg (exa_raws 𝒟 m Γ₂) Rad (blockOfFine m 𝒟.L x)})
      (f := Subtype.val) (g := Subtype.val) Subtype.val_injective Subtype.val_injective (fun k l hkl => ?_)
      (hD.psd m _) (fun k l => ?_) (exa_G_meas' hD hm _ _ _ _ _ _ _) (exa_G_meas' hD hm _ _ _ _ _ _ _)
      (fun ω ω' h1 h2 => ?_) (fun ω ω' h1 h2 => ?_)
    · have h1 := hreg _ _ k.2 l.2
      rw [hkl, torusSiteDist_self] at h1
      omega
    · by_contra hne
      have h1 := hreg _ _ k.2 l.2
      have h2 := h𝒟.fine ((exa_winCov_supp 𝒟 m hne).1.trans (h𝒟.kr.trans (by omega)))
      omega
    · exact hloc Γ₁ _ hA.1 tag tag ω ω' (fun _ _ => rfl) (fun x hx => h1 ⟨x, hx⟩) fun x hx a => h2 ⟨x, hx⟩ a
    · exact hloc Γ₂ _ hA.2 tag tag ω ω' (fun _ _ => rfl) (fun x hx => h1 ⟨x, hx⟩) fun x hx a => h2 ⟨x, hx⟩ a
  simp only [hint]
  -- factorization of the tags
  refine exa_tag_mul 𝒟.spec.b_wt 𝒟.spec.hb_nonneg 𝒟.spec.hb_sum
    (κ := {Y : TorusSite m // exa_reg (exa_raws 𝒟 m Γ₁) Rad Y})
    (κ' := {Y : TorusSite m // exa_reg (exa_raws 𝒟 m Γ₂) Rad Y}) (c := Subtype.val) (d := Subtype.val)
    (fun k l hkl => ?_) Subtype.val_injective Subtype.val_injective (fun t t' h => ?_) (fun t t' h => ?_)
  · have h1 := hreg _ _ k.2 l.2
    rw [hkl, torusSiteDist_self] at h1
    omega
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact hloc Γ₁ _ hA.1 t t' ω ω (fun Y hY => h ⟨Y, hY⟩) (fun _ _ => rfl) fun _ _ _ => rfl
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact hloc Γ₂ _ hA.2 t t' ω ω (fun Y hY => h ⟨Y, hY⟩) (fun _ _ => rfl) fun _ _ _ => rfl

/-- **The two cutoffs agree**, if all bonds inside the support are good. -/
theorem exa_phi_good {Γ : Finset (Atom m 𝒟.L)} {V : TorusConfig M m} (hgood : GoodOnTorus M m 𝒟.t' (𝒟.hull m Γ) V) :
    𝒟.phi m (4 * 𝒟.t') Γ V = 𝒟.phi m 𝒟.t' Γ V := by
  have h𝒟 := hD.sc
  have hbud := h𝒟.budget
  have ht := h𝒟.t'_pos
  rw [exa_phi_eq _ _ h𝒟, exa_phi_eq _ _ h𝒟]
  refine if_ctx_congr Iff.rfl (fun hA => ?_) fun _ => rfl
  refine Finset.sum_congr rfl fun tag _ => congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
  have hsub : ∀ Y, exa_reg (exa_raws 𝒟 m Γ) (12 * exa_e 𝒟) Y → Y ∈ 𝒟.hull m Γ := by
    rintro Y ⟨b, hb, hd⟩
    obtain ⟨α, hα, hbα⟩ := Finset.mem_biUnion.1 hb
    exact Finset.mem_biUnion.2 ⟨α, hα, Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hbα, by omega⟩⟩
  exact exa_G_same hD hm (B := exa_raws 𝒟 m Γ) le_rfl (fun α hα => exa_raw_sub hα) exa_pat_raw hA.2.2.2
    ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    (exa_tauAg_good h𝒟 (hD.per m hm) (fun e h1 h2 => hgood e (hsub _ h1) (hsub _ h2)) hD.c0_pos le_rfl (by linarith))

end Mul

end PCMMassGap
