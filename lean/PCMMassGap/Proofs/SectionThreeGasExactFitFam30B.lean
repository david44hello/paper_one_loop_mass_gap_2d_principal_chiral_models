-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactFitLoad30B
public import PCMMassGap.Proofs.SectionThreeGasExactSplit30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the connected families

A connected family with complete support `X` and short load, whose atoms are normal, is carried to a connected
family with complete support `X'`, with the same load and the same weight (`exa_Fit.fam_tr`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m']

lemma exa_base_le_load (α : Atom m 𝒟.L) : 𝒟.baseLoad m α ≤ 𝒟.load m α := by
  unfold GasData.load; split_ifs <;> omega

lemma exa_load_le {Γ : Finset (Atom m 𝒟.L)} {α : Atom m 𝒟.L} (hα : α ∈ Γ) : 𝒟.load m α ≤ 𝒟.loadOf m Γ :=
  Finset.single_le_sum (f := 𝒟.load m) (fun _ _ => Nat.zero_le _) hα

lemma exa_short_le {n R s s' : ℕ} (h : s' ≤ s) (hs : IsShort n R s) : IsShort n R s' := by
  unfold IsShort at *
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) hs

lemma exa_supp_hull {Γ : Finset (Atom m 𝒟.L)} {α : Atom m 𝒟.L} (hα : α ∈ Γ) : 𝒟.supp m α ⊆ 𝒟.hull m Γ :=
  Finset.subset_biUnion_of_mem (𝒟.supp m) hα

namespace exa_Fit

variable {S : exa_Sim 𝒟 m m'} {S' : exa_Sim 𝒟 m' m} {X : Finset (TorusSite m)} {X' : Finset (TorusSite m')}
  (h : exa_Fit S S' X X') (h' : exa_Fit S' S X' X) (hD : exa_Reg 𝒟)
  {Γ : Finset (Atom m 𝒟.L)} (hX : 𝒟.hull m Γ ⊆ X) (hN : ∀ α ∈ Γ, exa_Normal 𝒟 m α)
  (hs' : IsShort m' 𝒟.R' (𝒟.loadOf m Γ))

include hX in
lemma fam_supp {α : Atom m 𝒟.L} (hα : α ∈ Γ) : 𝒟.supp m α ⊆ X := (exa_supp_hull hα).trans hX

include hs' in
lemma fam_short {α : Atom m 𝒟.L} (hα : α ∈ Γ) : IsShort m' 𝒟.R' (𝒟.baseLoad m α) :=
  exa_short_le ((exa_base_le_load α).trans (exa_load_le hα)) hs'

include h hD hX hN hs' in
lemma fam_inv : (Γ.image S.at).image S'.at = Γ := by
  rw [Finset.image_image]
  refine (Finset.image_congr fun α hα => ?_).trans Finset.image_id
  exact h.at_inv (fam_supp hX hα) (hN α hα) hD (fam_short hs' hα)

include h hD hX hN hs' in
lemma fam_inj : Set.InjOn S.at (Γ : Set (Atom m 𝒟.L)) := fun α hα β hβ hab => by
  rw [← h.at_inv (fam_supp hX hα) (hN α hα) hD (fam_short hs' hα),
    ← h.at_inv (fam_supp hX hβ) (hN β hβ) hD (fam_short hs' hβ), hab]

omit [NeZero m] [NeZero m'] in
lemma fam_pat [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m') (Γ : Finset (Atom m 𝒟.L)) :
    patOf (Γ.image S.at) = (patOf Γ).image S.sd := by
  ext s'
  rw [exa_mem_pat, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨α, hα, h1⟩
    obtain ⟨s, rfl, hs⟩ := (at_seed_iff S α s').1 h1
    exact ⟨s, exa_mem_pat.2 hα, hs⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨.seed s, exa_mem_pat.1 hs, rfl⟩

omit [NeZero m] [NeZero m'] in
lemma fam_outInv [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m') (Γ : Finset (Atom m 𝒟.L)) :
    outInv (Γ.image S.at) = (outInv Γ).image S.bC := by
  unfold outInv
  rw [Finset.image_biUnion, Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun α _ => at_invB S α

include h hD hX hN hs' in
lemma fam_cov : covBonds (Γ.image S.at) = (covBonds Γ).image S.bF := by
  unfold covBonds
  rw [Finset.image_biUnion, Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun α hα => h.at_covInv (fam_supp hX hα) (hN α hα) hD (fam_short hs' hα)

include h h' hD hX hN hs' in
lemma fam_hull : 𝒟.hull m' (Γ.image S.at) = (𝒟.hull m Γ).image S.C := by
  unfold GasData.hull
  rw [Finset.image_biUnion, Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun α hα => h.at_supp h' (fam_supp hX hα) (hN α hα) hD (fam_short hs' hα)

include h h' hD hX hN hs' in
lemma fam_load : 𝒟.loadOf m' (Γ.image S.at) = 𝒟.loadOf m Γ := by
  unfold GasData.loadOf
  rw [Finset.sum_image (h.fam_inj hD hX hN hs')]
  exact Finset.sum_congr rfl fun α hα => h.at_load h' (fam_supp hX hα) (hN α hα) hD (fam_short hs' hα)

include h h' hD hX hN hs' in
lemma fam_conn (hc : IsSuppConnected (𝒟.supp m) Γ) : IsSuppConnected (𝒟.supp m') (Γ.image S.at) := by
  intro α' hα' β' hβ'
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hα'
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hβ'
  refine Relation.ReflTransGen.lift S.at (fun a b hab => ?_) _ _ (hc α hα β hβ)
  obtain ⟨ha, hb, hd⟩ := hab
  refine ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, fun hdis => hd ?_⟩
  rw [h.at_supp h' (fam_supp hX ha) (hN a ha) hD (fam_short hs' ha),
    h.at_supp h' (fam_supp hX hb) (hN b hb) hD (fam_short hs' hb)] at hdis
  exact Finset.disjoint_left.2 fun Y hY hY' => Finset.disjoint_left.1 hdis (Finset.mem_image_of_mem _ hY)
    (Finset.mem_image_of_mem _ hY')

include hX in
lemma fam_seed {s : Seed m 𝒟.L} (hs : s ∈ patOf Γ) {z : TorusSite (m * 𝒟.L)} (hz : z ∈ seedSites m 𝒟.L s) :
    exa_Core 𝒟 X (blockOfFine m 𝒟.L z) :=
  raw_core (fam_supp hX (exa_mem_pat.1 hs)) (Finset.mem_image_of_mem _ hz)

include h hD hX hN hs' in
/-- Admissible families are carried to admissible families. -/
lemma fam_adm (hdeg : ∀ α ∈ Γ, exa_Ndeg (𝒟 := 𝒟) α) (hadm : 𝒟.Adm m Γ) : 𝒟.Adm m' (Γ.image S.at) := by
  obtain ⟨h1, h2, h3, h4⟩ := hadm
  have hsites : ∀ α ∈ Γ, (S.at α).covSites = α.covSites.image S.F := fun α hα =>
    h.at_covSites (fam_supp hX hα) (hN α hα) hD (fam_short hs' hα)
  have hinv : ∀ α ∈ Γ, (S.at α).covInv = α.covInv.image S.bF := fun α hα =>
    h.at_covInv (fam_supp hX hα) (hN α hα) hD (fam_short hs' hα)
  have hdeep : ∀ α ∈ Γ, α.IsCov → ∀ x ∈ α.covSites, S.D 0 x := fun α hα hc x hx =>
    h.In (Nat.zero_le _) (raw_core (fam_supp hX hα) (exa_cov_raw hD.sc hc hx))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α' hα'
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hα'
    rw [fam_pat]
    refine h.at_free (fam_supp hX hα) (exa_Sim.exa_cp_ag fun s hs z hz => ?_) (h1 α hα)
    exact h.In (by norm_num) (fam_seed hX hs hz)
  · intro α' hα' hc
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hα'
    have h5 := h2 α hα ((at_isCov S α).1 hc)
    rw [hsites α hα, hinv α hα]
    exact ⟨h5.1.image _, h5.2.image _⟩
  · intro α' hα' β' hβ' hcα hcβ hne
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hα'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hβ'
    have kα := (at_isCov S α).1 hcα
    have kβ := (at_isCov S β).1 hcβ
    have h5 := h3 α hα β hβ kα kβ fun hab => hne (by rw [hab])
    rw [hsites α hα, hinv α hα, hsites β hβ, hinv β hβ]
    constructor
    · refine Finset.disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hy'
      obtain rfl := S.injF (hdeep β hβ kβ b hb) (hdeep α hα kα a ha) hab
      exact Finset.disjoint_left.1 h5.1 ha hb
    · refine Finset.disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hy'
      have ka := hdeep α hα kα _ ((hdeg α hα).2.2 a ha).1
      have kb := hdeep β hβ kβ _ ((hdeg β hβ).2.2 b hb).1
      obtain rfl := exa_Sim.exa_bF_inj kb ka hab
      exact Finset.disjoint_left.1 h5.2 ha hb
  · intro e' he'
    rw [h.fam_cov hD hX hN hs'] at he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
    rw [fam_pat]
    exact Finset.mem_image.2 ⟨.inl e, h4 e he, rfl⟩

include h h' hD hN hs' in
/-- **Transport of a connected family.** -/
theorem fam_tr (hm : 𝒟.Period m) (hm' : 𝒟.Period m') {τ : ℝ} (hτ : 𝒟.t' ≤ τ) (hdeg : ∀ α ∈ Γ, exa_Ndeg (𝒟 := 𝒟) α)
    {s : ℕ} (hΓ : Γ ∈ 𝒟.famsOf m X s) {V : TorusConfig M m} {V' : TorusConfig M m'}
    (hV : ∀ Y ∈ X, V' (S.C Y) = V Y) :
    Γ.image S.at ∈ 𝒟.famsOf m' X' s ∧ (Γ.image S.at).image S'.at = Γ ∧
      𝒟.phi m' τ (Γ.image S.at) V' = 𝒟.phi m τ Γ V := by
  obtain ⟨-, hne, hc, hadm, hhull, hload⟩ := Finset.mem_filter.1 hΓ
  have hX : 𝒟.hull m Γ ⊆ X := hhull.le
  have hadm' := h.fam_adm hD hX hN hs' hdeg hadm
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hne.image _, h.fam_conn h' hD hX hN hs' hc, hadm', ?_, ?_⟩,
    h.fam_inv hD hX hN hs', ?_⟩
  · rw [h.fam_hull h' hD hX hN hs', hhull, h.image_eq h']
  · rw [h.fam_load h' hD hX hN hs', hload]
  · refine exa_Sim.exa_phi_tr hD hm hm' hτ hadm hadm' (h.fam_inj hD hX hN hs') (fam_pat S Γ)
      (h.fam_cov hD hX hN hs') (fun α hα Y hY => h.In (by norm_num) (raw_core (fam_supp hX hα) hY))
      (fun α hα => h.at_ok (fam_supp hX hα) (hN α hα) hD (fam_short hs' hα)) fun Y hY => hV Y (h.mem hY)

end exa_Fit

end PCMMassGap
