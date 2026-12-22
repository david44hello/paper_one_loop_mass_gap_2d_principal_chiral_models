-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactNormal30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the three weights

For a short load the sums over the connected families with complete support `X` and with complete support `X'` have
the same terms. So the three weights `oldW`, `restW`, `seedW` are carried along.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m']

/-- The family is a single old error with anchor `O`. -/
def exa_IsOldAt (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (O : TorusSite m) (Γ : Finset (Atom m 𝒟.L)) : Prop :=
  ∃ α, α.IsOld ∧ 𝒟.oldAnchor m α = O ∧ Γ = {α}

/-- The first weight as a sum over families. -/
lemma exa_oldW_eq (O : TorusSite m) (X : Finset (TorusSite m)) (s : ℕ) (V : TorusConfig M m) :
    𝒟.oldW m O X s V = ∑ Γ ∈ (𝒟.famsOf m X s).filter (exa_IsOldAt 𝒟 m O), 𝒟.phi m (4 * 𝒟.t') Γ V := by
  unfold GasData.oldW
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun α _ => ({α} : Finset (Atom m 𝒟.L))) (fun α hα => ?_) (fun α _ β _ hab => ?_)
    (fun Γ hΓ => ?_) (fun α _ => rfl)
  · obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hα
    exact Finset.mem_filter.2 ⟨h3, α, h1, h2, rfl⟩
  · exact Finset.singleton_injective hab
  · obtain ⟨h3, α, h1, h2, rfl⟩ := Finset.mem_filter.1 hΓ
    exact ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, rfl⟩

namespace exa_Fit

variable {S : exa_Sim 𝒟 m m'} {S' : exa_Sim 𝒟 m' m} {X : Finset (TorusSite m)} {X' : Finset (TorusSite m')}
  (h : exa_Fit S S' X X') (h' : exa_Fit S' S X' X) (hD : exa_Reg 𝒟) (hm : 𝒟.Period m) (hm' : 𝒟.Period m')
  {s : ℕ} (hs : IsShort m 𝒟.R' s) (hs' : IsShort m' 𝒟.R' s) {V : TorusConfig M m} {V' : TorusConfig M m'}
  (hV : ∀ Y ∈ X, V' (S.C Y) = V Y)

include h h' hD hm hm' hs hs' hV in
/-- **Sums over families are carried along.** -/
theorem sum_tr {τ : ℝ} (hτ : 𝒟.t' ≤ τ) (Q : Finset (Atom m 𝒟.L) → Prop) (Q' : Finset (Atom m' 𝒟.L) → Prop)
    (hQ : ∀ Γ ∈ 𝒟.famsOf m X s, (∀ α ∈ Γ, exa_Normal 𝒟 m α) → (Q Γ ↔ Q' (Γ.image S.at))) :
    ∑ Γ' ∈ (𝒟.famsOf m' X' s).filter Q', 𝒟.phi m' τ Γ' V' = ∑ Γ ∈ (𝒟.famsOf m X s).filter Q, 𝒟.phi m τ Γ V := by
  have hV' : ∀ Y' ∈ X', V (S'.C Y') = V' Y' := fun Y' hY' => by
    rw [← hV _ (h'.map hY'), h'.inv hY']
  have key : ∀ Γ ∈ 𝒟.famsOf m X s, 𝒟.phi m τ Γ V ≠ 0 → (∀ α ∈ Γ, exa_Normal 𝒟 m α) ∧
      Γ.image S.at ∈ 𝒟.famsOf m' X' s ∧ (Γ.image S.at).image S'.at = Γ ∧
        𝒟.phi m' τ (Γ.image S.at) V' = 𝒟.phi m τ Γ V := by
    intro Γ hΓ hne
    have hl : 𝒟.loadOf m Γ = s := (Finset.mem_filter.1 hΓ).2.2.2.2.2
    have h1 := exa_fam_normal hD hm hne (by rw [hl]; exact hs)
    have hN := fun α hα => (h1 α hα).1
    exact ⟨hN, h.fam_tr h' hD hN (by rw [hl]; exact hs') hm hm' hτ (fun α hα => (h1 α hα).2) hΓ hV⟩
  have key' : ∀ Γ' ∈ 𝒟.famsOf m' X' s, 𝒟.phi m' τ Γ' V' ≠ 0 → (∀ α ∈ Γ', exa_Normal 𝒟 m' α) ∧
      Γ'.image S'.at ∈ 𝒟.famsOf m X s ∧ (Γ'.image S'.at).image S.at = Γ' ∧
        𝒟.phi m τ (Γ'.image S'.at) V = 𝒟.phi m' τ Γ' V' := by
    intro Γ hΓ hne
    have hl : 𝒟.loadOf m' Γ = s := (Finset.mem_filter.1 hΓ).2.2.2.2.2
    have h1 := exa_fam_normal hD hm' hne (by rw [hl]; exact hs')
    have hN := fun α hα => (h1 α hα).1
    exact ⟨hN, h'.fam_tr h hD hN (by rw [hl]; exact hs) hm' hm hτ (fun α hα => (h1 α hα).2) hΓ hV'⟩
  symm
  refine Finset.sum_bij_ne_zero (fun Γ _ _ => Γ.image S.at) (fun Γ hΓ hne => ?_) (fun Γ₁ h₁ hn₁ Γ₂ h₂ hn₂ h12 => ?_)
    (fun Γ' hΓ' hne' => ?_) (fun Γ hΓ hne => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hΓ
    obtain ⟨k0, k1, k2, k3⟩ := key Γ h1 hne
    exact Finset.mem_filter.2 ⟨k1, (hQ Γ h1 k0).1 h2⟩
  · have k1 := (key Γ₁ (Finset.mem_filter.1 h₁).1 hn₁).2.2.1
    have k2 := (key Γ₂ (Finset.mem_filter.1 h₂).1 hn₂).2.2.1
    rw [← k1, ← k2, h12]
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hΓ'
    obtain ⟨k0, k1, k2, k3⟩ := key' Γ' h1 hne'
    have hne : 𝒟.phi m τ (Γ'.image S'.at) V ≠ 0 := by rw [k3]; exact hne'
    refine ⟨Γ'.image S'.at, Finset.mem_filter.2 ⟨k1, ?_⟩, hne, k2⟩
    rw [hQ _ k1 (key _ k1 hne).1, k2]
    exact h2
  · exact (key Γ (Finset.mem_filter.1 hΓ).1 hne).2.2.2.symm

include h hD hs' in
/-- Being a single old error is carried along. -/
lemma isOldAt_tr {O : TorusSite m} (hO : O ∈ X) {Γ : Finset (Atom m 𝒟.L)} (hΓ : Γ ∈ 𝒟.famsOf m X s)
    (hN : ∀ α ∈ Γ, exa_Normal 𝒟 m α) : exa_IsOldAt 𝒟 m O Γ ↔ exa_IsOldAt 𝒟 m' (S.C O) (Γ.image S.at) := by
  obtain ⟨-, hne, hc, hadm, hhull, hload⟩ := Finset.mem_filter.1 hΓ
  have hX : 𝒟.hull m Γ ⊆ X := hhull.le
  have hsh : IsShort m' 𝒟.R' (𝒟.loadOf m Γ) := by rw [hload]; exact hs'
  have hanc := fun α (hα : α ∈ Γ) => h.at_oldAnchor (fam_supp hX hα) (hN α hα) hD (fam_short hsh hα)
  constructor
  · rintro ⟨α, h1, h2, rfl⟩
    have hα := Finset.mem_singleton_self α
    refine ⟨S.at α, (at_isOld S α).2 h1, ?_, Finset.image_singleton _ _⟩
    rw [(hanc α hα h1).1, h2]
  · rintro ⟨α', h1, h2, h3⟩
    obtain ⟨α, hα⟩ := hne
    have h4 : S.at α = α' := Finset.mem_singleton.1 (h3 ▸ Finset.mem_image_of_mem _ hα)
    rw [← h4] at h1 h2
    have h5 := (at_isOld S α).1 h1
    refine ⟨α, h5, ?_, ?_⟩
    · rw [(hanc α hα h5).1] at h2
      exact h.injC (fam_supp hX hα (hanc α hα h5).2) hO h2
    · refine Finset.eq_singleton_iff_unique_mem.2 ⟨hα, fun β hβ => ?_⟩
      refine h.fam_inj hD hX hN hsh hβ hα ?_
      rw [h4]
      exact Finset.mem_singleton.1 (h3 ▸ Finset.mem_image_of_mem _ hβ)

include h hD hs' in
lemma isRest_tr {Γ : Finset (Atom m 𝒟.L)} (hΓ : Γ ∈ 𝒟.famsOf m X s) (hN : ∀ α ∈ Γ, exa_Normal 𝒟 m α) :
    𝒟.IsRest m Γ ↔ 𝒟.IsRest m' (Γ.image S.at) := by
  obtain ⟨-, hne, hc, hadm, hhull, hload⟩ := Finset.mem_filter.1 hΓ
  have hX : 𝒟.hull m Γ ⊆ X := hhull.le
  have hsh : IsShort m' 𝒟.R' (𝒟.loadOf m Γ) := by rw [hload]; exact hs'
  unfold GasData.IsRest
  rw [fam_outInv, Finset.image_eq_empty]
  refine and_congr Iff.rfl (and_congr ⟨?_, ?_⟩ (not_congr ⟨?_, ?_⟩))
  · rintro ⟨α, hα, h1⟩
    exact ⟨S.at α, Finset.mem_image_of_mem _ hα, fun hv => h1 ((at_isVac S α).1 hv)⟩
  · rintro ⟨α', hα', h1⟩
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hα'
    exact ⟨α, hα, fun hv => h1 ((at_isVac S α).2 hv)⟩
  · rintro ⟨α, h1, rfl⟩
    exact ⟨S.at α, (at_isOld S α).2 h1, Finset.image_singleton _ _⟩
  · rintro ⟨α', h1, h3⟩
    obtain ⟨α, hα⟩ := hne
    have h4 : S.at α = α' := Finset.mem_singleton.1 (h3 ▸ Finset.mem_image_of_mem _ hα)
    rw [← h4] at h1
    refine ⟨α, (at_isOld S α).1 h1, Finset.eq_singleton_iff_unique_mem.2 ⟨hα, fun β hβ => ?_⟩⟩
    refine h.fam_inj hD hX hN hsh hβ hα ?_
    rw [h4]
    exact Finset.mem_singleton.1 (h3 ▸ Finset.mem_image_of_mem _ hβ)

/-- The output bonds of a family lie in its complete support. -/
lemma outInv_mem {Γ : Finset (Atom m 𝒟.L)} {e : TorusBond m} (he : e ∈ outInv Γ) :
    bondEnd1 e ∈ 𝒟.hull m Γ ∧ bondEnd2 e ∈ 𝒟.hull m Γ := by
  obtain ⟨α, hα, h1⟩ := Finset.mem_biUnion.1 he
  have key : ∀ Y ∈ 𝒟.raw m α, Y ∈ 𝒟.hull m Γ := fun Y hY => exa_supp_hull hα
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, Y, hY, (torusSiteDist_self m _).le.trans (Nat.zero_le _)⟩)
  cases α with
  | seed s₀ =>
    rcases s₀ with b | Y | b
    · exact absurd h1 (Finset.notMem_empty e)
    · exact absurd h1 (Finset.notMem_empty e)
    · obtain rfl : e = b := Finset.mem_singleton.1 h1
      have h2 : ∀ Y ∈ ({bondEnd1 e, bondEnd2 e} : Finset (TorusSite m)), Y ∈ 𝒟.raw m (.seed (.inr (.inr e))) := by
        intro Y hY
        refine Finset.mem_image.2 ⟨blockCorner m 𝒟.L Y, exa_Sim.exa_mem_outSeed.2 ?_, vac_blockOf_corner Y⟩
        rw [vac_blockOf_corner]; exact hY
      exact ⟨key _ (h2 _ (Finset.mem_insert_self _ _)),
        key _ (h2 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  | _ => exact absurd h1 (Finset.notMem_empty e)

include h in
/-- Sets of bonds in the region with the same image are equal. -/
lemma image_bC_inj {D₁ D₂ : Finset (TorusBond m)} (h₁ : ∀ e ∈ D₁, bondEnd1 e ∈ X) (h₂ : ∀ e ∈ D₂, bondEnd1 e ∈ X)
    (h12 : D₁.image S.bC = D₂.image S.bC) : D₁ = D₂ := by
  have key : ∀ {D₁ D₂ : Finset (TorusBond m)}, (∀ e ∈ D₁, bondEnd1 e ∈ X) → (∀ e ∈ D₂, bondEnd1 e ∈ X) →
      D₁.image S.bC = D₂.image S.bC → D₁ ⊆ D₂ := by
    intro D₁ D₂ h₁ h₂ h12 e he
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 (h12 ▸ Finset.mem_image_of_mem S.bC he)
    rwa [h.bC_injX (h₂ f hf) (h₁ e he) hfe] at hf
  exact Finset.Subset.antisymm (key h₁ h₂ h12) (key h₂ h₁ h12.symm)

omit [NeZero m] [NeZero m'] in
lemma chord_pair [NeZero m] (V : TorusConfig M m) (e : TorusBond m) {a b : TorusSite m}
    (hab : ({bondEnd1 e, bondEnd2 e} : Finset (TorusSite m)) = {a, b}) :
    torusBondChord M m V e = M.chordDist (V a) (V b) := by
  have h1 : ({bondEnd1 e, bondEnd2 e} : Set (TorusSite m)) = {a, b} := by
    rw [← Finset.coe_pair, ← Finset.coe_pair, hab]
  change M.chordDist (V (bondEnd1 e)) (V (bondEnd2 e)) = _
  rcases Set.pair_eq_pair_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3]; exact chordDist_comm_cov M _ _

include h h' hV in
/-- The bad bonds of the region are carried along. -/
lemma bad_tr (t : ℝ) : (badBonds M m' t V').filter (fun e => bondEnd1 e ∈ X' ∧ bondEnd2 e ∈ X') =
    ((badBonds M m t V).filter fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X).image S.bC := by
  have hchord : ∀ e : TorusBond m, bondEnd1 e ∈ X → bondEnd2 e ∈ X →
      torusBondChord M m' V' (S.bC e) = torusBondChord M m V e := fun e h1 h2 => by
    rw [chord_pair V' (S.bC e) (h.bC_ends h1 h2), hV _ h1, hV _ h2]
    rfl
  have hends : ∀ e : TorusBond m, bondEnd1 e ∈ X → bondEnd2 e ∈ X →
      bondEnd1 (S.bC e) ∈ X' ∧ bondEnd2 (S.bC e) ∈ X' := fun e h1 h2 => by
    have h3 : ({bondEnd1 (S.bC e), bondEnd2 (S.bC e)} : Finset (TorusSite m')) ⊆ X' := by
      rw [h.bC_ends h1 h2]
      intro Y hY
      rcases Finset.mem_insert.1 hY with rfl | hY
      · exact h.map h1
      · rw [Finset.mem_singleton.1 hY]; exact h.map h2
    exact ⟨h3 (Finset.mem_insert_self _ _), h3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hbad : ∀ {n : ℕ} [NeZero n] (U : TorusConfig M n) (e : TorusBond n), e ∈ badBonds M n t U ↔
      t < torusBondChord M n U e := fun U e => by unfold badBonds; simp
  ext e'
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := h'.bC_inv h2 h3
    have h5 : bondEnd1 (S'.bC e') ∈ X ∧ bondEnd2 (S'.bC e') ∈ X := by
      have h3 : ({bondEnd1 (S'.bC e'), bondEnd2 (S'.bC e')} : Finset (TorusSite m)) ⊆ X := by
        rw [h'.bC_ends h2 h3]
        intro Y hY
        rcases Finset.mem_insert.1 hY with rfl | hY
        · exact h'.map h2
        · rw [Finset.mem_singleton.1 hY]; exact h'.map h3
      exact ⟨h3 (Finset.mem_insert_self _ _), h3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    refine ⟨S'.bC e', Finset.mem_filter.2 ⟨?_, h5⟩, h4⟩
    rw [hbad] at h1 ⊢
    rw [← hchord _ h5.1 h5.2, h4]
    exact h1
  · rintro ⟨e, he, rfl⟩
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 he
    refine ⟨?_, hends e h2 h3⟩
    rw [hbad] at h1 ⊢
    rwa [hchord e h2 h3]

/-! ### The three weights -/

include hD in
lemma tau4 : 𝒟.t' ≤ 4 * 𝒟.t' := by have := hD.sc.t'_pos; linarith

include h h' hD hm hm' hs hs' hV in
theorem oldW_tr {O : TorusSite m} (hO : O ∈ X) : 𝒟.oldW m' (S.C O) X' s V' = 𝒟.oldW m O X s V := by
  rw [exa_oldW_eq, exa_oldW_eq]
  exact h.sum_tr h' hD hm hm' hs hs' hV (tau4 hD) _ _ fun Γ hΓ hN => h.isOldAt_tr hD hs' hO hΓ hN

include h h' hD hm hm' hs hs' hV in
theorem restW_tr {O : TorusSite m} (hO : O ∈ X) : 𝒟.restW m' (S.C O) X' s V' = 𝒟.restW m O X s V := by
  unfold GasData.restW
  rw [ite_eq_left (h.map hO), ite_eq_left hO, h.sum_tr h' hD hm hm' hs hs' hV (tau4 hD) (𝒟.IsRest m) (𝒟.IsRest m')
    fun Γ hΓ hN => h.isRest_tr hD hs' hΓ hN, h.image_eq h', Finset.card_image_of_injOn fun a ha b hb hab =>
      h.injC ha hb hab]

include h h' hD hm hm' hs hs' hV in
theorem seedW_tr {D : Finset (TorusBond m)} (hDX : ∀ e ∈ D, bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) :
    𝒟.seedW m' X' (D.image S.bC) s V' = 𝒟.seedW m X D s V := by
  unfold GasData.seedW
  refine if_congr (and_congr Finset.image_nonempty ?_) ?_ rfl
  · rw [h.bad_tr h' hV]
    exact ⟨fun h1 => h.image_bC_inj (fun e he => (Finset.mem_filter.1 he).2.1) (fun e he => (hDX e he).1) h1,
      fun h1 => by rw [h1]⟩
  · have key := h.sum_tr h' hD hm hm' hs hs' hV le_rfl (fun Γ => outInv Γ = D) (fun Γ => outInv Γ = D.image S.bC)
      fun Γ hΓ _ => by
        rw [fam_outInv]
        have hhull := (Finset.mem_filter.1 hΓ).2.2.2.2.1
        exact ⟨fun h1 => by rw [h1], fun h1 => h.image_bC_inj (fun e he => hhull ▸ (outInv_mem he).1)
          (fun e he => (hDX e he).1) h1⟩
    convert key

end exa_Fit

end PCMMassGap
