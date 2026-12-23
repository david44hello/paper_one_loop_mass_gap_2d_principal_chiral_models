-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactCore30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the core factor
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

lemma exa_seedSites_nonempty {n : ℕ} {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} [NeZero n] (s : Seed n 𝒟.L) :
    (seedSites n 𝒟.L s).Nonempty := by
  rcases s with e | Y | e
  · exact ⟨_, Finset.mem_insert_self _ _⟩
  · exact ⟨blockCorner n 𝒟.L Y, exa_Sim.exa_mem_block.2 (vac_blockOf_corner Y)⟩
  · exact ⟨blockCorner n 𝒟.L (bondEnd1 e), Finset.mem_union_left _
      (exa_Sim.exa_mem_block.2 (vac_blockOf_corner _))⟩

lemma exa_ite_and {A B C : Prop} {_ : Decidable A} {_ : Decidable B} {_ : Decidable C} (h : C ↔ A ∧ B) (v : ℝ) :
    (if C then v else 0) = if A then (if B then v else 0) else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [h, hA, hB]

lemma exa_seed_near' {n : ℕ} {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} [NeZero n] {C : Finset (Seed n 𝒟.L)}
    {s : Seed n 𝒟.L} (hs : s ∈ C) {r : ℝ} (hr : 0 ≤ r) : 𝒟.near n C r (seedSites n 𝒟.L s) := by
  obtain ⟨z, hz⟩ := exa_seedSites_nonempty (𝒟 := 𝒟) s
  exact ⟨s, hs, z, hz, z, hz, by rw [torusL1Dist_self]; positivity⟩

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] {S : exa_Sim 𝒟 m m'}
  {P : Finset (Seed m 𝒟.L)} {P' : Finset (Seed m' 𝒟.L)} {V : TorusConfig M m} {V' : TorusConfig M m'}
  {u : TorusConfig M (m * 𝒟.L)} {u' : TorusConfig M (m' * 𝒟.L)} {Z : GasData.Field M m 𝒟.L}
  {Z' : GasData.Field M m' 𝒟.L} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {tag' : TorusSite m' → Fin 𝒟.L × Fin 𝒟.L}
  {Cp : Finset (Seed m 𝒟.L)}

/-- The sites of the image of a seed. -/
lemma exa_sd_image {s : Seed m 𝒟.L} (h : ∀ z ∈ seedSites m 𝒟.L s, S.D 1 z) :
    seedSites m' 𝒟.L (S.sd s) = (seedSites m 𝒟.L s).image S.F := by
  ext x'
  constructor
  · intro hx'
    rcases s with e | Y | e
    · have h1 := h _ (Finset.mem_insert_self _ _)
      have h2 := h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h3 : seedSites m' 𝒟.L (S.sd (.inl e)) = {S.F (bondEnd1 e), S.F (bondEnd2 e)} :=
        S.exa_bF_ends (S.exa_Dmono (by omega) h1) (S.exa_Dmono (by omega) h2)
      rw [h3] at hx'
      rcases Finset.mem_insert.1 hx' with rfl | h
      · exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.1 h]
        exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · have h1 := h (blockCorner m 𝒟.L Y) (exa_mem_block.2 (vac_blockOf_corner Y))
      have h2 : S.In 0 Y := by
        have := S.exa_Dmono (Nat.zero_le 1) h1
        unfold D at this; rwa [vac_blockOf_corner] at this
      exact (exa_blockSites_image h2) ▸ hx'
    · have hY : ∀ Y ∈ ({bondEnd1 e, bondEnd2 e} : Finset (TorusSite m)), S.In 0 Y := by
        intro Y hY
        have h1 := h (blockCorner m 𝒟.L Y) (exa_mem_outSeed.2 (by rwa [vac_blockOf_corner]))
        have := S.exa_Dmono (Nat.zero_le 1) h1
        unfold D at this; rwa [vac_blockOf_corner] at this
      have h1 := exa_mem_outSeed.1 hx'
      rw [S.exa_bC_ends (hY _ (Finset.mem_insert_self _ _))
        (hY _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))] at h1
      have key : ∀ Y ∈ ({bondEnd1 e, bondEnd2 e} : Finset (TorusSite m)), blockOfFine m' 𝒟.L x' = S.C Y →
          x' ∈ (seedSites m 𝒟.L (.inr (.inr e))).image S.F := by
        intro Y hYe hY'
        obtain ⟨x, hx, rfl⟩ := S.exa_surjB (hY Y hYe) hY'
        exact Finset.mem_image_of_mem _ (exa_mem_outSeed.2 (by rwa [hx]))
      rcases Finset.mem_insert.1 h1 with h1 | h1
      · exact key _ (Finset.mem_insert_self _ _) h1
      · exact key _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_singleton.1 h1)
  · intro hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    exact S.exa_sd_sites hx (h x hx)

variable (hC : ∀ s ∈ Cp, ∀ z ∈ seedSites m 𝒟.L s, S.D 12 z)
include hC

lemma exa_cp_ag : S.AgP Cp (Cp.image S.sd) := by
  intro s z hz hzD
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s₁, hs₁, h1⟩
    obtain ⟨w, hw⟩ := exa_seedSites_nonempty (𝒟 := 𝒟) s₁
    rwa [← S.exa_sd_inj hw hz (S.exa_Dmono (by omega) (hC s₁ hs₁ w hw)) hzD h1]
  · exact fun h => ⟨s, h, rfl⟩

omit hC in
lemma exa_dist_of {n : ℕ} [NeZero n] {r : ℝ} (hr : r ≤ 40) {x z : TorusSite (n * 𝒟.L)}
    (h : torusL1Dist (n * 𝒟.L) x z ≤ r * 𝒟.R) : torusSiteDist (n * 𝒟.L) x z ≤ 40 * 𝒟.R := by
  rw [exa_L1] at h
  have h1 : r * (𝒟.R : ℝ) ≤ 40 * 𝒟.R := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
  exact_mod_cast h.trans h1

lemma exa_near_D {r : ℝ} (hr : r ≤ 40) {B : Finset (TorusSite (m * 𝒟.L))} (hn : 𝒟.near m Cp r B) :
    ∃ x ∈ B, S.D 11 x := by
  obtain ⟨s, hs, x, hx, z, hz, hd⟩ := hn
  refine ⟨x, hx, S.exa_stepD (hC s hs z hz) ?_⟩
  rw [torusSiteDist_symm]; exact exa_dist_of hr hd

lemma exa_near_surj {r : ℝ} (hr : r ≤ 40) {B' : Finset (TorusSite (m' * 𝒟.L))}
    (hn : 𝒟.near m' (Cp.image S.sd) r B') : ∃ x, S.D 11 x ∧ S.F x ∈ B' := by
  obtain ⟨s', hs', x', hx', z', hz', hd⟩ := hn
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
  rw [exa_sd_image fun z hz => S.exa_Dmono (by omega) (hC s hs z hz)] at hz'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
  have h1 := exa_dist_of hr hd
  rw [torusSiteDist_symm] at h1
  obtain ⟨x, hx, rfl, -⟩ := S.exa_surjD (hC s hs z hz) h1
  exact ⟨x, hx, hx'⟩

/-! ### 1. Products over bonds and blocks -/

lemma exa_coreE_tr {q : TorusConfig M (m * 𝒟.L)} {q' : TorusConfig M (m' * 𝒟.L)} (hq : S.AgF 6 q q')
    {cb : Finset (TorusBond (m * 𝒟.L))} (hcb : ∀ e ∈ cb, 𝒟.inSeed m Cp e) :
    ∏ e, exa_coreE 𝒟 m' (Cp.image S.sd) (cb.image S.bF) q' e = ∏ e, exa_coreE 𝒟 m Cp cb q e := by
  have hag := exa_cp_ag hC
  have hne : ∀ {n : ℕ} [NeZero n] {C : Finset (Seed n 𝒟.L)} {cb : Finset (TorusBond (n * 𝒟.L))}
      {q : TorusConfig M (n * 𝒟.L)} {e : TorusBond (n * 𝒟.L)}, exa_coreE 𝒟 n C cb q e ≠ 1 →
      𝒟.near n C 14 (seedSites n 𝒟.L (.inl e)) := by
    intro n _ C cb q e h
    unfold exa_coreE at h
    by_cases h1 : 𝒟.inSeed n C e
    · exact exa_seed_near' h1 (by norm_num)
    · by_contra h2
      simp [h1, h2] at h
  symm
  refine exa_prod_tr (fun e => S.D 10 (bondEnd1 e) ∧ S.D 10 (bondEnd2 e)) S.bF _ _
    (fun e f he hf h => exa_bF_inj (S.exa_Dmono (by omega) he.1) (S.exa_Dmono (by omega) hf.1) h)
    (fun e he => ?_) (fun e' he' => ?_) (fun e he => ?_)
  · obtain ⟨x, hx, hxD⟩ := exa_near_D hC (by norm_num) (hne he)
    exact S.exa_ends_D hxD hx
  · obtain ⟨x, hxD, hx⟩ := exa_near_surj hC (by norm_num) (hne he')
    obtain ⟨e, he, hxe⟩ := S.exa_bF_surj hxD hx (by omega)
    exact ⟨e, S.exa_ends_D hxD hxe, he⟩
  · have hB : ∀ x ∈ seedSites m 𝒟.L (.inl e), S.D 10 x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | h
      · exact he.1
      · rw [Finset.mem_singleton.1 h]; exact he.2
    have h1 : 𝒟.inSeed m' (Cp.image S.sd) (S.bF e) ↔ 𝒟.inSeed m Cp e :=
      exa_inSeed hag (S.exa_Dmono (by omega) he.1)
    have h2 : 𝒟.near m' (Cp.image S.sd) 14 (seedSites m' 𝒟.L (.inl (S.bF e))) ↔
        𝒟.near m Cp 14 (seedSites m 𝒟.L (.inl e)) := by
      rw [show (.inl (S.bF e) : Seed m' 𝒟.L) = S.sd (.inl e) from rfl,
        exa_sd_image fun z hz => S.exa_Dmono (by omega) (hB z hz)]
      exact exa_near_iff hag (by norm_num) (k := 10) (by omega) hB
    have h3 : S.bF e ∈ cb.image S.bF ↔ e ∈ cb := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨f, hf, hfe⟩
        have hfD := hC _ (hcb f hf) f.1 (Finset.mem_insert_self _ _)
        rwa [← exa_bF_inj (S.exa_Dmono (by omega) hfD) (S.exa_Dmono (by omega) he.1) hfe]
      · exact fun h => ⟨e, h, rfl⟩
    unfold exa_coreE
    rw [exa_chord_bF hq (S.exa_Dmono (by omega) he.1) (S.exa_Dmono (by omega) he.2)]
    simp only [h1, h2, h3]

lemma exa_coreO_tr (hwt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p)
    {q : TorusConfig M (m * 𝒟.L)} {q' : TorusConfig M (m' * 𝒟.L)} (hq : S.AgF 6 q q') (hV : S.AgC 0 V V')
    (ht : S.AgT tag tag') :
    ∏ Y, exa_coreO 𝒟 m' (Cp.image S.sd) V' q' tag' Y = ∏ Y, exa_coreO 𝒟 m Cp V q tag Y := by
  have hag := exa_cp_ag hC
  have hne : ∀ {n : ℕ} [NeZero n] {C : Finset (Seed n 𝒟.L)} {V : TorusConfig M n}
      {q : TorusConfig M (n * 𝒟.L)} {tag : TorusSite n → Fin 𝒟.L × Fin 𝒟.L} {Y : TorusSite n},
      exa_coreO 𝒟 n C V q tag Y ≠ 1 → 𝒟.near n C 14 (blockSites n 𝒟.L Y) := by
    intro n _ C V q tag Y h
    unfold exa_coreO at h
    by_cases h1 : (.inr (.inl Y) : Seed n 𝒟.L) ∈ C
    · exact exa_seed_near' h1 (by norm_num)
    · by_contra h2
      simp [h1, h2] at h
  symm
  refine exa_prod_tr (fun Y => S.In 10 Y) S.C _ _
    (fun e f he hf h => S.injC (S.exa_mono (by omega) he) (S.exa_mono (by omega) hf) h)
    (fun Y hY => ?_) (fun Y' hY' => ?_) (fun Y hY => ?_)
  · obtain ⟨x, hx, hxD⟩ := exa_near_D hC (by norm_num) (hne hY)
    rw [← exa_mem_block.1 hx]; exact S.exa_mono (by omega) hxD
  · obtain ⟨x, hxD, hx⟩ := exa_near_surj hC (by norm_num) (hne hY')
    exact ⟨blockOfFine m 𝒟.L x, S.exa_mono (by omega) hxD, by rw [← S.exa_blk hxD, exa_mem_block.1 hx]⟩
  · have h1 : (.inr (.inl (S.C Y)) : Seed m' 𝒟.L) ∈ Cp.image S.sd ↔ (.inr (.inl Y) : Seed m 𝒟.L) ∈ Cp :=
      hag (.inr (.inl Y)) (blockCorner m 𝒟.L Y) (exa_mem_block.2 (vac_blockOf_corner Y))
        (by unfold D; rw [vac_blockOf_corner]; exact S.exa_mono (by omega) hY)
    have h2 : 𝒟.near m' (Cp.image S.sd) 14 (blockSites m' 𝒟.L (S.C Y)) ↔
        𝒟.near m Cp 14 (blockSites m 𝒟.L Y) := by
      rw [exa_blockSites_image (S.exa_mono (by omega) hY)]
      exact exa_near_iff hag (by norm_num) (k := 10) (by omega) fun x hx => by
        unfold D; rw [exa_mem_block.1 hx]; exact hY
    unfold exa_coreO
    rw [hV Y (S.exa_mono (by omega) hY), exa_obsCenter hwt ht hq Y (S.exa_mono (by omega) hY)]
    simp only [h1, h2]

/-! ### 2. Sums over the rows near the seeds -/

lemma exa_sum_row {r : ℝ} (hr : r ≤ 40) {f : GasData.Row m 𝒟.L → ℝ} {f' : GasData.Row m' 𝒟.L → ℝ}
    (hf : S.AgR 10 f f') :
    (∑ i, if 𝒟.near m' (Cp.image S.sd) r (GasData.rowCell i) then f' i else 0) =
      ∑ i, if 𝒟.near m Cp r (GasData.rowCell i) then f i else 0 := by
  have hag := exa_cp_ag hC
  have hsite : ∀ {n : ℕ} [NeZero n] {i : GasData.Row n 𝒟.L} {x : TorusSite (n * 𝒟.L)}, x ∈ GasData.rowCell i →
      blockOfFine n 𝒟.L x = exa_site 𝒟 n i := by
    intro n _ i x hx
    rcases i with f | o
    · rw [Finset.mem_singleton.1 hx]; rfl
    · exact exa_mem_block.1 hx
  symm
  refine exa_sum_tr (fun i => S.In 10 (exa_site 𝒟 m i)) S.row _ _
    (fun e f he hf h => exa_row_inj (S.exa_mono (by omega) he) (S.exa_mono (by omega) hf) h)
    (fun i hi => ?_) (fun i' hi' => ?_) (fun i hi => ?_)
  · have hn : 𝒟.near m Cp r (GasData.rowCell i) := by by_contra h; simp [h] at hi
    obtain ⟨x, hx, hxD⟩ := exa_near_D hC hr hn
    rw [← hsite hx]; exact S.exa_mono (by omega) hxD
  · have hn : 𝒟.near m' (Cp.image S.sd) r (GasData.rowCell i') := by by_contra h; simp [h] at hi'
    obtain ⟨x, hxD, hx⟩ := exa_near_surj hC hr hn
    refine exa_row_surj (Y := blockOfFine m 𝒟.L x) hxD ?_
    rw [← S.exa_blk hxD, hsite hx, torusSiteDist_self]
    exact Nat.zero_le _
  · rw [hf i hi]
    exact if_congr (exa_near_row' hag hr hi).symm rfl rfl
where
  exa_near_row' {P : Finset (Seed m 𝒟.L)} {P' : Finset (Seed m' 𝒟.L)} (hP : S.AgP P P') {r : ℝ} (hr : r ≤ 40)
      {i : GasData.Row m 𝒟.L} (hi : S.In 10 (exa_site 𝒟 m i)) :
      𝒟.near m' P' r (GasData.rowCell (S.row i)) ↔ 𝒟.near m P r (GasData.rowCell i) := by
    rw [exa_rowCell (S.exa_mono (by omega) hi)]
    exact exa_near_iff hP hr (k := 10) (by omega) (exa_cell_D hi)

lemma exa_sum_fine {r : ℝ} (hr : r ≤ 40) {f : FineRow m 𝒟.L → ℝ} {f' : FineRow m' 𝒟.L → ℝ}
    (hf : S.AgFr 10 f f') :
    (∑ i : FineRow m' 𝒟.L, if 𝒟.near m' (Cp.image S.sd) r {fineTurn m' 𝒟.L i.1 i.2.2} then f' i else 0) =
      ∑ i : FineRow m 𝒟.L, if 𝒟.near m Cp r {fineTurn m 𝒟.L i.1 i.2.2} then f i else 0 := by
  have h := exa_sum_row hC hr (f := Sum.elim f fun _ => 0) (f' := Sum.elim f' fun _ => 0) (fun i hi => by
    rcases i with i | i
    · exact hf i hi
    · rfl)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, add_zero] at h
  exact h

lemma exa_sum_obs {r : ℝ} (hr : r ≤ 40) {f : ObsRow m → ℝ} {f' : ObsRow m' → ℝ} (hf : S.AgOb 10 f f') :
    (∑ i : ObsRow m', if 𝒟.near m' (Cp.image S.sd) r (blockSites m' 𝒟.L (coarseTurn m' i.1 i.2)) then f' i
        else 0) =
      ∑ i : ObsRow m, if 𝒟.near m Cp r (blockSites m 𝒟.L (coarseTurn m i.1 i.2)) then f i else 0 := by
  have h := exa_sum_row hC hr (f := Sum.elim (fun _ => 0) f) (f' := Sum.elim (fun _ => 0) f') (fun i hi => by
    rcases i with i | i
    · rfl
    · exact hf i hi)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, zero_add] at h
  exact h

lemma exa_sum_coarse {r : ℝ} (hr : r ≤ 40) {f : CoarseRow m → ℝ} {f' : CoarseRow m' → ℝ} (hf : S.AgCr 10 f f') :
    (∑ i : CoarseRow m', if 𝒟.near m' (Cp.image S.sd) r (blockSites m' 𝒟.L (coarseTurn m' i.1 i.2.2)) then f' i
        else 0) =
      ∑ i : CoarseRow m, if 𝒟.near m Cp r (blockSites m 𝒟.L (coarseTurn m i.1 i.2.2)) then f i else 0 := by
  have key : ∀ {n : ℕ} [NeZero n] (F : CoarseRow n → ℝ), ∑ i : CoarseRow n, F i =
      ∑ l : Fin 4, ∑ o : ObsRow n, F (o.1, l, o.2) := by
    intro n _ F
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [key, key]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact exa_sum_obs hC hr (f := fun o => f (o.1, l, o.2)) (f' := fun o => f' (o.1, l, o.2))
    fun o ho => hf (o.1, l, o.2) ho

lemma exa_sum_site {r : ℝ} (hr : r ≤ 40) {f : TorusSite (m * 𝒟.L) → ℝ} {f' : TorusSite (m' * 𝒟.L) → ℝ}
    (hf : S.AgF 10 f f') :
    (∑ x, if 𝒟.near m' (Cp.image S.sd) r {x} then f' x else 0) = ∑ x, if 𝒟.near m Cp r {x} then f x else 0 := by
  have hag := exa_cp_ag hC
  symm
  refine exa_sum_tr (fun x => S.D 10 x) S.F _ _
    (fun e f he hf h => S.injF (S.exa_mono (by omega) he) (S.exa_mono (by omega) hf) h)
    (fun x hx => ?_) (fun x' hx' => ?_) (fun x hx => ?_)
  · have hn : 𝒟.near m Cp r {x} := by by_contra h; simp [h] at hx
    obtain ⟨y, hy, hyD⟩ := exa_near_D hC hr hn
    rw [Finset.mem_singleton.1 hy] at hyD; exact S.exa_Dmono (by omega) hyD
  · have hn : 𝒟.near m' (Cp.image S.sd) r {x'} := by by_contra h; simp [h] at hx'
    obtain ⟨x, hxD, hx⟩ := exa_near_surj hC hr hn
    exact ⟨x, S.exa_Dmono (by omega) hxD, Finset.mem_singleton.1 hx⟩
  · rw [hf x hx]
    exact if_congr (exa_near_one hag hr (S.exa_Dmono (by omega) hx)).symm rfl rfl

lemma exa_near_filter {r : ℝ} (hr : r ≤ 40) :
    (Finset.univ.filter fun x => 𝒟.near m' (Cp.image S.sd) r {x}) =
      (Finset.univ.filter fun x => 𝒟.near m Cp r {x}).image S.F := by
  have hag := exa_cp_ag hC
  ext x'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨x, hxD, hx⟩ := exa_near_surj hC hr h
    obtain rfl := Finset.mem_singleton.1 hx
    exact ⟨x, (exa_near_one hag hr (S.exa_Dmono (by omega) hxD)).1 h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyD⟩ := exa_near_D hC hr hx
    rw [Finset.mem_singleton.1 hy] at hyD
    exact (exa_near_one hag hr (S.exa_Dmono (by omega) hyD)).2 hx

/-- **The core factor** is carried along by a local similarity. -/
theorem exa_core_tr (h : S.Ag P P' V V' u u' Z Z') (ht : S.AgT tag tag') (hinv : exa_Inv 𝒟) {τ τ' : ℝ}
    (hT : S.TauAg τ τ' V V') {cb : Finset (TorusBond (m * 𝒟.L))} (hcb : ∀ e ∈ cb, 𝒟.inSeed m Cp e) :
    exa_core 𝒟 m' τ' P' (Cp.image S.sd) (cb.image S.bF) V' u' tag' Z' = exa_core 𝒟 m τ P Cp cb V u tag Z := by
  have hq := exa_spins h
  have hξ := exa_ang h
  have hDn : ∀ x ∈ (Finset.univ.filter fun x => 𝒟.near m Cp 24 {x}), S.D 6 x := by
    intro x hx
    obtain ⟨y, hy, hyD⟩ := exa_near_D hC (by norm_num) (Finset.mem_filter.1 hx).2
    rw [Finset.mem_singleton.1 hy] at hyD; exact S.exa_Dmono (by omega) hyD
  have hH : (𝒟.hole m' (Cp.image S.sd)).card = (𝒟.hole m Cp).card := by
    unfold GasData.hole
    rw [exa_near_filter hC (by norm_num)]
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    have key : ∀ x ∈ (Finset.univ.filter fun x => 𝒟.near m Cp 3 {x}), S.D 0 x := by
      intro x hx
      obtain ⟨y, hy, hyD⟩ := exa_near_D hC (by norm_num) (Finset.mem_filter.1 hx).2
      rw [Finset.mem_singleton.1 hy] at hyD; exact S.exa_Dmono (by omega) hyD
    exact S.injF (key a ha) (key b hb) hab
  have hX : exa_coreX 𝒟 m' τ' P' (Cp.image S.sd) V' u' tag' Z' = exa_coreX 𝒟 m τ P Cp V u tag Z := by
    have s1 := exa_sum_fine hC (r := 5) (by norm_num)
      (fun f hf => exa_rowF hT hq (by omega) 𝒟.d0 f (S.exa_Dmono (by omega) hf))
    have s2 := exa_sum_obs hC (r := 5) (by norm_num)
      (fun o ho => exa_rowB h.V hT h.wt ht hq (by omega) o (S.exa_mono (by omega) ho))
    have s3 := exa_sum_coarse hC (r := 5) (by norm_num)
      (f := fun E => 𝒟.model.rowC m 𝒟.d0 τ V E + 𝒟.model.rowU m τ V (𝒟.spins m P V u Z) tag E + 𝒟.model.rowN m τ V E)
      (f' := fun E => 𝒟.model.rowC m' 𝒟.d0 τ' V' E + 𝒟.model.rowU m' τ' V' (𝒟.spins m' P' V' u' Z') tag' E +
        𝒟.model.rowN m' τ' V' E) (fun E hE => by
        simp only
        rw [hT.rowC 𝒟.d0 E (S.exa_mono (by omega) hE), exa_rowU h.V hT h.wt ht hq E (S.exa_mono (by omega) hE),
          exa_rowN hT E (S.exa_mono (by omega) hE)])
    have s4 := exa_sum_fine hC (r := 5) (by norm_num)
      (f := fun f => if 𝒟.selRow m P (.inl f) then
        (∑ a, (𝒟.model.linF m (𝒟.ang m P V u Z) f a + 𝒟.model.affF m V f a) ^ 2) / 2 else 0)
      (f' := fun f => if 𝒟.selRow m' P' (.inl f) then
        (∑ a, (𝒟.model.linF m' (𝒟.ang m' P' V' u' Z') f a + 𝒟.model.affF m' V' f a) ^ 2) / 2 else 0)
      (fun f hf => by
        have e1 : 𝒟.model.linF m' (𝒟.ang m' P' V' u' Z') (S.fr f) = 𝒟.model.linF m (𝒟.ang m P V u Z) f :=
          exa_linRow hξ (.inl f) (S.exa_mono (by omega) hf)
        simp only
        rw [e1, S.exa_affF h.V f (S.exa_mono (by omega) hf)]
        exact if_congr (exa_sel_iff h.P (i := .inl f) (S.exa_mono (by omega) hf)) rfl rfl)
    have s5 := exa_sum_obs hC (r := 5) (by norm_num)
      (f := fun o => if 𝒟.selRow m P (.inr o) then
        (∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m (𝒟.ang m P V u Z) o a + 𝒟.model.affO m V o a) ^ 2) / 2 else 0)
      (f' := fun o => if 𝒟.selRow m' P' (.inr o) then
        (∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m' (𝒟.ang m' P' V' u' Z') o a + 𝒟.model.affO m' V' o a) ^ 2) / 2
        else 0)
      (fun o ho => by
        have e1 : StepModel.linO (M := M) (L := 𝒟.L) m' (𝒟.ang m' P' V' u' Z') (S.ob o) =
            StepModel.linO (M := M) (L := 𝒟.L) m (𝒟.ang m P V u Z) o :=
          exa_linRow hξ (.inr o) (S.exa_mono (by omega) ho)
        simp only
        rw [e1, S.exa_affO h.wt h.V o (S.exa_mono (by omega) ho)]
        exact if_congr (exa_sel_iff h.P (i := .inr o) (S.exa_mono (by omega) ho)) rfl rfl)
    have s6 := exa_sum_row hC (r := 8) (by norm_num) (f := fun i => ∑ a, 𝒟.statRow m P V u i a ^ 2)
      (f' := fun i => ∑ a, 𝒟.statRow m' P' V' u' i a ^ 2) (fun i hi => by
        simp only
        rw [exa_statRow h i (S.exa_mono (by omega) hi)])
    have s7 := exa_sum_site hC (r := 14) (by norm_num)
      (f := fun x => listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg (𝒟.spins m P V u Z) x))
        (anchoredCfg (𝒟.spins m P V u Z) x))
      (f' := fun x => listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg (𝒟.spins m' P' V' u' Z') x))
        (anchoredCfg (𝒟.spins m' P' V' u' Z') x))
      (fun x hx => exa_masked_lists hinv.lists hq (S.exa_Dmono (by omega) hx))
    have a1 : ∀ {n : ℕ} [NeZero n] (τ : ℝ) (V : TorusConfig M n) (q : TorusConfig M (n * 𝒟.L)) tag (C : Finset (Seed n 𝒟.L)),
        𝒟.model.assignedRows n 𝒟.d0 𝒟.t τ 𝒟.R V q tag C =
        (∑ f : FineRow n 𝒟.L, if 𝒟.near n C 5 {fineTurn n 𝒟.L f.1 f.2.2} then
          𝒟.model.rowF n 𝒟.d0 𝒟.t τ V q f else 0) +
        (∑ o : ObsRow n, if 𝒟.near n C 5 (blockSites n 𝒟.L (coarseTurn n o.1 o.2)) then
          𝒟.model.rowB n τ V q tag o else 0) +
        ∑ E : CoarseRow n, if 𝒟.near n C 5 (blockSites n 𝒟.L (coarseTurn n E.1 E.2.2)) then
          𝒟.model.rowC n 𝒟.d0 τ V E + 𝒟.model.rowU n τ V q tag E + 𝒟.model.rowN n τ V E else 0 := by
      intro n _ τ V q tag C
      unfold StepModel.assignedRows
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
        exact Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
    have a2 : ∀ {n : ℕ} [NeZero n] (V : TorusConfig M n) (ξ : TorusSite (n * 𝒟.L) → Fin M.dim → ℝ)
        (Pt C : Finset (Seed n 𝒟.L)), 𝒟.model.selectedSquares n 𝒟.R V ξ Pt C =
        (∑ f : FineRow n 𝒟.L, if 𝒟.near n C 5 {fineTurn n 𝒟.L f.1 f.2.2} then
          (if 𝒟.selRow n Pt (.inl f) then
            (∑ a, (𝒟.model.linF n ξ f a + 𝒟.model.affF n V f a) ^ 2) / 2 else 0) else 0) +
        ∑ o : ObsRow n, if 𝒟.near n C 5 (blockSites n 𝒟.L (coarseTurn n o.1 o.2)) then
          (if 𝒟.selRow n Pt (.inr o) then
            (∑ a, (StepModel.linO (M := M) (L := 𝒟.L) n ξ o a + 𝒟.model.affO n V o a) ^ 2) / 2 else 0) else 0 := by
      intro n _ V ξ Pt C
      unfold StepModel.selectedSquares
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        exact Finset.sum_congr rfl fun _ _ => exa_ite_and Iff.rfl _
    unfold exa_coreX
    rw [a1, a1, a2, a2, s1, s2, s3, s4, s5, s6, s7]
  have hD := exa_sum_site hC (r := 16) (by norm_num)
    (f := fun x => 𝒟.detLead m P x - 𝒟.detLead m ∅ x) (f' := fun x => 𝒟.detLead m' P' x - 𝒟.detLead m' ∅ x)
    (fun x hx => by
      simp only
      rw [exa_detLead h.P (S.exa_Dmono (by omega) hx), exa_detLead exa_agP_empty (S.exa_Dmono (by omega) hx)])
  unfold exa_core
  rw [exa_coreE_tr hC hq hcb, exa_coreO_tr hC h.wt hq h.V ht, exa_near_filter hC (by norm_num),
    exa_attach h (j := 6) (by omega) hξ hDn, hH, hX, hD]

end exa_Sim

end PCMMassGap
