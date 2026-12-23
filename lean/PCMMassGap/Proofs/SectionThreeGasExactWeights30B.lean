-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactLift30B
import Mathlib

/-!
# Section 3, the gas of one step: the exact properties of the three weights

`exa_oldW_exact`, `exa_restW_exact`, `exa_seedW_exact`: shape, finiteness, locality, measurability and the symmetries of
the weights of the single old errors, of the other families without bad output bonds, and of the families with bad
output bonds.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ}

/-- Facts on the data of one step that the three weights need. -/
structure exa_Facts (𝒟 : GasData M σ) : Prop where
  reg : exa_Reg 𝒟
  spin : exa_Spin 𝒟
  old : exa_OldSpin 𝒟
  hop : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → exa_Hop 𝒟 m

variable (hF : exa_Facts 𝒟)
include hF

/-! ### 1. Single old errors -/

lemma exa_oldW_shape : exa_AnchShape 𝒟 𝒟.oldW := by
  intro m _ hm O X s V hne
  rw [exa_oldW_eq] at hne
  obtain ⟨h1, -, h2, h3, Γ, h4, ⟨α, h5, h6, rfl⟩, h7⟩ := exa_sum_shape hF.reg hm (hF.hop m hm) hne
  obtain ⟨u, tag, Z, hv⟩ := exa_phi_val hF.reg h7 (Finset.mem_singleton_self α)
  have h8 := exa_old_anchor hF.reg hm h5 hv
  rw [h6] at h8
  have hO : O ∈ X := h4 ▸ exa_supp_hull (Finset.mem_singleton_self α) h8
  exact ⟨h1, hO, h2 O hO, h3⟩

lemma exa_oldW_anch : exa_AnchTr 𝒟 𝒟.oldW := fun _ _ _ _ hm hm' _ _ _ _ h h' _ hs hs' _ _ hV _ hO =>
  h.oldW_tr h' hF.reg hm hm' hs hs' hV hO

theorem exa_oldW_exact : 𝒟.oldW.Exact 𝒟.L 𝒟.Cadm 𝒟.H' where
  shape := fun m _ hm O X s V hne => exa_oldW_shape hF m hm O X s V hne
  fin := fun m _ _ => ⟨exa_maxLoad 𝒟 m, fun O X s V hs => by rw [exa_oldW_eq]; exact exa_fams_load hs _ _⟩
  loc := fun m _ hm O X s V V' hV => by
    rw [exa_oldW_eq, exa_oldW_eq]
    exact exa_sum_loc hF.reg hm (exa_Fit.tau4 hF.reg) _ hV
  meas := fun m _ hm O X s => by
    have h1 : 𝒟.oldW m O X s = fun V => ∑ Γ ∈ (𝒟.famsOf m X s).filter (exa_IsOldAt 𝒟 m O),
        𝒟.phi m (4 * 𝒟.t') Γ V := funext fun V => exa_oldW_eq O X s V
    rw [h1]
    exact exa_sum_meas hF.reg hm _ X s _
  spin := fun m _ hm O X s hs u v V => by
    rw [exa_oldW_eq, exa_oldW_eq]
    exact exa_sum_spin hF.reg hm hF.spin hF.old _ hs _ u v V
  transl := fun m _ hm O X s hs a V => exa_anch_transl hF.reg (exa_oldW_anch hF) (exa_oldW_shape hF) m hm O X s hs a V
  square := fun m _ hm X s hs g V => exa_anch_square hF.reg (exa_oldW_anch hF) (exa_oldW_shape hF) m hm X s hs g V
  period := fun m m' _ _ hm hm' X s hs hs' h0 hX V V' hV =>
    exa_anch_period hF.reg (exa_oldW_anch hF) (exa_oldW_shape hF) m m' hm hm' X s hs hs' h0 hX V V' hV

/-! ### 2. Other families without bad output bonds -/

lemma exa_restW_shape : exa_AnchShape 𝒟 𝒟.restW := by
  intro m _ hm O X s V hne
  unfold GasData.restW at hne
  by_cases hO : O ∈ X
  · rw [ite_eq_left hO] at hne
    obtain ⟨h1, -, h2, h3, -⟩ := exa_sum_shape hF.reg hm (hF.hop m hm) (left_ne_zero_of_mul hne)
    exact ⟨h1, hO, h2 O hO, h3⟩
  · rw [ite_eq_right hO] at hne; exact absurd rfl hne

lemma exa_restW_anch : exa_AnchTr 𝒟 𝒟.restW := fun _ _ _ _ hm hm' _ _ _ _ h h' _ hs hs' _ _ hV _ hO =>
  h.restW_tr h' hF.reg hm hm' hs hs' hV hO

theorem exa_restW_exact : 𝒟.restW.Exact 𝒟.L 𝒟.Cadm 𝒟.H' where
  shape := fun m _ hm O X s V hne => exa_restW_shape hF m hm O X s V hne
  fin := fun m _ _ => ⟨exa_maxLoad 𝒟 m, fun O X s V hs => by
    unfold GasData.restW
    rw [exa_fams_load hs (𝒟.IsRest m), zero_div, ite_self]⟩
  loc := fun m _ hm O X s V V' hV => by
    unfold GasData.restW
    rw [exa_sum_loc hF.reg hm (exa_Fit.tau4 hF.reg) (𝒟.IsRest m) hV]
  meas := fun m _ hm O X s => by
    unfold GasData.restW
    by_cases hO : O ∈ X
    · simp only [ite_eq_left hO]
      exact (exa_sum_meas hF.reg hm _ X s (𝒟.IsRest m)).div_const _
    · simp only [ite_eq_right hO]
      exact measurable_const
  spin := fun m _ hm O X s hs u v V => by
    unfold GasData.restW
    rw [exa_sum_spin hF.reg hm hF.spin hF.old _ hs (𝒟.IsRest m) u v V]
  transl := fun m _ hm O X s hs a V => exa_anch_transl hF.reg (exa_restW_anch hF) (exa_restW_shape hF) m hm O X s hs a V
  square := fun m _ hm X s hs g V => exa_anch_square hF.reg (exa_restW_anch hF) (exa_restW_shape hF) m hm X s hs g V
  period := fun m m' _ _ hm hm' X s hs hs' h0 hX V V' hV =>
    exa_anch_period hF.reg (exa_restW_anch hF) (exa_restW_shape hF) m m' hm hm' X s hs hs' h0 hX V V' hV

/-! ### 3. Families with bad output bonds -/

omit hF in
/-- The weight with an inventory as a sum over families. -/
lemma exa_seedW_eq {m : ℕ} [NeZero m] (X : Finset (TorusSite m)) (D : Finset (TorusBond m)) (s : ℕ)
    (V : TorusConfig M m) : 𝒟.seedW m X D s V =
      if D.Nonempty ∧ (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) = D then
        ∑ Γ ∈ (𝒟.famsOf m X s).filter (fun Γ => outInv Γ = D), 𝒟.phi m 𝒟.t' Γ V else 0 := rfl

omit hF in
lemma exa_mem_bad {m : ℕ} [NeZero m] (t : ℝ) (U : TorusConfig M m) (e : TorusBond m) :
    e ∈ badBonds M m t U ↔ t < torusBondChord M m U e := by unfold badBonds; simp

omit hF in
/-- The condition on the bad bonds is measurable. -/
lemma exa_bad_meas {m : ℕ} [NeZero m] (t : ℝ) (X : Finset (TorusSite m)) (D : Finset (TorusBond m)) :
    MeasurableSet {V : TorusConfig M m | D.Nonempty ∧
      (badBonds M m t V).filter (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) = D} := by
  have hchord : ∀ e : TorusBond m, Measurable fun V : TorusConfig M m => torusBondChord M m V e := fun e =>
    exa_m_chord (q := fun V : TorusConfig M m => V) (fun x => measurable_pi_apply x) e
  have hset : {V : TorusConfig M m | D.Nonempty ∧ (badBonds M m t V).filter
      (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) = D} = {V | D.Nonempty} ∩ ⋂ e : TorusBond m,
        {V | (t < torusBondChord M m V e ∧ bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) ↔ e ∈ D} := by
    ext V
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter, exa_mem_bad]
  rw [hset]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun e => ?_)
  have h3 : MeasurableSet {V : TorusConfig M m | t < torusBondChord M m V e ∧ bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X} :=
    (measurableSet_lt measurable_const (hchord e)).inter (MeasurableSet.const _)
  by_cases he : e ∈ D
  · simpa only [he, iff_true] using h3
  · have h4 : {V : TorusConfig M m | (t < torusBondChord M m V e ∧ bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) ↔ e ∈ D} =
        {V : TorusConfig M m | t < torusBondChord M m V e ∧ bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X}ᶜ := by
      ext V; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, he, iff_false]
    rw [h4]
    exact h3.compl

omit hF in
/-- The sum over the families with a prescribed inventory, with one choice of the decision procedures. -/
lemma exa_seedW_eq' {m : ℕ} [NeZero m] (X : Finset (TorusSite m)) (D : Finset (TorusBond m)) (s : ℕ)
    (V : TorusConfig M m) : 𝒟.seedW m X D s V =
      if D.Nonempty ∧ (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) = D then
        ∑ Γ ∈ @Finset.filter _ (fun Γ : Finset (Atom m 𝒟.L) => outInv Γ = D) (fun _ => Classical.propDecidable _)
          (𝒟.famsOf m X s), 𝒟.phi m 𝒟.t' Γ V else 0 := by
  rw [exa_seedW_eq]
  refine if_congr Iff.rfl ?_ rfl
  congr

lemma exa_seedW_shape : exa_SeedShape 𝒟 𝒟.seedW := by
  intro m _ hm X D s V hne
  rw [exa_seedW_eq'] at hne
  by_cases hc : D.Nonempty ∧ (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) = D
  · rw [ite_eq_left hc] at hne
    obtain ⟨h1, h2, -, h3, -⟩ := exa_sum_shape hF.reg hm (hF.hop m hm) hne
    refine ⟨h1, h2, hc.1, fun e he => ?_, h3⟩
    rw [← hc.2] at he
    exact (Finset.mem_filter.1 he).2
  · rw [ite_eq_right hc] at hne; exact absurd rfl hne

lemma exa_seedW_tr : exa_SeedTr 𝒟 𝒟.seedW := fun _ _ _ _ hm hm' _ _ _ _ h h' _ hs hs' _ _ hV _ hDX =>
  h.seedW_tr h' hF.reg hm hm' hs hs' hV hDX

theorem exa_seedW_exact : 𝒟.seedW.Exact 𝒟.L 𝒟.Cadm 𝒟.H' where
  shape := fun m _ hm X D s V hne => exa_seedW_shape hF m hm X D s V hne
  fin := fun m _ _ => ⟨exa_maxLoad 𝒟 m, fun X D s V hs => by
    rw [exa_seedW_eq', exa_fams_load hs, ite_self]⟩
  loc := fun m _ hm X D s V V' hV => by
    have h1 : (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) =
        (badBonds M m 𝒟.t' V').filter (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) := by
      ext e
      rw [Finset.mem_filter, Finset.mem_filter, exa_mem_bad, exa_mem_bad]
      refine and_congr_left fun he => ?_
      have h2 : torusBondChord M m V e = torusBondChord M m V' e := by
        change M.chordDist (V (bondEnd1 e)) (V (bondEnd2 e)) = M.chordDist (V' (bondEnd1 e)) (V' (bondEnd2 e))
        rw [hV _ he.1, hV _ he.2]
      rw [h2]
    rw [exa_seedW_eq', exa_seedW_eq', h1, exa_sum_loc hF.reg hm le_rfl _ hV]
  meas := fun m _ hm X D s => by
    have h1 : 𝒟.seedW m X D s = fun V => if D.Nonempty ∧ (badBonds M m 𝒟.t' V).filter
        (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) = D then
          ∑ Γ ∈ @Finset.filter _ (fun Γ : Finset (Atom m 𝒟.L) => outInv Γ = D) (fun _ => Classical.propDecidable _)
            (𝒟.famsOf m X s), 𝒟.phi m 𝒟.t' Γ V else 0 := funext fun V => exa_seedW_eq' X D s V
    rw [h1]
    exact Measurable.ite (exa_bad_meas 𝒟.t' X D) (exa_sum_meas hF.reg hm _ X s _) measurable_const
  spin := fun m _ hm X D s hs u v V => by
    have h1 : badBonds M m 𝒟.t' (fun x => u * V x * v) = badBonds M m 𝒟.t' V := by
      ext e
      rw [exa_mem_bad, exa_mem_bad]
      exact iff_of_eq (congrArg (𝒟.t' < ·) (exa_bondChord_two u v V e))
    rw [exa_seedW_eq', exa_seedW_eq', h1, exa_sum_spin hF.reg hm hF.spin hF.old _ hs _ u v V]
  transl := fun m _ hm X D s hs a V => exa_seed_transl hF.reg (exa_seedW_tr hF) (exa_seedW_shape hF) m hm X D s hs a V
  period := fun m m' _ _ hm hm' X D s hs hs' _ hX hDX V V' hV =>
    exa_seed_period hF.reg (exa_seedW_tr hF) (exa_seedW_shape hF) m m' hm hm' X D s hs hs' hX hDX V V' hV
  square := fun m _ hm X D s hs _ hX hDX g V =>
    exa_seed_square hF.reg (exa_seedW_tr hF) (exa_seedW_shape hF) m hm X D s hs hX hDX g V

end PCMMassGap
