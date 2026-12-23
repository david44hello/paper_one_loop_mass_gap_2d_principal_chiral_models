-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasNorms30B
public import PCMMassGap.Proofs.SectionThreeGasData30B
public import PCMMassGap.Proofs.SectionThreeGasRegroup30B
import Mathlib

/-!
# Section 3, the gas of one step: the three kinds of polymers without bad output bonds

A connected family without output seeds is smooth, or a single old error, or belongs to the remainder.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

lemma phi_of_not_adm {τ : ℝ} {Γ : Finset (Atom m 𝒟.L)} (h : ¬𝒟.Adm m Γ) (V : TorusConfig M m) :
    𝒟.phi m τ Γ V = 0 := by
  unfold phi; rw [ite_eq_right h]

lemma outInv_singleton (α : Atom m 𝒟.L) : outInv {α} = α.inv := by
  unfold outInv; rw [Finset.singleton_biUnion]

lemma inv_vac {α : Atom m 𝒟.L} (h : α.IsVac) : α.inv = ∅ := by
  cases α <;> first | rfl | exact absurd h not_false

lemma inv_old {α : Atom m 𝒟.L} (h : α.IsOld) : α.inv = ∅ := by
  cases α <;> first | rfl | exact absurd h not_false

lemma not_vac_of_old {α : Atom m 𝒟.L} (h : α.IsOld) : ¬α.IsVac := by
  cases α <;> first | exact not_false | exact absurd h not_false

/-- Summing over the load gives all connected families with a given support. -/
lemma tsum_famsOf (X : Finset (TorusSite m)) (f : Finset (Atom m 𝒟.L) → ℝ) :
    (∑' s : ℕ, ∑ Γ ∈ 𝒟.famsOf m X s, f Γ) =
      ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Atom m 𝒟.L) => Γ.Nonempty ∧
        IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧ 𝒟.hull m Γ = X), f Γ := by
  let S : Finset ℕ := Finset.univ.image (𝒟.loadOf m)
  rw [tsum_eq_sum (s := S)]
  · have h : ∀ s ∈ S, ∑ Γ ∈ 𝒟.famsOf m X s, f Γ =
        ∑ Γ ∈ (Finset.univ.filter (fun Γ : Finset (Atom m 𝒟.L) => Γ.Nonempty ∧
          IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧ 𝒟.hull m Γ = X)).filter
            (fun Γ => 𝒟.loadOf m Γ = s), f Γ := by
      intro s _
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Γ
      rw [mem_famsOf, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨Finset.mem_univ _, h1, h2, h3, h4⟩, h5⟩
      · rintro ⟨⟨-, h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
    rw [Finset.sum_congr rfl h]
    exact Finset.sum_fiberwise_of_maps_to
      (fun Γ _ => Finset.mem_image_of_mem _ (Finset.mem_univ Γ)) _
  · intro s hs
    refine Finset.sum_eq_zero fun Γ hΓ => absurd ?_ hs
    exact Finset.mem_image.2 ⟨Γ, Finset.mem_univ _, ((mem_famsOf m).1 hΓ).2.2.2.2⟩

/-- Total weight of the remainder. -/
lemma restW_total (V : TorusConfig M m) {X : Finset (TorusSite m)} (hX : X.Nonempty) :
    𝒟.restW.total m V X = ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Atom m 𝒟.L) => Γ.Nonempty ∧
      IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧ 𝒟.hull m Γ = X),
        if 𝒟.IsRest m Γ then 𝒟.phi m (4 * 𝒟.t') Γ V else 0 := by
  have hc : (X.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hX).ne'
  have h1 : ∀ O : TorusSite m, (∑' s : ℕ, 𝒟.restW m O X s V) = if O ∈ X then
      (∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Atom m 𝒟.L) => Γ.Nonempty ∧
        IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧ 𝒟.hull m Γ = X),
          if 𝒟.IsRest m Γ then 𝒟.phi m (4 * 𝒟.t') Γ V else 0) / X.card else 0 := by
    intro O
    unfold restW
    by_cases hO : O ∈ X
    · simp only [hO, if_true]
      rw [tsum_div_const, ← tsum_famsOf m X]
      congr 1
      exact tsum_congr fun s => Finset.sum_filter _ _
    · simp only [hO, if_false, tsum_zero]
  unfold AnchoredW.total
  rw [Finset.sum_congr rfl fun O _ => h1 O, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : Finset.univ.filter (fun O => O ∈ X) = X := by ext O; simp
  rw [h2, mul_div_cancel₀ _ hc]

/-- Total weight of the single old errors. -/
lemma oldW_total (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    𝒟.oldW.total m V X = ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Atom m 𝒟.L) => Γ.Nonempty ∧
      IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧ 𝒟.hull m Γ = X),
        if ∃ α : Atom m 𝒟.L, α.IsOld ∧ Γ = {α} then 𝒟.phi m (4 * 𝒟.t') Γ V else 0 := by
  have h1 : ∀ (O : TorusSite m) (s : ℕ), 𝒟.oldW m O X s V = ∑ Γ ∈ 𝒟.famsOf m X s,
      ∑ α : Atom m 𝒟.L, if (α.IsOld ∧ 𝒟.oldAnchor m α = O) ∧ Γ = {α} then
        𝒟.phi m (4 * 𝒟.t') Γ V else 0 := by
    intro O s
    unfold oldW
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hα : α.IsOld ∧ 𝒟.oldAnchor m α = O
    · simp only [hα.1, hα.2, true_and, and_self]
      rw [Finset.sum_ite_eq']
    · have h2 : ¬(α.IsOld ∧ 𝒟.oldAnchor m α = O ∧ {α} ∈ 𝒟.famsOf m X s) := fun h => hα ⟨h.1, h.2.1⟩
      rw [ite_eq_right h2]
      symm
      exact Finset.sum_eq_zero fun Γ _ => ite_eq_right fun h => hα h.1
  unfold AnchoredW.total
  have h3 : ∀ O : TorusSite m, (∑' s : ℕ, 𝒟.oldW m O X s V) =
      ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Atom m 𝒟.L) => Γ.Nonempty ∧
        IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧ 𝒟.hull m Γ = X),
        ∑ α : Atom m 𝒟.L, if (α.IsOld ∧ 𝒟.oldAnchor m α = O) ∧ Γ = {α} then
          𝒟.phi m (4 * 𝒟.t') Γ V else 0 := by
    intro O
    rw [← tsum_famsOf m X]
    exact tsum_congr fun s => h1 O s
  rw [Finset.sum_congr rfl fun O _ => h3 O, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  rw [Finset.sum_comm]
  by_cases hΓ : ∃ α : Atom m 𝒟.L, α.IsOld ∧ Γ = {α}
  · obtain ⟨α, hα, rfl⟩ := hΓ
    rw [ite_eq_left ⟨α, hα, rfl⟩, Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single (𝒟.oldAnchor m α)]
      · exact ite_eq_left ⟨⟨hα, rfl⟩, rfl⟩
      · exact fun O _ hO => ite_eq_right fun h => hO h.1.2.symm
      · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun β _ hβ => Finset.sum_eq_zero fun O _ =>
        ite_eq_right fun h => hβ (Finset.singleton_injective h.2).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hΓ]
    exact Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun O _ =>
      ite_eq_right fun h => hΓ ⟨α, h.1.1, h.2⟩

/-- Total weight of the polymers with bad output bonds. -/
lemma seedW_total (V : TorusConfig M m) (X : Finset (TorusSite m)) {D : Finset (TorusBond m)}
    (hD : D.Nonempty) : (∑' s : ℕ, 𝒟.seedW m X D s V) =
      if (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) = D then
        ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Atom m 𝒟.L) =>
          (Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ) ∧ Γ.biUnion (𝒟.supp m) = X ∧
            Γ.biUnion Atom.inv = D), 𝒟.phi m 𝒟.t' Γ V else 0 := by
  unfold seedW
  by_cases hB : (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) = D
  · simp only [hD, hB, true_and, if_true]
    have h1 : ∀ s : ℕ, ∑ Γ ∈ (𝒟.famsOf m X s).filter (fun Γ => outInv Γ = D), 𝒟.phi m 𝒟.t' Γ V =
        ∑ Γ ∈ 𝒟.famsOf m X s, if outInv Γ = D then 𝒟.phi m 𝒟.t' Γ V else 0 := fun s =>
      Finset.sum_filter _ _
    rw [tsum_congr h1, tsum_famsOf m X, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    by_cases hadm : 𝒟.Adm m Γ
    · by_cases hout : outInv Γ = D
      · have hout' : Γ.biUnion Atom.inv = D := hout
        simp only [hadm, hout, hout', true_and, and_true, if_true, hull, and_assoc]
      · have hout' : ¬Γ.biUnion Atom.inv = D := hout
        simp only [hout, hout', and_false, if_false, ite_self]
    · simp only [phi_of_not_adm m hadm, ite_self]
  · simp only [hB, and_false, if_false, tsum_zero]

/-- **The regular polymers.** On a good support the connected families without output seeds are the smooth
part, the single old errors and the remainder. -/
lemma regular_split (V : TorusConfig M m) {X : Finset (TorusSite m)} (hX : X.Nonempty)
    (hext : ∀ Γ : Finset (Atom m 𝒟.L), outInv Γ = ∅ → 𝒟.hull m Γ = X →
      𝒟.phi m (4 * 𝒟.t') Γ V = 𝒟.phi m 𝒟.t' Γ V) :
    ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset (Atom m 𝒟.L) =>
        (Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ) ∧ Γ.biUnion (𝒟.supp m) = X ∧
          Γ.biUnion Atom.inv = ∅), 𝒟.phi m 𝒟.t' Γ V =
      𝒟.vacCut m V X + (𝒟.oldW.total m V X + 𝒟.restW.total m V X) := by
  rw [oldW_total, restW_total m V hX, vacCut, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  by_cases hadm : 𝒟.Adm m Γ
  swap
  · simp only [phi_of_not_adm m hadm, ite_self, add_zero]
  by_cases hbase : (Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ) ∧ Γ.biUnion (𝒟.supp m) = X
  swap
  · have h1 : ¬((Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ) ∧ Γ.biUnion (𝒟.supp m) = X ∧
        Γ.biUnion Atom.inv = ∅) := fun h => hbase ⟨h.1, h.2.1⟩
    have h2 : ¬(Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.hull m Γ = X ∧ ∀ α ∈ Γ, α.IsVac) :=
      fun h => hbase ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩
    have h3 : ¬(Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧ 𝒟.hull m Γ = X) :=
      fun h => hbase ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h3, add_zero, add_zero]
  obtain ⟨⟨hne, hconn⟩, hhull⟩ := hbase
  have hhull' : 𝒟.hull m Γ = X := hhull
  have h3 : Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.Adm m Γ ∧ 𝒟.hull m Γ = X :=
    ⟨hne, hconn, hadm, hhull'⟩
  rw [ite_eq_left h3, ite_eq_left h3]
  by_cases hvac : ∀ α ∈ Γ, α.IsVac
  · -- smooth
    have hout : outInv Γ = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨α, hα, heα⟩ := Finset.mem_biUnion.1 he
      rw [inv_vac m (hvac α hα)] at heα
      exact Finset.notMem_empty e heα
    have h4 : ¬∃ α : Atom m 𝒟.L, α.IsOld ∧ Γ = {α} := by
      rintro ⟨α, hα, rfl⟩
      exact not_vac_of_old m hα (hvac α (Finset.mem_singleton_self α))
    have h5 : ¬𝒟.IsRest m Γ := fun h => by
      obtain ⟨α, hα, hnv⟩ := h.2.1
      exact hnv (hvac α hα)
    rw [ite_eq_left ⟨⟨hne, hconn⟩, hhull, hout⟩, ite_eq_left ⟨hne, hconn, hhull', hvac⟩, ite_eq_right h4,
      ite_eq_right h5, add_zero, add_zero, hext Γ hout hhull']
  · have h6 : ¬(Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ ∧ 𝒟.hull m Γ = X ∧ ∀ α ∈ Γ, α.IsVac) :=
      fun h => hvac h.2.2.2
    rw [ite_eq_right h6, zero_add]
    push Not at hvac
    by_cases hold : ∃ α : Atom m 𝒟.L, α.IsOld ∧ Γ = {α}
    · have hout : outInv Γ = ∅ := by
        obtain ⟨α, hα, rfl⟩ := hold
        rw [outInv_singleton, inv_old m hα]
      have h5 : ¬𝒟.IsRest m Γ := fun h => h.2.2 hold
      rw [ite_eq_left ⟨⟨hne, hconn⟩, hhull, hout⟩, ite_eq_left hold, ite_eq_right h5, add_zero,
        hext Γ hout hhull']
    · rw [ite_eq_right hold, zero_add]
      by_cases hout : outInv Γ = ∅
      · rw [ite_eq_left ⟨⟨hne, hconn⟩, hhull, hout⟩, ite_eq_left ⟨hout, hvac, hold⟩, hext Γ hout hhull']
      · have h7 : ¬((Γ.Nonempty ∧ IsSuppConnected (𝒟.supp m) Γ) ∧ Γ.biUnion (𝒟.supp m) = X ∧
            Γ.biUnion Atom.inv = ∅) := fun h => hout h.2.2
        rw [ite_eq_right h7, ite_eq_right fun h => hout h.1]

/-! ### The ends of an output seed -/

lemma blockOf_corner (L : ℕ) [NeZero L] (Y : TorusSite m) : blockOfFine m L (blockCorner m L Y) = Y := by
  have hL : 0 < L := NeZero.pos L
  have h : ∀ a : ZMod m, ((((a.val * L : ℕ) : ZMod (m * L)).val / L : ℕ) : ZMod m) = a := by
    intro a
    have hlt : a.val * L < m * L := Nat.mul_lt_mul_of_pos_right a.val_lt hL
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hL, ZMod.natCast_zmod_val]
  exact Prod.ext (h Y.1) (h Y.2)

/-- An output seed has both ends of its bond in its support. -/
lemma inv_ends (α : Atom m 𝒟.L) : ∀ e ∈ α.inv,
    bondEnd1 e ∈ 𝒟.supp m α ∧ bondEnd2 e ∈ 𝒟.supp m α := by
  intro e he
  cases α with
  | seed s =>
    rcases s with e' | Y | e'
    · simp [Atom.inv] at he
    · simp [Atom.inv] at he
    · have : e = e' := by simpa [Atom.inv] using he
      subst this
      have hmem : ∀ Y : TorusSite m, blockCorner m 𝒟.L Y ∈ blockSites m 𝒟.L Y := fun Y =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, blockOf_corner m 𝒟.L Y⟩
      have hraw : ∀ Y : TorusSite m, (Y = bondEnd1 e ∨ Y = bondEnd2 e) →
          Y ∈ 𝒟.supp m (.seed (.inr (.inr e))) := by
        intro Y hY
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Y, ?_, by rw [torusSiteDist_self]; exact Nat.zero_le _⟩
        refine Finset.mem_image.2 ⟨blockCorner m 𝒟.L Y, ?_, blockOf_corner m 𝒟.L Y⟩
        rcases hY with rfl | rfl
        · exact Finset.mem_union_left _ (hmem _)
        · exact Finset.mem_union_right _ (hmem _)
      exact ⟨hraw _ (Or.inl rfl), hraw _ (Or.inr rfl)⟩
  | _ => simp [Atom.inv] at he

end GasData

end PCMMassGap
