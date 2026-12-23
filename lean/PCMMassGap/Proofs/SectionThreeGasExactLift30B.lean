-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactChartFit30B
public import PCMMassGap.Proofs.SectionThreeGasExactBasic30B
import Mathlib

/-!
# Section 3, the gas of one step: symmetries of weights from charts

A support with a record of short load lies in one chart (`exa_chart_of_rec`). If a weight is carried along by all pairs
of charts, then for short loads it is invariant under translations and the square group, and it does not depend on
the period (`exa_anch_transl`, `exa_anch_square`, `exa_anch_period`, `exa_seed_transl`, `exa_seed_square`,
`exa_seed_period`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ}

/-! ### 1. Charts of short supports -/

/-- `X` is placed by the chart `(s, o)` from a lattice set of small diameter. -/
def exa_Placed {m : ℕ} (X : Finset (TorusSite m)) (s : Fin 8) (o : LatticeSite) (W : Finset LatticeSite) : Prop :=
  exa_Small m W ∧ X = W.image (exa_cc m s o)

/-- Distances in a set of short load leave room for a chart. -/
lemma exa_room (hD : exa_Reg 𝒟) {m : ℕ} (hm : 𝒟.Period m) {s d : ℕ} (hs : IsShort m 𝒟.R' s)
    (hd : d ≤ 16 * 𝒟.R' * s) : 4 * d + 8 ≤ m := by
  obtain ⟨p, hp⟩ := hD.dyadic m hm
  have h1 := hD.per m hm
  have h2 := exa_Rpos' hD
  have h3 := hD.R'_le
  have h4 : 6 ≤ p := by
    by_contra h5
    have h6 : 2 ^ p ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h4
  unfold IsShort at hs
  rw [pow_add] at hp
  norm_num at hp
  have h5 : 64 * s * 𝒟.R' = 64 * (𝒟.R' * s) := by ring
  have h6 : 16 * 𝒟.R' * s = 16 * (𝒟.R' * s) := by ring
  omega

lemma exa_cc_zero {n : ℕ} (o w : LatticeSite) : exa_cc n 0 o w = projTorus n (latAdd w o) := rfl

/-- **A support with a record of short load lies in a chart.** -/
lemma exa_chart_of_rec (hD : exa_Reg 𝒟) {m : ℕ} [NeZero m] (hm : 𝒟.Period m) {X : Finset (TorusSite m)} {s : ℕ}
    (hs : IsShort m 𝒟.R' s) (hX : TorusRecord m 𝒟.R' X s) (hne : X.Nonempty) : ∃ o W, exa_Placed X 0 o W := by
  obtain ⟨o₀, ho₀⟩ := hne
  have h1 := torSmall_of_record hs hX
  have h2 := image_liftSet h1 ho₀
  have h3 := latSmall_liftSet h1 o₀
  have h4 : ∀ x, torMap o₀ x = exa_cc m 0 (liftSite o₀) x := fun x => by
    rw [exa_cc_zero, exa_proj_add, exa_proj_lift, add_comm]; rfl
  refine ⟨liftSite o₀, liftSet o₀ X, fun a ha b hb => ?_, ?_⟩
  · refine exa_room hD hm hs ?_
    have h5 := h3 a ha b hb
    have h6 := hX.dist_le (mem_liftSet.1 ha).2 (mem_liftSet.1 hb).2
    rwa [torusSiteDist_torMap o₀ a b (by omega)] at h6
  · conv_lhs => rw [← h2]
    exact Finset.image_congr fun x _ => h4 x

/-- A bounded lattice set whose placement has a record of short load is small. -/
lemma exa_small_of_rec (hD : exa_Reg 𝒟) {m : ℕ} [NeZero m] {W : Finset LatticeSite} {s : ℕ}
    (hs : IsShort m 𝒟.R' s) {g : Fin 8} {o : LatticeSite} (hX : TorusRecord m 𝒟.R' (W.image (exa_cc m g o)) s)
    (hW : ∀ x ∈ W, |x.1| + |x.2| ≤ (16 * 𝒟.R' * s : ℕ)) {n : ℕ} (hn : 𝒟.Period n) (hsn : IsShort n 𝒟.R' s) :
    exa_Small n W := by
  intro a ha b hb
  refine exa_room hD hn hsn ?_
  have h1 := hX.dist_le (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
  have key : ∀ x ∈ W, latDistNat x (0, 0) ≤ 16 * 𝒟.R' * s := fun x hx => by
    refine (latDistNat_le_iff x (0, 0) _).1 ?_
    simpa using hW x hx
  have h2 := latDistNat_triangle a (0, 0) b
  rw [latDistNat_symm (0, 0) b] at h2
  have h3 := key a ha
  have h4 := key b hb
  have h5 : 2 * latDistNat a b ≤ m := by
    unfold IsShort at hs
    have h6 : 64 * s * 𝒟.R' = 4 * (16 * 𝒟.R' * s) := by ring
    omega
  have h6 : torusSiteDist m (exa_cc m g o a) (exa_cc m g o b) = latDistNat a b := by
    unfold exa_cc
    rw [exa_Sim.exa_dist_turnC]
    have h7 := torusSiteDist_torMap (0 : TorusSite m) (latAdd a o) (latAdd b o) (by
      have : latDistNat (latAdd a o) (latAdd b o) = latDistNat a b := by unfold latDistNat latAdd; simp
      omega)
    unfold torMap at h7
    rw [zero_add, zero_add] at h7
    rw [h7]; unfold latDistNat latAdd; simp
  rwa [h6] at h1

lemma exa_cc_shift {m : ℕ} [NeZero m] (o w : LatticeSite) (a : TorusSite m) :
    exa_cc m 0 (latAdd o (liftSite a)) w = exa_cc m 0 o w + a := by
  rw [exa_cc_zero, exa_cc_zero, ← exa_latAdd_assoc, exa_proj_add, exa_proj_lift]

lemma exa_chS_zero (s : Fin 8) : exa_chS 0 s = s := by unfold exa_chS; revert s; decide

lemma exa_cc_turned {m : ℕ} [NeZero m] (g s : Fin 8) (o w : LatticeSite) :
    exa_cc m (vac_mul g s) o w = coarseTurn m g (exa_cc m s o w) := by
  unfold exa_cc; rw [StepModel.vac_coarse_mul]

lemma exa_turn_zero {m : ℕ} (g : Fin 8) : coarseTurn m g (0 : TorusSite m) = 0 := by
  fin_cases g <;> simp [coarseTurn, squareAct]

lemma exa_cc_plain {m : ℕ} (w : LatticeSite) : exa_cc m 0 (0, 0) w = projTorus m w := by
  rw [exa_cc_zero, exa_latAdd_zero]

/-! ### 2. Weights with an anchor -/

/-- A weight with an anchor that is carried along by pairs of inverse similarities. -/
def exa_AnchTr (𝒟 : GasData M σ) (w : AnchoredW M) : Prop :=
  ∀ (m m' : ℕ) [NeZero m] [NeZero m'], 𝒟.Period m → 𝒟.Period m' → ∀ (S : exa_Sim 𝒟 m m') (S' : exa_Sim 𝒟 m' m)
    (X : Finset (TorusSite m)) (X' : Finset (TorusSite m')), exa_Fit S S' X X' → exa_Fit S' S X' X →
    ∀ s, IsShort m 𝒟.R' s → IsShort m' 𝒟.R' s → ∀ (V : TorusConfig M m) (V' : TorusConfig M m'),
      (∀ Y ∈ X, V' (S.C Y) = V Y) → ∀ O ∈ X, w m' (S.C O) X' s V' = w m O X s V

/-- The shape of the supports of a weight with an anchor. -/
def exa_AnchShape (𝒟 : GasData M σ) (w : AnchoredW M) : Prop :=
  ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ O X s V, w m O X s V ≠ 0 →
    1 ≤ s ∧ O ∈ X ∧ TorusConnected m O X ∧ TorusRecord m 𝒟.R' X s

section Anch

variable (hD : exa_Reg 𝒟) {w : AnchoredW M} (htr : exa_AnchTr 𝒟 w) (hsh : exa_AnchShape 𝒟 w)
include hD htr

/-- A weight read in two charts. -/
lemma exa_anch_two {m m' : ℕ} [NeZero m] [NeZero m'] (hm : 𝒟.Period m) (hm' : 𝒟.Period m') {W : Finset LatticeSite}
    (hW : exa_Small m W) (hW' : exa_Small m' W) (s₁ s₂ : Fin 8) (o₁ o₂ : LatticeSite) {s : ℕ}
    (hs : IsShort m 𝒟.R' s) (hs' : IsShort m' 𝒟.R' s) {V : TorusConfig M m} {V' : TorusConfig M m'}
    (hV : ∀ y ∈ W, V' (exa_cc m' s₂ o₂ y) = V (exa_cc m s₁ o₁ y)) {a : LatticeSite} (ha : a ∈ W) :
    w m' (exa_cc m' s₂ o₂ a) (W.image (exa_cc m' s₂ o₂)) s V' = w m (exa_cc m s₁ o₁ a) (W.image (exa_cc m s₁ o₁)) s V := by
  have h1 := exa_chart_fit (𝒟 := 𝒟) hW hW' hD.sc (hD.per m hm) (hD.per m' hm') hD.R'_le s₁ s₂ o₁ o₂
  have h2 := exa_chart_fit (𝒟 := 𝒟) hW' hW hD.sc (hD.per m' hm') (hD.per m hm) hD.R'_le s₂ s₁ o₂ o₁
  have h3 := htr m m' hm hm' _ _ _ _ h1 h2 s hs hs' V V' (fun Y hY => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hY
    rw [exa_ch_C hW hW' hD.sc _ _ _ s₁ s₂ o₁ o₂ hb]
    exact hV b hb) _ (Finset.mem_image_of_mem _ ha)
  rwa [exa_ch_C hW hW' hD.sc _ _ _ s₁ s₂ o₁ o₂ ha] at h3

include hsh

lemma exa_anch_transl (m : ℕ) [NeZero m] (hm : 𝒟.Period m) (O : TorusSite m) (X : Finset (TorusSite m)) (s : ℕ)
    (hs : IsShort m 𝒟.R' s) (a : TorusSite m) (V : TorusConfig M m) :
    w m (O + a) (X.image fun x => x + a) s V = w m O X s (fun x => V (x + a)) := by
  have main : (O ∈ X ∧ ∃ o W, exa_Placed X 0 o W) →
      w m (O + a) (X.image fun x => x + a) s V = w m O X s (fun x => V (x + a)) := by
    rintro ⟨hO, o, W, hW, rfl⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hO
    have h1 := exa_anch_two hD htr hm hm hW hW 0 0 o (latAdd o (liftSite a)) hs hs (V := fun x => V (x + a)) (V' := V)
      (fun y _ => by rw [exa_cc_shift]) hb
    rw [← h1, exa_cc_shift, Finset.image_image]
    congr 1
    exact Finset.image_congr fun y _ => (exa_cc_shift o y a).symm
  by_cases h : O ∈ X ∧ ∃ o W, exa_Placed X 0 o W
  · exact main h
  · have hR : w m O X s (fun x => V (x + a)) = 0 := by
      by_contra hne
      obtain ⟨-, h2, -, h3⟩ := hsh m hm _ _ _ _ hne
      exact h ⟨h2, exa_chart_of_rec hD hm hs h3 ⟨_, h2⟩⟩
    have hL : w m (O + a) (X.image fun x => x + a) s V = 0 := by
      by_contra hne
      obtain ⟨-, h2, -, h3⟩ := hsh m hm _ _ _ _ hne
      obtain ⟨o, W, hW, hXW⟩ := exa_chart_of_rec hD hm hs h3 ⟨_, h2⟩
      obtain ⟨y, hy, hya⟩ := Finset.mem_image.1 h2
      rw [add_right_cancel hya] at hy
      refine h ⟨hy, latAdd o (liftSite (-a)), W, hW, ?_⟩
      have h4 : (X.image fun x => x + a).image (fun x => x + -a) = X := by
        rw [Finset.image_image]
        exact (Finset.image_congr fun x _ => by simp).trans Finset.image_id
      rw [← h4, hXW, Finset.image_image]
      exact Finset.image_congr fun y _ => (exa_cc_shift o y (-a)).symm
    rw [hR, hL]

lemma exa_anch_square (m : ℕ) [NeZero m] (hm : 𝒟.Period m) (X : Finset (TorusSite m)) (s : ℕ)
    (hs : IsShort m 𝒟.R' s) (g : Fin 8) (V : TorusConfig M m) :
    w m 0 (X.image (coarseTurn m g)) s V = w m 0 X s (fun x => V (coarseTurn m g x)) := by
  have main : ∀ s₁, ((0 : TorusSite m) ∈ X ∧ ∃ o W, exa_Placed X s₁ o W) →
      w m 0 (X.image (coarseTurn m g)) s V = w m 0 X s (fun x => V (coarseTurn m g x)) := by
    rintro s₁ ⟨hO, o, W, hW, rfl⟩
    obtain ⟨b, hb, hb0⟩ := Finset.mem_image.1 hO
    have h1 := exa_anch_two hD htr hm hm hW hW s₁ (vac_mul g s₁) o o hs hs (V := fun x => V (coarseTurn m g x))
      (V' := V) (fun y _ => by rw [exa_cc_turned]) hb
    rw [exa_cc_turned, hb0, exa_turn_zero] at h1
    rw [← h1, Finset.image_image]
    congr 1
    exact Finset.image_congr fun y _ => (exa_cc_turned g s₁ o y).symm
  by_cases h : ∃ s₁, (0 : TorusSite m) ∈ X ∧ ∃ o W, exa_Placed X s₁ o W
  · obtain ⟨s₁, h⟩ := h
    exact main s₁ h
  · have hR : w m 0 X s (fun x => V (coarseTurn m g x)) = 0 := by
      by_contra hne
      obtain ⟨-, h2, -, h3⟩ := hsh m hm _ _ _ _ hne
      exact h ⟨0, h2, exa_chart_of_rec hD hm hs h3 ⟨_, h2⟩⟩
    have hL : w m 0 (X.image (coarseTurn m g)) s V = 0 := by
      by_contra hne
      obtain ⟨-, h2, -, h3⟩ := hsh m hm _ _ _ _ hne
      obtain ⟨o, W, hW, hXW⟩ := exa_chart_of_rec hD hm hs h3 ⟨_, h2⟩
      obtain ⟨y, hy, hya⟩ := Finset.mem_image.1 h2
      have hy0 : y = 0 := (vac_turn (0 : ZMod m) g).injective (hya.trans (exa_turn_zero g).symm)
      rw [hy0] at hy
      refine h ⟨vac_mul (vac_inv g) 0, hy, o, W, hW, ?_⟩
      have h4 : (X.image (coarseTurn m g)).image (coarseTurn m (vac_inv g)) = X := by
        rw [Finset.image_image]
        refine (Finset.image_congr fun x _ => ?_).trans Finset.image_id
        exact (vac_turn (0 : ZMod m) g).symm_apply_apply x
      rw [← h4, hXW, Finset.image_image]
      exact Finset.image_congr fun y _ => (exa_cc_turned (vac_inv g) 0 o y).symm
    rw [hR, hL]

lemma exa_anch_period (m m' : ℕ) [NeZero m] [NeZero m'] (hm : 𝒟.Period m) (hm' : 𝒟.Period m')
    (X : Finset LatticeSite) (s : ℕ) (hs : IsShort m 𝒟.R' s) (hs' : IsShort m' 𝒟.R' s)
    (h0 : ((0, 0) : LatticeSite) ∈ X) (hX : ∀ x ∈ X, |x.1| + |x.2| ≤ (16 * 𝒟.R' * s : ℕ))
    (V : TorusConfig M m) (V' : TorusConfig M m') (hV : ∀ x ∈ X, V (projTorus m x) = V' (projTorus m' x)) :
    w m 0 (X.image (projTorus m)) s V = w m' 0 (X.image (projTorus m')) s V' := by
  have himg : ∀ n : ℕ, X.image (projTorus n) = X.image (exa_cc n 0 (0, 0)) := fun n =>
    Finset.image_congr fun x _ => (exa_cc_plain x).symm
  by_cases h : exa_Small m X ∧ exa_Small m' X
  · have h1 := exa_anch_two hD htr hm hm' h.1 h.2 0 0 (0, 0) (0, 0) hs hs' (V := V) (V' := V')
      (fun y hy => by rw [exa_cc_plain, exa_cc_plain, hV y hy]) h0
    rw [exa_cc_plain, exa_cc_plain, exa_proj_zero, exa_proj_zero, ← himg, ← himg] at h1
    exact h1.symm
  · have hL : w m 0 (X.image (projTorus m)) s V = 0 := by
      by_contra hne
      obtain ⟨-, -, -, h3⟩ := hsh m hm _ _ _ _ hne
      rw [himg] at h3
      exact h ⟨exa_small_of_rec hD hs h3 hX hm hs, exa_small_of_rec hD hs h3 hX hm' hs'⟩
    have hR : w m' 0 (X.image (projTorus m')) s V' = 0 := by
      by_contra hne
      obtain ⟨-, -, -, h3⟩ := hsh m' hm' _ _ _ _ hne
      rw [himg] at h3
      exact h ⟨exa_small_of_rec hD hs' h3 hX hm hs, exa_small_of_rec hD hs' h3 hX hm' hs'⟩
    rw [hR, hL]

end Anch

/-! ### 3. Weights with an inventory -/

/-- A weight with an inventory that is carried along by pairs of inverse similarities. -/
def exa_SeedTr (𝒟 : GasData M σ) (w : SeedW M) : Prop :=
  ∀ (m m' : ℕ) [NeZero m] [NeZero m'], 𝒟.Period m → 𝒟.Period m' → ∀ (S : exa_Sim 𝒟 m m') (S' : exa_Sim 𝒟 m' m)
    (X : Finset (TorusSite m)) (X' : Finset (TorusSite m')), exa_Fit S S' X X' → exa_Fit S' S X' X →
    ∀ s, IsShort m 𝒟.R' s → IsShort m' 𝒟.R' s → ∀ (V : TorusConfig M m) (V' : TorusConfig M m'),
      (∀ Y ∈ X, V' (S.C Y) = V Y) → ∀ D : Finset (TorusBond m), (∀ e ∈ D, bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) →
        w m' X' (D.image S.bC) s V' = w m X D s V

/-- The shape of the supports of a weight with an inventory. -/
def exa_SeedShape (𝒟 : GasData M σ) (w : SeedW M) : Prop :=
  ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ X D s V, w m X D s V ≠ 0 →
    1 ≤ s ∧ X.Nonempty ∧ D.Nonempty ∧ (∀ e ∈ D, bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) ∧ TorusRecord m 𝒟.R' X s

section Seed

variable (hD : exa_Reg 𝒟) {w : SeedW M} (htr : exa_SeedTr 𝒟 w) (hsh : exa_SeedShape 𝒟 w)

/-- Placement of a lattice bond. -/
def exa_cb (n : ℕ) (s : Fin 8) (o : LatticeSite) (e : LatticeBond) : TorusBond n := exa_bond s (exa_cc n s o e.1) e.2

include hD htr in
lemma exa_seed_two {m m' : ℕ} [NeZero m] [NeZero m'] (hm : 𝒟.Period m) (hm' : 𝒟.Period m') {W : Finset LatticeSite}
    (hW : exa_Small m W) (hW' : exa_Small m' W) (s₂ : Fin 8) (o₁ o₂ : LatticeSite) {s : ℕ}
    (hs : IsShort m 𝒟.R' s) (hs' : IsShort m' 𝒟.R' s) {V : TorusConfig M m} {V' : TorusConfig M m'}
    (hV : ∀ y ∈ W, V' (exa_cc m' s₂ o₂ y) = V (exa_cc m 0 o₁ y)) {D : Finset (TorusBond m)}
    (hDX : ∀ e ∈ D, bondEnd1 e ∈ W.image (exa_cc m 0 o₁) ∧ bondEnd2 e ∈ W.image (exa_cc m 0 o₁))
    (C : TorusSite m → TorusSite m') (hC : ∀ y ∈ W, C (exa_cc m 0 o₁ y) = exa_cc m' s₂ o₂ y) :
    w m' (W.image (exa_cc m' s₂ o₂)) (D.image fun e => exa_bond s₂ (C e.1) e.2) s V' =
      w m (W.image (exa_cc m 0 o₁)) D s V := by
  have h1 := exa_chart_fit (𝒟 := 𝒟) hW hW' hD.sc (hD.per m hm) (hD.per m' hm') hD.R'_le 0 s₂ o₁ o₂
  have h2 := exa_chart_fit (𝒟 := 𝒟) hW' hW hD.sc (hD.per m' hm') (hD.per m hm) hD.R'_le s₂ 0 o₂ o₁
  have h3 := htr m m' hm hm' _ _ _ _ h1 h2 s hs hs' V V' (fun Y hY => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hY
    rw [exa_ch_C hW hW' hD.sc _ _ _ 0 s₂ o₁ o₂ hb]
    exact hV b hb) D hDX
  rw [← h3]
  congr 1
  refine Finset.image_congr fun e he => ?_
  obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 (hDX e he).1
  have h4 := exa_chS_zero s₂
  change exa_bond s₂ (C e.1) e.2 = exa_bond (exa_chS 0 s₂) _ e.2
  have h5 := exa_ch_C (𝒟 := 𝒟) hW hW' hD.sc (hD.per m hm) (hD.per m' hm') hD.R'_le 0 s₂ o₁ o₂ hb
  have h6 : e.1 = exa_cc m 0 o₁ b := hbe.symm
  rw [h4, h6, h5, hC b hb]

include hD htr hsh

lemma exa_seed_transl (m : ℕ) [NeZero m] (hm : 𝒟.Period m) (X : Finset (TorusSite m)) (D : Finset (TorusBond m)) (s : ℕ)
    (hs : IsShort m 𝒟.R' s) (a : TorusSite m) (V : TorusConfig M m) :
    w m (X.image fun x => x + a) (D.image fun e => (e.1 + a, e.2)) s V = w m X D s (fun x => V (x + a)) := by
  have hend : ∀ e : TorusBond m, bondEnd2 ((e.1 + a, e.2) : TorusBond m) = bondEnd2 e + a := fun e => by
    unfold bondEnd2; simp only; abel
  have hmem : ∀ y, y + a ∈ (X.image fun x => x + a) → y ∈ X := fun y hy => by
    obtain ⟨z, hz, hza⟩ := Finset.mem_image.1 hy
    rwa [← add_right_cancel hza]
  by_cases h : (∀ e ∈ D, bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X) ∧ ∃ o W, exa_Placed X 0 o W
  · obtain ⟨hDX, o, W, hW, rfl⟩ := h
    have h1 := exa_seed_two hD htr hm hm hW hW 0 o (latAdd o (liftSite a)) hs hs (V := fun x => V (x + a)) (V' := V)
      (fun y _ => by rw [exa_cc_shift]) hDX (fun x => x + a) (fun y _ => (exa_cc_shift o y a).symm)
    rw [← h1, Finset.image_image]
    refine congrArg₂ (fun X D => w m X D s V) ?_ ?_
    · exact Finset.image_congr fun y _ => (exa_cc_shift o y a).symm
    · exact Finset.image_congr fun e _ => (exa_bond_zero _ _).symm
  · have hR : w m X D s (fun x => V (x + a)) = 0 := by
      by_contra hne
      obtain ⟨-, h2, -, h4, h3⟩ := hsh m hm _ _ _ _ hne
      exact h ⟨h4, exa_chart_of_rec hD hm hs h3 h2⟩
    have hL : w m (X.image fun x => x + a) (D.image fun e => (e.1 + a, e.2)) s V = 0 := by
      by_contra hne
      obtain ⟨-, h2, -, h4, h3⟩ := hsh m hm _ _ _ _ hne
      obtain ⟨o, W, hW, hXW⟩ := exa_chart_of_rec hD hm hs h3 h2
      refine h ⟨fun e he => ?_, latAdd o (liftSite (-a)), W, hW, ?_⟩
      · have h5 := h4 _ (Finset.mem_image_of_mem _ he)
        rw [hend] at h5
        exact ⟨hmem _ h5.1, hmem _ h5.2⟩
      · have h4 : (X.image fun x => x + a).image (fun x => x + -a) = X := by
          rw [Finset.image_image]
          exact (Finset.image_congr fun x _ => by simp).trans Finset.image_id
        rw [← h4, hXW, Finset.image_image]
        exact Finset.image_congr fun y _ => (exa_cc_shift o y (-a)).symm
    rw [hR, hL]

omit hD htr hsh in
lemma exa_place_bonds {n : ℕ} {X : Finset LatticeSite} {D : Finset LatticeBond}
    (hDX : ∀ e ∈ D, e.1 ∈ X ∧ latBondTip e ∈ X) :
    ∀ e ∈ D.image (fun e => ((projTorus n e.1, e.2) : TorusBond n)),
      bondEnd1 e ∈ X.image (exa_cc n 0 (0, 0)) ∧ bondEnd2 e ∈ X.image (exa_cc n 0 (0, 0)) := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
  obtain ⟨h1, h2⟩ := hDX e he
  refine ⟨Finset.mem_image.2 ⟨e.1, h1, exa_cc_plain _⟩, Finset.mem_image.2 ⟨latBondTip e, h2, ?_⟩⟩
  have h3 := exa_tip_place (n := n) 0 e
  rw [zero_add, zero_add] at h3
  rw [exa_cc_plain, h3]

omit hD htr hsh in
lemma exa_plain_image (n : ℕ) (X : Finset LatticeSite) : X.image (projTorus n) = X.image (exa_cc n 0 (0, 0)) :=
  Finset.image_congr fun x _ => (exa_cc_plain x).symm

lemma exa_seed_period (m m' : ℕ) [NeZero m] [NeZero m'] (hm : 𝒟.Period m) (hm' : 𝒟.Period m')
    (X : Finset LatticeSite) (D : Finset LatticeBond) (s : ℕ) (hs : IsShort m 𝒟.R' s) (hs' : IsShort m' 𝒟.R' s)
    (hX : ∀ x ∈ X, |x.1| + |x.2| ≤ (16 * 𝒟.R' * s : ℕ)) (hDX : ∀ e ∈ D, e.1 ∈ X ∧ latBondTip e ∈ X)
    (V : TorusConfig M m) (V' : TorusConfig M m') (hV : ∀ x ∈ X, V (projTorus m x) = V' (projTorus m' x)) :
    w m (X.image (projTorus m)) (D.image fun e => (projTorus m e.1, e.2)) s V =
      w m' (X.image (projTorus m')) (D.image fun e => (projTorus m' e.1, e.2)) s V' := by
  rw [exa_plain_image, exa_plain_image]
  by_cases h : exa_Small m X ∧ exa_Small m' X
  · have h1 := exa_seed_two hD htr hm hm' h.1 h.2 0 (0, 0) (0, 0) hs hs' (V := V) (V' := V')
      (fun y hy => by rw [exa_cc_plain, exa_cc_plain, hV y hy]) (exa_place_bonds hDX)
      (exa_chC m m' X 0 0 (0, 0) (0, 0)) (fun y hy => exa_chC_cc h.1 hy)
    rw [← h1, Finset.image_image]
    congr 1
    refine Finset.image_congr fun e he => ?_
    have h2 := exa_chC_cc (m' := m') (s₂ := 0) (o₂ := (0, 0)) (s₁ := 0) (o₁ := (0, 0)) h.1 (hDX e he).1
    rw [exa_cc_plain, exa_cc_plain] at h2
    simp only [Function.comp]
    rw [h2, exa_bond_zero]
  · have hL : w m (X.image (exa_cc m 0 (0, 0))) (D.image fun e => (projTorus m e.1, e.2)) s V = 0 := by
      by_contra hne
      obtain ⟨-, -, -, -, h3⟩ := hsh m hm _ _ _ _ hne
      exact h ⟨exa_small_of_rec hD hs h3 hX hm hs, exa_small_of_rec hD hs h3 hX hm' hs'⟩
    have hR : w m' (X.image (exa_cc m' 0 (0, 0))) (D.image fun e => (projTorus m' e.1, e.2)) s V' = 0 := by
      by_contra hne
      obtain ⟨-, -, -, -, h3⟩ := hsh m' hm' _ _ _ _ hne
      exact h ⟨exa_small_of_rec hD hs' h3 hX hm hs, exa_small_of_rec hD hs' h3 hX hm' hs'⟩
    rw [hR, hL]

lemma exa_seed_square (m : ℕ) [NeZero m] (hm : 𝒟.Period m)
    (X : Finset LatticeSite) (D : Finset LatticeBond) (s : ℕ) (hs : IsShort m 𝒟.R' s)
    (hX : ∀ x ∈ X, |x.1| + |x.2| ≤ (16 * 𝒟.R' * s : ℕ)) (hDX : ∀ e ∈ D, e.1 ∈ X ∧ latBondTip e ∈ X)
    (g : Fin 8) (V : TorusConfig M m) :
    w m ((X.image (squareSym g)).image (projTorus m))
        ((D.image (squareBond g)).image fun e => (projTorus m e.1, e.2)) s V =
      w m (X.image (projTorus m)) (D.image fun e => (projTorus m e.1, e.2)) s (fun x => V (coarseTurn m g x)) := by
  have hcc : ∀ x, exa_cc m g (0, 0) x = projTorus m (squareSym g x) := fun x => by
    unfold exa_cc coarseTurn; rw [exa_latAdd_zero, vac_proj_sym]
  have hcg : ∀ x, exa_cc m g (0, 0) x = coarseTurn m g (exa_cc m 0 (0, 0) x) := fun x => by
    rw [← exa_cc_turned, exa_Sim.exa_mul_zero]
  have himg : (X.image (squareSym g)).image (projTorus m) = X.image (exa_cc m g (0, 0)) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => (hcc x).symm
  rw [himg, exa_plain_image]
  by_cases h : exa_Small m X
  · have h1 := exa_seed_two hD htr hm hm h h g (0, 0) (0, 0) hs hs (V := fun x => V (coarseTurn m g x)) (V' := V)
      (fun y hy => by rw [hcg]) (exa_place_bonds hDX) (coarseTurn m g) (fun y hy => (hcg y).symm)
    rw [← h1, Finset.image_image, Finset.image_image]
    congr 1
    refine Finset.image_congr fun e he => ?_
    have h3 := hcg e.1
    rw [hcc, exa_cc_plain] at h3
    simp only [Function.comp]
    rw [← h3, exa_squareBond g e]
    unfold exa_bond
    rw [exa_proj_add]
  · have hL : w m (X.image (exa_cc m g (0, 0))) ((D.image (squareBond g)).image fun e => (projTorus m e.1, e.2)) s V = 0 := by
      by_contra hne
      obtain ⟨-, -, -, -, h3⟩ := hsh m hm _ _ _ _ hne
      exact h (exa_small_of_rec hD hs h3 hX hm hs)
    have hR : w m (X.image (exa_cc m 0 (0, 0))) (D.image fun e => (projTorus m e.1, e.2)) s
        (fun x => V (coarseTurn m g x)) = 0 := by
      by_contra hne
      obtain ⟨-, -, -, -, h3⟩ := hsh m hm _ _ _ _ hne
      exact h (exa_small_of_rec hD hs h3 hX hm hs)
    rw [hR, hL]

end Seed

end PCMMassGap
