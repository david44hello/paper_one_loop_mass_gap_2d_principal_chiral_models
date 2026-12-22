-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactWorld30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of the covariance, the angles and the spins of a pattern
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] {S : exa_Sim 𝒟 m m'}
  {P : Finset (Seed m 𝒟.L)} {P' : Finset (Seed m' 𝒟.L)}

/-! ### 1. The window covariance -/

lemma exa_win_image (hP : S.AgP P P') {k : ℕ} (hk : 3 ≤ k) {x : TorusSite (m * 𝒟.L)} (hx : S.D (k + 1) x) {r : ℕ}
    (hr : r ≤ 40 * 𝒟.R) :
    exa_win 𝒟 m' (𝒟.hole m' P') r (S.F x) = (exa_win 𝒟 m (𝒟.hole m P) r x).image S.F := by
  ext z'
  simp only [exa_win, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, exa_L1, Nat.cast_le]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz, rfl, hd⟩ := S.exa_surjD hx (h2.trans hr)
    exact ⟨z, ⟨fun h => h1 ((exa_hole_iff hP (S.exa_Dmono hk hz)).2 h), hd.trans_le h2⟩, rfl⟩
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    have hz : S.D k z := S.exa_stepD hx (h2.trans hr)
    refine ⟨fun h => h1 ((exa_hole_iff hP (S.exa_Dmono hk hz)).1 h), ?_⟩
    rwa [S.distF (S.exa_mono (Nat.zero_le _) hx) (S.exa_mono (Nat.zero_le _) hz)]

/-- Window inverses are transported, if the matrix is. -/
lemma exa_winEnt_sim (hP : S.AgP P P') {k : ℕ} (hk : 3 ≤ k) {x y : TorusSite (m * 𝒟.L)} (hx : S.D (k + 1) x)
    (hy : S.D k y) {r : ℕ} (hr : r ≤ 40 * 𝒟.R) {B : TorusSite (m * 𝒟.L) → TorusSite (m * 𝒟.L) → ℝ} {B'}
    (hB : ∀ a b, S.D k a → S.D k b → B' (S.F a) (S.F b) = B a b) :
    exa_winEnt B' (exa_win 𝒟 m' (𝒟.hole m' P') r (S.F x)) (S.F y) (S.F x) =
      exa_winEnt B (exa_win 𝒟 m (𝒟.hole m P) r x) y x := by
  have hW : ∀ a ∈ exa_win 𝒟 m (𝒟.hole m P) r x, S.D k a := fun a ha => by
    have h := (Finset.mem_filter.1 ha).2.2
    rw [exa_L1, Nat.cast_le] at h
    exact S.exa_stepD hx (h.trans hr)
  rw [exa_win_image hP hk hx hr]
  exact exa_winEnt_tr S.F (S.D k) (fun a b ha hb hab =>
    S.injF (S.exa_mono (Nat.zero_le _) ha) (S.exa_mono (Nat.zero_le _) hb) hab) B B' _ hW
    (fun a ha b hb => hB a b (hW a ha) (hW b hb)) hy (S.exa_Dmono (by omega) hx)

lemma exa_winCov (hP : S.AgP P P') {x y : TorusSite (m * 𝒟.L)} (hx : S.D 4 x) (hy : S.D 4 y) :
    𝒟.winCov m' P' (S.F x) (S.F y) = 𝒟.winCov m P x y := by
  have hr : kernelRange 𝒟.R ≤ 40 * 𝒟.R := S.sc.kr.trans (by omega)
  have hB : ∀ a b, S.D 3 a → S.D 3 b → 𝒟.prec m' (S.F a) (S.F b) = 𝒟.prec m a b := fun a b ha hb =>
    (S.prec (S.exa_mono (Nat.zero_le _) ha) (S.exa_mono (Nat.zero_le _) hb)).symm
  rw [exa_winCov_eq, exa_winCov_eq,
    exa_winEnt_sim hP le_rfl hx (S.exa_Dmono (by omega) hy) hr hB,
    exa_winEnt_sim hP le_rfl hy (S.exa_Dmono (by omega) hx) hr hB]
  simp only [exa_hole_iff hP (S.exa_Dmono (by omega) hx), exa_hole_iff hP (S.exa_Dmono (by omega) hy)]

/-! ### 2. Angles and spins -/

/-- Agreement of the patterns, the output spins, the frozen spins and the Gaussian fields. -/
structure Ag (S : exa_Sim 𝒟 m m') (P : Finset (Seed m 𝒟.L)) (P' : Finset (Seed m' 𝒟.L)) (V : TorusConfig M m)
    (V' : TorusConfig M m') (u : TorusConfig M (m * 𝒟.L)) (u' : TorusConfig M (m' * 𝒟.L))
    (Z : GasData.Field M m 𝒟.L) (Z' : GasData.Field M m' 𝒟.L) : Prop where
  wt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p
  P : S.AgP P P'
  V : S.AgC 0 V V'
  u : S.AgF 0 u u'
  Z : ∀ x, S.D 0 x → ∀ a, Z' (S.F x, a) = Z (x, a)

variable {V : TorusConfig M m} {V' : TorusConfig M m'} {u : TorusConfig M (m * 𝒟.L)}
  {u' : TorusConfig M (m' * 𝒟.L)} {Z : GasData.Field M m 𝒟.L} {Z' : GasData.Field M m' 𝒟.L}
  (h : S.Ag P P' V V' u u' Z Z')
include h

lemma exa_affRow : S.AgR 2 (𝒟.affRow m V) (𝒟.affRow m' V') := by
  intro i hi
  rcases i with f | o
  · exact S.exa_affF h.V f hi
  · exact S.exa_affO h.wt h.V o hi

lemma exa_holeAngle : S.AgF 3 (𝒟.holeAngle m P V u) (𝒟.holeAngle m' P' V' u') := by
  intro x hx
  have h0 : S.D 0 x := S.exa_Dmono (by omega) hx
  funext a
  unfold GasData.holeAngle
  rw [h.u x h0, S.exa_blk hx, h.V _ h0]
  exact if_congr (exa_hole_iff h.P hx) rfl rfl

/-- The selected affine rows with the frozen angles inserted. -/
lemma exa_selAff : S.AgR 4
    (fun i a => if 𝒟.selRow m P i then 𝒟.affRow m V i a + 𝒟.linRow m (𝒟.holeAngle m P V u) i a else 0)
    (fun i a => if 𝒟.selRow m' P' i then 𝒟.affRow m' V' i a + 𝒟.linRow m' (𝒟.holeAngle m' P' V' u') i a
      else 0) := by
  intro i hi
  funext a
  simp only
  rw [exa_affRow h i (S.exa_mono (by omega) hi), exa_linRow (exa_holeAngle h) i hi]
  exact if_congr (exa_sel_iff h.P (S.exa_mono (by omega) hi)) rfl rfl

lemma exa_mean : S.AgF 6 (𝒟.mean m P V u) (𝒟.mean m' P' V' u') := by
  intro x hx
  funext a
  unfold GasData.mean
  congr 1
  have hr : kernelRange 𝒟.R ≤ 40 * 𝒟.R := S.sc.kr.trans (by omega)
  refine (exa_sum_tr (fun y => S.D 5 y) S.F _ _ (fun a b ha hb hab =>
    S.injF (S.exa_mono (Nat.zero_le _) ha) (S.exa_mono (Nat.zero_le _) hb) hab)
    (fun y hy => ?_) (fun y' hy' => ?_) (fun y hy => ?_)).symm
  · exact S.exa_stepD hx ((exa_winCov_supp 𝒟 m (left_ne_zero_of_mul hy)).1.trans hr)
  · obtain ⟨y, hy, hy', -⟩ := S.exa_surjD hx ((exa_winCov_supp 𝒟 m' (left_ne_zero_of_mul hy')).1.trans hr)
    exact ⟨y, hy, hy'⟩
  · rw [exa_winCov h.P (S.exa_Dmono (by omega) hx) (S.exa_Dmono (by omega) hy), exa_gradRow (exa_selAff h) y hy]

lemma exa_statRow : S.AgR 7 (𝒟.statRow m P V u) (𝒟.statRow m' P' V' u') := by
  intro i hi
  funext a
  unfold GasData.statRow
  rw [exa_affRow h i (S.exa_mono (by omega) hi), exa_linRow (exa_holeAngle h) i (S.exa_mono (by omega) hi),
    exa_linRow (exa_mean h) i hi]
  exact if_congr (exa_sel_iff h.P (S.exa_mono (by omega) hi)) rfl rfl

lemma exa_ang : S.AgF 6 (𝒟.ang m P V u Z) (𝒟.ang m' P' V' u' Z') := by
  intro x hx
  funext a
  unfold GasData.ang
  rw [exa_holeAngle h x (S.exa_Dmono (by omega) hx), exa_mean h x hx, h.Z x (S.exa_Dmono (by omega) hx)]
  exact if_congr (exa_hole_iff h.P (S.exa_Dmono (by omega) hx)) rfl rfl

lemma exa_spins : S.AgF 6 (𝒟.spins m P V u Z) (𝒟.spins m' P' V' u' Z') := by
  intro x hx
  have h0 : S.D 0 x := S.exa_Dmono (by omega) hx
  unfold GasData.spins
  rw [exa_ang h x hx, h.u x h0, S.exa_blk hx, h.V _ h0]
  exact if_congr (exa_hole_iff h.P (S.exa_Dmono (by omega) hx)) rfl rfl

omit h in
/-- Products of cutoffs. -/
lemma exa_cutOn {j : ℕ} {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} {ξ'} (hξ : S.AgF j ξ ξ')
    {B : Finset (TorusSite (m * 𝒟.L))} (hB : ∀ x ∈ B, S.D j x) :
    𝒟.cutOn m' (B.image S.F) ξ' = 𝒟.cutOn m B ξ := by
  unfold GasData.cutOn
  rw [Finset.prod_image fun a ha b hb hab => S.injF (S.exa_mono (Nat.zero_le _) (hB a ha))
    (S.exa_mono (Nat.zero_le _) (hB b hb)) hab]
  exact Finset.prod_congr rfl fun x hx => by rw [hξ x (hB x hx)]

lemma exa_attach {j : ℕ} (hj : 3 ≤ j) {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} {ξ'} (hξ : S.AgF j ξ ξ')
    {B : Finset (TorusSite (m * 𝒟.L))} (hB : ∀ x ∈ B, S.D j x) :
    𝒟.attach m' P' ξ' (B.image S.F) = 𝒟.attach m P ξ B := by
  have hset : B.image S.F \ 𝒟.hole m' P' = (B \ 𝒟.hole m P).image S.F := by
    ext x'
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun h' => hn ((exa_hole_iff h.P (S.exa_Dmono hj (hB x hx))).2 h')⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h' => hn ((exa_hole_iff h.P (S.exa_Dmono hj (hB x hx))).1 h')⟩
  unfold GasData.attach
  rw [hset]
  exact exa_cutOn hξ fun x hx => hB x (Finset.mem_sdiff.1 hx).1

end exa_Sim

end PCMMassGap
