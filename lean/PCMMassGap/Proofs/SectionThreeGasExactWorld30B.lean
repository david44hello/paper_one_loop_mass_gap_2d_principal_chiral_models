-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactPat30B
import Mathlib

/-!
# Section 3, the gas of one step: transport of a pattern and of its spins

`exa_Ag` says that two sets of data (pattern, output spins, frozen spins) agree along a local similarity. Then
the holes, the window covariance, the predicted angles and the fine spins agree at a smaller depth.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace exa_Sim

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] (S : exa_Sim 𝒟 m m')

/-! ### 1. Bonds and seeds -/

lemma exa_small {n : ℕ} (h : 64 * 𝒟.R ≤ n) (sc : exa_Scales 𝒟) {z : LatticeSite}
    (hz : latDistNat z (0, 0) ≤ 16 * 𝒟.R) : 4 * latDistNat z (0, 0) ≤ n * 𝒟.L ∧ 4 * latDistNat z (0, 0) ≤ n := by
  have hL : 1 ≤ 𝒟.L := NeZero.one_le
  have h1 : 4 * latDistNat z (0, 0) ≤ n := by omega
  exact ⟨h1.trans (Nat.le_mul_of_pos_right n hL), h1⟩

lemma exa_mul_zero (g : Fin 8) : vac_mul g 0 = g := by revert g; decide

lemma exa_rF_zero (x : TorusSite (m * 𝒟.L)) : fineTurn m' 𝒟.L S.s (S.rF 0 x) = S.F x := by
  have h := S.exa_turn_rF 0 x
  rwa [exa_mul_zero] at h

lemma exa_rC_zero (x : TorusSite m) : coarseTurn m' S.s (S.rC 0 x) = S.C x := by
  have h := S.exa_turn_rC 0 x
  rwa [exa_mul_zero] at h

/-- A fine displacement is turned. -/
lemma exa_addF0 {x : TorusSite (m * 𝒟.L)} (z : LatticeSite) (hx : S.D 0 x)
    (hz : S.D 0 (x + projTorus (m * 𝒟.L) z)) (h1 : 4 * latDistNat z (0, 0) ≤ m * 𝒟.L)
    (h2 : 4 * latDistNat z (0, 0) ≤ m' * 𝒟.L) :
    S.F (x + projTorus (m * 𝒟.L) z) = S.F x + projTorus (m' * 𝒟.L) (squareSym S.s z) := by
  have h := S.addF 0 (y := x) z hx hz h1 h2
  rw [exa_mul_zero] at h
  refine h.trans ?_
  change squareAct _ S.s (S.rF 0 x + projTorus (m' * 𝒟.L) z) = _
  rw [vac_act_add, vac_proj_sym]
  exact congrArg (· + _) (S.exa_rF_zero x)

lemma exa_addC0 {x : TorusSite m} (z : LatticeSite) (hx : S.In 0 x)
    (hz : S.In 0 (x + projTorus m z)) (h1 : 4 * latDistNat z (0, 0) ≤ m) (h2 : 4 * latDistNat z (0, 0) ≤ m') :
    S.C (x + projTorus m z) = S.C x + projTorus m' (squareSym S.s z) := by
  have h := S.addC 0 (Y := x) z hx hz h1 h2
  rw [exa_mul_zero] at h
  refine h.trans ?_
  change squareAct _ S.s (S.rC 0 x + projTorus m' z) = _
  rw [vac_act_add, vac_proj_sym]
  exact congrArg (· + _) (S.exa_rC_zero x)

/-- Image of a bond of the fine torus. -/
noncomputable def bF (e : TorusBond (m * 𝒟.L)) : TorusBond (m' * 𝒟.L) := exa_bond S.s (S.F e.1) e.2

/-- Image of a bond of the coarse torus. -/
noncomputable def bC (e : TorusBond m) : TorusBond m' := exa_bond S.s (S.C e.1) e.2

/-- Image of a seed. -/
noncomputable def sd : Seed m 𝒟.L → Seed m' 𝒟.L := Sum.map S.bF (Sum.map S.C S.bC)

lemma exa_unit_dist (b : Bool) : latDistNat (exa_unit b) (0, 0) = 1 := by revert b; decide

include S in
lemma exa_Rpos : 1 ≤ 𝒟.R := by
  have h1 := S.sc.R_ge
  have h2 : 0 < 𝒟.L := NeZero.pos _
  omega

include S in
lemma exa_epos : 3 ≤ exa_e 𝒟 := S.sc.e_pos

lemma exa_bF_ends {e : TorusBond (m * 𝒟.L)} (h1 : S.D 0 (bondEnd1 e)) (h2 : S.D 0 (bondEnd2 e)) :
    ({bondEnd1 (S.bF e), bondEnd2 (S.bF e)} : Finset (TorusSite (m' * 𝒟.L))) =
      {S.F (bondEnd1 e), S.F (bondEnd2 e)} := by
  have hR := S.exa_Rpos
  have hu : latDistNat (exa_unit e.2) (0, 0) ≤ 16 * 𝒟.R := by rw [exa_unit_dist]; omega
  rw [exa_step_eq] at h2
  rw [show bondEnd2 e = e.1 + projTorus _ (exa_unit e.2) from exa_step_eq e]
  rw [show bondEnd1 e = e.1 from rfl, S.exa_addF0 (x := e.1) _ h1 h2 (exa_small S.per S.sc hu).1 (exa_small S.per' S.sc hu).1]
  exact exa_bond_ends _ _ _

lemma exa_bC_ends {e : TorusBond m} (h1 : S.In 0 (bondEnd1 e)) (h2 : S.In 0 (bondEnd2 e)) :
    ({bondEnd1 (S.bC e), bondEnd2 (S.bC e)} : Finset (TorusSite m')) =
      {S.C (bondEnd1 e), S.C (bondEnd2 e)} := by
  have hR := S.exa_Rpos
  have hu : latDistNat (exa_unit e.2) (0, 0) ≤ 16 * 𝒟.R := by rw [exa_unit_dist]; omega
  rw [exa_step_eq] at h2
  rw [show bondEnd2 e = e.1 + projTorus _ (exa_unit e.2) from exa_step_eq e]
  rw [show bondEnd1 e = e.1 from rfl, S.exa_addC0 (x := e.1) _ h1 h2 (exa_small S.per S.sc hu).2 (exa_small S.per' S.sc hu).2]
  exact exa_bond_ends _ _ _

lemma exa_ends_D {k : ℕ} {e : TorusBond (m * 𝒟.L)} {z : TorusSite (m * 𝒟.L)} (hz : S.D (k + 1) z)
    (h : z ∈ ({bondEnd1 e, bondEnd2 e} : Finset _)) : S.D k (bondEnd1 e) ∧ S.D k (bondEnd2 e) := by
  have hR := S.exa_Rpos
  have h1 := torusSiteDist_bondEnds_le_one (m * 𝒟.L) e
  rcases Finset.mem_insert.1 h with rfl | h
  · exact ⟨S.exa_Dmono (by omega) hz, S.exa_stepD hz (by omega)⟩
  · rw [Finset.mem_singleton.1 h] at hz
    exact ⟨S.exa_stepD hz (by rw [torusSiteDist_symm]; omega), S.exa_Dmono (by omega) hz⟩

lemma exa_ends_In {k : ℕ} {e : TorusBond m} {z : TorusSite m} (hz : S.In (k + 1) z)
    (h : z ∈ ({bondEnd1 e, bondEnd2 e} : Finset _)) : S.In k (bondEnd1 e) ∧ S.In k (bondEnd2 e) := by
  have hR := S.exa_epos
  have h1 := torusSiteDist_bondEnds_le_one m e
  rcases Finset.mem_insert.1 h with rfl | h
  · exact ⟨S.exa_mono (by omega) hz, S.step hz (by omega)⟩
  · rw [Finset.mem_singleton.1 h] at hz
    exact ⟨S.step hz (by rw [torusSiteDist_symm]; omega), S.exa_mono (by omega) hz⟩

lemma exa_dist_neg {n : ℕ} [NeZero n] (x : TorusSite n) (c : LatticeSite) :
    torusSiteDist n x (x - projTorus n c) ≤ latDistNat c (0, 0) := by
  have h := torusSiteDist_proj_le (n := n) (x - projTorus n c) c (0, 0)
  have h0 : projTorus n (0, 0) = 0 := by simp [projTorus]
  rwa [h0, add_zero, sub_add_cancel] at h

lemma exa_base_dist (s : Fin 8) (b : Bool) : latDistNat (squareBond s ((0, 0), b)).1 (0, 0) ≤ 1 := by
  revert s b; decide

/-- Every bond at an image is an image. -/
lemma exa_bF_surj {k : ℕ} {z : TorusSite (m * 𝒟.L)} (hz : S.D (k + 1) z) {e' : TorusBond (m' * 𝒟.L)}
    (h : S.F z ∈ ({bondEnd1 e', bondEnd2 e'} : Finset _)) (hk : 1 ≤ k) :
    ∃ e, S.bF e = e' ∧ z ∈ ({bondEnd1 e, bondEnd2 e} : Finset _) := by
  have hR := S.exa_Rpos
  obtain ⟨b, hb⟩ := exa_bond_dir_surj S.s e'.2
  set c := (squareBond S.s ((0, 0), b)).1 with hc
  have h1 : torusSiteDist (m' * 𝒟.L) (S.F z) (e'.1 - projTorus _ c) ≤ 2 := by
    have h2 : torusSiteDist (m' * 𝒟.L) (S.F z) e'.1 ≤ 1 := by
      have h3 := torusSiteDist_bondEnds_le_one (m' * 𝒟.L) e'
      rcases Finset.mem_insert.1 h with h | h
      · rw [h]; exact (torusSiteDist_self _ _).trans_le (by omega)
      · rw [Finset.mem_singleton.1 h, torusSiteDist_symm]; exact h3
    have h3 := torusSiteDist_triangle _ (S.F z) e'.1 (e'.1 - projTorus _ c)
    have h4 := (exa_dist_neg e'.1 c).trans (exa_base_dist S.s b)
    omega
  obtain ⟨x, hx, hx', -⟩ := S.exa_surjD hz (h1.trans (by omega))
  have he : S.bF (x, b) = e' := by
    refine Prod.ext ?_ hb
    change S.F x + projTorus _ (squareBond S.s ((0, 0), b)).1 = e'.1
    rw [hx', sub_add_cancel]
  refine ⟨(x, b), he, ?_⟩
  have hends := S.exa_ends_D (k := 0) (e := ((x, b) : TorusBond (m * 𝒟.L))) (z := x) (S.exa_Dmono hk hx)
    (Finset.mem_insert_self _ _)
  rw [← he, S.exa_bF_ends hends.1 hends.2] at h
  have hz0 : S.D 0 z := S.exa_Dmono (by omega) hz
  rcases Finset.mem_insert.1 h with h | h
  · exact Finset.mem_insert.2 (Or.inl (S.injF hz0 hends.1 h))
  · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (S.injF hz0 hends.2 (Finset.mem_singleton.1 h))))

lemma exa_bC_surj {k : ℕ} {z : TorusSite m} (hz : S.In (k + 1) z) {e' : TorusBond m'}
    (h : S.C z ∈ ({bondEnd1 e', bondEnd2 e'} : Finset _)) (hk : 1 ≤ k) :
    ∃ e, S.bC e = e' ∧ z ∈ ({bondEnd1 e, bondEnd2 e} : Finset _) := by
  have hR := S.exa_epos
  obtain ⟨b, hb⟩ := exa_bond_dir_surj S.s e'.2
  set c := (squareBond S.s ((0, 0), b)).1 with hc
  have h1 : torusSiteDist m' (S.C z) (e'.1 - projTorus _ c) ≤ 2 := by
    have h2 : torusSiteDist m' (S.C z) e'.1 ≤ 1 := by
      have h3 := torusSiteDist_bondEnds_le_one m' e'
      rcases Finset.mem_insert.1 h with h | h
      · rw [h]; exact (torusSiteDist_self _ _).trans_le (by omega)
      · rw [Finset.mem_singleton.1 h, torusSiteDist_symm]; exact h3
    have h3 := torusSiteDist_triangle _ (S.C z) e'.1 (e'.1 - projTorus _ c)
    have h4 := (exa_dist_neg e'.1 c).trans (exa_base_dist S.s b)
    omega
  obtain ⟨x, hx, hx', -⟩ := S.exa_surjIn hz (h1.trans (by omega))
  have he : S.bC (x, b) = e' := by
    refine Prod.ext ?_ hb
    change S.C x + projTorus _ (squareBond S.s ((0, 0), b)).1 = e'.1
    rw [hx', sub_add_cancel]
  refine ⟨(x, b), he, ?_⟩
  have hends := S.exa_ends_In (k := 0) (e := ((x, b) : TorusBond m)) (z := x) (S.exa_mono hk hx)
    (Finset.mem_insert_self _ _)
  rw [← he, S.exa_bC_ends hends.1 hends.2] at h
  have hz0 : S.In 0 z := S.exa_mono (by omega) hz
  rcases Finset.mem_insert.1 h with h | h
  · exact Finset.mem_insert.2 (Or.inl (S.injC hz0 hends.1 h))
  · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (S.injC hz0 hends.2 (Finset.mem_singleton.1 h))))

lemma exa_mem_block {n : ℕ} [NeZero n] {Y : TorusSite n} {x : TorusSite (n * 𝒟.L)} :
    x ∈ blockSites n 𝒟.L Y ↔ blockOfFine n 𝒟.L x = Y := by simp [blockSites]

lemma exa_mem_outSeed {n : ℕ} [NeZero n] {e : TorusBond n} {x : TorusSite (n * 𝒟.L)} :
    x ∈ seedSites n 𝒟.L (.inr (.inr e)) ↔
      blockOfFine n 𝒟.L x ∈ ({bondEnd1 e, bondEnd2 e} : Finset (TorusSite n)) := by
  unfold seedSites
  simp only [Finset.mem_union, exa_mem_block, Finset.mem_insert, Finset.mem_singleton]

lemma exa_sd_sites {s₀ : Seed m 𝒟.L} {z : TorusSite (m * 𝒟.L)} (h : z ∈ seedSites m 𝒟.L s₀) (hz : S.D 1 z) :
    S.F z ∈ seedSites m' 𝒟.L (S.sd s₀) := by
  rcases s₀ with e | Y | e
  · have h1 := S.exa_ends_D (k := 0) hz h
    change S.F z ∈ ({bondEnd1 (S.bF e), bondEnd2 (S.bF e)} : Finset _)
    rw [S.exa_bF_ends h1.1 h1.2]
    rcases Finset.mem_insert.1 h with rfl | h
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.1 h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · change S.F z ∈ blockSites m' 𝒟.L (S.C Y)
    rw [exa_mem_block, S.exa_blk hz, exa_mem_block.1 h]
  · have h0 := exa_mem_outSeed.1 h
    have h1 := S.exa_ends_In (k := 0) hz h0
    change S.F z ∈ seedSites m' 𝒟.L (.inr (.inr (S.bC e)))
    rw [exa_mem_outSeed, S.exa_bC_ends h1.1 h1.2, S.exa_blk hz]
    rcases Finset.mem_insert.1 h0 with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.1 h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

lemma exa_sd_lift {s' : Seed m' 𝒟.L} {z : TorusSite (m * 𝒟.L)} (h : S.F z ∈ seedSites m' 𝒟.L s') (hz : S.D 2 z) :
    ∃ s₀, S.sd s₀ = s' ∧ z ∈ seedSites m 𝒟.L s₀ := by
  rcases s' with e | Y | e
  · obtain ⟨e₀, he, hz'⟩ := S.exa_bF_surj (k := 1) hz h le_rfl
    exact ⟨.inl e₀, congrArg Sum.inl he, hz'⟩
  · refine ⟨.inr (.inl (blockOfFine m 𝒟.L z)), ?_, exa_mem_block.2 rfl⟩
    have h1 := exa_mem_block.1 h
    rw [S.exa_blk hz] at h1
    exact congrArg (fun Y => Sum.inr (Sum.inl Y)) h1
  · have h0 := exa_mem_outSeed.1 h
    rw [S.exa_blk hz] at h0
    obtain ⟨e₀, he, hz'⟩ := S.exa_bC_surj (k := 1) hz h0 le_rfl
    exact ⟨.inr (.inr e₀), congrArg (fun e => Sum.inr (Sum.inr e)) he, exa_mem_outSeed.2 hz'⟩

/-- Seeds that meet the region are determined by their images. -/
lemma exa_sd_inj {s₀ s₁ : Seed m 𝒟.L} {z w : TorusSite (m * 𝒟.L)} (hz : z ∈ seedSites m 𝒟.L s₀)
    (hw : w ∈ seedSites m 𝒟.L s₁) (hzD : S.D 1 z) (hwD : S.D 1 w) (h : S.sd s₀ = S.sd s₁) : s₀ = s₁ := by
  rcases s₀ with e | Y | e <;> rcases s₁ with e' | Y' | e'
  · have h1 : S.bF e = S.bF e' := Sum.inl_injective h
    have h2 := exa_bond_inj S.s e.2 e'.2 (show (S.bF e).2 = (S.bF e').2 by rw [h1])
    have h3 : S.F e.1 = S.F e'.1 := by
      have h4 := congrArg Prod.fst h1
      simp only [bF, exa_bond, h2] at h4
      exact add_right_cancel h4
    exact congrArg Sum.inl (Prod.ext (S.injF (S.exa_ends_D (k := 0) hzD hz).1 (S.exa_ends_D (k := 0) hwD hw).1 h3) h2)
  · exact absurd h (by simp [sd])
  · exact absurd h (by simp [sd])
  · exact absurd h (by simp [sd])
  · have h1 : S.C Y = S.C Y' := Sum.inl_injective (Sum.inr_injective h)
    rw [← exa_mem_block.1 hz, ← exa_mem_block.1 hw] at h1 ⊢
    rw [S.injC (S.exa_mono (Nat.zero_le _) hzD) (S.exa_mono (Nat.zero_le _) hwD) h1]
  · exact absurd h (by simp [sd])
  · exact absurd h (by simp [sd])
  · exact absurd h (by simp [sd])
  · have h1 : S.bC e = S.bC e' := Sum.inr_injective (Sum.inr_injective h)
    have h2 := exa_bond_inj S.s e.2 e'.2 (show (S.bC e).2 = (S.bC e').2 by rw [h1])
    have h3 : S.C e.1 = S.C e'.1 := by
      have h4 := congrArg Prod.fst h1
      simp only [bC, exa_bond, h2] at h4
      exact add_right_cancel h4
    exact congrArg (fun e => Sum.inr (Sum.inr e))
      (Prod.ext (S.injC (S.exa_ends_In (k := 0) hzD (exa_mem_outSeed.1 hz)).1
        (S.exa_ends_In (k := 0) hwD (exa_mem_outSeed.1 hw)).1 h3) h2)

/-! ### 2. Patterns -/

/-- Two patterns agree along the similarity. -/
def AgP (P : Finset (Seed m 𝒟.L)) (P' : Finset (Seed m' 𝒟.L)) : Prop :=
  ∀ s₀ z, z ∈ seedSites m 𝒟.L s₀ → S.D 1 z → (S.sd s₀ ∈ P' ↔ s₀ ∈ P)

variable {S} {P : Finset (Seed m 𝒟.L)} {P' : Finset (Seed m' 𝒟.L)}

lemma exa_near_iff (hP : S.AgP P P') {r : ℝ} (hr : r ≤ 40) {k : ℕ} (hk : 3 ≤ k)
    {B : Finset (TorusSite (m * 𝒟.L))} (hB : ∀ x ∈ B, S.D k x) :
    𝒟.near m' P' r (B.image S.F) ↔ 𝒟.near m P r B := by
  have hd : ∀ {n : ℕ} [NeZero n] {x z : TorusSite (n * 𝒟.L)}, torusL1Dist (n * 𝒟.L) x z ≤ r * 𝒟.R →
      torusSiteDist (n * 𝒟.L) x z ≤ 40 * 𝒟.R := by
    intro n _ x z h
    rw [exa_L1] at h
    have h1 : r * (𝒟.R : ℝ) ≤ 40 * 𝒟.R := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact_mod_cast h.trans h1
  constructor
  · rintro ⟨s', hs', x', hx', z', hz', hxz⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨z, hz, rfl, hzd⟩ := S.exa_surjD (k := k - 1) (by rw [Nat.sub_add_cancel (by omega)]; exact hB x hx) (hd hxz)
    obtain ⟨s₀, rfl, hs₀⟩ := S.exa_sd_lift hz' (S.exa_Dmono (by omega) hz)
    refine ⟨s₀, (hP s₀ z hs₀ (S.exa_Dmono (by omega) hz)).1 hs', x, hx, z, hs₀, ?_⟩
    rw [exa_L1] at hxz ⊢
    rwa [hzd]
  · rintro ⟨s₀, hs₀, x, hx, z, hz, hxz⟩
    have hzD : S.D (k - 1) z :=
      S.exa_stepD (by rw [Nat.sub_add_cancel (by omega)]; exact hB x hx) (hd hxz)
    refine ⟨S.sd s₀, (hP s₀ z hz (S.exa_Dmono (by omega) hzD)).2 hs₀, S.F x, Finset.mem_image_of_mem _ hx, S.F z,
      S.exa_sd_sites hz (S.exa_Dmono (by omega) hzD), ?_⟩
    rw [exa_L1] at hxz ⊢
    rwa [S.distF (S.exa_mono (Nat.zero_le _) (hB x hx)) (S.exa_mono (Nat.zero_le _) hzD)]

lemma exa_near_one (hP : S.AgP P P') {r : ℝ} (hr : r ≤ 40) {x : TorusSite (m * 𝒟.L)} (hx : S.D 3 x) :
    𝒟.near m' P' r {S.F x} ↔ 𝒟.near m P r {x} := by
  have h := exa_near_iff hP hr le_rfl (B := {x}) (fun y hy => by rwa [Finset.mem_singleton.1 hy])
  rwa [Finset.image_singleton] at h

lemma exa_hole_iff (hP : S.AgP P P') {x : TorusSite (m * 𝒟.L)} (hx : S.D 3 x) :
    S.F x ∈ 𝒟.hole m' P' ↔ x ∈ 𝒟.hole m P := by
  unfold GasData.hole
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr (by simp) (exa_near_one hP (by norm_num) hx)

/-! ### 3. Rows -/

variable (S)

/-- Image of a row. -/
noncomputable def row : GasData.Row m 𝒟.L → GasData.Row m' 𝒟.L := Sum.map S.fr S.ob

variable {S}

lemma exa_site_row {i : GasData.Row m 𝒟.L} (h : S.In 0 (exa_site 𝒟 m i)) :
    exa_site 𝒟 m' (S.row i) = S.C (exa_site 𝒟 m i) := by
  rcases i with f | o
  · change blockOfFine m' 𝒟.L (fineTurn m' 𝒟.L (vac_mul S.s f.1) (S.rF f.1 f.2.2)) = _
    rw [exa_turn_rF]
    exact S.exa_blk h
  · exact S.exa_turn_rC _ _

lemma exa_blockSites_image {Y : TorusSite m} (hY : S.In 0 Y) :
    blockSites m' 𝒟.L (S.C Y) = (blockSites m 𝒟.L Y).image S.F := by
  ext x'
  rw [exa_mem_block, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨x, hx, hx'⟩ := S.exa_surjB hY h
    exact ⟨x, exa_mem_block.2 hx, hx'⟩
  · rintro ⟨x, hx, rfl⟩
    have h := exa_mem_block.1 hx
    rw [S.exa_blk (k := 0) (by unfold D; rwa [h]), h]

lemma exa_rowCell {i : GasData.Row m 𝒟.L} (h : S.In 0 (exa_site 𝒟 m i)) :
    GasData.rowCell (S.row i) = (GasData.rowCell i).image S.F := by
  rcases i with f | o
  · change ({fineTurn m' 𝒟.L (vac_mul S.s f.1) (S.rF f.1 f.2.2)} : Finset _) = _
    rw [exa_turn_rF]
    exact (Finset.image_singleton _ _).symm
  · change blockSites m' 𝒟.L (coarseTurn m' (vac_mul S.s o.1) (S.rC o.1 o.2)) = _
    rw [exa_turn_rC]
    exact exa_blockSites_image h

lemma exa_cell_D {i : GasData.Row m 𝒟.L} {k : ℕ} (h : S.In k (exa_site 𝒟 m i)) :
    ∀ x ∈ GasData.rowCell i, S.D k x := by
  intro x hx
  rcases i with f | o
  · rw [Finset.mem_singleton.1 hx]; exact h
  · unfold D; rw [exa_mem_block.1 hx]; exact h

lemma exa_near_row (hP : S.AgP P P') {r : ℝ} (hr : r ≤ 40) {i : GasData.Row m 𝒟.L} (hi : S.In 3 (exa_site 𝒟 m i)) :
    𝒟.near m' P' r (GasData.rowCell (S.row i)) ↔ 𝒟.near m P r (GasData.rowCell i) := by
  rw [exa_rowCell (S.exa_mono (by omega) hi)]
  exact exa_near_iff hP hr le_rfl (exa_cell_D hi)

lemma exa_sel_iff (hP : S.AgP P P') {i : GasData.Row m 𝒟.L} (hi : S.In 3 (exa_site 𝒟 m i)) :
    𝒟.selRow m' P' (S.row i) ↔ 𝒟.selRow m P i := by
  have h := not_congr (exa_near_row hP (r := 5 / 2) (by norm_num) hi)
  unfold GasData.near at h
  push Not at h
  exact h

lemma exa_row_inj {i i' : GasData.Row m 𝒟.L} (hi : S.In 0 (exa_site 𝒟 m i)) (hi' : S.In 0 (exa_site 𝒟 m i'))
    (h : S.row i = S.row i') : i = i' := by
  have hmul : ∀ g g' : Fin 8, vac_mul S.s g = vac_mul S.s g' → g = g' := fun g g' hg =>
    (vac_mulEquiv S.s).injective hg
  rcases i with ⟨g, l, y⟩ | ⟨g, y⟩ <;> rcases i' with ⟨g', l', y'⟩ | ⟨g', y'⟩
  · have h1 := Sum.inl_injective h
    simp only [fr, Prod.mk.injEq] at h1
    obtain ⟨h2, rfl, h4⟩ := h1
    obtain rfl := hmul _ _ h2
    obtain rfl : y = y' := S.exa_rF_inj (k := 0) hi hi' h4
    rfl
  · exact absurd h (by simp [row])
  · exact absurd h (by simp [row])
  · have h1 := Sum.inr_injective h
    simp only [ob, Prod.mk.injEq] at h1
    obtain ⟨h2, h4⟩ := h1
    obtain rfl := hmul _ _ h2
    obtain rfl : y = y' := S.exa_rC_inj (k := 0) hi hi' h4
    rfl

/-- Every row near an image is an image. -/
lemma exa_row_surj {k : ℕ} {Y : TorusSite m} (hY : S.In (k + 1) Y) {i' : GasData.Row m' 𝒟.L}
    (h : torusSiteDist m' (S.C Y) (exa_site 𝒟 m' i') ≤ exa_e 𝒟) :
    ∃ i, S.In k (exa_site 𝒟 m i) ∧ S.row i = i' := by
  obtain ⟨Z, hZ, hZ', -⟩ := S.exa_surjIn hY h
  rcases i' with ⟨g', l, y'⟩ | ⟨g', y'⟩
  · obtain ⟨g, rfl⟩ := (vac_mulEquiv S.s).surjective g'
    obtain ⟨z, hz, hz'⟩ := S.exa_surjB (S.exa_mono (Nat.zero_le _) hZ) hZ'.symm
    obtain ⟨y, rfl⟩ := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) g).surjective z
    refine ⟨.inl (g, l, y), ?_, ?_⟩
    · change S.In k (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y))
      rw [show blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y) = Z from hz]; exact hZ
    · have h1 : S.rF g y = y' := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m' * 𝒟.L)) (vac_mul S.s g)).injective
        ((S.exa_turn_rF g y).trans hz')
      change (Sum.inl (vac_mul S.s g, l, S.rF g y) : GasData.Row m' 𝒟.L) = _
      rw [h1]; rfl
  · obtain ⟨g, rfl⟩ := (vac_mulEquiv S.s).surjective g'
    obtain ⟨y, rfl⟩ := (vac_turn (0 : ZMod m) g).surjective Z
    refine ⟨.inr (g, y), hZ, ?_⟩
    have h1 : S.rC g y = y' := (vac_turn (0 : ZMod m') (vac_mul S.s g)).injective ((S.exa_turn_rC g y).trans hZ')
    change (Sum.inr (vac_mul S.s g, S.rC g y) : GasData.Row m' 𝒟.L) = _
    rw [h1]; rfl

lemma exa_torusQ {Y : TorusSite m} (hY : S.In 0 Y) {x : TorusSite (m * 𝒟.L)} (hx : S.D 0 x) :
    torusQ smoothL5Profile1D 𝒟.L m' (S.C Y) (S.F x) = torusQ smoothL5Profile1D 𝒟.L m Y x := by
  rw [exa_torusQ_eq S.sc.L_ge, exa_torusQ_eq S.sc.L_ge, ← (vac_blk (L := 𝒟.L) S.s).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [vac_weight_blk, ← S.pt hY]
  congr 1
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
  exact S.injF (by rwa [vac_blockOf_pt]) hx h

lemma exa_rowMat {i : GasData.Row m 𝒟.L} (hi : S.In 0 (exa_site 𝒟 m i)) {x : TorusSite (m * 𝒟.L)}
    (hx : S.D 0 x) : 𝒟.rowMat m' (S.row i) (S.F x) = 𝒟.rowMat m i x := by
  rcases i with f | o
  · obtain ⟨y, rfl⟩ := (vac_turn ((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L)) f.1).surjective x
    have h1 := exa_rowMat_inl 𝒟 m f y
    have h2 := exa_rowMat_inl 𝒟 m' (S.fr f) (S.rF f.1 y)
    rw [show fineTurn m' 𝒟.L (S.fr f).1 (S.rF f.1 y) = S.F (fineTurn m 𝒟.L f.1 y) from S.exa_turn_rF _ _] at h2
    refine h2.trans (Eq.trans ?_ h1.symm)
    exact congrArg _ (S.kX f.1 f.2.1 hi hx).symm
  · change -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m' (coarseTurn m' (vac_mul S.s o.1) (S.rC o.1 o.2))
      (S.F x)) = _
    rw [exa_turn_rC, exa_torusQ (Y := coarseTurn m o.1 o.2) hi hx]
    rfl

/-- Agreement of functions on the rows. -/
def AgR {α : Type*} (S : exa_Sim 𝒟 m m') (j : ℕ) (w : GasData.Row m 𝒟.L → α) (w' : GasData.Row m' 𝒟.L → α) : Prop :=
  ∀ i, S.In j (exa_site 𝒟 m i) → w' (S.row i) = w i

lemma exa_linRow {j : ℕ} {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} {ξ'} (hξ : S.AgF j ξ ξ') :
    S.AgR (j + 1) (𝒟.linRow m ξ) (𝒟.linRow m' ξ') := by
  intro i hi
  funext a
  rw [exa_linRow_eq, exa_linRow_eq]
  refine (exa_sum_tr (fun x => S.D j x) S.F _ _ (fun a b ha hb hab =>
    S.injF (S.exa_mono (Nat.zero_le _) ha) (S.exa_mono (Nat.zero_le _) hb) hab)
    (fun x hx => ?_) (fun x' hx' => ?_) (fun x hx => ?_)).symm
  · exact S.step hi (exa_rowMat_supp S.sc (left_ne_zero_of_mul hx))
  · have h1 := exa_rowMat_supp S.sc (left_ne_zero_of_mul hx')
    rw [exa_site_row (S.exa_mono (Nat.zero_le _) hi)] at h1
    obtain ⟨Z, hZ, hZ', -⟩ := S.exa_surjIn hi h1
    obtain ⟨x, hx, rfl⟩ := S.exa_surjB (S.exa_mono (Nat.zero_le _) hZ) hZ'.symm
    exact ⟨x, by unfold D; rwa [hx], rfl⟩
  · rw [exa_rowMat (S.exa_mono (Nat.zero_le _) hi) (S.exa_mono (Nat.zero_le _) hx), hξ x hx]

lemma exa_gradRow {j : ℕ} {w : GasData.Row m 𝒟.L → Fin M.dim → ℝ} {w'} (hw : S.AgR j w w') :
    S.AgF (j + 1) (𝒟.gradRow m w) (𝒟.gradRow m' w') := by
  intro x hx
  funext a
  unfold GasData.gradRow
  refine (exa_sum_tr (fun i => S.In j (exa_site 𝒟 m i)) S.row _ _ (fun a b ha hb hab =>
    exa_row_inj (S.exa_mono (Nat.zero_le _) ha) (S.exa_mono (Nat.zero_le _) hb) hab)
    (fun i hi => ?_) (fun i' hi' => ?_) (fun i hi => ?_)).symm
  · have h1 := exa_rowMat_supp S.sc (left_ne_zero_of_mul hi)
    rw [torusSiteDist_symm] at h1
    exact S.step hx h1
  · have h1 := exa_rowMat_supp S.sc (left_ne_zero_of_mul hi')
    rw [torusSiteDist_symm, S.exa_blk hx] at h1
    exact exa_row_surj hx h1
  · rw [exa_rowMat (S.exa_mono (Nat.zero_le _) hi) (S.exa_mono (Nat.zero_le _) hx), hw i hi]

end exa_Sim

end PCMMassGap
