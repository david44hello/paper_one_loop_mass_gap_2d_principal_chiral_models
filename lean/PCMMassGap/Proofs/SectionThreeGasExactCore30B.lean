-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactValue30B
import Mathlib

/-!
# Section 3, the gas of one step: the core factor of a part of a pattern

`exa_core Pt Cp` is the core factor of the seeds in `Cp`, computed with the spins of the whole pattern `Pt`. For
`Cp = Pt` it is `GasData.coreVal` (`exa_core_self`). It is a product over separated parts (`exa_core_union`),
and it is carried along by a local similarity (`exa_Sim.exa_core_tr`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

section Core

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Factor of an input bond. -/
noncomputable def exa_coreE (Cp : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
    (q : TorusConfig M (m * 𝒟.L)) (e : TorusBond (m * 𝒟.L)) : ℝ :=
  if 𝒟.inSeed m Cp e then
    (1 - edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e)) *
      (if e ∈ cb ↔ 𝒟.t < torusBondChord M (m * 𝒟.L) q e then 1 else 0)
  else if 𝒟.near m Cp 14 (seedSites m 𝒟.L (.inl e)) then edgeProf 𝒟.t (torusBondChord M (m * 𝒟.L) q e) else 1

/-- Factor of an observation. -/
noncomputable def exa_coreO (Cp : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (q : TorusConfig M (m * 𝒟.L))
    (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Y : TorusSite m) : ℝ :=
  if (.inr (.inl Y) : Seed m 𝒟.L) ∈ Cp then 1 - obsProf 𝒟.W 𝒟.t (M.chordDist (V Y) (𝒟.model.obsCenter m q tag Y))
  else if 𝒟.near m Cp 14 (blockSites m 𝒟.L Y) then
    obsProf 𝒟.W 𝒟.t (M.chordDist (V Y) (𝒟.model.obsCenter m q tag Y)) else 1

/-- Exponent of the core: rows minus affine squares, stationary squares, list terms. -/
noncomputable def exa_coreX (τ : ℝ) (Pt Cp : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) (Z : GasData.Field M m 𝒟.L) : ℝ :=
  𝒟.b * (𝒟.model.assignedRows m 𝒟.d0 𝒟.t τ 𝒟.R V (𝒟.spins m Pt V u Z) tag Cp -
      𝒟.model.selectedSquares m 𝒟.R V (𝒟.ang m Pt V u Z) Pt Cp) +
    𝒟.b / 2 * (∑ i : GasData.Row m 𝒟.L, if 𝒟.near m Cp 8 (GasData.rowCell i) then
      ∑ a, 𝒟.statRow m Pt V u i a ^ 2 else 0) +
    ∑ x : TorusSite (m * 𝒟.L), if 𝒟.near m Cp 14 {x} then
      listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg (𝒟.spins m Pt V u Z) x))
        (anchoredCfg (𝒟.spins m Pt V u Z) x) else 0

/-- Core factor of the seeds in `Cp`, with the spins of the pattern `Pt`. -/
noncomputable def exa_core (τ : ℝ) (Pt Cp : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Z : GasData.Field M m 𝒟.L) : ℝ :=
  (∏ e : TorusBond (m * 𝒟.L), exa_coreE 𝒟 m Cp cb (𝒟.spins m Pt V u Z) e) *
  (∏ Y : TorusSite m, exa_coreO 𝒟 m Cp V (𝒟.spins m Pt V u Z) tag Y) *
  𝒟.attach m Pt (𝒟.ang m Pt V u Z) (Finset.univ.filter fun x => 𝒟.near m Cp 24 {x}) *
  ((𝒟.chart.c₀ * (2 * Real.pi / 𝒟.b) ^ ((M.dim : ℝ) / 2)) ^ (𝒟.hole m Cp).card)⁻¹ *
  Real.exp ((M.dim : ℝ) / 2 * ∑ x, if 𝒟.near m Cp 16 {x} then 𝒟.detLead m Pt x - 𝒟.detLead m ∅ x else 0) *
  Real.exp (-(exa_coreX 𝒟 m τ Pt Cp V u tag Z))

variable {𝒟 m}

lemma exa_near_mono {P : Finset (Seed m 𝒟.L)} {r r' : ℝ} (h : r ≤ r') {B : Finset (TorusSite (m * 𝒟.L))}
    (hn : 𝒟.near m P r B) : 𝒟.near m P r' B := by
  obtain ⟨s, hs, x, hx, z, hz, hd⟩ := hn
  exact ⟨s, hs, x, hx, z, hz, hd.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩

lemma exa_winEnt_congr {A : Type*} {B B' : A → A → ℝ} {W : Finset A} (h : ∀ a ∈ W, ∀ b ∈ W, B a b = B' a b)
    (y x : A) : exa_winEnt B W y x = exa_winEnt B' W y x := by
  unfold exa_winEnt
  split_ifs with h1
  · have h2 : (Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1) = Matrix.of fun a b : {z // z ∈ W} => B' a.1 b.1 := by
      ext a b
      exact h a.1 a.2 b.1 b.2
    rw [h2]
  · rfl

/-- Far from the seeds the leading determinant is that of the empty pattern. -/
lemma exa_detLead_far (h𝒟 : exa_Scales 𝒟) {P : Finset (Seed m 𝒟.L)} {x : TorusSite (m * 𝒟.L)}
    (hx : ¬𝒟.near m P 16 {x}) : 𝒟.detLead m P x = 𝒟.detLead m ∅ x := by
  have hr := h𝒟.kr
  have hno : ∀ z, torusSiteDist (m * 𝒟.L) x z ≤ 13 * 𝒟.R → z ∉ 𝒟.hole m P := by
    intro z hz hzh
    obtain ⟨s, hs, y, hy, w, hw, hd⟩ := (Finset.mem_filter.1 hzh).2
    rw [Finset.mem_singleton.1 hy] at hd
    refine hx ⟨s, hs, x, Finset.mem_singleton_self _, w, hw, ?_⟩
    rw [exa_L1] at hd ⊢
    have h1 : torusSiteDist (m * 𝒟.L) z w ≤ 3 * 𝒟.R := by exact_mod_cast hd
    have h2 := torusSiteDist_triangle _ x z w
    exact_mod_cast (show torusSiteDist (m * 𝒟.L) x w ≤ 16 * 𝒟.R by omega)
  have hhole : ∀ z, z ∉ 𝒟.hole m ∅ := fun z hz => by
    obtain ⟨s, hs, -⟩ := (Finset.mem_filter.1 hz).2
    exact Finset.notMem_empty s hs
  have hwin : ∀ (y : TorusSite (m * 𝒟.L)) (r : ℕ), torusSiteDist (m * 𝒟.L) x y + r ≤ 13 * 𝒟.R →
      exa_win 𝒟 m (𝒟.hole m P) r y = exa_win 𝒟 m (𝒟.hole m ∅) r y := by
    intro y r hy
    refine Finset.filter_congr fun z _ => ?_
    refine and_congr_left fun hz => ?_
    rw [exa_L1, Nat.cast_le] at hz
    have h2 := torusSiteDist_triangle _ x y z
    exact iff_of_true (hno z (by omega)) (hhole z)
  have hcov : ∀ a b, torusSiteDist (m * 𝒟.L) x a ≤ 𝒟.R → torusSiteDist (m * 𝒟.L) x b ≤ 𝒟.R →
      𝒟.winCov m P a b = 𝒟.winCov m ∅ a b := by
    intro a b ha hb
    rw [exa_winCov_eq, exa_winCov_eq, hwin a _ (by omega), hwin b _ (by omega)]
    simp only [hno a (by omega), hno b (by omega), hhole]
  unfold GasData.detLead
  rw [ite_eq_right (hno x (by rw [torusSiteDist_self]; omega)), ite_eq_right (hhole x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  congr 1
  rw [exa_resWin_eq, exa_resWin_eq, ite_eq_right (hno x (by rw [torusSiteDist_self]; omega)),
    ite_eq_right (hhole x), hwin x _ (by rw [torusSiteDist_self]; omega)]
  refine exa_winEnt_congr (fun a ha b hb => ?_) _ _
  have h1 := (Finset.mem_filter.1 ha).2.2
  have h2 := (Finset.mem_filter.1 hb).2.2
  rw [exa_L1, Nat.cast_le] at h1 h2
  rw [hcov a b h1 h2]

/-- The core factor of a pattern. -/
lemma exa_core_self (h𝒟 : exa_Scales 𝒟) (τ : ℝ) (Pt : Finset (Seed m 𝒟.L)) (cb : Finset (TorusBond (m * 𝒟.L)))
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Z : GasData.Field M m 𝒟.L) :
    𝒟.coreVal m τ Pt cb V u tag Z = exa_core 𝒟 m τ Pt Pt cb V u tag Z := by
  have h1 : ∑ x, (𝒟.detLead m Pt x - 𝒟.detLead m ∅ x) =
      ∑ x, if 𝒟.near m Pt 16 {x} then 𝒟.detLead m Pt x - 𝒟.detLead m ∅ x else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [exa_detLead_far h𝒟 hx, sub_self]
  unfold exa_core exa_coreE exa_coreO exa_coreX GasData.coreVal
  rw [← h1]

/-! ### Products over separated parts -/

/-- Two sets of seeds are farther than `100 R` from each other. -/
def exa_Sep (C₁ C₂ : Finset (Seed m 𝒟.L)) : Prop :=
  ∀ s₁ ∈ C₁, ∀ s₂ ∈ C₂, ∀ z₁ ∈ seedSites m 𝒟.L s₁, ∀ z₂ ∈ seedSites m 𝒟.L s₂,
    100 * 𝒟.R < torusSiteDist (m * 𝒟.L) z₁ z₂

lemma exa_near_union {C₁ C₂ : Finset (Seed m 𝒟.L)} {r : ℝ} {B : Finset (TorusSite (m * 𝒟.L))} :
    𝒟.near m (C₁ ∪ C₂) r B ↔ 𝒟.near m C₁ r B ∨ 𝒟.near m C₂ r B := by
  unfold GasData.near
  simp only [Finset.mem_union, or_and_right, exists_or]

variable {C₁ C₂ : Finset (Seed m 𝒟.L)} (hsep : exa_Sep C₁ C₂)
include hsep

lemma exa_sep_near {r : ℝ} (hr : r ≤ 24) {B : Finset (TorusSite (m * 𝒟.L))}
    (hB : ∀ x ∈ B, ∀ y ∈ B, torusSiteDist (m * 𝒟.L) x y ≤ 8 * 𝒟.R) (h₁ : 𝒟.near m C₁ r B)
    (h₂ : 𝒟.near m C₂ r B) : False := by
  obtain ⟨s₁, hs₁, x, hx, z, hz, hd⟩ := h₁
  obtain ⟨s₂, hs₂, y, hy, w, hw, hd'⟩ := h₂
  have key : ∀ x z : TorusSite (m * 𝒟.L), torusL1Dist (m * 𝒟.L) x z ≤ r * 𝒟.R →
      torusSiteDist (m * 𝒟.L) x z ≤ 24 * 𝒟.R := by
    intro x z h
    rw [exa_L1] at h
    have h1 : r * (𝒟.R : ℝ) ≤ 24 * 𝒟.R := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
    exact_mod_cast h.trans h1
  have h1 := key _ _ hd
  have h2 := key _ _ hd'
  have h3 := hB x hx y hy
  have h4 := hsep s₁ hs₁ s₂ hs₂ z hz w hw
  have h5 := torusSiteDist_triangle _ z x w
  have h6 := torusSiteDist_triangle _ x y w
  rw [torusSiteDist_symm _ z x] at h5
  omega

omit hsep in
lemma exa_diam_block (h𝒟 : exa_Scales 𝒟) (Y : TorusSite m) :
    ∀ x ∈ blockSites m 𝒟.L Y, ∀ y ∈ blockSites m 𝒟.L Y, torusSiteDist (m * 𝒟.L) x y ≤ 8 * 𝒟.R := by
  intro x hx y hy
  have h1 := exa_same_block ((exa_Sim.exa_mem_block.1 hx).trans (exa_Sim.exa_mem_block.1 hy).symm)
  have h2 := h𝒟.R_ge
  omega

omit hsep in
lemma exa_diam_cell (h𝒟 : exa_Scales 𝒟) (i : GasData.Row m 𝒟.L) :
    ∀ x ∈ GasData.rowCell i, ∀ y ∈ GasData.rowCell i, torusSiteDist (m * 𝒟.L) x y ≤ 8 * 𝒟.R := by
  rcases i with f | o
  · intro x hx y hy
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy, torusSiteDist_self]
    omega
  · exact exa_diam_block h𝒟 _

omit hsep in
lemma exa_diam_one (x : TorusSite (m * 𝒟.L)) :
    ∀ y ∈ ({x} : Finset (TorusSite (m * 𝒟.L))), ∀ z ∈ ({x} : Finset (TorusSite (m * 𝒟.L))),
      torusSiteDist (m * 𝒟.L) y z ≤ 8 * 𝒟.R := by
  intro y hy z hz
  rw [Finset.mem_singleton.1 hy, Finset.mem_singleton.1 hz, torusSiteDist_self]
  omega

omit hsep in
lemma exa_diam_edge (h𝒟 : exa_Scales 𝒟) (e : TorusBond (m * 𝒟.L)) :
    ∀ y ∈ seedSites m 𝒟.L (.inl e), ∀ z ∈ seedSites m 𝒟.L (.inl e), torusSiteDist (m * 𝒟.L) y z ≤ 8 * 𝒟.R := by
  intro y hy z hz
  have h1 := torusSiteDist_bondEnds_le_one (m * 𝒟.L) e
  have h2 := h𝒟.R_ge
  have h3 := h𝒟.L_ge
  have hy' : y = bondEnd1 e ∨ y = bondEnd2 e := by simpa [seedSites] using hy
  have hz' : z = bondEnd1 e ∨ z = bondEnd2 e := by simpa [seedSites] using hz
  rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl
  · rw [torusSiteDist_self]; omega
  · omega
  · rw [torusSiteDist_symm]; omega
  · rw [torusSiteDist_self]; omega

/-- A sum of terms near the seeds splits. -/
lemma exa_sum_split {A : Type*} [Fintype A] {r : ℝ} (hr : r ≤ 24) (B : A → Finset (TorusSite (m * 𝒟.L)))
    (hB : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, torusSiteDist (m * 𝒟.L) x y ≤ 8 * 𝒟.R) (f : A → ℝ) :
    (∑ i, if 𝒟.near m (C₁ ∪ C₂) r (B i) then f i else 0) =
      (∑ i, if 𝒟.near m C₁ r (B i) then f i else 0) + ∑ i, if 𝒟.near m C₂ r (B i) then f i else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : 𝒟.near m C₁ r (B i)
  · have h2 : ¬𝒟.near m C₂ r (B i) := fun h2 => exa_sep_near hsep hr (hB i) h1 h2
    simp [exa_near_union, h1, h2]
  · simp [exa_near_union, h1]

lemma exa_seed_near {s : Seed m 𝒟.L} (hs : s ∈ C₁) {r : ℝ} (hr : 0 ≤ r) : 𝒟.near m C₁ r (seedSites m 𝒟.L s) := by
  have hne : (seedSites m 𝒟.L s).Nonempty := by
    rcases s with e | Y | e
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact ⟨blockCorner m 𝒟.L Y, exa_Sim.exa_mem_block.2 (vac_blockOf_corner Y)⟩
    · exact ⟨blockCorner m 𝒟.L (bondEnd1 e), Finset.mem_union_left _
        (exa_Sim.exa_mem_block.2 (vac_blockOf_corner _))⟩
  obtain ⟨z, hz⟩ := hne
  refine ⟨s, hs, z, hz, z, hz, ?_⟩
  rw [torusL1Dist_self]; positivity

/-- **Separated parts factor.** -/
theorem exa_core_union (h𝒟 : exa_Scales 𝒟) {τ : ℝ} {Pt : Finset (Seed m 𝒟.L)} {cb₁ cb₂ : Finset (TorusBond (m * 𝒟.L))}
    (h₁ : ∀ e ∈ cb₁, 𝒟.inSeed m C₁ e) (h₂ : ∀ e ∈ cb₂, 𝒟.inSeed m C₂ e)
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Z : GasData.Field M m 𝒟.L) :
    exa_core 𝒟 m τ Pt (C₁ ∪ C₂) (cb₁ ∪ cb₂) V u tag Z =
      exa_core 𝒟 m τ Pt C₁ cb₁ V u tag Z * exa_core 𝒟 m τ Pt C₂ cb₂ V u tag Z := by
  have hsep' : exa_Sep C₂ C₁ := fun s₁ hs₁ s₂ hs₂ z₁ hz₁ z₂ hz₂ => by
    rw [torusSiteDist_symm]; exact hsep s₂ hs₂ s₁ hs₁ z₂ hz₂ z₁ hz₁
  set q := 𝒟.spins m Pt V u Z
  set ξ := 𝒟.ang m Pt V u Z
  have hE : ∀ e, exa_coreE 𝒟 m (C₁ ∪ C₂) (cb₁ ∪ cb₂) q e = exa_coreE 𝒟 m C₁ cb₁ q e * exa_coreE 𝒟 m C₂ cb₂ q e := by
    intro e
    have hB := exa_diam_edge (m := m) h𝒟 e
    have hU : 𝒟.inSeed m (C₁ ∪ C₂) e ↔ 𝒟.inSeed m C₁ e ∨ 𝒟.inSeed m C₂ e := Finset.mem_union
    unfold exa_coreE
    by_cases c1 : 𝒟.inSeed m C₁ e
    · have n1 : 𝒟.near m C₁ 14 (seedSites m 𝒟.L (.inl e)) := exa_seed_near hsep c1 (by norm_num)
      have n2 : ¬𝒟.near m C₂ 14 (seedSites m 𝒟.L (.inl e)) := fun h => exa_sep_near hsep (by norm_num) hB n1 h
      have c2 : ¬𝒟.inSeed m C₂ e := fun h => n2 (exa_seed_near hsep' h (by norm_num))
      have hcb : e ∈ cb₁ ∪ cb₂ ↔ e ∈ cb₁ := by
        rw [Finset.mem_union]; exact or_iff_left fun h => c2 (h₂ e h)
      simp only [hU, c1, c2, n2, hcb, or_false, if_true, if_false, mul_one]
    · by_cases c2 : 𝒟.inSeed m C₂ e
      · have n1 : 𝒟.near m C₂ 14 (seedSites m 𝒟.L (.inl e)) := exa_seed_near hsep' c2 (by norm_num)
        have n2 : ¬𝒟.near m C₁ 14 (seedSites m 𝒟.L (.inl e)) := fun h => exa_sep_near hsep (by norm_num) hB h n1
        have hcb : e ∈ cb₁ ∪ cb₂ ↔ e ∈ cb₂ := by
          rw [Finset.mem_union]; exact or_iff_right fun h => c1 (h₁ e h)
        simp only [hU, c1, c2, n2, hcb, false_or, if_true, if_false, one_mul]
      · by_cases n1 : 𝒟.near m C₁ 14 (seedSites m 𝒟.L (.inl e))
        · have n2 : ¬𝒟.near m C₂ 14 (seedSites m 𝒟.L (.inl e)) := fun h => exa_sep_near hsep (by norm_num) hB n1 h
          simp only [hU, exa_near_union, c1, c2, n1, n2, or_false, if_true, if_false, mul_one]
        · simp only [hU, exa_near_union, c1, c2, n1, false_or, if_false, one_mul]
  have hO : ∀ Y, exa_coreO 𝒟 m (C₁ ∪ C₂) V q tag Y = exa_coreO 𝒟 m C₁ V q tag Y * exa_coreO 𝒟 m C₂ V q tag Y := by
    intro Y
    have hB := exa_diam_block (m := m) h𝒟 Y
    have hU : (.inr (.inl Y) : Seed m 𝒟.L) ∈ C₁ ∪ C₂ ↔ (.inr (.inl Y) : Seed m 𝒟.L) ∈ C₁ ∨
        (.inr (.inl Y) : Seed m 𝒟.L) ∈ C₂ := Finset.mem_union
    unfold exa_coreO
    by_cases c1 : (.inr (.inl Y) : Seed m 𝒟.L) ∈ C₁
    · have n1 : 𝒟.near m C₁ 14 (blockSites m 𝒟.L Y) := exa_seed_near hsep c1 (by norm_num)
      have n2 : ¬𝒟.near m C₂ 14 (blockSites m 𝒟.L Y) := fun h => exa_sep_near hsep (by norm_num) hB n1 h
      have c2 : (.inr (.inl Y) : Seed m 𝒟.L) ∉ C₂ := fun h => n2 (exa_seed_near hsep' h (by norm_num))
      simp only [hU, c1, c2, n2, or_false, if_true, if_false, mul_one]
    · by_cases c2 : (.inr (.inl Y) : Seed m 𝒟.L) ∈ C₂
      · have n1 : 𝒟.near m C₂ 14 (blockSites m 𝒟.L Y) := exa_seed_near hsep' c2 (by norm_num)
        have n2 : ¬𝒟.near m C₁ 14 (blockSites m 𝒟.L Y) := fun h => exa_sep_near hsep (by norm_num) hB h n1
        simp only [hU, c1, c2, n2, false_or, if_true, if_false, one_mul]
      · by_cases n1 : 𝒟.near m C₁ 14 (blockSites m 𝒟.L Y)
        · have n2 : ¬𝒟.near m C₂ 14 (blockSites m 𝒟.L Y) := fun h => exa_sep_near hsep (by norm_num) hB n1 h
          simp only [hU, exa_near_union, c1, c2, n1, n2, or_false, if_true, if_false, mul_one]
        · simp only [hU, exa_near_union, c1, c2, n1, false_or, if_false, one_mul]
  have hAdisj : Disjoint (Finset.univ.filter fun x => 𝒟.near m C₁ 24 {x})
      (Finset.univ.filter fun x => 𝒟.near m C₂ 24 {x}) := by
    rw [Finset.disjoint_filter]
    exact fun x _ h1 h2 => exa_sep_near hsep le_rfl (exa_diam_one x) h1 h2
  have hA : 𝒟.attach m Pt ξ (Finset.univ.filter fun x => 𝒟.near m (C₁ ∪ C₂) 24 {x}) =
      𝒟.attach m Pt ξ (Finset.univ.filter fun x => 𝒟.near m C₁ 24 {x}) *
        𝒟.attach m Pt ξ (Finset.univ.filter fun x => 𝒟.near m C₂ 24 {x}) := by
    have h1 : (Finset.univ.filter fun x => 𝒟.near m (C₁ ∪ C₂) 24 {x}) =
        (Finset.univ.filter fun x => 𝒟.near m C₁ 24 {x}) ∪ Finset.univ.filter fun x => 𝒟.near m C₂ 24 {x} := by
      ext x; simp [exa_near_union]
    unfold GasData.attach GasData.cutOn
    rw [h1, Finset.union_sdiff_distrib, Finset.prod_union
      (hAdisj.mono Finset.sdiff_subset Finset.sdiff_subset)]
  have hH : (𝒟.hole m (C₁ ∪ C₂)).card = (𝒟.hole m C₁).card + (𝒟.hole m C₂).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x; simp [GasData.hole, exa_near_union]
    · unfold GasData.hole
      rw [Finset.disjoint_filter]
      exact fun x _ h1 h2 => exa_sep_near hsep (by norm_num) (exa_diam_one x) h1 h2
  have hX : exa_coreX 𝒟 m τ Pt (C₁ ∪ C₂) V u tag Z =
      exa_coreX 𝒟 m τ Pt C₁ V u tag Z + exa_coreX 𝒟 m τ Pt C₂ V u tag Z := by
    have s1 := exa_sum_split hsep (r := 5) (by norm_num) (fun f : FineRow m 𝒟.L => {fineTurn m 𝒟.L f.1 f.2.2})
      (fun f => exa_diam_one _) (𝒟.model.rowF m 𝒟.d0 𝒟.t τ V q)
    have s2 := exa_sum_split hsep (r := 5) (by norm_num) (fun o : ObsRow m => blockSites m 𝒟.L (coarseTurn m o.1 o.2))
      (fun o => exa_diam_block h𝒟 _) (𝒟.model.rowB m τ V q tag)
    have s3 := exa_sum_split hsep (r := 5) (by norm_num)
      (fun E : CoarseRow m => blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) (fun E => exa_diam_block h𝒟 _)
      (fun E => 𝒟.model.rowC m 𝒟.d0 τ V E + 𝒟.model.rowU m τ V q tag E + 𝒟.model.rowN m τ V E)
    have hsel : ∀ (C : Finset (Seed m 𝒟.L)) (B : Finset (TorusSite (m * 𝒟.L))) (v : ℝ),
        (if (∃ s ∈ C, SeedWithin m 𝒟.L (5 * (𝒟.R : ℝ)) B s) ∧
            ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * (𝒟.R : ℝ)) B s then v else 0) =
          if 𝒟.near m C 5 B then (if ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * (𝒟.R : ℝ)) B s then v else 0) else 0 := by
      intro C B v
      rw [ite_and]; exact if_congr Iff.rfl rfl rfl
    have s4 := exa_sum_split hsep (r := 5) (by norm_num) (fun f : FineRow m 𝒟.L => {fineTurn m 𝒟.L f.1 f.2.2})
      (fun f => exa_diam_one _) (fun f => if ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * (𝒟.R : ℝ))
        {fineTurn m 𝒟.L f.1 f.2.2} s then (∑ a, (𝒟.model.linF m ξ f a + 𝒟.model.affF m V f a) ^ 2) / 2 else 0)
    have s5 := exa_sum_split hsep (r := 5) (by norm_num) (fun o : ObsRow m => blockSites m 𝒟.L (coarseTurn m o.1 o.2))
      (fun o => exa_diam_block h𝒟 _) (fun o => if ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * (𝒟.R : ℝ))
        (blockSites m 𝒟.L (coarseTurn m o.1 o.2)) s then
          (∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m ξ o a + 𝒟.model.affO m V o a) ^ 2) / 2 else 0)
    have s6 := exa_sum_split hsep (r := 8) (by norm_num) (fun i : GasData.Row m 𝒟.L => GasData.rowCell i)
      (exa_diam_cell h𝒟) (fun i => ∑ a, 𝒟.statRow m Pt V u i a ^ 2)
    have s7 := exa_sum_split hsep (r := 14) (by norm_num) (fun x : TorusSite (m * 𝒟.L) => {x})
      (fun x => exa_diam_one x) (fun x => listsAt 𝒟.T 𝒟.lists 𝒟.b (ballMask M 𝒟.t 𝒟.R (anchoredCfg q x))
        (anchoredCfg q x))
    have a1 : ∀ C, 𝒟.model.assignedRows m 𝒟.d0 𝒟.t τ 𝒟.R V q tag C =
        (∑ f : FineRow m 𝒟.L, if 𝒟.near m C 5 {fineTurn m 𝒟.L f.1 f.2.2} then
          𝒟.model.rowF m 𝒟.d0 𝒟.t τ V q f else 0) +
        (∑ o : ObsRow m, if 𝒟.near m C 5 (blockSites m 𝒟.L (coarseTurn m o.1 o.2)) then
          𝒟.model.rowB m τ V q tag o else 0) +
        ∑ E : CoarseRow m, if 𝒟.near m C 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then
          𝒟.model.rowC m 𝒟.d0 τ V E + 𝒟.model.rowU m τ V q tag E + 𝒟.model.rowN m τ V E else 0 := fun C => by
      unfold StepModel.assignedRows
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
        exact Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
    have a2 : ∀ C, 𝒟.model.selectedSquares m 𝒟.R V ξ Pt C =
        (∑ f : FineRow m 𝒟.L, if 𝒟.near m C 5 {fineTurn m 𝒟.L f.1 f.2.2} then
          (if ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * (𝒟.R : ℝ)) {fineTurn m 𝒟.L f.1 f.2.2} s then
            (∑ a, (𝒟.model.linF m ξ f a + 𝒟.model.affF m V f a) ^ 2) / 2 else 0) else 0) +
        ∑ o : ObsRow m, if 𝒟.near m C 5 (blockSites m 𝒟.L (coarseTurn m o.1 o.2)) then
          (if ∀ s ∈ Pt, ¬SeedWithin m 𝒟.L (5 / 2 * (𝒟.R : ℝ)) (blockSites m 𝒟.L (coarseTurn m o.1 o.2)) s then
            (∑ a, (StepModel.linO (M := M) (L := 𝒟.L) m ξ o a + 𝒟.model.affO m V o a) ^ 2) / 2 else 0) else 0 := by
      intro C
      unfold StepModel.selectedSquares
      simp only [hsel]
    unfold exa_coreX
    rw [a1, a1, a1, a2, a2, a2, s1, s2, s3, s4, s5, s6, s7]
    ring
  have hD := exa_sum_split hsep (r := 16) (by norm_num) (fun x : TorusSite (m * 𝒟.L) => {x})
    (fun x => exa_diam_one x) (fun x => 𝒟.detLead m Pt x - 𝒟.detLead m ∅ x)
  unfold exa_core
  rw [Finset.prod_congr rfl fun e _ => hE e, Finset.prod_congr rfl fun Y _ => hO Y, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, hA, hH, hX, hD, pow_add, mul_inv, mul_add, Real.exp_add, neg_add, Real.exp_add]
  ring

end Core

end PCMMassGap
