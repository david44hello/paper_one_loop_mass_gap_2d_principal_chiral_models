-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededBase30B
public import PCMMassGap.Proofs.SectionThreeGasHitsDiam30B
import Mathlib

/-!
# Section 3, families with seeds: the complete support of a family

* `seeh_num`: the lengths of one step as natural numbers.
* `see_hull_card`, `see_card_le_load`: numbers of blocks and of letters against the load.
* `seeh_supp_diam`: the support of every letter with a nonzero envelope has diameter at most `4 R'` times its load.
* `see_hull_dist`: diameter of the complete support of a connected family.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

namespace GasData

/-- The lengths of one step. -/
structure SeehNum {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) : Prop where
  L_ge : 1000 ≤ 𝒟.L
  R'_ge : 10 ^ 6 ≤ 𝒟.R'
  R'_le : 𝒟.R' ≤ 𝒟.R
  R_le : 𝒟.R ≤ 2 * 𝒟.R'

lemma seeh_num {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) : 𝒟.SeehNum := by
  have h1 : 𝒟.R ≤ 2 * 𝒟.R' := by exact_mod_cast h.R'_lo
  have h2 : (10 : ℝ) ^ 12 ≤ 𝒟.R := by
    refine le_trans ?_ h.R_lo
    nlinarith [h.ell_big]
  have h3 : 10 ^ 12 ≤ 𝒟.R := by exact_mod_cast h2
  exact ⟨h.L_ge, by omega, h.R'_hi, h1⟩

section Load

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Number of blocks of the support of one letter. -/
lemma seeh_supp_card (α : Atom m 𝒟.L) : (𝒟.supp m α).card ≤ (16 * 𝒟.R' + 1) ^ 2 * 𝒟.load m α := by
  unfold load
  split_ifs with h
  · exact h
  · have h1 : 1 ≤ (16 * 𝒟.R' + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc (𝒟.supp m α).card ≤ 1 * ((𝒟.supp m α).card + 𝒟.baseLoad m α) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ h1

/-- Number of blocks of a complete support. -/
lemma see_hull_card (Γ : Finset (Atom m 𝒟.L)) :
    (𝒟.hull m Γ).card ≤ (16 * 𝒟.R' + 1) ^ 2 * 𝒟.loadOf m Γ := by
  unfold hull loadOf
  rw [Finset.mul_sum]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun α _ => seeh_supp_card 𝒟 m α)

/-- The number of seeds and of letters is at most the load. -/
lemma see_card_le_load (Γ : Finset (Atom m 𝒟.L)) : Γ.card ≤ 𝒟.loadOf m Γ ∧ (patOf Γ).card ≤ 𝒟.loadOf m Γ := by
  have h1 : Γ.card ≤ 𝒟.loadOf m Γ := by
    unfold loadOf
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun α _ => hit_load_pos α
  refine ⟨h1, le_trans ?_ h1⟩
  refine Finset.card_le_card_of_injOn (fun s => Atom.seed s) (fun s hs => (Finset.mem_filter.mp hs).2) ?_
  intro s _ s' _ hss
  exact Atom.seed.inj hss

end Load

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The blocks of the two ends of an input bond. -/
lemma seeh_block_bond (hf : 𝒟.SeehNum) (e : TorusBond (m * 𝒟.L)) :
    torusSiteDist m (blockOfFine m 𝒟.L (bondEnd2 e)) (blockOfFine m 𝒟.L (bondEnd1 e)) ≤ 2 := by
  have h1 := hit_block_dist (bondEnd1 e) (bondEnd2 e)
  have h2 := torusSiteDist_bondEnds_le_one (m * 𝒟.L) e
  have h3 : torusSiteDist (m * 𝒟.L) (bondEnd1 e) (bondEnd2 e) / 𝒟.L = 0 :=
    Nat.div_eq_of_lt (by have := hf.L_ge; omega)
  rw [torusSiteDist_symm]
  omega

/-- Diameter of a support that sits near one block. -/
lemma seeh_diam_point (hf : 𝒟.SeehNum) {α : Atom m 𝒟.L} {X : TorusSite m}
    (hX : ∀ y ∈ 𝒟.raw m α, torusSiteDist m y X ≤ 2) {Y Y' : TorusSite m} (hY : Y ∈ 𝒟.supp m α)
    (hY' : Y' ∈ 𝒟.supp m α) : torusSiteDist m Y Y' ≤ 4 * 𝒟.R' * 𝒟.load m α := by
  have hR := hf.R'_ge
  have hl := hit_load_pos α
  have key : ∀ Z ∈ 𝒟.supp m α, torusSiteDist m X Z ≤ 𝒟.R' + 2 := fun Z hZ => by
    obtain ⟨y, hy, hd⟩ := (hit_mem_supp m).1 hZ
    have h1 := hX y hy
    have h2 := torusSiteDist_triangle m X y Z
    rw [torusSiteDist_symm m X y] at h2
    omega
  refine (hit_diam_of_center (key Y hY) (key Y' hY')).trans ?_
  calc 2 * (𝒟.R' + 2) ≤ 4 * 𝒟.R' * 1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ hl

/-- Diameter of the support of a tail. -/
lemma seeh_diam_tail (hf : 𝒟.SeehNum) {α : Atom m 𝒟.L} {x₀ : TorusSite m} {J : Finset (TorusSite m)}
    (hr : 𝒟.raw m α = insert x₀ (J.biUnion (boxPath m x₀))) (hl : 𝒟.starLoad m x₀ J ≤ 𝒟.baseLoad m α)
    {Y Y' : TorusSite m} (hY : Y ∈ 𝒟.supp m α) (hY' : Y' ∈ 𝒟.supp m α) :
    torusSiteDist m Y Y' ≤ 4 * 𝒟.R' * 𝒟.load m α := by
  have hR := hf.R'_ge
  have key : ∀ Z ∈ 𝒟.supp m α, torusSiteDist m x₀ Z ≤ 𝒟.R' * 𝒟.load m α := fun Z hZ => by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (hl.trans (hit_baseLoad_le_load α)))
    obtain ⟨c, hc, hd⟩ := (hit_mem_supp m).1 hZ
    rw [hr] at hc
    change _ ≤ 𝒟.R' * (1 + ∑ z ∈ J, (2 * (torusSiteDist m x₀ z / 𝒟.R') + 4))
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hd.trans (Nat.le_mul_of_pos_right _ (by omega))
    · obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.1 hc
      have h1 := hit_boxPath_dist hcy
      have h2 := torusSiteDist_triangle m x₀ c Z
      have h3 : 2 * (torusSiteDist m x₀ y / 𝒟.R') + 4 ≤ ∑ z ∈ J, (2 * (torusSiteDist m x₀ z / 𝒟.R') + 4) :=
        Finset.single_le_sum (f := fun z => 2 * (torusSiteDist m x₀ z / 𝒟.R') + 4) (fun _ _ => Nat.zero_le _) hy
      have h4 : torusSiteDist m x₀ y ≤ 𝒟.R' * (torusSiteDist m x₀ y / 𝒟.R' + 1) :=
        (Nat.lt_mul_div_succ _ (by omega)).le
      calc torusSiteDist m x₀ Z ≤ 𝒟.R' * (torusSiteDist m x₀ y / 𝒟.R' + 1) + 𝒟.R' := by omega
        _ = 𝒟.R' * (torusSiteDist m x₀ y / 𝒟.R' + 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  refine (hit_diam_of_center (key Y hY) (key Y' hY')).trans ?_
  have : 4 * 𝒟.R' * 𝒟.load m α = 4 * (𝒟.R' * 𝒟.load m α) := Nat.mul_assoc _ _ _
  omega

/-- Diameter of a support that comes from a record. -/
lemma seeh_diam_record (hf : 𝒟.SeehNum) {α : Atom m 𝒟.L} {U : Finset (TorusSite (m * 𝒟.L))} {s : ℕ}
    (hr : 𝒟.raw m α = U.image (blockOfFine m 𝒟.L)) (hb : 𝒟.baseLoad m α = 𝒟.projLoad s)
    (hU : TorusRecord (m * 𝒟.L) 𝒟.R U s) {x : TorusSite (m * 𝒟.L)} (hx : x ∈ U)
    {Y Y' : TorusSite m} (hY : Y ∈ 𝒟.supp m α) (hY' : Y' ∈ 𝒟.supp m α) :
    torusSiteDist m Y Y' ≤ 4 * 𝒟.R' * 𝒟.load m α := by
  have hL := hf.L_ge
  have hR := hf.R'_ge
  have h := (hit_record_cover (m := m) (by omega) (by omega) hf.R'_le hf.R_le hU).2 x hx
  have hl := hit_baseLoad_le_load α
  rw [hb] at hl
  have key : ∀ Z ∈ 𝒟.supp m α, torusSiteDist m (blockOfFine m 𝒟.L x) Z ≤ 𝒟.R' * (2 * 𝒟.load m α) :=
    fun Z hZ => ((h Z (by rw [← hr]; exact (hit_mem_supp m).1 hZ)).1).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
  refine (hit_diam_of_center (key Y hY) (key Y' hY')).trans (le_of_eq ?_)
  ring

/-- Diameter of the support of a chain. -/
lemma seeh_diam_chain (hf : 𝒟.SeehNum) {α : Atom m 𝒟.L} {J : Finset (TorusSite (m * 𝒟.L))}
    (hr : 𝒟.raw m α = J.image (blockOfFine m 𝒟.L)) (hb : 𝒟.baseLoad m α = max 1 J.card)
    (hJ : 𝒟.hopConn m J) {Y Y' : TorusSite m} (hY : Y ∈ 𝒟.supp m α) (hY' : Y' ∈ 𝒟.supp m α) :
    torusSiteDist m Y Y' ≤ 4 * 𝒟.R' * 𝒟.load m α := by
  have hR := hf.R'_ge
  have hR2 := hf.R_le
  have hL := hf.L_ge
  have hl := hit_baseLoad_le_load α
  have hl1 := hit_load_pos α
  rw [hb] at hl
  have hcard : J.card ≤ 𝒟.load m α := (le_max_right _ _).trans hl
  obtain ⟨z, hz, hd⟩ := (hit_mem_supp m).1 hY
  obtain ⟨z', hz', hd'⟩ := (hit_mem_supp m).1 hY'
  rw [hr] at hz hz'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hz'
  have h1 := (dist_le_of_chain (torusSiteDist (m * 𝒟.L)) (torusSiteDist_self _) (torusSiteDist_symm _)
    (torusSiteDist_triangle _) J (2 * 𝒟.R) hy (hJ.2 y hy y' hy')).2
  have h2 := hit_block_dist (m := m) (L := 𝒟.L) y y'
  have h3 : torusSiteDist (m * 𝒟.L) y y' / 𝒟.L ≤ 𝒟.R' * 𝒟.load m α := by
    refine Nat.div_le_of_le_mul (h1.trans ?_)
    calc 2 * 𝒟.R * (J.card - 1) ≤ (4 * 𝒟.R') * 𝒟.load m α := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (𝒟.R' * 𝒟.load m α) := by ring
      _ ≤ 𝒟.L * (𝒟.R' * 𝒟.load m α) := Nat.mul_le_mul_right _ (by omega)
  have h4 := torusSiteDist_triangle m Y (blockOfFine m 𝒟.L y) Y'
  have h5 := torusSiteDist_triangle m (blockOfFine m 𝒟.L y) (blockOfFine m 𝒟.L y') Y'
  rw [torusSiteDist_symm m Y (blockOfFine m 𝒟.L y)] at h4
  have h6 : 𝒟.R' * 1 ≤ 𝒟.R' * 𝒟.load m α := Nat.mul_le_mul_left _ hl1
  have h7 : 4 * 𝒟.R' * 𝒟.load m α = 4 * (𝒟.R' * 𝒟.load m α) := Nat.mul_assoc _ _ _
  omega

/-- The blocks of a seed lie within two steps of one block. -/
lemma seeh_seed_center (hf : 𝒟.SeehNum) (s : Seed m 𝒟.L) :
    ∃ X, ∀ y ∈ 𝒟.raw m (.seed s), torusSiteDist m y X ≤ 2 := by
  rcases s with e | X | e
  · refine ⟨blockOfFine m 𝒟.L (bondEnd1 e), fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
    · rw [Finset.mem_singleton.1 hx]; exact seeh_block_bond hf e
  · refine ⟨X, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [(Finset.mem_filter.1 hx).2]
    exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
  · refine ⟨bondEnd1 e, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rcases Finset.mem_union.1 hx with hx | hx
    · rw [(Finset.mem_filter.1 hx).2]
      exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
    · rw [(Finset.mem_filter.1 hx).2, torusSiteDist_symm]
      exact (torusSiteDist_bondEnds_le_one m e).trans (by norm_num)

/-- **Diameter of the support of one letter** with a nonzero envelope. The winding labels need that the fine torus is
admitted at the input level. -/
theorem seeh_supp_diam (hf : 𝒟.SeehNum) (hs : 𝒟.HitState m) {α : Atom m 𝒟.L} (hm : 𝒟.maj m α ≠ 0)
    {Y Y' : TorusSite m} (hY : Y ∈ 𝒟.supp m α) (hY' : Y' ∈ 𝒟.supp m α) :
    torusSiteDist m Y Y' ≤ 4 * 𝒟.R' * 𝒟.load m α := by
  have single : ∀ {X : TorusSite m}, 𝒟.raw m α = {X} → ∀ y ∈ 𝒟.raw m α, torusSiteDist m y X ≤ 2 := by
    intro X hr y hy
    rw [hr, Finset.mem_singleton] at hy
    rw [hy]; exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
  cases α with
  | seed s =>
    obtain ⟨X, hX⟩ := seeh_seed_center (m := m) hf s
    exact seeh_diam_point hf hX hY hY'
  | vac i => exact seeh_diam_point hf (single rfl) hY hY'
  | defect E => exact seeh_diam_point hf (single rfl) hY hY'
  | inTail f J far =>
    exact seeh_diam_tail hf (J := J.image (blockOfFine m 𝒟.L)) (by rw [Finset.image_biUnion]; rfl)
      (Nat.le_add_right _ _) hY hY'
  | outTail E J far => exact seeh_diam_tail hf (J := J) rfl (Nat.le_add_right _ _) hY hY'
  | theta x => exact seeh_diam_point hf (single rfl) hY hY'
  | oldB x X s =>
    have hz : 𝒟.N.errB (X.1, (s : ℕ)) ≠ 0 := fun h => hm (by
      change _ * _ * 𝒟.N.errB (X.1, (s : ℕ)) = 0; rw [h, mul_zero])
    have hb : 𝒟.S.err.bulk X.1 s ≠ 0 := fun h => hz (hs.norms.errB_zero _ _ h)
    obtain ⟨-, h2, -, h4⟩ := hs.inClass.err_reg.bulk_shape _ _ hb
    exact seeh_diam_record hf (U := X.1.image fun z => x + projTorus (m * 𝒟.L) z)
      (by rw [Finset.image_image]; rfl) rfl (h4.image_torus x) (hit_origin_mem x h2) hY hY'
  | oldW x X =>
    have hex : ∃ s : ℕ, 𝒟.N.errW (m * 𝒟.L) x (X, s) ≠ 0 := by
      by_contra hz
      push Not at hz
      refine hm ?_
      change _ * ∑' s : ℕ, _ * 𝒟.N.errW (m * 𝒟.L) x (X, s) = 0
      simp only [hz, mul_zero, tsum_zero]
    obtain ⟨s₁, hs₁⟩ := hex
    have hmem : sInf {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0} ∈
        {s : ℕ | 𝒟.S.err.wind (m * 𝒟.L) x X s ≠ 0} :=
      Nat.sInf_mem ⟨s₁, fun h => hs₁ (hs.norms.errW_zero _ _ _ _ h)⟩
    obtain ⟨-, -, h3, -, h5⟩ := hs.inClass.err_reg.wind_shape _ hs.period _ _ _ hmem
    exact seeh_diam_record hf (U := X) rfl rfl h5 h3 hY hY'
  | lin x => exact seeh_diam_point hf (single rfl) hY hY'
  | quad J =>
    have hJ : 𝒟.hopConn m J := by
      by_contra h; exact hm (ite_eq_right h)
    exact seeh_diam_chain hf rfl rfl hJ hY hY'
  | det J =>
    have hJ : 𝒟.hopConn m J := by
      by_contra h; exact hm (ite_eq_right h)
    exact seeh_diam_chain hf rfl rfl hJ hY hY'
  | edge e =>
    refine seeh_diam_point hf (X := blockOfFine m 𝒟.L (bondEnd1 e)) (fun y hy => ?_) hY hY'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
    · rw [Finset.mem_singleton.1 hx]; exact seeh_block_bond hf e
  | noise X => exact seeh_diam_point hf (single rfl) hY hY'
  | chart x => exact seeh_diam_point hf (single rfl) hY hY'
  | covB x X D s g =>
    have hb : 𝒟.S.cov.bulk X.1 D.1 s ≠ 0 := fun h => hm (hs.norms.covB_zero _ _ _ h)
    obtain ⟨-, h2, -, -, h4⟩ := hs.inClass.cov_reg.bulk_shape _ _ _ hb
    exact seeh_diam_record hf
      (U := (X.1 ∪ (joinLat 𝒟.R (X.1.image (squareSym g)) s).image (squareSym (squareSymInv g))).image
        fun z => x + projTorus (m * 𝒟.L) z)
      (by rw [Finset.image_image]; rfl) rfl ((hit_joinLat h4 g).image_torus x)
      (hit_origin_mem x (Finset.mem_union_left _ h2)) hY hY'
  | covW X D =>
    have hex : ∃ s : ℕ, 𝒟.N.covW (m * 𝒟.L) ((X, D), s) ≠ 0 := by
      by_contra hz
      push Not at hz
      refine hm ?_
      change ∑' s : ℕ, 𝒟.N.covW (m * 𝒟.L) ((X, D), s) = 0
      simp only [hz, tsum_zero]
    obtain ⟨s₁, hs₁⟩ := hex
    have hmem : sInf {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0} ∈
        {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0} :=
      Nat.sInf_mem ⟨s₁, fun h => hs₁ (hs.norms.covW_zero _ _ _ _ h)⟩
    obtain ⟨-, -, ⟨x, hx⟩, -, -, h5⟩ := hs.inClass.cov_reg.wind_shape _ hs.period _ _ _ hmem
    exact seeh_diam_record hf (U := X ∪ joinTor (m * 𝒟.L) 𝒟.R X (sInf {s : ℕ | 𝒟.S.cov.wind (m * 𝒟.L) X D s ≠ 0}))
      rfl rfl (hit_joinTor h5) (Finset.mem_union_left _ hx) hY hY'

/-- **Diameter of a complete support**, if the fine torus is admitted at the input level. -/
theorem seeh_hull_dist (h : SeeReg K 𝒟) (hper : LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L))
    {Γ : Finset (Atom m 𝒟.L)} (hc : IsSuppConnected (𝒟.supp m) Γ) (hlive : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) :
    ∀ O ∈ 𝒟.hull m Γ, ∀ Y ∈ 𝒟.hull m Γ,
      (torusSiteDist m O Y : ℝ) ≤ (𝒟.R : ℝ) ^ 2 * (1 + 𝒟.loadOf m Γ) := by
  intro O hO Y hY
  have hf := seeh_num h
  have h1 := hit_conn_dist (torusSiteDist m) (torusSiteDist_triangle m) (𝒟.supp m)
    (fun α => 4 * 𝒟.R' * 𝒟.load m α) hc
    (fun α hα x hx y hy => seeh_supp_diam hf ⟨h.state, h.norms, hper⟩ (hlive α hα) hx hy) hO hY
  rw [← Finset.mul_sum] at h1
  have h2 : 4 * 𝒟.R' ≤ 𝒟.R ^ 2 := by
    have := hf.R'_ge
    have := hf.R'_le
    nlinarith
  have h3 : torusSiteDist m O Y ≤ 𝒟.R ^ 2 * (1 + 𝒟.loadOf m Γ) :=
    h1.trans (Nat.mul_le_mul h2 (Nat.le_add_left _ _))
  exact_mod_cast h3

end GasData

end PCMMassGap
