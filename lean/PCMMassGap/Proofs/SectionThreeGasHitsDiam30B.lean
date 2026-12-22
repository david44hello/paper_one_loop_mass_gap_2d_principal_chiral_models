-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasHits30B
import Mathlib

/-!
# Section 3, the gas of one step: diameters of the supports and rates of the growth

* `hit_conn_dist`: the diameter of a connected family is at most the sum of the diameters.
* `hit_supp_diam`: a support with a nonzero envelope has diameter at most `4 R'` times its load.
* `hit_growth_load`, `hit_growth_site`: the rates of the Gaussian growth, for one letter and at one site.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Distances in a connected family. -/
lemma hit_conn_dist {ι σ : Type*} [DecidableEq σ] (d : σ → σ → ℕ)
    (ht : ∀ a b c, d a c ≤ d a b + d b c) (supp : ι → Finset σ) (D : ι → ℕ) {Γ : Finset ι}
    (hconn : IsSuppConnected supp Γ) (hD : ∀ α ∈ Γ, ∀ x ∈ supp α, ∀ y ∈ supp α, d x y ≤ D α)
    {x y : σ} (hx : x ∈ Γ.biUnion supp) (hy : y ∈ Γ.biUnion supp) : d x y ≤ ∑ α ∈ Γ, D α := by
  obtain ⟨α₀, hα₀, hx₀⟩ := Finset.mem_biUnion.1 hx
  -- a largest subfamily in which the distances from `x` are bounded
  let good : Finset (Finset ι) := Γ.powerset.filter fun C =>
    α₀ ∈ C ∧ ∀ α ∈ C, ∀ z ∈ supp α, d x z ≤ ∑ β ∈ C, D β
  have hne : good.Nonempty := by
    refine ⟨{α₀}, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hα₀),
      Finset.mem_singleton_self _, fun α hα z hz => ?_⟩⟩
    rw [Finset.mem_singleton.1 hα] at hz
    rw [Finset.sum_singleton]
    exact hD α₀ hα₀ x hx₀ z hz
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image good Finset.card hne
  obtain ⟨hCΓ, h1, h2⟩ := Finset.mem_filter.1 hC
  rw [Finset.mem_powerset] at hCΓ
  have hall : C = Γ := by
    by_contra hneq
    obtain ⟨γ, hγ, hγC⟩ := Finset.exists_of_ssubset (hCΓ.ssubset_of_ne hneq)
    have hcross : ∀ v, InSetReach supp Γ α₀ v → v ∉ C →
        ∃ α ∈ C, ∃ β ∈ Γ, β ∉ C ∧ suppAdj supp α β := by
      intro v hv
      induction hv with
      | refl => exact fun h => absurd h1 h
      | @tail b c _ hbc ih =>
        intro hc
        by_cases hb : b ∈ C
        · exact ⟨b, hb, c, hbc.2.1, hc, hbc.2.2⟩
        · exact ih hb
    obtain ⟨α, hα, β, hβ, hβC, hadj⟩ := hcross γ (hconn α₀ hα₀ γ hγ) hγC
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.1 hadj
    have hins : insert β C ∈ good := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hβ hCΓ),
        Finset.mem_insert_of_mem h1, fun δ hδ w hw => ?_⟩
      rw [Finset.sum_insert hβC]
      rcases Finset.mem_insert.1 hδ with rfl | hδ
      · have e1 := h2 α hα z hz1
        have e2 := hD δ hβ z hz2 w hw
        have e3 := ht x z w
        omega
      · exact (h2 δ hδ w hw).trans (Nat.le_add_left _ _)
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hβC] at this
    omega
  obtain ⟨α, hα, hyα⟩ := Finset.mem_biUnion.1 hy
  rw [← hall] at hα ⊢
  exact h2 α hα y hyα

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

lemma hit_baseLoad_pos (α : Atom m 𝒟.L) : 1 ≤ 𝒟.baseLoad m α := by
  cases α <;> simp only [baseLoad, starLoad, projLoad] <;> omega

lemma hit_load_pos (α : Atom m 𝒟.L) : 1 ≤ 𝒟.load m α := by
  have h := hit_baseLoad_pos α
  unfold load
  split_ifs <;> omega

lemma hit_baseLoad_le_load (α : Atom m 𝒟.L) : 𝒟.baseLoad m α ≤ 𝒟.load m α := by
  unfold load
  split_ifs <;> omega

/-- From a center to the diameter. -/
lemma hit_diam_of_center {X Y Y' : TorusSite m} {r : ℕ} (h : torusSiteDist m X Y ≤ r)
    (h' : torusSiteDist m X Y' ≤ r) : torusSiteDist m Y Y' ≤ 2 * r := by
  have h1 := torusSiteDist_triangle m Y X Y'
  rw [torusSiteDist_symm m Y X] at h1
  omega

/-- Diameter of a support that sits near one block. -/
lemma hit_diam_point (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} {X : TorusSite m}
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
lemma hit_diam_tail (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} {x₀ : TorusSite m} {J : Finset (TorusSite m)}
    (hr : 𝒟.raw m α = insert x₀ (J.biUnion (boxPath m x₀))) (hl : 𝒟.starLoad m x₀ J ≤ 𝒟.baseLoad m α)
    {Y Y' : TorusSite m} (hY : Y ∈ 𝒟.supp m α) (hY' : Y' ∈ 𝒟.supp m α) :
    torusSiteDist m Y Y' ≤ 4 * 𝒟.R' * 𝒟.load m α := by
  have h := (hit_tail_geom m hf x₀ J).2
  have key : ∀ Z ∈ 𝒟.supp m α, torusSiteDist m x₀ Z ≤ 𝒟.R' * 𝒟.load m α := fun Z hZ =>
    (h Z (by rw [← hr]; exact (hit_mem_supp m).1 hZ)).trans
      (Nat.mul_le_mul_left _ (hl.trans (hit_baseLoad_le_load α)))
  refine (hit_diam_of_center (key Y hY) (key Y' hY')).trans ?_
  have : 4 * 𝒟.R' * 𝒟.load m α = 4 * (𝒟.R' * 𝒟.load m α) := Nat.mul_assoc _ _ _
  omega

/-- Diameter of a support that comes from a record. -/
lemma hit_diam_record (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} {U : Finset (TorusSite (m * 𝒟.L))} {s : ℕ}
    (hr : 𝒟.raw m α = U.image (blockOfFine m 𝒟.L)) (hb : 𝒟.baseLoad m α = 𝒟.projLoad s)
    (hU : TorusRecord (m * 𝒟.L) 𝒟.R U s) {x : TorusSite (m * 𝒟.L)} (hx : x ∈ U)
    {Y Y' : TorusSite m} (hY : Y ∈ 𝒟.supp m α) (hY' : Y' ∈ 𝒟.supp m α) :
    torusSiteDist m Y Y' ≤ 4 * 𝒟.R' * 𝒟.load m α := by
  have hL := hf.L_ge
  have h := (hit_record_cover (m := m) (by omega) hf.R'_ge hf.R'_le hf.R_le hU).2 x hx
  have hl := hit_baseLoad_le_load α
  rw [hb] at hl
  have key : ∀ Z ∈ 𝒟.supp m α, torusSiteDist m (blockOfFine m 𝒟.L x) Z ≤ 𝒟.R' * (2 * 𝒟.load m α) :=
    fun Z hZ => ((h Z (by rw [← hr]; exact (hit_mem_supp m).1 hZ)).1).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
  refine (hit_diam_of_center (key Y hY) (key Y' hY')).trans (le_of_eq ?_)
  ring

/-- Diameter of the support of a chain. -/
lemma hit_diam_chain (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} {J : Finset (TorusSite (m * 𝒟.L))}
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

/-- **Diameter of a support.** -/
theorem hit_supp_diam (hf : 𝒟.HitFacts) (hs : 𝒟.HitState m) {α : Atom m 𝒟.L} (hm : 𝒟.maj m α ≠ 0)
    (hc : ¬α.IsCov) (hseed : ∀ s, α ≠ .seed s) {Y Y' : TorusSite m} (hY : Y ∈ 𝒟.supp m α)
    (hY' : Y' ∈ 𝒟.supp m α) : torusSiteDist m Y Y' ≤ 4 * 𝒟.R' * 𝒟.load m α := by
  have single : ∀ {X : TorusSite m}, 𝒟.raw m α = {X} → ∀ y ∈ 𝒟.raw m α, torusSiteDist m y X ≤ 2 := by
    intro X hr y hy
    rw [hr, Finset.mem_singleton] at hy
    rw [hy]; exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
  cases α with
  | seed s => exact absurd rfl (hseed s)
  | vac i => exact hit_diam_point hf (single rfl) hY hY'
  | defect E => exact hit_diam_point hf (single rfl) hY hY'
  | inTail f J far =>
    exact hit_diam_tail hf (J := J.image (blockOfFine m 𝒟.L)) (by rw [Finset.image_biUnion]; rfl)
      (Nat.le_add_right _ _) hY hY'
  | outTail E J far => exact hit_diam_tail hf (J := J) rfl (Nat.le_add_right _ _) hY hY'
  | theta x => exact hit_diam_point hf (single rfl) hY hY'
  | oldB x X s =>
    have hz : 𝒟.N.errB (X.1, (s : ℕ)) ≠ 0 := fun h => hm (by
      change _ * _ * 𝒟.N.errB (X.1, (s : ℕ)) = 0; rw [h, mul_zero])
    have hb : 𝒟.S.err.bulk X.1 s ≠ 0 := fun h => hz (hs.norms.errB_zero _ _ h)
    obtain ⟨-, h2, -, h4⟩ := hs.inClass.err_reg.bulk_shape _ _ hb
    exact hit_diam_record hf (U := X.1.image fun z => x + projTorus (m * 𝒟.L) z)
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
    exact hit_diam_record hf (U := X) rfl rfl h5 h3 hY hY'
  | lin x => exact hit_diam_point hf (single rfl) hY hY'
  | quad J =>
    have hJ : 𝒟.hopConn m J := by
      by_contra h; exact hm (ite_eq_right h)
    exact hit_diam_chain hf rfl rfl hJ hY hY'
  | det J =>
    have hJ : 𝒟.hopConn m J := by
      by_contra h; exact hm (ite_eq_right h)
    exact hit_diam_chain hf rfl rfl hJ hY hY'
  | edge e =>
    refine hit_diam_point hf (X := blockOfFine m 𝒟.L (bondEnd1 e)) (fun y hy => ?_) hY hY'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
    · rw [Finset.mem_singleton.1 hx]; exact hit_block_bond m e hf
  | noise X => exact hit_diam_point hf (single rfl) hY hY'
  | chart x => exact hit_diam_point hf (single rfl) hY hY'
  | covB x X D s g => exact absurd trivial hc
  | covW X D => exact absurd trivial hc

/-! ### 2. Rates -/

lemma hit_growth_nonneg (α : Atom m 𝒟.L) : 0 ≤ 𝒟.growth m α := by
  cases α <;> simp only [growth, tiny] <;> positivity

/-- `tiny` against a power of the radius. -/
lemma hit_tiny_le (hf : 𝒟.HitFacts) {n : ℕ} (hn : 1 ≤ n) : 𝒟.tiny n * (n : ℝ) ≤ ((𝒟.R : ℝ) ^ 4)⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : 2 ≤ 𝒟.hitT := by
    have h := hf.T_ge
    have h1 := hit_rate_one hf
    have h2 : 0 ≤ (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate := by positivity
    change 2 * (hitA + 4 + (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate) ≤ 𝒟.hitT at h
    rw [hit_A_eq] at h; linarith
  have h3 : 𝒟.tiny n * (n : ℝ) ≤ Real.exp (-(1 / 2 * 𝒟.hitT)) := by
    have h4 : 𝒟.tiny n = Real.exp (-((n : ℝ) * 𝒟.hitT)) := rfl
    have h5 : (n : ℝ) ≤ Real.exp ((n : ℝ) - 1) := by linarith [Real.add_one_le_exp ((n : ℝ) - 1)]
    rw [h4]
    calc _ ≤ Real.exp (-((n : ℝ) * 𝒟.hitT)) * Real.exp ((n : ℝ) - 1) := by gcongr
      _ = Real.exp (-((n : ℝ) * 𝒟.hitT) + ((n : ℝ) - 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  refine h3.trans ?_
  have hR0 := hf.R'_pos
  have hR1 : (0 : ℝ) < 𝒟.R := lt_of_lt_of_le hR0 (by exact_mod_cast hf.R'_le)
  have hR2 : (𝒟.R : ℝ) ≤ 2 * 𝒟.R' := by exact_mod_cast hf.R_le
  have hL : (1 : ℝ) ≤ (𝒟.L : ℝ) ^ 2 := one_le_pow₀ (by have := hf.L_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.L))
  have h6 : Real.exp (-(1 / 2 * 𝒟.hitT)) ≤ 𝒟.hitEps := by
    refine le_trans ?_ hf.f_tiny
    have h7 : 1 ≤ 𝒟.H ^ (3 : ℝ) := Real.one_le_rpow hf.one_le_H (by norm_num)
    have h8 : 1 ≤ Real.exp (hitA + 10) := Real.one_le_exp (by rw [hit_A_eq]; norm_num)
    have h9 := Real.exp_pos (-(1 / 2 * 𝒟.hitT))
    calc Real.exp (-(1 / 2 * 𝒟.hitT)) = 1 * Real.exp (-(1 / 2 * 𝒟.hitT)) * 1 := by ring
      _ ≤ _ := by gcongr
  refine h6.trans (inv_anti₀ (by positivity) ?_)
  calc (𝒟.R : ℝ) ^ 4 ≤ (2 * 𝒟.R') ^ 4 := by gcongr
    _ = 16 * 1 * (𝒟.R' : ℝ) ^ 4 := by ring
    _ ≤ 10 ^ 8 * (𝒟.L : ℝ) ^ 2 * (𝒟.R' : ℝ) ^ 4 := by gcongr; norm_num

/-- Growth of one letter against its load. -/
lemma hit_growth_load (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} (hm : 𝒟.maj m α ≠ 0) :
    𝒟.growth m α * (𝒟.load m α : ℝ) ≤ ((𝒟.R : ℝ) ^ 4)⁻¹ := by
  have h0 : (0 : ℝ) ≤ ((𝒟.R : ℝ) ^ 4)⁻¹ := by positivity
  have hone : ∀ {β : Atom m 𝒟.L}, 𝒟.baseLoad m β = 1 → (𝒟.raw m β).card ≤ 2 →
      𝒟.growth m β = ((𝒟.R : ℝ) ^ 4)⁻¹ → 𝒟.growth m β * (𝒟.load m β : ℝ) ≤ ((𝒟.R : ℝ) ^ 4)⁻¹ := by
    intro β h1 h2 h3
    rw [hit_load_one m hf h1 h2, h3, Nat.cast_one, mul_one]
  cases α with
  | lin x =>
    rw [hit_load_one m hf rfl (by change ({_} : Finset _).card ≤ 2; simp)]
    exact hit_tiny_le hf le_rfl
  | quad J =>
    have hJ : 𝒟.hopConn m J := by
      by_contra h; exact hm (ite_eq_right h)
    have hcard : 1 ≤ J.card := Finset.card_pos.2 hJ.1
    have hbl : 𝒟.baseLoad m (.quad J) = J.card := max_eq_right hcard
    have hload : 𝒟.load m (.quad J) = J.card := by
      have hR3 := hf.R'_ge
      rw [hit_load_eq m, hbl]
      rw [hbl]
      refine (hit_supp_card m _).trans ?_
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) Finset.card_image_le
    rw [hload]
    change 𝒟.tiny (max 1 J.card) * _ ≤ _
    rw [max_eq_right hcard]
    exact hit_tiny_le hf hcard
  | edge e => exact hone rfl (Finset.card_image_le.trans Finset.card_le_two) rfl
  | noise X => exact hone rfl (by change ({_} : Finset _).card ≤ 2; simp) rfl
  | chart x => exact hone rfl (by change ({_} : Finset _).card ≤ 2; simp) rfl
  | _ => simp only [growth, zero_mul]; exact h0

/-- A letter near one block has a weight of order one. -/
lemma hit_near_W (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} {X Y : TorusSite m}
    (hX : ∀ y ∈ 𝒟.raw m α, torusSiteDist m y X ≤ 2) (hY : Y ∈ 𝒟.supp m α) :
    1 ≤ Real.exp 4 * hitW m 𝒟.R' Y X := by
  have hR3 := hf.R'_ge
  obtain ⟨y, hy, hd⟩ := (hit_mem_supp m).1 hY
  have h1 := hX y hy
  have h2 := torusSiteDist_triangle m Y y X
  rw [torusSiteDist_symm m Y y] at h2
  have h3 : torusSiteDist m Y X / 𝒟.R' ≤ 2 := Nat.div_le_of_le_mul (by omega)
  have h4 := hit_one_le_W (Y := Y) (X := X) (r := 𝒟.R') (k := 2) (by exact_mod_cast h3)
  convert h4 using 3; norm_num

/-- The opened defaults, which grow with the rate `R⁻⁴`. -/
noncomputable def hitOpen (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Y : TorusSite m) : Atom m 𝒟.L → ℝ
  | .edge e => ((𝒟.R : ℝ) ^ 4)⁻¹ * (Real.exp 4 * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L e.1))
  | .noise X => ((𝒟.R : ℝ) ^ 4)⁻¹ * (Real.exp 4 * hitW m 𝒟.R' Y X)
  | .chart x => ((𝒟.R : ℝ) ^ 4)⁻¹ * (Real.exp 4 * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x))
  | _ => 0

lemma hit_open_nonneg (Y : TorusSite m) (α : Atom m 𝒟.L) : 0 ≤ 𝒟.hitOpen m Y α := by
  have hW := fun X => (hit_W_pos m 𝒟.R' Y X).le
  cases α <;> simp only [hitOpen, le_refl] <;> exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hW _))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
lemma hit_open_sum (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ α, 𝒟.hitOpen m Y α ≤ ((𝒟.R : ℝ) ^ 4)⁻¹ * (Real.exp 4 * (4 * 𝒟.hitLam)) := by
  rw [← (hit_atomEquiv m 𝒟.L).symm.sum_comp, hit_sum16]
  have h1 := hit_sum_bond m hf Y
  have h2 := hit_sum_X m hf Y
  have h3 := hit_sum_x m hf Y
  have e : ∑ e : TorusBond (m * 𝒟.L), 𝒟.hitOpen m Y (.edge e) + (∑ X : TorusSite m, 𝒟.hitOpen m Y (.noise X) +
      ∑ x : TorusSite (m * 𝒟.L), 𝒟.hitOpen m Y (.chart x)) ≤
      ((𝒟.R : ℝ) ^ 4)⁻¹ * (Real.exp 4 * (4 * 𝒟.hitLam)) := by
    simp only [hitOpen, ← Finset.mul_sum]
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (by positivity)
    linarith
  refine le_trans (le_of_eq ?_) e
  simp only [hit_atomEquiv, Equiv.coe_fn_symm_mk, hitOpen, Finset.sum_const_zero, zero_add, add_zero]

/-- **Rates at one site**, over all letters with a nonzero envelope. -/
theorem hit_growth_site (hf : 𝒟.HitFacts) (hs : 𝒟.HitState m) (Y : TorusSite m) (Γ : Finset (Atom m 𝒟.L))
    (hΓ : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) (hg : ∀ α : Atom m 𝒟.L, 0 ≤ 𝒟.maj m α) :
    ∑ α ∈ Γ, (if Y ∈ 𝒟.supp m α then 𝒟.growth m α else 0) ≤
      (((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2)⁻¹ + ((𝒟.R : ℝ) ^ 4)⁻¹ * (Real.exp 4 * (4 * 𝒟.hitLam)) := by
  have hgain : ∀ α : Atom m 𝒟.L, 0 ≤ 𝒟.gain m α := fun α => by
    have h := fun x => hit_H_nonneg hf x
    cases α <;> simp only [gain] <;> first | exact h _ | exact (Real.exp_pos _).le | exact zero_le_one
  have hnn : ∀ α : Atom m 𝒟.L, 0 ≤ 𝒟.hitAt m Y α := hit_at_nonneg m (fun α => mul_nonneg (hgain α) (hg α)) Y
  have hH3 : 1 ≤ 𝒟.H ^ (3 : ℝ) := Real.one_le_rpow hf.one_le_H (by norm_num)
  -- letters whose rate is their envelope
  have henv : ∀ α : Atom m 𝒟.L, 1 ≤ 𝒟.gain m α → 𝒟.growth m α = 𝒟.maj m α → Y ∈ 𝒟.supp m α →
      𝒟.growth m α ≤ 𝒟.hitAt m Y α := by
    intro α h1 h2 h3
    unfold hitAt hitTerm
    rw [ite_eq_left h3, h2]
    have h4 : 1 ≤ Real.exp (hitA * (𝒟.load m α : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by rw [hit_A_eq]; norm_num) (Nat.cast_nonneg _))
    have h5 := hg α
    calc 𝒟.maj m α = 1 * 𝒟.maj m α * 1 := by ring
      _ ≤ _ := by gcongr
  have hopen : ∀ (α : Atom m 𝒟.L) (X : TorusSite m), (∀ y ∈ 𝒟.raw m α, torusSiteDist m y X ≤ 2) →
      𝒟.growth m α = ((𝒟.R : ℝ) ^ 4)⁻¹ → Y ∈ 𝒟.supp m α →
      𝒟.growth m α ≤ ((𝒟.R : ℝ) ^ 4)⁻¹ * (Real.exp 4 * hitW m 𝒟.R' Y X) := by
    intro α X h1 h2 h3
    rw [h2]
    exact le_mul_of_one_le_right (by positivity) (hit_near_W hf h1 h3)
  have single : ∀ {α : Atom m 𝒟.L} {X : TorusSite m}, 𝒟.raw m α = {X} →
      ∀ y ∈ 𝒟.raw m α, torusSiteDist m y X ≤ 2 := by
    intro α X hr y hy
    rw [hr, Finset.mem_singleton] at hy
    rw [hy]; exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
  have hterm : ∀ α ∈ Γ, (if Y ∈ 𝒟.supp m α then 𝒟.growth m α else 0) ≤ 𝒟.hitAt m Y α + 𝒟.hitOpen m Y α := by
    intro α hα
    have h1 := hnn α
    have h2 := hit_open_nonneg (𝒟 := 𝒟) Y α
    split_ifs with hY
    · cases α with
      | lin x => exact (henv (.lin x) hH3 rfl hY).trans (le_add_of_nonneg_right h2)
      | quad J =>
        have hJ : 𝒟.hopConn m J := by
          by_contra h; exact hΓ _ hα (ite_eq_right h)
        refine (henv (.quad J) hH3 ?_ hY).trans (le_add_of_nonneg_right h2)
        change 𝒟.tiny (max 1 J.card) = if 𝒟.hopConn m J then 𝒟.tiny J.card else 0
        rw [ite_eq_left hJ, max_eq_right (Finset.card_pos.2 hJ.1)]
      | edge e =>
        refine (hopen (.edge e) (blockOfFine m 𝒟.L (bondEnd1 e)) (fun y hy => ?_) rfl hY).trans
          (le_add_of_nonneg_left h1)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
        · rw [Finset.mem_singleton.1 hx]; exact hit_block_bond m e hf
      | noise X => exact (hopen (.noise X) X (single rfl) rfl hY).trans (le_add_of_nonneg_left h1)
      | chart x =>
        exact (hopen (.chart x) (blockOfFine m 𝒟.L x) (single rfl) rfl hY).trans (le_add_of_nonneg_left h1)
      | _ => exact add_nonneg h1 h2
    · exact add_nonneg h1 h2
  calc _ ≤ ∑ α ∈ Γ, (𝒟.hitAt m Y α + 𝒟.hitOpen m Y α) := Finset.sum_le_sum hterm
    _ ≤ ∑ α, (𝒟.hitAt m Y α + 𝒟.hitOpen m Y α) :=
        Finset.sum_le_univ_sum_of_nonneg fun α => add_nonneg (hnn α) (hit_open_nonneg Y α)
    _ = ∑ α, 𝒟.hitAt m Y α + ∑ α, 𝒟.hitOpen m Y α := Finset.sum_add_distrib
    _ ≤ _ := add_le_add ((hit_all hf hs Y).trans (hit_budget hf)) (hit_open_sum hf Y)

end GasData

end PCMMassGap
