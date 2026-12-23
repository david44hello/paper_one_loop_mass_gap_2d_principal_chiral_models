-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasHitsClass30B
import Mathlib

/-!
# Section 3, the gas of one step: sums over the tails and the chains

* `hit_tail_geom`: the support of a tail has the size of its load.
* `hit_inTail`, `hit_outTail`: the sum over all sets `J` is a product over the sites.
* `hit_quad`, `hit_det`: connected sets of sites, by `gas_conn_sum`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-! ### 1. Tails -/

/-- Support and distances of a star of coordinate paths. -/
lemma hit_tail_geom (hf : 𝒟.HitFacts) (x₀ : TorusSite m) (J : Finset (TorusSite m)) :
    (Finset.univ.filter fun Y => ∃ y ∈ insert x₀ (J.biUnion (boxPath m x₀)), torusSiteDist m y Y ≤ 𝒟.R').card ≤
        (16 * 𝒟.R' + 1) ^ 2 * 𝒟.starLoad m x₀ J ∧
      ∀ Y, (∃ y ∈ insert x₀ (J.biUnion (boxPath m x₀)), torusSiteDist m y Y ≤ 𝒟.R') →
        torusSiteDist m x₀ Y ≤ 𝒟.R' * 𝒟.starLoad m x₀ J := by
  have hR := hf.R'_ge
  set R' := 𝒟.R' with hR'
  have hk : ∀ y, torusSiteDist m x₀ y ≤ R' * (torusSiteDist m x₀ y / R' + 1) := fun y =>
    (Nat.lt_mul_div_succ _ (by omega)).le
  constructor
  · have hsub : (Finset.univ.filter fun Y => ∃ y ∈ insert x₀ (J.biUnion (boxPath m x₀)),
        torusSiteDist m y Y ≤ R') ⊆ (Finset.univ.filter fun Y => torusSiteDist m x₀ Y ≤ R') ∪
          J.biUnion fun y => Finset.univ.filter fun Y => ∃ c ∈ boxPath m x₀ y, torusSiteDist m c Y ≤ R' := by
      intro Y hY
      obtain ⟨c, hc, hd⟩ := (Finset.mem_filter.1 hY).2
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)
      · obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.1 hc
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hcy, hd⟩⟩)
    have hone : ∀ y, (Finset.univ.filter fun Y => ∃ c ∈ boxPath m x₀ y, torusSiteDist m c Y ≤ R').card ≤
        (16 * R' + 1) ^ 2 * (2 * (torusSiteDist m x₀ y / R') + 4) := by
      intro y
      refine (hit_boxPath_card x₀ y R').trans ?_
      have h1 := hk y
      set k := torusSiteDist m x₀ y / R'
      have h2 : 2 * (torusSiteDist m x₀ y + R') + 1 ≤ (2 * R' + 1) * (k + 2) := by nlinarith
      calc 4 * ((2 * R' + 1) * (2 * (torusSiteDist m x₀ y + R') + 1))
          ≤ 4 * ((2 * R' + 1) * ((2 * R' + 1) * (k + 2))) := by gcongr
        _ = (2 * (2 * R' + 1) ^ 2) * (2 * k + 4) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    unfold starLoad
    rw [Nat.mul_add, mul_one, Finset.mul_sum]
    refine Nat.add_le_add ((torusSiteDist_ball_card_le m x₀ R').trans (Nat.pow_le_pow_left (by omega) 2)) ?_
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _ => hone y)
  · rintro Y ⟨c, hc, hd⟩
    change _ ≤ R' * (1 + ∑ z ∈ J, (2 * (torusSiteDist m x₀ z / R') + 4))
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hd.trans (Nat.le_mul_of_pos_right _ (by omega))
    · obtain ⟨y, hy, hcy⟩ := Finset.mem_biUnion.1 hc
      have h1 := hit_boxPath_dist hcy
      have h2 := torusSiteDist_triangle m x₀ c Y
      have h3 : 2 * (torusSiteDist m x₀ y / R') + 4 ≤ ∑ z ∈ J, (2 * (torusSiteDist m x₀ z / R') + 4) :=
        Finset.single_le_sum (f := fun z => 2 * (torusSiteDist m x₀ z / R') + 4) (fun _ _ => Nat.zero_le _) hy
      have h4 := hk y
      calc torusSiteDist m x₀ Y ≤ R' * (torusSiteDist m x₀ y / R' + 1) + R' := by omega
        _ = R' * (torusSiteDist m x₀ y / R' + 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- The rate that is left for the sum over the sets `J`. -/
noncomputable def hitRate (𝒟 : GasData M σ) : ℝ := Real.log 𝒟.hitLam

lemma hit_rate_exp (hf : 𝒟.HitFacts) : Real.exp 𝒟.hitRate = 𝒟.hitLam := Real.exp_log hf.lam_pos

lemma hit_rate_one (hf : 𝒟.HitFacts) : 1 ≤ 𝒟.hitRate := by
  unfold hitRate
  rw [Real.le_log_iff_exp_le hf.lam_pos]
  have h1 : (1 : ℝ) ≤ (𝒟.L : ℝ) ^ 2 := one_le_pow₀ (by have := hf.L_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.L))
  have h2 : (1 : ℝ) ≤ (𝒟.R' : ℝ) ^ 2 := one_le_pow₀ (by have := hf.R'_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.R'))
  have h3 := Real.exp_one_lt_d9
  unfold hitLam
  nlinarith

/-- An atom with the envelope of a tail. -/
lemma hit_tail_term (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} {x₀ : TorusSite m} {J : Finset (TorusSite m)}
    (hr : 𝒟.raw m α = insert x₀ (J.biUnion (boxPath m x₀))) (hl : 𝒟.starLoad m x₀ J ≤ 𝒟.baseLoad m α)
    (hg : 𝒟.gain m α * 𝒟.maj m α = 𝒟.H ^ (3 : ℝ) * 𝒟.tiny (𝒟.baseLoad m α)) (Y : TorusSite m) :
    𝒟.hitAt m Y α ≤ 𝒟.H ^ (3 : ℝ) * Real.exp (-(1 / 2 * 𝒟.hitT)) *
      Real.exp (-((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate * ((𝒟.starLoad m x₀ J : ℕ) : ℝ))) * hitW m 𝒟.R' Y x₀ := by
  obtain ⟨h1, h2⟩ := hit_tail_geom m hf x₀ J
  have hsupp : 𝒟.supp m α = Finset.univ.filter fun Y => ∃ y ∈ insert x₀ (J.biUnion (boxPath m x₀)),
      torusSiteDist m y Y ≤ 𝒟.R' := by unfold supp; rw [hr]
  have hH := hit_H_nonneg hf 3
  have hW := hit_W_pos m 𝒟.R' Y x₀
  unfold hitAt
  split_ifs with hY
  · have hd : torusSiteDist m Y x₀ / 𝒟.R' ≤ 𝒟.starLoad m x₀ J := by
      rw [torusSiteDist_symm]
      rw [hsupp, Finset.mem_filter] at hY
      exact Nat.div_le_of_le_mul (h2 Y hY.2)
    have h4 := hit_one_le_W (Y := Y) (X := x₀) (r := 𝒟.R') (k := ((𝒟.starLoad m x₀ J : ℕ) : ℝ))
      (by exact_mod_cast hd)
    have hload : 𝒟.load m α = 𝒟.baseLoad m α :=
      hit_load_eq m (by rw [hsupp]; exact h1.trans (Nat.mul_le_mul_left _ hl))
    unfold hitTerm
    rw [hload, hg]
    set l : ℝ := ((𝒟.baseLoad m α : ℕ) : ℝ) with hldef
    set k : ℝ := ((𝒟.starLoad m x₀ J : ℕ) : ℝ) with hkdef
    have hkl : k ≤ l := Nat.cast_le.2 hl
    have hk1 : 1 ≤ k := by
      have : 1 ≤ 𝒟.starLoad m x₀ J := by unfold starLoad; omega
      exact Nat.one_le_cast.2 this
    have hρ := hit_rate_one hf
    have hT := hf.T_ge
    have hA := hit_A_eq
    have hLρ : 0 ≤ (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate := by positivity
    change 2 * (hitA + 4 + (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate) ≤ 𝒟.hitT at hT
    have htiny : 𝒟.tiny (𝒟.baseLoad m α) = Real.exp (-(l * 𝒟.hitT)) := rfl
    rw [htiny]
    calc 𝒟.H ^ (3 : ℝ) * Real.exp (-(l * 𝒟.hitT)) * Real.exp (hitA * l)
        ≤ 𝒟.H ^ (3 : ℝ) * Real.exp (-(l * 𝒟.hitT)) * Real.exp (hitA * l) *
            (Real.exp (2 * k) * hitW m 𝒟.R' Y x₀) := le_mul_of_one_le_right (by positivity) h4
      _ = 𝒟.H ^ (3 : ℝ) * Real.exp (-(l * 𝒟.hitT) + hitA * l + 2 * k) * hitW m 𝒟.R' Y x₀ := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ 𝒟.H ^ (3 : ℝ) * Real.exp (-(1 / 2 * 𝒟.hitT) + -((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate * k)) *
            hitW m 𝒟.R' Y x₀ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hH) hW.le
          have e1 : 1 / 2 * 𝒟.hitT * l ≥ (hitA + 4 + (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate) * l :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          have e2 : 1 / 2 * 𝒟.hitT * 1 ≤ 1 / 2 * 𝒟.hitT * l :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have e3 : (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate * k ≤ (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate * l :=
            mul_le_mul_of_nonneg_left hkl hLρ
          nlinarith
      _ = _ := by rw [Real.exp_add]; ring
  · positivity

omit [NeZero m] in
/-- Weight of one site in the sum over the sets `J`. -/
lemma hit_site_weight (hf : 𝒟.HitFacts) (x₀ y : TorusSite m) :
    Real.exp (-(𝒟.hitRate * ((2 * (torusSiteDist m x₀ y / 𝒟.R') + 4 : ℕ) : ℝ))) ≤
      𝒟.hitLam⁻¹ * hitW m 𝒟.R' x₀ y := by
  have h1 := hit_rate_one hf
  rw [← hit_rate_exp hf, ← Real.exp_neg]
  unfold hitW
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast
  have : (0 : ℝ) ≤ ((torusSiteDist m x₀ y / 𝒟.R' : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The sum over the sets of fine sites. -/
lemma hit_star_sum_fine (hf : 𝒟.HitFacts) (x₀ : TorusSite m) :
    ∑ J : Finset (TorusSite (m * 𝒟.L)), Real.exp (-((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate *
      ((𝒟.starLoad m x₀ (J.image (blockOfFine m 𝒟.L)) : ℕ) : ℝ))) ≤ 3 := by
  have hρ := hit_rate_one hf
  have hlam := hf.lam_pos
  let g : TorusSite m → ℕ := fun y => 2 * (torusSiteDist m x₀ y / 𝒟.R') + 4
  let w : TorusSite (m * 𝒟.L) → ℝ := fun y => Real.exp (-(𝒟.hitRate * ((g (blockOfFine m 𝒟.L y) : ℕ) : ℝ)))
  have hterm : ∀ J : Finset (TorusSite (m * 𝒟.L)), Real.exp (-((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate *
      ((𝒟.starLoad m x₀ (J.image (blockOfFine m 𝒟.L)) : ℕ) : ℝ))) ≤ ∏ y ∈ J, w y := by
    intro J
    have h1 : ∑ y ∈ J, g (blockOfFine m 𝒟.L y) ≤ 𝒟.L ^ 2 * 𝒟.starLoad m x₀ (J.image (blockOfFine m 𝒟.L)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := J.image (blockOfFine m 𝒟.L))
        (g := blockOfFine m 𝒟.L) (fun y hy => Finset.mem_image_of_mem _ hy)]
      unfold starLoad
      rw [Nat.mul_add, Finset.mul_sum]
      refine (Finset.sum_le_sum fun Z _ => ?_).trans (Nat.le_add_left _ _)
      rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_univ J))).trans (hit_block_card Z))
    have h2 : (∑ y ∈ J, ((g (blockOfFine m 𝒟.L y) : ℕ) : ℝ)) ≤
        (𝒟.L : ℝ) ^ 2 * ((𝒟.starLoad m x₀ (J.image (blockOfFine m 𝒟.L)) : ℕ) : ℝ) := by exact_mod_cast h1
    simp only [w]
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith
  refine (Finset.sum_le_sum fun J _ => hterm J).trans
    ((hit_subset_sum w fun y => (Real.exp_pos _).le).trans ?_)
  have hsum : ∑ y, w y ≤ 1 := by
    calc ∑ y, w y ≤ ∑ y, 𝒟.hitLam⁻¹ * hitW m 𝒟.R' x₀ (blockOfFine m 𝒟.L y) :=
          Finset.sum_le_sum fun y _ => hit_site_weight m hf x₀ _
      _ = 𝒟.hitLam⁻¹ * ∑ y, hitW m 𝒟.R' x₀ (blockOfFine m 𝒟.L y) := (Finset.mul_sum _ _ _).symm
      _ ≤ 𝒟.hitLam⁻¹ * 𝒟.hitLam := mul_le_mul_of_nonneg_left (hit_sum_x m hf x₀) (inv_nonneg.2 hlam.le)
      _ = 1 := inv_mul_cancel₀ hlam.ne'
  exact (Real.exp_le_exp.2 hsum).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

/-- The sum over the sets of coarse sites. -/
lemma hit_star_sum_coarse (hf : 𝒟.HitFacts) (x₀ : TorusSite m) :
    ∑ J : Finset (TorusSite m), Real.exp (-((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate *
      ((𝒟.starLoad m x₀ J : ℕ) : ℝ))) ≤ 3 := by
  have hρ := hit_rate_one hf
  have hlam := hf.lam_pos
  have hL : (1 : ℝ) ≤ (𝒟.L : ℝ) ^ 2 :=
    one_le_pow₀ (by have := hf.L_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.L))
  let g : TorusSite m → ℕ := fun y => 2 * (torusSiteDist m x₀ y / 𝒟.R') + 4
  let w : TorusSite m → ℝ := fun y => Real.exp (-(𝒟.hitRate * ((g y : ℕ) : ℝ)))
  have hterm : ∀ J : Finset (TorusSite m), Real.exp (-((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate *
      ((𝒟.starLoad m x₀ J : ℕ) : ℝ))) ≤ ∏ y ∈ J, w y := by
    intro J
    have h1 : (∑ y ∈ J, ((g y : ℕ) : ℝ)) ≤ ((𝒟.starLoad m x₀ J : ℕ) : ℝ) := by
      unfold starLoad; push_cast; simp only [g]; push_cast; linarith
    have h0 : (0 : ℝ) ≤ ((𝒟.starLoad m x₀ J : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [w]
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
    calc 𝒟.hitRate * ∑ y ∈ J, ((g y : ℕ) : ℝ) ≤ 𝒟.hitRate * ((𝒟.starLoad m x₀ J : ℕ) : ℝ) := by gcongr
      _ ≤ (𝒟.L : ℝ) ^ 2 * (𝒟.hitRate * ((𝒟.starLoad m x₀ J : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hL
      _ = _ := by ring
  refine (Finset.sum_le_sum fun J _ => hterm J).trans
    ((hit_subset_sum w fun y => (Real.exp_pos _).le).trans ?_)
  have hsum : ∑ y, w y ≤ 1 := by
    calc ∑ y, w y ≤ ∑ y, 𝒟.hitLam⁻¹ * hitW m 𝒟.R' x₀ y :=
          Finset.sum_le_sum fun y _ => hit_site_weight m hf x₀ _
      _ = 𝒟.hitLam⁻¹ * ∑ y, hitW m 𝒟.R' x₀ y := (Finset.mul_sum _ _ _).symm
      _ ≤ 𝒟.hitLam⁻¹ * 𝒟.hitLam := mul_le_mul_of_nonneg_left (hit_sum_X m hf x₀) (inv_nonneg.2 hlam.le)
      _ = 1 := inv_mul_cancel₀ hlam.ne'
  exact (Real.exp_le_exp.2 hsum).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

/-- The smallness of the tails, with room for a factor `6`. -/
lemma hit_six_eps (hf : 𝒟.HitFacts) : 𝒟.H ^ (3 : ℝ) * Real.exp (-(1 / 2 * 𝒟.hitT)) * 6 ≤ 𝒟.hitEps := by
  refine le_trans ?_ hf.f_tiny
  have h1 : (6 : ℝ) ≤ Real.exp (hitA + 10) := by
    have := Real.add_one_le_exp (hitA + 10); rw [hit_A_eq] at *; linarith
  have := hit_H_nonneg hf 3
  gcongr

lemma hit_inTail (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ q : FineRow m 𝒟.L × Finset (TorusSite (m * 𝒟.L)) × Bool, 𝒟.hitAt m Y (.inTail q.1 q.2.1 q.2.2) ≤
      200 * (𝒟.hitEps * 𝒟.hitLam) := by
  let x₀ : FineRow m 𝒟.L → TorusSite m := fun f => blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2)
  have hterm : ∀ f J b, 𝒟.hitAt m Y (.inTail f J b) ≤ 𝒟.H ^ (3 : ℝ) * Real.exp (-(1 / 2 * 𝒟.hitT)) *
      Real.exp (-((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate *
        ((𝒟.starLoad m (x₀ f) (J.image (blockOfFine m 𝒟.L)) : ℕ) : ℝ))) * hitW m 𝒟.R' Y (x₀ f) := fun f J b =>
    hit_tail_term m hf (J := J.image (blockOfFine m 𝒟.L))
      (by rw [Finset.image_biUnion]; rfl) (Nat.le_add_right _ _) rfl Y
  have hrow : ∀ f, ∑ q : Finset (TorusSite (m * 𝒟.L)) × Bool, 𝒟.hitAt m Y (.inTail f q.1 q.2) ≤
      𝒟.hitEps * hitW m 𝒟.R' Y (x₀ f) := by
    intro f
    rw [Fintype.sum_prod_type]
    have hW := hit_W_pos m 𝒟.R' Y (x₀ f)
    have hH := hit_H_nonneg hf 3
    set c := 𝒟.H ^ (3 : ℝ) * Real.exp (-(1 / 2 * 𝒟.hitT)) with hc
    have hc0 : 0 ≤ c := by positivity
    calc _ ≤ ∑ J : Finset (TorusSite (m * 𝒟.L)), 2 * (c * hitW m 𝒟.R' Y (x₀ f)) *
          Real.exp (-((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate *
            ((𝒟.starLoad m (x₀ f) (J.image (blockOfFine m 𝒟.L)) : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun J _ => by
            rw [Fintype.sum_bool]
            have h1 := hterm f J true
            have h2 := hterm f J false
            linarith
      _ = 2 * (c * hitW m 𝒟.R' Y (x₀ f)) * _ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (c * hitW m 𝒟.R' Y (x₀ f)) * 3 :=
          mul_le_mul_of_nonneg_left (hit_star_sum_fine m hf (x₀ f)) (by positivity)
      _ = c * 6 * hitW m 𝒟.R' Y (x₀ f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hit_six_eps hf) hW.le
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ f, 𝒟.hitEps * hitW m 𝒟.R' Y (x₀ f) := Finset.sum_le_sum fun f _ => hrow f
    _ = 𝒟.hitEps * ∑ f, hitW m 𝒟.R' Y (x₀ f) := (Finset.mul_sum _ _ _).symm
    _ ≤ 𝒟.hitEps * (32 * 𝒟.hitLam) := mul_le_mul_of_nonneg_left (hit_sum_fineRow m hf Y) hf.eps_pos.le
    _ ≤ _ := by nlinarith [mul_pos hf.eps_pos hf.lam_pos]

lemma hit_outTail (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ q : CoarseRow m × Finset (TorusSite m) × Bool, 𝒟.hitAt m Y (.outTail q.1 q.2.1 q.2.2) ≤
      200 * (𝒟.hitEps * 𝒟.hitLam) := by
  let x₀ : CoarseRow m → TorusSite m := fun E => coarseTurn m E.1 E.2.2
  have hterm : ∀ E J b, 𝒟.hitAt m Y (.outTail E J b) ≤ 𝒟.H ^ (3 : ℝ) * Real.exp (-(1 / 2 * 𝒟.hitT)) *
      Real.exp (-((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate *
        ((𝒟.starLoad m (x₀ E) J : ℕ) : ℝ))) * hitW m 𝒟.R' Y (x₀ E) := fun E J b =>
    hit_tail_term m hf (J := J) rfl (Nat.le_add_right _ _) rfl Y
  have hrow : ∀ E, ∑ q : Finset (TorusSite m) × Bool, 𝒟.hitAt m Y (.outTail E q.1 q.2) ≤
      𝒟.hitEps * hitW m 𝒟.R' Y (x₀ E) := by
    intro E
    rw [Fintype.sum_prod_type]
    have hW := hit_W_pos m 𝒟.R' Y (x₀ E)
    have hH := hit_H_nonneg hf 3
    set c := 𝒟.H ^ (3 : ℝ) * Real.exp (-(1 / 2 * 𝒟.hitT)) with hc
    have hc0 : 0 ≤ c := by positivity
    calc _ ≤ ∑ J : Finset (TorusSite m), 2 * (c * hitW m 𝒟.R' Y (x₀ E)) *
          Real.exp (-((𝒟.L : ℝ) ^ 2 * 𝒟.hitRate * ((𝒟.starLoad m (x₀ E) J : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun J _ => by
            rw [Fintype.sum_bool]
            have h1 := hterm E J true
            have h2 := hterm E J false
            linarith
      _ = 2 * (c * hitW m 𝒟.R' Y (x₀ E)) * _ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (c * hitW m 𝒟.R' Y (x₀ E)) * 3 :=
          mul_le_mul_of_nonneg_left (hit_star_sum_coarse m hf (x₀ E)) (by positivity)
      _ = c * 6 * hitW m 𝒟.R' Y (x₀ E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hit_six_eps hf) hW.le
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ E, 𝒟.hitEps * hitW m 𝒟.R' Y (x₀ E) := Finset.sum_le_sum fun E _ => hrow E
    _ = 𝒟.hitEps * ∑ E, hitW m 𝒟.R' Y (x₀ E) := (Finset.mul_sum _ _ _).symm
    _ ≤ 𝒟.hitEps * (32 * 𝒟.hitLam) := mul_le_mul_of_nonneg_left (hit_sum_coarseRow m hf Y) hf.eps_pos.le
    _ ≤ _ := by nlinarith [mul_pos hf.eps_pos hf.lam_pos]

/-! ### 2. Chains -/

lemma hit_hopConn {J : Finset (TorusSite (m * 𝒟.L))} (hJ : 𝒟.hopConn m J) :
    IsSuppConnected (fun y => 𝒟.fball m y (2 * 𝒟.R)) J := by
  intro x hx y hy
  refine Relation.ReflTransGen.mono (fun a b hab => ⟨hab.1, hab.2.1, fun hd => ?_⟩) _ _ (hJ.2 x hx y hy)
  refine Finset.disjoint_left.1 hd (Finset.mem_filter.2 ⟨Finset.mem_univ b, hab.2.2⟩)
    (Finset.mem_filter.2 ⟨Finset.mem_univ b, ?_⟩)
  rw [torusSiteDist_self]; exact Nat.zero_le _

/-- The sum over the connected sets that contain a site. -/
lemma hit_hop_sum (hf : 𝒟.HitFacts) (y : TorusSite (m * 𝒟.L)) :
    ∑ J ∈ Finset.univ.filter (fun J : Finset (TorusSite (m * 𝒟.L)) => 𝒟.hopConn m J ∧ y ∈ J),
      Real.exp (-((1 / 2 * 𝒟.hitT - hitA) * (J.card : ℝ))) ≤ 1 := by
  have hlam := hf.lam_pos
  have hR3 := hf.R'_ge
  set a := Real.exp (-(1 / 2 * 𝒟.hitT - hitA)) with ha
  let K : ℝ := ((2 * (2 * 𝒟.R) + 1 : ℕ) : ℝ) ^ 2
  have hK1 : 1 ≤ K := one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
  have hKlam : K ≤ 𝒟.hitLam := by
    have h1 : ((2 * (2 * 𝒟.R) + 1 : ℕ) : ℝ) ≤ 9 * (𝒟.R' : ℝ) := by
      have := hf.R_le; exact_mod_cast (by omega : 2 * (2 * 𝒟.R) + 1 ≤ 9 * 𝒟.R')
    have h2 : (1 : ℝ) ≤ (𝒟.L : ℝ) ^ 2 :=
      one_le_pow₀ (by have := hf.L_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.L))
    calc K ≤ (9 * (𝒟.R' : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      _ = 81 * (𝒟.R' : ℝ) ^ 2 * 1 := by ring
      _ ≤ 100 * (𝒟.R' : ℝ) ^ 2 * (𝒟.L : ℝ) ^ 2 := by gcongr; norm_num
      _ = 𝒟.hitLam := by unfold hitLam; ring
  have hae : a * Real.exp 1 * K ≤ K⁻¹ := by
    have hT := hf.T_ge
    have hρ := hit_rate_one hf
    have hL2 : (2 : ℝ) ≤ (𝒟.L : ℝ) ^ 2 := by
      have h1 : (2 : ℝ) ≤ 𝒟.L := by have := hf.L_ge; exact_mod_cast (by omega : 2 ≤ 𝒟.L)
      nlinarith
    change 2 * (hitA + 4 + (𝒟.L : ℝ) ^ 2 * 𝒟.hitRate) ≤ 𝒟.hitT at hT
    have h1 : a * Real.exp 1 ≤ (𝒟.hitLam ^ 2)⁻¹ := by
      rw [← hit_rate_exp hf, ha, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith
    have hK0 : 0 < K := by linarith
    calc a * Real.exp 1 * K ≤ (𝒟.hitLam ^ 2)⁻¹ * 𝒟.hitLam := by gcongr
      _ = 𝒟.hitLam⁻¹ := by field_simp
      _ ≤ K⁻¹ := inv_anti₀ hK0 hKlam
  have hball : ∀ x, ((𝒟.fball m x (2 * 𝒟.R)).card : ℝ) ≤ K * 1 := fun x => by
    rw [mul_one]
    have h := torusSiteDist_ball_card_le (m * 𝒟.L) x (2 * 𝒟.R)
    have h' : ((𝒟.fball m x (2 * 𝒟.R)).card : ℝ) ≤ (((2 * (2 * 𝒟.R) + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.2 h
    rwa [Nat.cast_pow] at h'
  have h := gas_conn_sum (fun y => 𝒟.fball m y (2 * 𝒟.R)) (fun _ => 1) (fun _ => a) (K := K) (by linarith)
    (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le) hball (fun x => by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ((Finset.univ.filter fun i => x ∈ 𝒟.fball m i (2 * 𝒟.R)).card : ℝ) ≤ K := by
        have h3 : (Finset.univ.filter fun i => x ∈ 𝒟.fball m i (2 * 𝒟.R)) = 𝒟.fball m x (2 * 𝒟.R) := by
          ext i
          simp only [fball, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [torusSiteDist_symm]
        rw [h3]; exact (hball x).trans (mul_one K).le
      calc _ ≤ K * (a * Real.exp 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = a * Real.exp 1 * K := by ring
        _ ≤ _ := hae) y
  refine le_trans ?_ (h.trans (inv_le_one_of_one_le₀ hK1))
  calc _ = ∑ J ∈ Finset.univ.filter (fun J : Finset (TorusSite (m * 𝒟.L)) => 𝒟.hopConn m J ∧ y ∈ J),
        ∏ _i ∈ J, a := Finset.sum_congr rfl fun J _ => by
          rw [Finset.prod_const, ha, ← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ => ?_) fun J _ _ =>
          Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hJ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hit_hopConn m h1,
          Finset.mem_biUnion.2 ⟨y, h2, Finset.mem_filter.2 ⟨Finset.mem_univ y, ?_⟩⟩⟩
        rw [torusSiteDist_self]; exact Nat.zero_le _

/-- The sum over the letters `quad` and `det`. -/
lemma hit_chain (hf : 𝒟.HitFacts) (Y : TorusSite m) (c : Finset (TorusSite (m * 𝒟.L)) → Atom m 𝒟.L)
    (hr : ∀ J, 𝒟.raw m (c J) = J.image (blockOfFine m 𝒟.L)) (hb : ∀ J, 𝒟.baseLoad m (c J) = max 1 J.card)
    (hg : ∀ J, 𝒟.gain m (c J) * 𝒟.maj m (c J) =
      𝒟.H ^ (3 : ℝ) * if 𝒟.hopConn m J then 𝒟.tiny J.card else 0) :
    ∑ J, 𝒟.hitAt m Y (c J) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) := by
  have hR3 := hf.R'_ge
  have hH := hit_H_nonneg hf 3
  set C := 𝒟.H ^ (3 : ℝ) * Real.exp (-(1 / 2 * 𝒟.hitT)) with hC
  have hC0 : 0 ≤ C := by positivity
  let t : Finset (TorusSite (m * 𝒟.L)) → ℝ := fun J =>
    if 𝒟.hopConn m J then Real.exp (-((1 / 2 * 𝒟.hitT - hitA) * (J.card : ℝ))) else 0
  have ht0 : ∀ J, 0 ≤ t J := fun J => by simp only [t]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  have hterm : ∀ J, 𝒟.hitAt m Y (c J) ≤
      ∑ y ∈ J, Real.exp 4 * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L y) * (C * t J) := by
    intro J
    have hsum0 : ∀ y ∈ J, 0 ≤ Real.exp 4 * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L y) * (C * t J) := fun y _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hit_W_pos _ _ _ _).le) (mul_nonneg hC0 (ht0 J))
    unfold hitAt
    split_ifs with hY
    · by_cases hJ : 𝒟.hopConn m J
      · obtain ⟨z, hz, hd⟩ := (hit_mem_supp m).1 hY
        rw [hr] at hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        refine le_trans ?_ (Finset.single_le_sum hsum0 hy)
        have hcard : 1 ≤ J.card := Finset.card_pos.2 hJ.1
        have hcard' : (1 : ℝ) ≤ J.card := by exact_mod_cast hcard
        have hbl : 𝒟.baseLoad m (c J) = J.card := by rw [hb]; exact max_eq_right hcard
        have hload : 𝒟.load m (c J) = J.card := by
          rw [hit_load_eq m, hbl]
          rw [hbl]
          refine (hit_supp_card m _).trans ?_
          rw [hr, Nat.mul_comm]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) Finset.card_image_le
        have hk : torusSiteDist m Y (blockOfFine m 𝒟.L y) / 𝒟.R' ≤ 2 := by
          rw [torusSiteDist_symm]; exact Nat.div_le_of_le_mul (by omega)
        have h4 := hit_one_le_W (Y := Y) (X := blockOfFine m 𝒟.L y) (r := 𝒟.R') (k := 2) (by exact_mod_cast hk)
        have htJ : t J = Real.exp (-((1 / 2 * 𝒟.hitT - hitA) * (J.card : ℝ))) := ite_eq_left hJ
        have hT0 : 0 ≤ 𝒟.hitT := Real.rpow_nonneg (Nat.cast_nonneg _) _
        unfold hitTerm
        rw [hg, ite_eq_left hJ, hload, htJ]
        have htiny : 𝒟.tiny J.card = Real.exp (-((J.card : ℝ) * 𝒟.hitT)) := rfl
        rw [htiny]
        have h5 : 𝒟.H ^ (3 : ℝ) * Real.exp (-((J.card : ℝ) * 𝒟.hitT)) * Real.exp (hitA * (J.card : ℝ)) ≤
            C * Real.exp (-((1 / 2 * 𝒟.hitT - hitA) * (J.card : ℝ))) := by
          rw [hC, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hH
          nlinarith
        refine h5.trans ?_
        have h6 : 0 ≤ C * Real.exp (-((1 / 2 * 𝒟.hitT - hitA) * (J.card : ℝ))) := by positivity
        have h7 : (1 : ℝ) ≤ Real.exp 4 * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L y) := by
          convert h4 using 3; norm_num
        exact le_mul_of_one_le_left h6 h7
      · unfold hitTerm
        rw [hg, ite_eq_right hJ, mul_zero, zero_mul]
        exact Finset.sum_nonneg hsum0
    · exact Finset.sum_nonneg hsum0
  calc ∑ J, 𝒟.hitAt m Y (c J)
      ≤ ∑ J, ∑ y ∈ J, Real.exp 4 * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L y) * (C * t J) :=
        Finset.sum_le_sum fun J _ => hterm J
    _ = ∑ y, ∑ J ∈ Finset.univ.filter (fun J : Finset (TorusSite (m * 𝒟.L)) => y ∈ J),
          Real.exp 4 * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L y) * (C * t J) :=
        Finset.sum_comm' fun J y => by simp
    _ = ∑ y, Real.exp 4 * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L y) * C *
          ∑ J ∈ Finset.univ.filter (fun J : Finset (TorusSite (m * 𝒟.L)) => y ∈ J), t J := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ => by ring
    _ ≤ ∑ y, Real.exp 4 * hitW m 𝒟.R' Y (blockOfFine m 𝒟.L y) * C * 1 := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hit_W_pos _ _ _ _).le) hC0)
        refine le_trans (le_of_eq ?_) (hit_hop_sum m hf y)
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun J _ => ?_
        simp only [t]
        by_cases h1 : 𝒟.hopConn m J <;> by_cases h2 : y ∈ J <;> simp [h1, h2]
    _ = C * Real.exp 4 * ∑ y, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L y) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ 𝒟.hitEps * 𝒟.hitLam := by
        refine mul_le_mul (le_trans ?_ hf.f_tiny) (hit_sum_x m hf Y)
          (Finset.sum_nonneg fun y _ => (hit_W_pos _ _ _ _).le) hf.eps_pos.le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by rw [hit_A_eq]; norm_num)) hC0
    _ ≤ _ := by nlinarith [mul_pos hf.eps_pos hf.lam_pos]

lemma hit_quad (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ J : Finset (TorusSite (m * 𝒟.L)), 𝒟.hitAt m Y (.quad J) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) :=
  hit_chain m hf Y (fun J => .quad J) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

lemma hit_det (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ J : Finset (TorusSite (m * 𝒟.L)), 𝒟.hitAt m Y (.det J) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) :=
  hit_chain m hf Y (fun J => .det J) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

end GasData

end PCMMassGap
