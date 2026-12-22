-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasHitsCount30B
public import PCMMassGap.Proofs.SectionThreeGasSums30B
public import PCMMassGap.Proofs.SectionThreeReserveDirect30B
import Mathlib

/-!
# Section 3, the gas of one step: geometry of the atoms and the letters with one anchor

* `HitFacts`: the inequalities between the scales that are used in the sums of the envelopes.
* `hit_load_eq`, `hit_supp_card`: the load is not raised if the support has the size of its class.
* `hit_point`: an atom that sits at one block.
* `hit_seed`, `hit_vac`, `hit_defect`, `hit_theta`, `hit_lin`, `hit_edge`, `hit_noise`, `hit_chart`: the sums
  over these classes.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- The exponent of the load in the sums of the envelopes. -/
noncomputable def hitA : ℝ := gasExponent + 2

lemma hit_A_eq : hitA = 131074 := by unfold hitA gasExponent; norm_num

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- The smallness that every class needs. -/
noncomputable def hitEps : ℝ := (10 ^ 8 * (𝒟.L : ℝ) ^ 2 * (𝒟.R' : ℝ) ^ 4)⁻¹

/-- Bound of the sum of the weights over the fine sites. -/
noncomputable def hitLam : ℝ := 100 * (𝒟.L : ℝ) ^ 2 * (𝒟.R' : ℝ) ^ 2

/-- The number `R^{3/4}`. -/
noncomputable def hitT : ℝ := (𝒟.R : ℝ) ^ (3 / 4 : ℝ)

/-- Inequalities between the scales. They hold for large `H'`. -/
structure HitFacts : Prop where
  L_ge : 2 ^ 18 ≤ 𝒟.L
  R'_ge : 3 ≤ 𝒟.R'
  R'_le : 𝒟.R' ≤ 𝒟.R
  R_le : 𝒟.R ≤ 2 * 𝒟.R'
  one_le_H : 1 ≤ 𝒟.H
  T_ge : 2 * (hitA + 4 + (𝒟.L : ℝ) ^ 2 * Real.log 𝒟.hitLam) ≤ 𝒟.hitT
  f_seed : Real.exp (-𝒟.p) * Real.exp (hitA + 10) ≤ 𝒟.hitEps
  f_vac : 𝒟.H ^ (-(1 / 5 : ℝ)) * Real.exp (hitA + 10) ≤ 𝒟.hitEps
  f_theta : 𝒟.H ^ (-(3 / 10 : ℝ)) * Real.exp (hitA + 10) ≤ 𝒟.hitEps
  f_dflt : 𝒟.H ^ (3 : ℝ) * Real.exp (-(2 * 𝒟.p)) * Real.exp (hitA + 10) ≤ 𝒟.hitEps
  f_tiny : 𝒟.H ^ (3 : ℝ) * Real.exp (-(1 / 2 * 𝒟.hitT)) * Real.exp (hitA + 10) ≤ 𝒟.hitEps
  f_old : 𝒟.H ^ (19 / 10 : ℝ) * (𝒟.R : ℝ) ^ 𝒟.D * ((𝒟.D.factorial : ℝ) * Real.exp (32 * hitA + 10)) *
    errCap 𝒟.H ≤ 𝒟.hitEps
  f_cov : 8 * Real.exp (32 * hitA + 10) * covCap 𝒟.P 𝒟.H ≤ 𝒟.hitEps

/-- One term of the sum over the atoms. -/
noncomputable def hitTerm (m : ℕ) [NeZero m] (α : Atom m 𝒟.L) : ℝ :=
  𝒟.gain m α * 𝒟.maj m α * Real.exp (hitA * (𝒟.load m α : ℝ))

/-- One term of the sum over the atoms at the site `Y`. -/
noncomputable def hitAt (m : ℕ) [NeZero m] (Y : TorusSite m) (α : Atom m 𝒟.L) : ℝ :=
  if Y ∈ 𝒟.supp m α then 𝒟.hitTerm m α else 0

variable {𝒟} (m : ℕ) [NeZero m]

lemma HitFacts.R'_pos (hf : 𝒟.HitFacts) : (0 : ℝ) < 𝒟.R' := by
  have := hf.R'_ge; exact_mod_cast (by omega : 0 < 𝒟.R')

lemma HitFacts.L_pos (hf : 𝒟.HitFacts) : (0 : ℝ) < 𝒟.L := by
  have := hf.L_ge; exact_mod_cast (by omega : 0 < 𝒟.L)

lemma HitFacts.eps_pos (hf : 𝒟.HitFacts) : 0 < 𝒟.hitEps := by
  have := hf.R'_pos; have := hf.L_pos; unfold hitEps; positivity

lemma HitFacts.lam_pos (hf : 𝒟.HitFacts) : 0 < 𝒟.hitLam := by
  have := hf.R'_pos; have := hf.L_pos; unfold hitLam; positivity

/-- All classes together: every class sum is at most `200 eps lam`. -/
lemma hit_budget (hf : 𝒟.HitFacts) :
    16 * (200 * (𝒟.hitEps * 𝒟.hitLam)) ≤ (((16 * 𝒟.R' + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hR := hf.R'_pos
  have hL := hf.L_pos
  have hR1 : (1 : ℝ) ≤ 𝒟.R' := by have := hf.R'_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.R')
  have h1 : 16 * (200 * (𝒟.hitEps * 𝒟.hitLam)) = (312.5 * (𝒟.R' : ℝ) ^ 2)⁻¹ := by
    unfold hitEps hitLam; field_simp; norm_num
  rw [h1]
  refine inv_anti₀ (by positivity) ?_
  push_cast
  nlinarith

/-! ### 1. Supports and loads -/

lemma hit_mem_supp {α : Atom m 𝒟.L} {Y : TorusSite m} :
    Y ∈ 𝒟.supp m α ↔ ∃ y ∈ 𝒟.raw m α, torusSiteDist m y Y ≤ 𝒟.R' := by
  unfold supp; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

/-- The load is not raised if the support has the size of its class. -/
lemma hit_load_eq {α : Atom m 𝒟.L}
    (h : (𝒟.supp m α).card ≤ (16 * 𝒟.R' + 1) ^ 2 * 𝒟.baseLoad m α) : 𝒟.load m α = 𝒟.baseLoad m α :=
  ite_eq_left h

lemma hit_supp_card (α : Atom m 𝒟.L) : (𝒟.supp m α).card ≤ (𝒟.raw m α).card * (2 * 𝒟.R' + 1) ^ 2 := by
  have hsub : 𝒟.supp m α ⊆ (𝒟.raw m α).biUnion fun y =>
      Finset.univ.filter fun Y => torusSiteDist m y Y ≤ 𝒟.R' := by
    intro Y hY
    obtain ⟨y, hy, hd⟩ := (hit_mem_supp m).1 hY
    exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun y _ => torusSiteDist_ball_card_le m y 𝒟.R')

lemma hit_load_one (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} (hb : 𝒟.baseLoad m α = 1) (hc : (𝒟.raw m α).card ≤ 2) :
    𝒟.load m α = 1 := by
  have h3 := hf.R'_ge
  rw [hit_load_eq m, hb]
  rw [hb, mul_one]
  refine (hit_supp_card m α).trans ((Nat.mul_le_mul_right _ hc).trans ?_)
  nlinarith

lemma hit_at_nonneg (h : ∀ α : Atom m 𝒟.L, 0 ≤ 𝒟.gain m α * 𝒟.maj m α) (Y : TorusSite m) (α : Atom m 𝒟.L) :
    0 ≤ 𝒟.hitAt m Y α := by
  unfold hitAt hitTerm
  split_ifs
  · exact mul_nonneg (h α) (Real.exp_pos _).le
  · exact le_rfl

/-- An atom of load one that sits near the block `X`. -/
lemma hit_point (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} (hb : 𝒟.baseLoad m α = 1) (hc : (𝒟.raw m α).card ≤ 2)
    {X : TorusSite m} (hX : ∀ y ∈ 𝒟.raw m α, torusSiteDist m y X ≤ 2)
    (he : 𝒟.gain m α * 𝒟.maj m α * Real.exp (hitA + 10) ≤ 𝒟.hitEps)
    (h0 : 0 ≤ 𝒟.gain m α * 𝒟.maj m α) (Y : TorusSite m) :
    𝒟.hitAt m Y α ≤ 𝒟.hitEps * hitW m 𝒟.R' Y X := by
  have hR3 := hf.R'_ge
  unfold hitAt
  split_ifs with hY
  · obtain ⟨y, hy, hd⟩ := (hit_mem_supp m).1 hY
    have h1 := hX y hy
    have h2 := torusSiteDist_triangle m Y y X
    rw [torusSiteDist_symm m Y y] at h2
    have h3 : torusSiteDist m Y X / 𝒟.R' ≤ 2 := Nat.div_le_of_le_mul (by omega)
    have h4 := hit_one_le_W (Y := Y) (X := X) (r := 𝒟.R') (k := 2) (by exact_mod_cast h3)
    have hW := hit_W_pos m 𝒟.R' Y X
    unfold hitTerm
    rw [hit_load_one m hf hb hc, Nat.cast_one, mul_one]
    calc 𝒟.gain m α * 𝒟.maj m α * Real.exp hitA
        ≤ 𝒟.gain m α * 𝒟.maj m α * Real.exp hitA * (Real.exp (2 * 2) * hitW m 𝒟.R' Y X) :=
          le_mul_of_one_le_right (mul_nonneg h0 (Real.exp_pos _).le) h4
      _ = 𝒟.gain m α * 𝒟.maj m α * Real.exp (hitA + 4) * hitW m 𝒟.R' Y X := by
          rw [Real.exp_add]; norm_num; ring
      _ ≤ 𝒟.gain m α * 𝒟.maj m α * Real.exp (hitA + 10) * hitW m 𝒟.R' Y X := by
          have : Real.exp (hitA + 4) ≤ Real.exp (hitA + 10) := Real.exp_le_exp.2 (by linarith)
          gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right he hW.le
  · exact mul_nonneg hf.eps_pos.le (hit_W_pos _ _ _ _).le

/-! ### 2. Sums of the weights over the anchors -/

lemma hit_sum_X (hf : 𝒟.HitFacts) (Y : TorusSite m) : ∑ X, hitW m 𝒟.R' Y X ≤ 𝒟.hitLam := by
  have hL : (1 : ℝ) ≤ (𝒟.L : ℝ) ^ 2 := by
    refine one_le_pow₀ ?_
    have := hf.L_ge; exact_mod_cast (by omega : 1 ≤ 𝒟.L)
  have h := hit_site_sum m (r := 𝒟.R') (by have := hf.R'_ge; omega) Y
  have h2 : (0 : ℝ) ≤ 100 * (𝒟.R' : ℝ) ^ 2 := by positivity
  unfold hitLam
  nlinarith

lemma hit_sum_x (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ x : TorusSite (m * 𝒟.L), hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x) ≤ 𝒟.hitLam := by
  have h := hit_site_sum m (r := 𝒟.R') (by have := hf.R'_ge; omega) Y
  refine (hit_sum_fine fun X => (hit_W_pos m 𝒟.R' Y X).le).trans ?_
  unfold hitLam
  calc (𝒟.L : ℝ) ^ 2 * ∑ X, hitW m 𝒟.R' Y X ≤ (𝒟.L : ℝ) ^ 2 * (100 * (𝒟.R' : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

lemma hit_sum_fineRow (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ f : FineRow m 𝒟.L, hitW m 𝒟.R' Y (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2)) ≤ 32 * 𝒟.hitLam := by
  have h : ∀ g : Fin 8, ∑ x : TorusSite (m * 𝒟.L), hitW m 𝒟.R' Y (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g x)) ≤
      𝒟.hitLam := fun g => by
    rw [(fineTurn_bijective m 𝒟.L g).sum_comp fun x => hitW m 𝒟.R' Y (blockOfFine m 𝒟.L x)]
    exact hit_sum_x m hf Y
  have e : ∀ g : Fin 8, ∑ p : Fin 4 × TorusSite (m * 𝒟.L), hitW m 𝒟.R' Y (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g p.2)) ≤ 4 * 𝒟.hitLam := fun g => by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _c : Fin 4, 𝒟.hitLam := Finset.sum_le_sum fun _ _ => h g
      _ = _ := by simp
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ _g : Fin 8, 4 * 𝒟.hitLam := Finset.sum_le_sum fun g _ => e g
    _ = 32 * 𝒟.hitLam := by simp; ring

lemma hit_sum_coarseRow (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ E : CoarseRow m, hitW m 𝒟.R' Y (coarseTurn m E.1 E.2.2) ≤ 32 * 𝒟.hitLam := by
  have h : ∀ g : Fin 8, ∑ X : TorusSite m, hitW m 𝒟.R' Y (coarseTurn m g X) ≤ 𝒟.hitLam := fun g => by
    rw [(coarseTurn_bijective m g).sum_comp fun X => hitW m 𝒟.R' Y X]
    exact hit_sum_X m hf Y
  have e : ∀ g : Fin 8, ∑ p : Fin 4 × TorusSite m, hitW m 𝒟.R' Y (coarseTurn m g p.2) ≤ 4 * 𝒟.hitLam := fun g => by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _c : Fin 4, 𝒟.hitLam := Finset.sum_le_sum fun _ _ => h g
      _ = _ := by simp
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ _g : Fin 8, 4 * 𝒟.hitLam := Finset.sum_le_sum fun g _ => e g
    _ = 32 * 𝒟.hitLam := by simp; ring

lemma hit_sum_obsRow (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ o : ObsRow m, hitW m 𝒟.R' Y (coarseTurn m o.1 o.2) ≤ 8 * 𝒟.hitLam := by
  rw [Fintype.sum_prod_type]
  have h : ∀ g : Fin 8, ∑ X : TorusSite m, hitW m 𝒟.R' Y (coarseTurn m g X) ≤ 𝒟.hitLam := fun g => by
    rw [(coarseTurn_bijective m g).sum_comp fun X => hitW m 𝒟.R' Y X]
    exact hit_sum_X m hf Y
  calc _ ≤ ∑ _g : Fin 8, 𝒟.hitLam := Finset.sum_le_sum fun g _ => h g
    _ = _ := by simp

lemma hit_sum_bond (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ e : TorusBond (m * 𝒟.L), hitW m 𝒟.R' Y (blockOfFine m 𝒟.L e.1) ≤ 2 * 𝒟.hitLam := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  exact_mod_cast mul_le_mul_of_nonneg_left (hit_sum_x m hf Y) (by norm_num : (0 : ℝ) ≤ 2)

lemma hit_sum_coarseBond (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ e : TorusBond m, hitW m 𝒟.R' Y e.1 ≤ 2 * 𝒟.hitLam := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  exact_mod_cast mul_le_mul_of_nonneg_left (hit_sum_X m hf Y) (by norm_num : (0 : ℝ) ≤ 2)

/-- From the bound of single atoms to the bound of a class. -/
lemma hit_class {ι : Type*} [Fintype ι] (hf : 𝒟.HitFacts) {Y : TorusSite m} (c : ι → Atom m 𝒟.L)
    (π : ι → TorusSite m) {n : ℝ} (hn : n ≤ 200) (hπ : ∑ i, hitW m 𝒟.R' Y (π i) ≤ n * 𝒟.hitLam)
    (h : ∀ i, 𝒟.hitAt m Y (c i) ≤ 𝒟.hitEps * hitW m 𝒟.R' Y (π i)) :
    ∑ i, 𝒟.hitAt m Y (c i) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) := by
  have h1 := hf.eps_pos
  have h2 := hf.lam_pos
  calc ∑ i, 𝒟.hitAt m Y (c i) ≤ ∑ i, 𝒟.hitEps * hitW m 𝒟.R' Y (π i) := Finset.sum_le_sum fun i _ => h i
    _ = 𝒟.hitEps * ∑ i, hitW m 𝒟.R' Y (π i) := (Finset.mul_sum _ _ _).symm
    _ ≤ 𝒟.hitEps * (n * 𝒟.hitLam) := by gcongr
    _ = n * (𝒟.hitEps * 𝒟.hitLam) := by ring
    _ ≤ _ := by gcongr

/-! ### 3. The letters with one anchor -/

lemma hit_block_bond (e : TorusBond (m * 𝒟.L)) (hf : 𝒟.HitFacts) :
    torusSiteDist m (blockOfFine m 𝒟.L (bondEnd2 e)) (blockOfFine m 𝒟.L (bondEnd1 e)) ≤ 2 := by
  have h1 := hit_block_dist (bondEnd1 e) (bondEnd2 e)
  have h2 := torusSiteDist_bondEnds_le_one (m * 𝒟.L) e
  have h3 : torusSiteDist (m * 𝒟.L) (bondEnd1 e) (bondEnd2 e) / 𝒟.L = 0 :=
    Nat.div_eq_of_lt (by have := hf.L_ge; omega)
  rw [torusSiteDist_symm]
  omega

lemma hit_blockSites_image (Y : TorusSite m) :
    (blockSites m 𝒟.L Y).image (blockOfFine m 𝒟.L) ⊆ {Y} := by
  intro X hX
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hX
  exact Finset.mem_singleton.2 (Finset.mem_filter.1 hx).2

lemma hit_H_mul (hf : 𝒟.HitFacts) (x y : ℝ) : 𝒟.H ^ x * 𝒟.H ^ y = 𝒟.H ^ (x + y) :=
  (Real.rpow_add (by linarith [hf.one_le_H]) x y).symm

lemma hit_H_nonneg (hf : 𝒟.HitFacts) (x : ℝ) : 0 ≤ 𝒟.H ^ x :=
  Real.rpow_nonneg (by linarith [hf.one_le_H]) x

/-- Envelope of an opened default. -/
lemma hit_dflt_eps (hf : 𝒟.HitFacts) :
    𝒟.H ^ (3 : ℝ) * Real.exp (-(2 * 𝒟.p)) * Real.exp (hitA + 10) ≤ 𝒟.hitEps := hf.f_dflt

lemma hit_tiny_eps (hf : 𝒟.HitFacts) : 𝒟.H ^ (3 : ℝ) * 𝒟.tiny 1 * Real.exp (hitA + 10) ≤ 𝒟.hitEps := by
  refine le_trans ?_ hf.f_tiny
  have hT : 0 ≤ (𝒟.R : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h : 𝒟.tiny 1 ≤ Real.exp (-(1 / 2 * 𝒟.hitT)) := by
    unfold tiny hitT; rw [Nat.cast_one, one_mul]; exact Real.exp_le_exp.2 (by linarith)
  have := hit_H_nonneg hf 3
  gcongr

lemma hit_seed (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ s : Seed m 𝒟.L, 𝒟.hitAt m Y (.seed s) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) := by
  have hg : ∀ s : Seed m 𝒟.L, 𝒟.gain m (.seed s) * 𝒟.maj m (.seed s) = Real.exp (-𝒟.p) := fun s => by
    change Real.exp 𝒟.p * Real.exp (-(2 * 𝒟.p)) = _
    rw [← Real.exp_add]; ring_nf
  let π : Seed m 𝒟.L → TorusSite m := fun
    | .inl e => blockOfFine m 𝒟.L e.1
    | .inr (.inl X) => X
    | .inr (.inr e) => e.1
  refine hit_class m hf _ π (n := 5) (by norm_num) ?_ fun s => ?_
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 := hit_sum_bond m hf Y
    have h2 := hit_sum_X m hf Y
    have h3 := hit_sum_coarseBond m hf Y
    change ∑ e : TorusBond (m * 𝒟.L), hitW m 𝒟.R' Y (blockOfFine m 𝒟.L e.1) +
      (∑ X : TorusSite m, hitW m 𝒟.R' Y X + ∑ e : TorusBond m, hitW m 𝒟.R' Y e.1) ≤ _
    linarith
  · have hraw : (𝒟.raw m (.seed s)).card ≤ 2 ∧ ∀ y ∈ 𝒟.raw m (.seed s), torusSiteDist m y (π s) ≤ 2 := by
      rcases s with e | X | e
      · change (({bondEnd1 e, bondEnd2 e} : Finset _).image (blockOfFine m 𝒟.L)).card ≤ 2 ∧
          ∀ y ∈ ({bondEnd1 e, bondEnd2 e} : Finset _).image (blockOfFine m 𝒟.L), _
        refine ⟨Finset.card_image_le.trans Finset.card_le_two, fun y hy => ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
        · rw [Finset.mem_singleton.1 hx]; exact hit_block_bond m e hf
      · have h := hit_blockSites_image (𝒟 := 𝒟) m X
        refine ⟨(Finset.card_le_card h).trans (by simp), fun y hy => ?_⟩
        rw [Finset.mem_singleton.1 (h hy)]
        exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
      · have h : 𝒟.raw m (.seed (.inr (.inr e))) ⊆ {bondEnd1 e, bondEnd2 e} := by
          change (blockSites m 𝒟.L (bondEnd1 e) ∪ blockSites m 𝒟.L (bondEnd2 e)).image (blockOfFine m 𝒟.L) ⊆ _
          rw [Finset.image_union]
          exact Finset.union_subset ((hit_blockSites_image m _).trans (by simp))
            ((hit_blockSites_image m _).trans (by simp))
        refine ⟨(Finset.card_le_card h).trans Finset.card_le_two, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 (h hy) with rfl | hy
        · exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
        · rw [Finset.mem_singleton.1 hy, torusSiteDist_symm]
          exact (torusSiteDist_bondEnds_le_one m e).trans (by norm_num)
    exact hit_point m hf rfl hraw.1 hraw.2 (by rw [hg]; exact hf.f_seed) (by rw [hg]; exact (Real.exp_pos _).le) Y

lemma hit_vac (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ i : StepModel.VacIdx m 𝒟.L, 𝒟.hitAt m Y (.vac i) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) := by
  have hg : ∀ i : StepModel.VacIdx m 𝒟.L, 𝒟.gain m (.vac i) * 𝒟.maj m (.vac i) = 𝒟.H ^ (-(1 / 5 : ℝ)) :=
    fun i => by
      change 𝒟.H ^ (1 / 5 : ℝ) * 𝒟.H ^ (-(2 / 5 : ℝ)) = _
      rw [hit_H_mul hf]; norm_num
  refine hit_class m hf _ (StepModel.vacAnchor m) (n := 114) (by norm_num) ?_ fun i => ?_
  · simp only [Fintype.sum_sum_type, StepModel.vacAnchor, StepModel.vacSite, vac_blockOf_corner]
    have h1 := hit_sum_fineRow m hf Y
    have h2 := hit_sum_obsRow m hf Y
    have h3 := hit_sum_coarseRow m hf Y
    have h4 := hit_sum_x m hf Y
    linarith
  · have hr : 𝒟.raw m (.vac i) = {StepModel.vacAnchor m i} := rfl
    refine hit_point m hf rfl (by rw [hr]; simp) (fun y hy => ?_) (by rw [hg]; exact hf.f_vac)
      (by rw [hg]; exact hit_H_nonneg hf _) Y
    rw [hr, Finset.mem_singleton] at hy
    rw [hy]; exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)

/-- A letter whose raw support is one block. -/
lemma hit_single (hf : 𝒟.HitFacts) {α : Atom m 𝒟.L} (hb : 𝒟.baseLoad m α = 1) {X : TorusSite m}
    (hr : 𝒟.raw m α = {X}) (he : 𝒟.gain m α * 𝒟.maj m α * Real.exp (hitA + 10) ≤ 𝒟.hitEps)
    (h0 : 0 ≤ 𝒟.gain m α * 𝒟.maj m α) (Y : TorusSite m) :
    𝒟.hitAt m Y α ≤ 𝒟.hitEps * hitW m 𝒟.R' Y X := by
  refine hit_point m hf hb (by rw [hr]; simp) (fun y hy => ?_) he h0 Y
  rw [hr, Finset.mem_singleton] at hy
  rw [hy]; exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)

lemma hit_defect (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ E : CoarseRow m, 𝒟.hitAt m Y (.defect E) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) :=
  hit_class m hf _ (fun E => coarseTurn m E.1 E.2.2) (by norm_num) (hit_sum_coarseRow m hf Y) fun E =>
    hit_single m hf (α := .defect E) rfl rfl (hit_tiny_eps hf) (mul_nonneg (hit_H_nonneg hf _) (Real.exp_pos _).le) Y

lemma hit_theta (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ x : TorusSite (m * 𝒟.L), 𝒟.hitAt m Y (.theta x) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) := by
  have hg : ∀ x : TorusSite (m * 𝒟.L), 𝒟.gain m (.theta x) * 𝒟.maj m (.theta x) = 𝒟.H ^ (-(3 / 10 : ℝ)) :=
    fun x => by
      change 𝒟.H ^ (11 / 5 : ℝ) * 𝒟.H ^ (-(5 / 2 : ℝ)) = _
      rw [hit_H_mul hf]; norm_num
  exact hit_class m hf _ (fun x => blockOfFine m 𝒟.L x) (n := 1) (by norm_num)
    (by rw [one_mul]; exact hit_sum_x m hf Y) fun x =>
    hit_single m hf rfl rfl (by rw [hg]; exact hf.f_theta) (by rw [hg]; exact hit_H_nonneg hf _) Y

lemma hit_lin (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ x : TorusSite (m * 𝒟.L), 𝒟.hitAt m Y (.lin x) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) :=
  hit_class m hf _ (fun x => blockOfFine m 𝒟.L x) (n := 1) (by norm_num)
    (by rw [one_mul]; exact hit_sum_x m hf Y) fun x =>
    hit_single m hf (α := .lin x) rfl rfl (hit_tiny_eps hf) (mul_nonneg (hit_H_nonneg hf _) (Real.exp_pos _).le) Y

lemma hit_chart (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ x : TorusSite (m * 𝒟.L), 𝒟.hitAt m Y (.chart x) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) :=
  hit_class m hf _ (fun x => blockOfFine m 𝒟.L x) (n := 1) (by norm_num)
    (by rw [one_mul]; exact hit_sum_x m hf Y) fun x =>
    hit_single m hf (α := .chart x) rfl rfl hf.f_dflt (mul_nonneg (hit_H_nonneg hf _) (Real.exp_pos _).le) Y

lemma hit_noise (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ X : TorusSite m, 𝒟.hitAt m Y (.noise X) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) :=
  hit_class m hf _ (fun X => X) (n := 1) (by norm_num) (by rw [one_mul]; exact hit_sum_X m hf Y) fun X =>
    hit_single m hf (α := .noise X) rfl rfl hf.f_dflt (mul_nonneg (hit_H_nonneg hf _) (Real.exp_pos _).le) Y

lemma hit_edge (hf : 𝒟.HitFacts) (Y : TorusSite m) :
    ∑ e : TorusBond (m * 𝒟.L), 𝒟.hitAt m Y (.edge e) ≤ 200 * (𝒟.hitEps * 𝒟.hitLam) := by
  refine hit_class m hf _ (fun e => blockOfFine m 𝒟.L e.1) (n := 2) (by norm_num) (hit_sum_bond m hf Y)
    fun e => ?_
  have hr : 𝒟.raw m (.edge e) = ({bondEnd1 e, bondEnd2 e} : Finset _).image (blockOfFine m 𝒟.L) := rfl
  refine hit_point m hf (α := .edge e) rfl (by rw [hr]; exact Finset.card_image_le.trans Finset.card_le_two) (fun y hy => ?_)
    hf.f_dflt (mul_nonneg (hit_H_nonneg hf _) (Real.exp_pos _).le) Y
  rw [hr] at hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact (torusSiteDist_self m _).le.trans (Nat.zero_le _)
  · rw [Finset.mem_singleton.1 hx]; exact hit_block_bond m e hf

end GasData

end PCMMassGap
