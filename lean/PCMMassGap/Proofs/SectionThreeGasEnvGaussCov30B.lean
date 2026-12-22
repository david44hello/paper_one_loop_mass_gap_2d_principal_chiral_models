-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussWin30B
public import PCMMassGap.Proofs.SectionThreeGasSectorGram30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsMean30B
import Mathlib

/-!
# Section 3, the gas of one step: tools for the window covariance of a pattern

`v1.tex` lines 1017-1042. Sums of `exp (-α d)` over the torus, the exponential moment of the cut precision,
matrices that are extended by zero from the exterior, and the range of the quadratic of the rows.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Sums over the torus and the moment of the cut precision -/

/-- Bound of the sum of `exp (-α d)` over the torus. -/
noncomputable def envqS (α : ℝ) : ℝ := (2 / (1 - Real.exp (-α))) ^ 2

lemma envq_S_nonneg (α : ℝ) : 0 ≤ envqS α := sq_nonneg _

lemma envq_S_pos {α : ℝ} (hα : 0 < α) : 0 < envqS α := by
  have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact pow_pos (div_pos two_pos (by linarith)) 2

lemma envq_exp_sum_line (n : ℕ) [NeZero n] {α : ℝ} (hα : 0 < α) (a : ZMod n) :
    ∑ b : ZMod n, Real.exp (-α * (zmodDist n a b : ℝ)) ≤ 2 / (1 - Real.exp (-α)) := by
  have hr0 : 0 < Real.exp (-α) := Real.exp_pos _
  have hr1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : ∀ k : ℕ, Real.exp (-α * (k : ℝ)) = Real.exp (-α) ^ k := fun k => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hgeom : ∑ u : ZMod n, Real.exp (-α) ^ u.val ≤ (1 - Real.exp (-α))⁻¹ := by
    have h1 : ∑ u : ZMod n, Real.exp (-α) ^ u.val = ∑ k ∈ Finset.univ.image (fun u : ZMod n => u.val),
        Real.exp (-α) ^ k := (Finset.sum_image fun u _ v _ h => ZMod.val_injective n h).symm
    rw [h1, ← tsum_geometric_of_lt_one hr0.le hr1]
    exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun k _ => pow_nonneg hr0.le k
  have hpt : ∀ b : ZMod n, Real.exp (-α * (zmodDist n a b : ℝ)) ≤
      Real.exp (-α) ^ (b - a).val + Real.exp (-α) ^ (a - b).val := fun b => by
    unfold zmodDist
    rcases min_choice (a - b).val (b - a).val with h | h <;> rw [h, hpow]
    · exact le_add_of_nonneg_left (pow_nonneg hr0.le _)
    · exact le_add_of_nonneg_right (pow_nonneg hr0.le _)
  have h2 := (Equiv.subRight a).sum_comp fun u : ZMod n => Real.exp (-α) ^ u.val
  have h3 := (Equiv.subLeft a).sum_comp fun u : ZMod n => Real.exp (-α) ^ u.val
  simp only [Equiv.subRight_apply, Equiv.subLeft_apply] at h2 h3
  calc _ ≤ ∑ b : ZMod n, (Real.exp (-α) ^ (b - a).val + Real.exp (-α) ^ (a - b).val) :=
        Finset.sum_le_sum fun b _ => hpt b
    _ ≤ (1 - Real.exp (-α))⁻¹ + (1 - Real.exp (-α))⁻¹ := by
        rw [Finset.sum_add_distrib, h2, h3]; exact add_le_add hgeom hgeom
    _ = _ := by rw [div_eq_mul_inv]; ring

lemma envq_exp_sum (n : ℕ) [NeZero n] {α : ℝ} (hα : 0 < α) (x : TorusSite n) :
    ∑ y : TorusSite n, Real.exp (-α * torusL1Dist n x y) ≤ envqS α := by
  have h1 : ∀ y : TorusSite n, Real.exp (-α * torusL1Dist n x y) =
      Real.exp (-α * (zmodDist n x.1 y.1 : ℝ)) * Real.exp (-α * (zmodDist n x.2 y.2 : ℝ)) := fun y => by
    unfold torusL1Dist; rw [← Real.exp_add]; congr 1; ring
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  simp only
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, envqS, sq]
  exact mul_le_mul (envq_exp_sum_line n hα x.1) (envq_exp_sum_line n hα x.2)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    ((Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (envq_exp_sum_line n hα x.1))

/-- Exponential moment of the cut precision. -/
lemma envq_prec_moment {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (h m R : ℕ) [NeZero m] (x : TorusSite (m * L)) :
    ∑ y, |cutPrec fam h m R x y| * Real.exp (holeCTRate fam * torusL1Dist (m * L) x y) ≤
      famKExpConst fam + Real.exp 1 := by
  set α := holeCTRate fam with hα
  have hα0 : 0 < α := holeCTRate_pos hL fam
  have hαm : α ≤ fam.m_op := le_trans (min_le_left _ _) (by linarith [fam.hm_op])
  have hαL : α ≤ 1 / (2 * (L : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨hQ0, -, hQs, hQ1⟩ := torusQstarQ_props hL m
  obtain ⟨hs, hb⟩ := fam_K_exp_rate_sfs fam h (liftSite x) le_rfl
  have hK : ∑ y, |foldT (m * L) (fun z => if latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ) then
      fam.K h (liftSite x) z else 0) y| * Real.exp (α * torusL1Dist (m * L) x y) ≤ famKExpConst fam := by
    refine foldT_weighted (fun y => (Real.exp_pos _).le) fun S => ?_
    refine le_trans (Finset.sum_le_sum fun z _ => ?_)
      ((hs.sum_le_tsum S fun z _ => by positivity).trans hb)
    refine mul_le_mul (by split_ifs <;> simp) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
    have h1 := torusL1Dist_projTorus_le (n := m * L) (liftSite x) z
    rw [projTorus_lift] at h1
    exact mul_le_mul hαm h1 (torusL1Dist_nonneg _ _ _) fam.hm_op.le
  have hQ : ∑ y, torusQstarQ L m x y * Real.exp (α * torusL1Dist (m * L) x y) ≤ Real.exp 1 := by
    calc _ ≤ ∑ y, torusQstarQ L m x y * Real.exp 1 := Finset.sum_le_sum fun y _ => by
          by_cases hy : torusQstarQ L m x y = 0
          · simp [hy]
          · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hQ0 x y)
            calc α * torusL1Dist (m * L) x y ≤ 1 / (2 * (L : ℝ)) * (2 * L) :=
                  mul_le_mul hαL (hQs x y hy) (torusL1Dist_nonneg _ _ _) (by positivity)
              _ = 1 := by field_simp
      _ = (∑ y, torusQstarQ L m x y) * Real.exp 1 := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le (hQ1 x)
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) ((Finset.sum_add_distrib (s := Finset.univ)).le.trans
    (add_le_add hK hQ))
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_of_nonneg (hQ0 x y)).le)

/-! ### 2. Extension by zero -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma envq_mem_ext {Hole : Finset (TorusSite (m * 𝒟.L))} {x : TorusSite (m * 𝒟.L)} :
    x ∈ holeExteriorSites m 𝒟.L Hole ↔ x ∉ Hole := by simp [holeExteriorSites]

variable {Hole : Finset (TorusSite (m * 𝒟.L))}

lemma envq_extend_in (B : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ)
    (x y : {z // z ∈ holeExteriorSites m 𝒟.L Hole}) : 𝒟.extend m Hole B x.1 y.1 = B x y := by
  simp [extend, x.2, y.2]

lemma envq_extend_out (B : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ)
    {x y : TorusSite (m * 𝒟.L)} (h : x ∉ holeExteriorSites m 𝒟.L Hole ∨ y ∉ holeExteriorSites m 𝒟.L Hole) :
    𝒟.extend m Hole B x y = 0 := by
  unfold extend
  rw [Matrix.of_apply]
  rcases h with h | h
  · rw [dite_eq_right h]
  · split_ifs <;> rfl

/-- Sums over the exterior. -/
lemma envq_sum_ext {f : TorusSite (m * 𝒟.L) → ℝ} (hf : ∀ z, z ∉ holeExteriorSites m 𝒟.L Hole → f z = 0) :
    ∑ z, f z = ∑ z : {z // z ∈ holeExteriorSites m 𝒟.L Hole}, f z.1 := by
  rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L Hole) f]
  exact (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hf z hz).symm

lemma envq_extend_mul
    (B C : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ) :
    𝒟.extend m Hole B * 𝒟.extend m Hole C = 𝒟.extend m Hole (B * C) := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hx : x ∈ holeExteriorSites m 𝒟.L Hole
  swap
  · rw [𝒟.envq_extend_out m _ (.inl hx)]
    exact Finset.sum_eq_zero fun z _ => by rw [𝒟.envq_extend_out m _ (.inl hx), zero_mul]
  by_cases hy : y ∈ holeExteriorSites m 𝒟.L Hole
  swap
  · rw [𝒟.envq_extend_out m _ (.inr hy)]
    exact Finset.sum_eq_zero fun z _ => by rw [𝒟.envq_extend_out m C (.inr hy), mul_zero]
  rw [𝒟.envq_sum_ext m (Hole := Hole) fun z hz => by rw [𝒟.envq_extend_out m _ (.inr hz), zero_mul],
    𝒟.envq_extend_in m (B * C) ⟨x, hx⟩ ⟨y, hy⟩, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun z _ => by
    rw [𝒟.envq_extend_in m B ⟨x, hx⟩ z, 𝒟.envq_extend_in m C z ⟨y, hy⟩]

lemma envq_extend_row
    {B : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hB : ∀ x, ∑ y, |B x y| ≤ b) (x : TorusSite (m * 𝒟.L)) : ∑ y, |𝒟.extend m Hole B x y| ≤ b := by
  by_cases hx : x ∈ holeExteriorSites m 𝒟.L Hole
  · rw [𝒟.envq_sum_ext m (Hole := Hole) fun z hz => by rw [𝒟.envq_extend_out m _ (.inr hz), abs_zero]]
    refine (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)).trans (hB ⟨x, hx⟩)
    rw [𝒟.envq_extend_in m B ⟨x, hx⟩ y]
  · rw [Finset.sum_eq_zero fun y _ => by rw [𝒟.envq_extend_out m _ (.inl hx), abs_zero]]
    exact hb

/-- Two matrices that vanish off the exterior are equal if they agree on it. -/
lemma envq_extend_eq {G : Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ}
    {B : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ}
    (hin : ∀ x y : {z // z ∈ holeExteriorSites m 𝒟.L Hole}, G x.1 y.1 = B x y)
    (hout : ∀ x y, x ∉ holeExteriorSites m 𝒟.L Hole ∨ y ∉ holeExteriorSites m 𝒟.L Hole → G x y = 0) :
    G = 𝒟.extend m Hole B := by
  ext x y
  by_cases hx : x ∈ holeExteriorSites m 𝒟.L Hole
  · by_cases hy : y ∈ holeExteriorSites m 𝒟.L Hole
    · exact (hin ⟨x, hx⟩ ⟨y, hy⟩).trans (𝒟.envq_extend_in m B ⟨x, hx⟩ ⟨y, hy⟩).symm
    · rw [hout x y (.inr hy), 𝒟.envq_extend_out m _ (.inr hy)]
  · rw [hout x y (.inl hx), 𝒟.envq_extend_out m _ (.inl hx)]

lemma envq_extId_eq (Pt : Finset (Seed m 𝒟.L)) : 𝒟.extId m Pt = 𝒟.extend m (𝒟.hole m Pt) 1 := by
  refine 𝒟.envq_extend_eq m (fun x y => ?_) fun x y h => ?_
  · unfold extId
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ite_eq_right ((𝒟.envq_mem_ext m).mp x.2)]
    · rw [Matrix.diagonal_apply_ne _ fun h => hxy (Subtype.ext h), Matrix.one_apply_ne hxy]
  · unfold extId
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.diagonal_apply_eq, ite_eq_left (by simpa [holeExteriorSites] using h)]
    · exact Matrix.diagonal_apply_ne _ hxy

/-! ### 3. Ranges -/

lemma envq_block_dist {x y : TorusSite (m * 𝒟.L)} (h : blockOfFine m 𝒟.L x = blockOfFine m 𝒟.L y) :
    torusL1Dist (m * 𝒟.L) x y ≤ 4 * 𝒟.L := by
  have h1 := torusL1Dist_corner (m := m) (L := 𝒟.L) x
  have h2 := torusL1Dist_corner (m := m) (L := 𝒟.L) y
  rw [← h] at h2
  have h3 := torusL1Dist_tri (m * 𝒟.L) x (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x)) y
  rw [torusL1Dist_symm (m * 𝒟.L) (blockCorner m 𝒟.L (blockOfFine m 𝒟.L x)) y] at h3
  linarith

lemma envq_quad_rng (hL : 6 ≤ 𝒟.L) {Pt : Finset (Seed m 𝒟.L)} {x y : TorusSite (m * 𝒟.L)}
    (h : 𝒟.quadMat m Pt x y ≠ 0) : torusL1Dist (m * 𝒟.L) x y ≤ 2 * (kernelRange 𝒟.R : ℝ) + 4 * 𝒟.L := by
  unfold quadMat at h
  rw [Matrix.of_apply] at h
  split_ifs at h with h1
  · exact absurd rfl h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hi with hs
  swap
  · exact absurd rfl hi
  have hix := left_ne_zero_of_mul hi
  have hiy := right_ne_zero_of_mul hi
  have hL0 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ kernelRange 𝒟.R := Nat.cast_nonneg _
  rcases i with f | o
  · have key : ∀ z, 𝒟.rowMat m (.inl f) z ≠ 0 →
        torusL1Dist (m * 𝒟.L) z (fineTurn m 𝒟.L f.1 f.2.2) ≤ kernelRange 𝒟.R := fun z hz => by
      have h2 := 𝒟.rowMat_fine m (f := f) (y := z)
      split_ifs at h2 with h3
      · rw [torusL1Dist_eq_cast]; exact_mod_cast h3
      · exact absurd (abs_nonpos_iff.mp h2) hz
    have h2 := key x hix
    have h3 := key y hiy
    have h4 := torusL1Dist_tri (m * 𝒟.L) x (fineTurn m 𝒟.L f.1 f.2.2) y
    rw [torusL1Dist_symm (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) y] at h4
    linarith
  · have key : ∀ z, 𝒟.rowMat m (.inr o) z ≠ 0 → coarseTurn m o.1 o.2 = blockOfFine m 𝒟.L z := fun z hz => by
      by_contra hne
      have h2 := 𝒟.torusQ_le_one m hL (coarseTurn m o.1 o.2) z
      rw [ite_eq_right hne] at h2
      refine hz ?_
      change -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) z) = 0
      rw [abs_nonpos_iff.mp h2]; ring
    have h2 := 𝒟.envq_block_dist m ((key x hix).symm.trans (key y hiy))
    linarith

end GasData

end PCMMassGap
