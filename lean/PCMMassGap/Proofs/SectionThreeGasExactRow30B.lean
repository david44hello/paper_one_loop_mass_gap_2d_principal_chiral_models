-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactSim30B
import Mathlib

/-!
# Section 3, the gas of one step: ranges of the kernels, and transport of the rows

The kernels of the numerical step have a finite range. So every row of the step, read along a local
similarity, has the same value.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Ranges -/

lemma exa_tsum_ne {f : LatticeSite → ℝ} (h : ∑' k, f k ≠ 0) : ∃ k, f k ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (by simp [hn])

lemma exa_proj_fold {n : ℕ} [NeZero n] (y : TorusSite n) (k : LatticeSite) :
    projTorus n (latAdd (liftSite y) (latScale (n : ℤ) k)) = y := by
  refine Prod.ext ?_ ?_ <;> simp [projTorus, liftSite, latAdd, latScale]

lemma exa_proj_lift {n : ℕ} [NeZero n] (y : TorusSite n) : projTorus n (liftSite y) = y := by
  refine Prod.ext ?_ ?_ <;> simp [projTorus, liftSite]

lemma exa_dist_le_lat {n : ℕ} [NeZero n] (a b : LatticeSite) :
    torusSiteDist n (projTorus n a) (projTorus n b) ≤ latDistNat a b := by
  have h := torusSiteDist_proj_le (n := n) 0 a b
  rwa [zero_add, zero_add] at h

lemma exa_latDist_nat (a b : LatticeSite) : latDist a b = (latDistNat a b : ℝ) := by
  unfold latDist
  rw [← latDistNat_cast]
  simp

/-- Distance of two sites in terms of any lifts. -/
lemma exa_dist_fold {n : ℕ} [NeZero n] (x y : TorusSite n) (k : LatticeSite) :
    torusSiteDist n x y ≤ latDistNat (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
  have h := exa_dist_le_lat (n := n) (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))
  rwa [exa_proj_lift, exa_proj_fold] at h

section Range

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {n : ℕ} [NeZero n]

lemma exa_kerX_supp {i : Fin 4} {y₀ y : TorusSite (n * 𝒟.L)} (h : 𝒟.model.kerX n (i, y₀) y ≠ 0) :
    torusSiteDist (n * 𝒟.L) y₀ y ≤ kernelRange 𝒟.R := by
  obtain ⟨k, hk⟩ := exa_tsum_ne h
  simp only [ne_eq, ite_eq_right_iff, not_forall] at hk
  obtain ⟨hc, -⟩ := hk
  have h1 : latDist (liftSite y₀) (latAdd (liftSite y) (latScale ((n * 𝒟.L : ℕ) : ℤ) k)) ≤ kernelRange 𝒟.R := hc
  rw [exa_latDist_nat] at h1
  exact (exa_dist_fold y₀ y k).trans (by exact_mod_cast h1)

lemma exa_coarse_range (h𝒟 : exa_Scales 𝒟) {d : ℕ} (h : (𝒟.L : ℝ) * d ≤ kernelRange 𝒟.R) : d ≤ exa_e 𝒟 := by
  have h1 : 𝒟.L * d ≤ kernelRange 𝒟.R := by exact_mod_cast h
  have h2 := h𝒟.kr
  have h3 := h𝒟.step
  have hL : 0 < 𝒟.L := NeZero.pos _
  exact Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm d]; omega) hL

lemma exa_kerX'_supp (h𝒟 : exa_Scales 𝒟) {i : Fin 4} {Y₀ Y : TorusSite n} (h : 𝒟.model.kerX' n (i, Y₀) Y ≠ 0) :
    torusSiteDist n Y₀ Y ≤ exa_e 𝒟 := by
  obtain ⟨k, hk⟩ := exa_tsum_ne h
  simp only [ne_eq, ite_eq_right_iff, not_forall] at hk
  obtain ⟨hc, -⟩ := hk
  have h1 : (𝒟.L : ℝ) * latDist (liftSite Y₀) (latAdd (liftSite Y) (latScale (n : ℤ) k)) ≤ kernelRange 𝒟.R := hc
  rw [exa_latDist_nat] at h1
  exact (exa_dist_fold Y₀ Y k).trans (exa_coarse_range h𝒟 h1)

lemma exa_kerMc_supp (h𝒟 : exa_Scales 𝒟) {j : Fin 4} {W Y : TorusSite n} (h : 𝒟.model.kerMc n W (j, Y) ≠ 0) :
    torusSiteDist n W Y ≤ exa_e 𝒟 := by
  obtain ⟨k, hk⟩ := exa_tsum_ne h
  simp only [ne_eq, ite_eq_right_iff, not_forall] at hk
  obtain ⟨hc, -⟩ := hk
  have h1 : (𝒟.L : ℝ) * latDist (liftSite W) (latAdd (liftSite Y) (latScale (n : ℤ) k)) ≤ kernelRange 𝒟.R := hc
  rw [exa_latDist_nat] at h1
  exact (exa_dist_fold W Y k).trans (exa_coarse_range h𝒟 h1)

lemma exa_corner_fold (Y : TorusSite n) (k : LatticeSite) :
    projTorus (n * 𝒟.L) (latScale (𝒟.L : ℤ) (latAdd (liftSite Y) (latScale (n : ℤ) k))) = blockCorner n 𝒟.L Y := by
  have h0 : ((n : ZMod (n * 𝒟.L)) * (𝒟.L : ZMod (n * 𝒟.L))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have key : ∀ a k : ℤ, ((𝒟.L : ZMod (n * 𝒟.L)) * ((a : ZMod (n * 𝒟.L)) + (n : ZMod (n * 𝒟.L)) * k)) =
      (a : ZMod (n * 𝒟.L)) * 𝒟.L := by
    intro a k
    linear_combination (k : ZMod (n * 𝒟.L)) * h0
  refine Prod.ext ?_ ?_
  · have := key (Y.1.val : ℤ) k.1
    simpa [projTorus, liftSite, latAdd, latScale, blockCorner] using this
  · have := key (Y.2.val : ℤ) k.2
    simpa [projTorus, liftSite, latAdd, latScale, blockCorner] using this

lemma exa_coarse_fine {L : ℕ} (hL : 0 < L) (ζ p : LatticeSite) :
    (latDistNat ζ (latScale (L : ℤ) p) : ℝ) ≤ L * siteDistToCoarse L ζ p + L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hc : 0 ≤ blockCenterOffset L ∧ 2 * blockCenterOffset L ≤ L := by
    unfold blockCenterOffset
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    constructor <;> linarith
  have key : ∀ a b : ℤ, (|a - L * b| : ℝ) ≤ L * |((a : ℝ) - blockCenterOffset L) / L - b| + blockCenterOffset L := by
    intro a b
    have h1 : (L : ℝ) * |((a : ℝ) - blockCenterOffset L) / L - b| = |(a : ℝ) - blockCenterOffset L - L * b| := by
      rw [← abs_of_pos hLr, ← abs_mul, abs_of_pos hLr]
      congr 1
      field_simp
    rw [h1]
    have h2 : (a : ℝ) - L * b = ((a : ℝ) - blockCenterOffset L - L * b) + blockCenterOffset L := by ring
    calc |(a : ℝ) - L * b| ≤ |(a : ℝ) - blockCenterOffset L - L * b| + |blockCenterOffset L| := by
          rw [h2]; exact abs_add_le _ _
      _ = _ := by rw [abs_of_nonneg hc.1]
  have h1 := key ζ.1 p.1
  have h2 := key ζ.2 p.2
  have h3 : (latDistNat ζ (latScale (L : ℤ) p) : ℝ) = |(ζ.1 : ℝ) - L * p.1| + |(ζ.2 : ℝ) - L * p.2| := by
    rw [← exa_latDist_nat]
    unfold latDist latScale
    push_cast
    rfl
  rw [h3]
  unfold siteDistToCoarse
  rw [mul_add]
  linarith [hc.2]

lemma exa_kerMf_supp (h𝒟 : exa_Scales 𝒟) {i j : Fin 4} {y : TorusSite (n * 𝒟.L)} {Y : TorusSite n}
    (h : 𝒟.model.kerMf n (i, y) (j, Y) ≠ 0) :
    torusSiteDist (n * 𝒟.L) y (blockCorner n 𝒟.L Y) ≤ 𝒟.R := by
  obtain ⟨k, hk⟩ := exa_tsum_ne h
  simp only [ne_eq, ite_eq_right_iff, not_forall] at hk
  obtain ⟨hc, -⟩ := hk
  have h1 : (𝒟.L : ℝ) * siteDistToCoarse 𝒟.L (liftSite y) (latAdd (liftSite Y) (latScale (n : ℤ) k)) ≤
    kernelRange 𝒟.R := hc
  have h2 := exa_dist_le_lat (n := n * 𝒟.L) (liftSite y)
    (latScale (𝒟.L : ℤ) (latAdd (liftSite Y) (latScale (n : ℤ) k)))
  rw [exa_proj_lift, exa_corner_fold] at h2
  have h3 := exa_coarse_fine (NeZero.pos 𝒟.L) (liftSite y) (latAdd (liftSite Y) (latScale (n : ℤ) k))
  have h4 : latDistNat (liftSite y) (latScale (𝒟.L : ℤ) (latAdd (liftSite Y) (latScale (n : ℤ) k))) ≤
      kernelRange 𝒟.R + 𝒟.L := by
    have : (latDistNat (liftSite y) (latScale (𝒟.L : ℤ) (latAdd (liftSite Y) (latScale (n : ℤ) k))) : ℝ) ≤
      kernelRange 𝒟.R + 𝒟.L := by linarith
    exact_mod_cast this
  have h5 := h𝒟.kr'
  have h6 := h𝒟.range
  omega

lemma exa_kerMf_blk (h𝒟 : exa_Scales 𝒟) {i j : Fin 4} {y : TorusSite (n * 𝒟.L)} {Y : TorusSite n}
    (h : 𝒟.model.kerMf n (i, y) (j, Y) ≠ 0) : torusSiteDist n (blockOfFine n 𝒟.L y) Y ≤ exa_e 𝒟 := by
  have h1 := exa_kerMf_supp h𝒟 h
  have h2 := h𝒟.fine (m := n) (x := y) (y := blockCorner n 𝒟.L Y) (by omega)
  rwa [vac_blockOf_corner] at h2

lemma exa_torusQ_eq {L : ℕ} [NeZero L] (hL : 6 ≤ L) (Y : TorusSite n) (x : TorusSite (n * L)) :
    torusQ smoothL5Profile1D L n Y x =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * if vac_pt n L Y p = x then (1 : ℝ) else 0 := by
  have h1 := torusQ_apply_eq hL n Y fun z => if z = x then (1 : ℝ) else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun p _ => by rw [mul_ite, mul_one, mul_zero]; rfl

lemma exa_torusQ_supp {L : ℕ} [NeZero L] (hL : 6 ≤ L) {Y : TorusSite n} {x : TorusSite (n * L)}
    (h : torusQ smoothL5Profile1D L n Y x ≠ 0) : blockOfFine n L x = Y := by
  rw [exa_torusQ_eq hL] at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hx : vac_pt n L Y p = x
  · rw [← hx, vac_blockOf_pt]
  · simp [hx] at hp

lemma exa_same_block {L : ℕ} [NeZero L] {x y : TorusSite (n * L)} (h : blockOfFine n L x = blockOfFine n L y) :
    torusSiteDist (n * L) x y ≤ 2 * L := by
  obtain ⟨p, hp⟩ := vac_exists_pt x
  obtain ⟨q, hq⟩ := vac_exists_pt y
  rw [hp, hq, h]
  set Y := blockOfFine n L y
  have h1 := exa_dist_le_lat (n := n * L) (((Y.1.val * L + p.1.val : ℕ) : ℤ), ((Y.2.val * L + p.2.val : ℕ) : ℤ))
    (((Y.1.val * L + q.1.val : ℕ) : ℤ), ((Y.2.val * L + q.2.val : ℕ) : ℤ))
  have h2 : ∀ p : Fin L × Fin L, projTorus (n * L) (((Y.1.val * L + p.1.val : ℕ) : ℤ), ((Y.2.val * L + p.2.val : ℕ) : ℤ)) =
      vac_pt n L Y p := fun p => by
    simp only [projTorus, vac_pt, Int.cast_natCast]
  rw [h2, h2] at h1
  refine h1.trans ?_
  unfold latDistNat
  have := p.1.isLt; have := p.2.isLt; have := q.1.isLt; have := q.2.isLt
  simp only
  omega

lemma exa_prec_supp (h𝒟 : exa_Scales 𝒟) {x y : TorusSite (n * 𝒟.L)} (h : 𝒟.prec n x y ≠ 0) :
    torusSiteDist (n * 𝒟.L) x y ≤ 𝒟.R := by
  have h5 := h𝒟.kr'
  have h6 := h𝒟.range
  by_cases h1 : torusQstarQ 𝒟.L n x y = 0
  · have h2 : 𝒟.prec n x y = _ := rfl
    unfold GasData.prec cutPrec at h
    rw [h1, add_zero] at h
    obtain ⟨k, hk⟩ := exa_tsum_ne h
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hk
    obtain ⟨hc, -⟩ := hk
    rw [exa_latDist_nat] at hc
    have h3 : latDistNat (liftSite x) (latAdd (liftSite y) (latScale ((n * 𝒟.L : ℕ) : ℤ) k)) ≤
      4 * kernelRange 𝒟.R := by exact_mod_cast hc
    have h4 := exa_dist_fold x y k
    omega
  · obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have h2 := exa_torusQ_supp h𝒟.L_ge (left_ne_zero_of_mul hY)
    have h3 := exa_torusQ_supp h𝒟.L_ge (right_ne_zero_of_mul hY)
    have h4 := exa_same_block (h2.trans h3.symm)
    omega

end Range

end PCMMassGap
