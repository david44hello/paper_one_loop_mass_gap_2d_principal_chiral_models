-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactChart30B
import Mathlib

/-!
# Section 3, the gas of one step: the local similarity between two charts
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. The fine part of `M_h` and the precision -/

/-- Folding a kernel that is invariant under joint shifts by one period can be read at any lifts. -/
lemma exa_fold_lift2 {n L : ℕ} [NeZero n] [NeZero L] (J : LatticeSite → LatticeSite → ℝ)
    (hJ : ∀ k z y, J (latAdd z (latScale ((n * L : ℕ) : ℤ) k)) (latAdd y (latScale (n : ℤ) k)) = J z y)
    (a b : LatticeSite) :
    ∑' k : LatticeSite, J (liftSite (projTorus (n * L) a)) (latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) k)) =
      ∑' k : LatticeSite, J a (latAdd b (latScale (n : ℤ) k)) := by
  let p : LatticeSite := (a.1 / ((n * L : ℕ) : ℤ), a.2 / ((n * L : ℕ) : ℤ))
  let q : LatticeSite := (b.1 / (n : ℤ), b.2 / (n : ℤ))
  have ha : latAdd (liftSite (projTorus (n * L) a)) (latScale ((n * L : ℕ) : ℤ) p) = a :=
    (torusLatticeEquiv (n * L)).right_inv a
  have hb : latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) q) = b := (torusLatticeEquiv n).right_inv b
  rw [← (latShift_sfs (q.1 - p.1, q.2 - p.2)).tsum_eq fun k =>
    J (liftSite (projTorus (n * L) a)) (latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) k))]
  refine tsum_congr fun k => ?_
  have h1 := hJ p (liftSite (projTorus (n * L) a))
    (latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) (latShift_sfs (q.1 - p.1, q.2 - p.2) k)))
  have h2 : latAdd (latAdd (liftSite (projTorus n b))
      (latScale (n : ℤ) (latShift_sfs (q.1 - p.1, q.2 - p.2) k))) (latScale (n : ℤ) p) =
      latAdd b (latScale (n : ℤ) k) := by
    conv_rhs => rw [← hb]
    change latAdd (latAdd (liftSite (projTorus n b)) (latScale (n : ℤ) (latAdd k (q.1 - p.1, q.2 - p.2))))
      (latScale (n : ℤ) p) = _
    refine Prod.ext ?_ ?_ <;> simp only [latAdd, latScale] <;> ring
  rw [ha, h2] at h1
  exact h1.symm

section Kernels

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (h𝒟 : exa_Scales 𝒟) {n : ℕ} [NeZero n] (hn : 64 * 𝒟.R ≤ n)
include h𝒟 hn

lemma exa_kerMf_val (i j : Fin 4) (c d : LatticeSite) (hd : 4 * latDistNat d (0, 0) + 8 ≤ n) (q : Fin 𝒟.L × Fin 𝒟.L) :
    𝒟.model.kerMf n (i, vac_pt n 𝒟.L (projTorus n c) q) (j, projTorus n (latAdd c d)) =
      if 𝒟.model.cut (𝒟.L * siteDistToCoarse 𝒟.L (exa_zeta0 𝒟.L (0, 0) q) d) then
        𝒟.fam.M_fine 𝒟.h (i, exa_zeta0 𝒟.L (0, 0) q) (j, d) else 0 := by
  have hL : 0 < 𝒟.L := NeZero.pos _
  let J : LatticeSite → LatticeSite → ℝ := fun z p =>
    if 𝒟.model.cut (𝒟.L * siteDistToCoarse 𝒟.L z p) then 𝒟.fam.M_fine 𝒟.h (i, z) (j, p) else 0
  have hshift : ∀ a z y, J (latAdd z (latScale (𝒟.L : ℤ) a)) (latAdd y a) = J z y := by
    intro a z y
    have h1 := 𝒟.fam.M_translation 𝒟.h i j z y a
    simp only [J]
    rw [siteDistToCoarse_shift]
    refine if_congr Iff.rfl ?_ rfl
    exact h1
  have hJ : ∀ k z y, J (latAdd z (latScale ((n * 𝒟.L : ℕ) : ℤ) k)) (latAdd y (latScale (n : ℤ) k)) = J z y := by
    intro k z y
    have h1 := hshift (latScale (n : ℤ) k) z y
    rwa [show latScale (𝒟.L : ℤ) (latScale (n : ℤ) k) = latScale ((n * 𝒟.L : ℕ) : ℤ) k by
      refine Prod.ext ?_ ?_ <;> simp only [latScale] <;> push_cast <;> ring] at h1
  have hrange : ∀ z p, J z p ≠ 0 → latDistNat z (latScale (𝒟.L : ℤ) p) ≤ kernelRange 𝒟.R + 𝒟.L := by
    intro z p h
    have hc : 𝒟.model.cut (𝒟.L * siteDistToCoarse 𝒟.L z p) := by
      by_contra hc
      exact h (ite_eq_right hc)
    have h1 : (𝒟.L : ℝ) * siteDistToCoarse 𝒟.L z p ≤ kernelRange 𝒟.R := hc
    have h2 := exa_coarse_fine hL z p
    have h3 : (latDistNat z (latScale (𝒟.L : ℤ) p) : ℝ) ≤ kernelRange 𝒟.R + 𝒟.L := by linarith
    exact_mod_cast h3
  rw [← exa_pt_proj]
  refine (exa_fold_lift2 J hJ (exa_zeta0 𝒟.L c q) (latAdd c d)).trans ?_
  have hz : exa_zeta0 𝒟.L c q = latAdd (exa_zeta0 𝒟.L (0, 0) q) (latScale (𝒟.L : ℤ) c) := by
    refine Prod.ext ?_ ?_ <;> simp only [exa_zeta0, latAdd, latScale] <;> ring
  have hterm : ∀ k, J (exa_zeta0 𝒟.L c q) (latAdd (latAdd c d) (latScale (n : ℤ) k)) =
      J (exa_zeta0 𝒟.L (0, 0) q) (latAdd d (latScale (n : ℤ) k)) := by
    intro k
    have h1 := hshift c (exa_zeta0 𝒟.L (0, 0) q) (latAdd d (latScale (n : ℤ) k))
    rw [hz, ← h1]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only [latAdd] <;> ring
  simp only [hterm]
  rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
  · have : latAdd d (latScale (n : ℤ) (0, 0)) = d := by refine Prod.ext ?_ ?_ <;> simp [latAdd, latScale]
    rw [this]
  · intro k hk
    by_contra hne
    have h1 := hrange _ _ hne
    unfold latDistNat latAdd latScale exa_zeta0 at h1
    simp only [mul_zero, latAdd, latScale, zero_add] at h1
    have h5 : latDistNat d (0, 0) = d.1.natAbs + d.2.natAbs := by unfold latDistNat; simp
    have hR := h𝒟.R_ge
    have hkr := h𝒟.kr'
    have key : ∀ (r : Fin 𝒟.L) (y l : ℤ), 4 * y.natAbs + 8 ≤ n → l ≠ 0 →
        kernelRange 𝒟.R + 𝒟.L < ((r.val : ℤ) - (𝒟.L : ℤ) * (y + (n : ℤ) * l)).natAbs := by
      intro r y l hy hl
      have hr := r.isLt
      have h6 : (n : ℤ) ≤ |(n : ℤ) * l| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
        have : (1 : ℤ) ≤ |l| := Int.one_le_abs hl
        nlinarith [Int.natCast_nonneg n]
      rw [Int.abs_eq_natAbs] at h6
      have h7 : n ≤ 2 * (y + (n : ℤ) * l).natAbs := by omega
      have h8 : ((𝒟.L : ℤ) * (y + (n : ℤ) * l)).natAbs = 𝒟.L * (y + (n : ℤ) * l).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h9 : (y + (n : ℤ) * l).natAbs ≤ 𝒟.L * (y + (n : ℤ) * l).natAbs := Nat.le_mul_of_pos_left _ hL
      omega
    have hk' : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (Prod.ext h.1 h.2)
    rcases hk' with h | h
    · have := key q.1 d.1 k.1 (by omega) h; omega
    · have := key q.2 d.2 k.2 (by omega) h; omega

omit h𝒟 hn in
lemma exa_proj_eq_iff {c d : LatticeSite} (hd : 4 * latDistNat d (0, 0) + 8 ≤ n) :
    projTorus n c = projTorus n (latAdd c d) ↔ d = (0, 0) := by
  constructor
  · intro h
    have h1 := projTorus_inj h (by
      have : latDistNat c (latAdd c d) = latDistNat d (0, 0) := by unfold latDistNat latAdd; simp
      omega)
    refine Prod.ext ?_ ?_
    · have := congrArg Prod.fst h1; simp only [latAdd] at this; linarith
    · have := congrArg Prod.snd h1; simp only [latAdd] at this; linarith
  · rintro rfl
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [latAdd]

omit hn in
lemma exa_Q_pt (Y Y₀ : TorusSite n) (q : Fin 𝒟.L × Fin 𝒟.L) :
    torusQ smoothL5Profile1D 𝒟.L n Y (vac_pt n 𝒟.L Y₀ q) = if Y = Y₀ then smoothL5BumpWeight 𝒟.L q else 0 := by
  rw [exa_torusQ_eq h𝒟.L_ge]
  by_cases h : Y = Y₀
  · subst h
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hp
      rw [ite_eq_right fun h => hp (exa_pt_inj h), mul_zero]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [ite_eq_right fun h' => h ?_, mul_zero]
    have := congrArg (blockOfFine n 𝒟.L) h'
    rwa [vac_blockOf_pt, vac_blockOf_pt] at this

lemma exa_prec_val (c d : LatticeSite) (hd : 4 * latDistNat d (0, 0) + 8 ≤ n) (q₁ q₂ : Fin 𝒟.L × Fin 𝒟.L) :
    𝒟.prec n (vac_pt n 𝒟.L (projTorus n c) q₁) (vac_pt n 𝒟.L (projTorus n (latAdd c d)) q₂) =
      (if latDist (0, 0) (exa_disp 𝒟.L q₁ d q₂) ≤ 4 * (kernelRange 𝒟.R : ℝ) then
        𝒟.fam.K 𝒟.h (0, 0) (exa_disp 𝒟.L q₁ d q₂) else 0) +
      if d = (0, 0) then smoothL5BumpWeight 𝒟.L q₁ * smoothL5BumpWeight 𝒟.L q₂ else 0 := by
  have hkr := h𝒟.kr'
  have hR := h𝒟.R_ge
  have hL : 0 < 𝒟.L := NeZero.pos _
  have hnL : n ≤ n * 𝒟.L := Nat.le_mul_of_pos_right n hL
  unfold GasData.prec cutPrec
  congr 1
  · rw [← exa_pt_proj, ← exa_pt_proj, exa_zeta0_disp 𝒟.L c d q₁ q₂]
    refine exa_fold_one (n := n * 𝒟.L) (fun a b => if latDist a b ≤ 4 * (kernelRange 𝒟.R : ℝ) then
      𝒟.fam.K 𝒟.h a b else 0) (fun e x y => ?_) (ρ := 4 * kernelRange 𝒟.R) (by omega) (fun a b hab => ?_) _ _
      (exa_disp_half hd q₁ q₂)
    · rw [latDist_shift_sfs, (fam_trans_inv h𝒟.L_ge 𝒟.fam 𝒟.h).1 e x y]
    · by_contra hlt
      refine hab (ite_eq_right fun h => hlt ?_)
      rw [exa_latDist_nat] at h
      exact_mod_cast h
  · unfold torusQstarQ
    simp only [exa_Q_pt h𝒟]
    by_cases hd0 : d = (0, 0)
    · have h1 := (exa_proj_eq_iff (n := n) (c := c) hd).2 hd0
      rw [ite_eq_left hd0, ← h1]
      simp
    · have h1 : projTorus n c ≠ projTorus n (latAdd c d) := fun h => hd0 ((exa_proj_eq_iff hd).1 h)
      rw [ite_eq_right hd0]
      refine Finset.sum_eq_zero fun Y _ => ?_
      by_cases hY : Y = projTorus n c
      · rw [ite_eq_right (fun h => h1 (hY.symm.trans h)), mul_zero]
      · rw [ite_eq_right hY, zero_mul]

omit h𝒟 hn in
lemma exa_dist_pt {c d : LatticeSite} (hd : 4 * latDistNat d (0, 0) + 8 ≤ n) (q₁ q₂ : Fin 𝒟.L × Fin 𝒟.L) :
    torusSiteDist (n * 𝒟.L) (vac_pt n 𝒟.L (projTorus n c) q₁) (vac_pt n 𝒟.L (projTorus n (latAdd c d)) q₂) =
      latDistNat (exa_disp 𝒟.L q₁ d q₂) (0, 0) := by
  rw [← exa_pt_proj, ← exa_pt_proj, exa_zeta0_disp 𝒟.L c d q₁ q₂]
  obtain ⟨h1, h2⟩ := exa_disp_half (n := n) hd q₁ q₂
  set D := exa_disp 𝒟.L q₁ d q₂
  set z := exa_zeta0 𝒟.L c q₁
  have e1 := zmodDist_eq_of_near (m := n * 𝒟.L) 0 z.1 (z.1 + D.1) (by omega)
  have e2 := zmodDist_eq_of_near (m := n * 𝒟.L) 0 z.2 (z.2 + D.2) (by omega)
  rw [zero_add, zero_add] at e1 e2
  refine (congrArg₂ (· + ·) e1 e2).trans ?_
  unfold latDistNat
  simp only
  omega

omit h𝒟 hn in
lemma exa_dist_proj {c d : LatticeSite} (hd : 4 * latDistNat d (0, 0) + 8 ≤ n) :
    torusSiteDist n (projTorus n c) (projTorus n (latAdd c d)) = latDistNat d (0, 0) := by
  have h5 : latDistNat d (0, 0) = d.1.natAbs + d.2.natAbs := by unfold latDistNat; simp
  have e1 := zmodDist_eq_of_near (m := n) 0 c.1 (c.1 + d.1) (by omega)
  have e2 := zmodDist_eq_of_near (m := n) 0 c.2 (c.2 + d.2) (by omega)
  rw [zero_add, zero_add] at e1 e2
  refine (congrArg₂ (· + ·) e1 e2).trans ?_
  unfold latDistNat
  simp only
  omega

end Kernels

end PCMMassGap
