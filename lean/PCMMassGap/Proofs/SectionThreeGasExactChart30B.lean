-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactId30B
public import PCMMassGap.Proofs.SectionThreeReserveKernel30B
import Mathlib

/-!
# Section 3, the gas of one step: charts of small regions

A small region of the coarse torus of side `m` is the image of a finite set `W` of `ℤ²` under a translation
followed by a turn. Two such charts, on tori of sides `m` and `m'`, give a local similarity (`exa_chartSim`). In the
coordinates of the rows it is a translation by whole blocks, so all kernels are carried along.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Turns -/

lemma exa_blk_mul {L : ℕ} (s g : Fin 8) (p : Fin L × Fin L) : vac_blk s (vac_blk g p) = vac_blk (vac_mul s g) p := by
  rcases p with ⟨a, b⟩
  fin_cases s <;> fin_cases g <;> simp [vac_blk, vac_blkFun, vac_mul]

lemma exa_blk_zero {L : ℕ} (p : Fin L × Fin L) : vac_blk 0 p = p := rfl

lemma exa_inv_mul_rev (s g : Fin 8) : vac_inv (vac_mul s g) = vac_mul (vac_inv g) (vac_inv s) := by
  revert s g; decide

/-- Fine point of `ℤ²` with offset `q` in the block over `c`. -/
def exa_zeta0 (L : ℕ) (c : LatticeSite) (q : Fin L × Fin L) : LatticeSite :=
  latAdd (latScale (L : ℤ) c) ((q.1.val : ℤ), (q.2.val : ℤ))

lemma exa_pt_proj {n L : ℕ} [NeZero n] [NeZero L] (c : LatticeSite) (q : Fin L × Fin L) :
    projTorus (n * L) (exa_zeta0 L c q) = vac_pt n L (projTorus n c) q := by
  have h0 : ((n : ZMod (n * L)) * (L : ZMod (n * L))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have key : ∀ (a : ℤ) (r : Fin L), (((L : ℤ) * a + (r.val : ℤ) : ℤ) : ZMod (n * L)) =
      ((((a : ZMod n)).val * L + r.val : ℕ) : ZMod (n * L)) := by
    intro a r
    have h1 : (((a : ZMod n)).val : ℤ) = a % (n : ℤ) := ZMod.val_intCast a
    have h2 := Int.emod_add_mul_ediv a n
    have h3 : (a : ZMod (n * L)) = ((((a : ZMod n)).val : ℕ) : ZMod (n * L)) + n * ((a / (n : ℤ) : ℤ) : ZMod (n * L)) := by
      have h4 : ((a % (n : ℤ) + n * (a / n) : ℤ) : ZMod (n * L)) = (a : ZMod (n * L)) := by rw [h2]
      rw [← h4, ← h1]
      push_cast
      rfl
    push_cast
    rw [h3]
    linear_combination ((a / (n : ℤ) : ℤ) : ZMod (n * L)) * h0
  exact Prod.ext (key c.1 q.1) (key c.2 q.2)

/-! ### 2. Folded kernels at small displacements -/

/-- Displacement between two fine points, the second one in the block at distance `d`. -/
def exa_disp (L : ℕ) (q₁ : Fin L × Fin L) (d : LatticeSite) (q₂ : Fin L × Fin L) : LatticeSite :=
  ((L : ℤ) * d.1 + q₂.1.val - q₁.1.val, (L : ℤ) * d.2 + q₂.2.val - q₁.2.val)

lemma exa_zeta0_disp (L : ℕ) (c d : LatticeSite) (q₁ q₂ : Fin L × Fin L) :
    exa_zeta0 L (latAdd c d) q₂ = latAdd (exa_zeta0 L c q₁) (exa_disp L q₁ d q₂) := by
  refine Prod.ext ?_ ?_ <;> simp only [exa_zeta0, latAdd, latScale, exa_disp] <;> ring

/-- Coordinates of a site are at most `n / 2` in size. -/
def exa_half (n : ℕ) (d : LatticeSite) : Prop := 2 * d.1.natAbs ≤ n ∧ 2 * d.2.natAbs ≤ n

lemma exa_disp_half {n L : ℕ} {d : LatticeSite} (h : 4 * latDistNat d (0, 0) + 8 ≤ n)
    (q₁ q₂ : Fin L × Fin L) : exa_half (n * L) (exa_disp L q₁ d q₂) := by
  have key : ∀ (a : ℤ) (r r' : Fin L), 4 * a.natAbs + 8 ≤ n → 2 * ((L : ℤ) * a + r'.val - r.val).natAbs ≤ n * L := by
    intro a r r' ha
    have h1 := r.isLt
    have h2 := r'.isLt
    have h3 : ((L : ℤ) * a + r'.val - r.val).natAbs ≤ L * a.natAbs + L := by
      have h4 : ((L : ℤ) * a).natAbs = L * a.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      omega
    calc 2 * ((L : ℤ) * a + r'.val - r.val).natAbs ≤ 2 * (L * a.natAbs + L) := Nat.mul_le_mul_left _ h3
      _ = (2 * a.natAbs + 2) * L := by ring
      _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
  have h5 : latDistNat d (0, 0) = d.1.natAbs + d.2.natAbs := by unfold latDistNat; simp
  exact ⟨key _ _ _ (by omega), key _ _ _ (by omega)⟩

/-- The sum over the images of a translation invariant kernel of short range has one term, if the displacement is
small. -/
lemma exa_fold_one {n : ℕ} [NeZero n] (J : LatticeSite → LatticeSite → ℝ)
    (hJ : ∀ c x y, J (latAdd x c) (latAdd y c) = J x y) {ρ : ℕ} (hρ : 2 * ρ < n)
    (hr : ∀ a b, J a b ≠ 0 → latDistNat a b ≤ ρ) (a d : LatticeSite) (hd : exa_half n d) :
    ∑' k : LatticeSite, J (liftSite (projTorus n a)) (latAdd (liftSite (projTorus n (latAdd a d))) (latScale (n : ℤ) k)) =
      J (0, 0) d := by
  rw [vac_fold_lift J hJ a (latAdd a d), tsum_eq_single ((0 : ℤ), (0 : ℤ))]
  · have h1 := hJ a (0, 0) d
    rw [← h1]
    congr 1 <;> refine Prod.ext ?_ ?_ <;> simp [latAdd, latScale, add_comm]
  · intro k hk
    by_contra hne
    have h1 := hr _ _ hne
    unfold latDistNat latAdd latScale at h1
    simp only at h1
    obtain ⟨h2, h3⟩ := hd
    have key : ∀ x y : ℤ, 2 * y.natAbs ≤ n → (x - (x + y + (n : ℤ) * 0)).natAbs = y.natAbs := by
      intro x y _; omega
    have key2 : ∀ (x y l : ℤ), 2 * y.natAbs ≤ n → l ≠ 0 → n ≤ 2 * (x - (x + y + (n : ℤ) * l)).natAbs := by
      intro x y l hy hl
      have h4 : (n : ℤ) ≤ |(n : ℤ) * l| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
        have : (1 : ℤ) ≤ |l| := Int.one_le_abs hl
        nlinarith [Int.natCast_nonneg n]
      rw [Int.abs_eq_natAbs] at h4
      omega
    have hk' : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (Prod.ext h.1 h.2)
    rcases hk' with h | h
    · have := key2 a.1 d.1 k.1 h2 h; omega
    · have := key2 a.2 d.2 k.2 h3 h; omega

section Kernels

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (h𝒟 : exa_Scales 𝒟) {n : ℕ} [NeZero n] (hn : 64 * 𝒟.R ≤ n)
include h𝒟 hn

omit h𝒟 hn in
lemma exa_X_shift (h : ℕ) (i : Fin 4) (c x y : LatticeSite) :
    𝒟.fam.X_ker h (i, latAdd x c) (latAdd y c) = 𝒟.fam.X_ker h (i, x) y := X_ker_shift 𝒟.fam h i x y c

/-- The edge operator at a small displacement, for any cut. -/
lemma exa_kerX_val {cut : ℝ → Prop} {ρ : ℕ} (hρ : 2 * ρ < n * 𝒟.L) (hcut : ∀ k : ℕ, cut k → k ≤ ρ) (i : Fin 4)
    (c d : LatticeSite) (hd : 4 * latDistNat d (0, 0) + 8 ≤ n) (q₁ q₂ : Fin 𝒟.L × Fin 𝒟.L) :
    (𝒟.cutModel cut).kerX n (i, vac_pt n 𝒟.L (projTorus n c) q₁) (vac_pt n 𝒟.L (projTorus n (latAdd c d)) q₂) =
      if cut (latDistNat (0, 0) (exa_disp 𝒟.L q₁ d q₂)) then
        𝒟.fam.X_ker 𝒟.h (i, (0, 0)) (exa_disp 𝒟.L q₁ d q₂) else 0 := by
  rw [← exa_pt_proj, ← exa_pt_proj, exa_zeta0_disp 𝒟.L c d q₁ q₂]
  refine (exa_fold_one (n := n * 𝒟.L) (fun a b => if cut (latDist a b) then 𝒟.fam.X_ker 𝒟.h (i, a) b else 0)
    (fun e x y => ?_) hρ (fun a b hab => ?_) _ _ (exa_disp_half hd q₁ q₂)).trans ?_
  · rw [latDist_shift_sfs, exa_X_shift]
  · by_contra hlt
    refine hab (ite_eq_right fun h => hlt ?_)
    rw [exa_latDist_nat] at h
    exact hcut _ h
  · simp only [exa_latDist_nat]

omit hn in
lemma exa_kerX'_val {cut : ℝ → Prop} {ρ : ℕ} (hρ : 2 * ρ < n) (hcut : ∀ k : ℕ, cut (𝒟.L * k) → k ≤ ρ) (i : Fin 4)
    (c d : LatticeSite) (hd : 4 * latDistNat d (0, 0) + 8 ≤ n) :
    (𝒟.cutModel cut).kerX' n (i, projTorus n c) (projTorus n (latAdd c d)) =
      if cut (𝒟.L * latDistNat (0, 0) d) then 𝒟.fam.X_ker (𝒟.h + 1) (i, (0, 0)) d else 0 := by
  have hd' : exa_half n d := by
    have h5 : latDistNat d (0, 0) = d.1.natAbs + d.2.natAbs := by unfold latDistNat; simp
    exact ⟨by omega, by omega⟩
  refine (exa_fold_one (n := n) (fun a b => if cut (𝒟.L * latDist a b) then 𝒟.fam.X_ker (𝒟.h + 1) (i, a) b else 0)
    (fun e x y => ?_) hρ (fun a b hab => ?_) _ _ hd').trans ?_
  · rw [latDist_shift_sfs, exa_X_shift]
  · by_contra hlt
    refine hab (ite_eq_right fun h => hlt ?_)
    rw [exa_latDist_nat] at h
    exact hcut _ h
  · simp only [exa_latDist_nat]

omit hn in
lemma exa_kerMc_val {ρ : ℕ} (hρ : 2 * ρ < n) (hcut : ∀ k : ℕ, 𝒟.model.cut (𝒟.L * k) → k ≤ ρ) (j : Fin 4)
    (c d : LatticeSite) (hd : 4 * latDistNat d (0, 0) + 8 ≤ n) :
    𝒟.model.kerMc n (projTorus n c) (j, projTorus n (latAdd c d)) =
      if 𝒟.model.cut (𝒟.L * latDistNat (0, 0) d) then 𝒟.fam.M_coarse 𝒟.h (0, 0) (j, d) else 0 := by
  have hd' : exa_half n d := by
    have h5 : latDistNat d (0, 0) = d.1.natAbs + d.2.natAbs := by unfold latDistNat; simp
    exact ⟨by omega, by omega⟩
  refine (exa_fold_one (n := n) (fun a b => if 𝒟.model.cut (𝒟.L * latDist a b) then
    𝒟.fam.M_coarse 𝒟.h a (j, b) else 0) (fun e x y => ?_) hρ (fun a b hab => ?_) _ _ hd').trans ?_
  · rw [latDist_shift_sfs, 𝒟.fam.completion_4_8_V, 𝒟.fam.completion_4_8_V]
    refine if_congr Iff.rfl ?_ rfl
    have h1 := exa_X_shift (𝒟 := 𝒟) (𝒟.h + 1) j e y x
    exact h1
  · by_contra hlt
    refine hab (ite_eq_right fun h => hlt ?_)
    rw [exa_latDist_nat] at h
    exact hcut _ h
  · simp only [exa_latDist_nat]

end Kernels

end PCMMassGap
