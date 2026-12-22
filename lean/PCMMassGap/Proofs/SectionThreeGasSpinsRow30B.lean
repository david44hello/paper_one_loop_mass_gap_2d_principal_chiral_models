-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsCov30B
public import PCMMassGap.Proofs.SectionThreeReserveIdent30B
public import PCMMassGap.Proofs.SectionThreeReserveMean30B
public import PCMMassGap.Proofs.SectionThreeReserveExp30B
public import PCMMassGap.Proofs.SectionThreeExtractChart30B
import Mathlib

/-!
# Section 3, the gas of one step: affine rows as short range combinations of spins

`ShortRow`: a row is `∑ c_k ⟨T, ρ(V_{s_k}) ρ(V_{Y₀})*⟩` with bounded coefficients, almost zero sum, and all sites
`s_k` close to `Y₀`. The fine and the observation rows at angle zero have this form.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. The block map does not increase distances -/

section Block

variable {m L : ℕ} [NeZero m] [NeZero L]

lemma spin_div_step (a : ZMod (m * L)) :
    (((a + 1).val / L : ℕ) : ZMod m) = (((a.val + 1) / L : ℕ) : ZMod m) := by
  by_cases h : a.val + 1 < m * L
  · have h1 : a + 1 = ((a.val + 1 : ℕ) : ZMod (m * L)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h1, ZMod.val_natCast_of_lt h]
  · have h1 : a.val + 1 = m * L := le_antisymm (ZMod.val_lt a) (not_lt.mp h)
    have h2 : a + 1 = 0 := by
      have h3 : ((a.val + 1 : ℕ) : ZMod (m * L)) = 0 := by rw [h1, ZMod.natCast_self]
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h3
    rw [h2, h1, ZMod.val_zero, Nat.zero_div, Nat.mul_div_cancel _ (NeZero.pos L), ZMod.natCast_self, Nat.cast_zero]

lemma spin_block_coord (a : ZMod (m * L)) :
    (((a + 1).val / L : ℕ) : ZMod m) = ((a.val / L : ℕ) : ZMod m) ∨
      (((a + 1).val / L : ℕ) : ZMod m) = ((a.val / L : ℕ) : ZMod m) + 1 := by
  rw [spin_div_step, Nat.succ_div]
  split_ifs
  · right; push_cast; rfl
  · left; rw [add_zero]

lemma spin_block_step (x : TorusSite (m * L)) (d : Bool) :
    blockOfFine m L (x + bondStep (m * L) d) = blockOfFine m L x ∨
      blockOfFine m L (x + bondStep (m * L) d) = blockOfFine m L x + bondStep m d := by
  cases d
  · rcases spin_block_coord (m := m) (L := L) x.1 with h | h
    · left; exact Prod.ext h (by simp [blockOfFine, bondStep, stepX])
    · right; exact Prod.ext h (by simp [blockOfFine, bondStep, stepX])
  · rcases spin_block_coord (m := m) (L := L) x.2 with h | h
    · left; exact Prod.ext (by simp [blockOfFine, bondStep, stepY]) h
    · right; exact Prod.ext (by simp [blockOfFine, bondStep, stepY]) h

lemma spin_dist_step (n : ℕ) [NeZero n] (Y : TorusSite n) (d : Bool) :
    torusSiteDist n Y (Y + bondStep n d) ≤ 1 := by
  have h := torusL1Dist_step n Y d
  rw [torusL1Dist_eq_cast] at h
  exact_mod_cast h

lemma spin_block_dist : ∀ (k : ℕ) (a b : TorusSite (m * L)), torusSiteDist (m * L) a b ≤ k →
    torusSiteDist m (blockOfFine m L a) (blockOfFine m L b) ≤ k := by
  intro k
  induction k with
  | zero =>
      intro a b h
      have h1 : torusSiteDist (m * L) a b = 0 := Nat.le_zero.mp h
      unfold torusSiteDist at h1
      have h2 : a = b := Prod.ext (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_right h1))
        (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_left h1))
      rw [h2, torusSiteDist_self]
  | succ k ih =>
      intro a b h
      by_cases h0 : 0 < torusSiteDist (m * L) a b
      · obtain ⟨a', d, h1, h2⟩ := torus_step h0
        have h3 := ih a' b (by omega)
        have h4 : torusSiteDist m (blockOfFine m L a) (blockOfFine m L a') ≤ 1 := by
          rcases h2 with h2 | h2
          · rcases spin_block_step a d with h5 | h5
            · rw [h2, h5, torusSiteDist_self]; exact Nat.zero_le _
            · rw [h2, h5]; exact spin_dist_step m _ d
          · rcases spin_block_step a' d with h5 | h5
            · rw [h2, h5, torusSiteDist_self]; exact Nat.zero_le _
            · rw [h2, h5, torusSiteDist_symm]; exact spin_dist_step m _ d
        have h5 := torusSiteDist_triangle m (blockOfFine m L a) (blockOfFine m L a') (blockOfFine m L b)
        omega
      · exact (ih a b (by omega)).trans (Nat.le_succ k)

lemma spin_coord_shift (a : ZMod (m * L)) (d : ℕ) :
    zmodDist m ((a.val / L : ℕ) : ZMod m) (((a + (d : ZMod (m * L))).val / L : ℕ) : ZMod m) ≤ d / L + 1 := by
  have hL : 0 < L := NeZero.pos L
  have h1 : a + (d : ZMod (m * L)) = ((a.val + d : ℕ) : ZMod (m * L)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : (((a + (d : ZMod (m * L))).val / L : ℕ) : ZMod m) = (((a.val + d) / L : ℕ) : ZMod m) := by
    rw [h1, ZMod.val_natCast, Nat.mod_mul_left_div_self, ZMod.natCast_mod]
  have h3 : a.val / L ≤ (a.val + d) / L := Nat.div_le_div_right (Nat.le_add_right _ _)
  have h4 : (a.val + d) / L ≤ a.val / L + d / L + 1 := by
    have h5 := Nat.div_add_mod a.val L
    have h6 := Nat.div_add_mod d L
    have h7 := Nat.mod_lt a.val hL
    have h8 := Nat.mod_lt d hL
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hL).mpr ?_)
    nlinarith
  rw [h2]
  unfold zmodDist
  refine (min_le_right _ _).trans ?_
  rw [← Nat.cast_sub h3]
  exact (natCast_val_le _ _).trans (by omega)

lemma spin_coord_div (a b : ZMod (m * L)) :
    zmodDist m ((a.val / L : ℕ) : ZMod m) ((b.val / L : ℕ) : ZMod m) ≤ zmodDist (m * L) a b / L + 1 := by
  have h : zmodDist (m * L) a b = (b - a).val ∨ zmodDist (m * L) a b = (a - b).val := by
    unfold zmodDist
    rcases min_choice (a - b).val (b - a).val with h | h
    · right; exact h
    · left; exact h
  rcases h with h | h
  · have h1 := spin_coord_shift (m := m) (L := L) a (b - a).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h1
    rw [h]; exact h1
  · have h1 := spin_coord_shift (m := m) (L := L) b (a - b).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h1
    have h2 : ∀ u v : ZMod m, zmodDist m u v = zmodDist m v u := fun u v => min_comm _ _
    rw [h, h2]; exact h1

/-- The block map divides distances by `L`, up to two steps. -/
lemma spin_block_dist_div (a b : TorusSite (m * L)) :
    torusSiteDist m (blockOfFine m L a) (blockOfFine m L b) ≤ torusSiteDist (m * L) a b / L + 2 := by
  have h1 := spin_coord_div (m := m) (L := L) a.1 b.1
  have h2 := spin_coord_div (m := m) (L := L) a.2 b.2
  have h3 := Nat.add_div_le_add_div (zmodDist (m * L) a.1 b.1) (zmodDist (m * L) a.2 b.2) L
  unfold torusSiteDist blockOfFine
  simp only
  omega

end Block

/-! ### 2. Short range rows -/

section Rows

variable {M : PCMGroupRep}

/-- A row that is a short range combination of the ratios `ρ(V_s) ρ(V_{Y₀})*`: the coefficients have `ℓ¹` norm at
most `C`, their sum is at most `ε`, and all sites lie within `k₀` of `Y₀`. -/
def ShortRow (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (m : ℕ)
    (w : TorusConfig M m → Fin M.dim → ℝ) (C ε : ℝ) (k₀ : ℕ) (Y₀ : TorusSite m) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (s : ι → TorusSite m),
    (∀ V a, w V a = ∑ k, c k * frobInner (T a) (M.ρ (V (s k)) * (M.ρ (V Y₀))ᴴ)) ∧
    ∑ k, |c k| ≤ C ∧ |∑ k, c k| ≤ ε ∧ ∀ k, c k ≠ 0 → torusSiteDist m (s k) Y₀ ≤ k₀

lemma spin_lin {ι : Type*} [Fintype ι] {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℂ) (c : ι → ℝ)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner B ((∑ k, (c k : ℂ) • A k) * D) = ∑ k, c k * frobInner B (A k * D) := by
  rw [Finset.sum_mul]
  change Extract.pairL B _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change frobInner B (((c k : ℝ) : ℂ) • A k * D) = _
  rw [Matrix.smul_mul]
  exact Extract.frobInner_smul_right' _ _ _

namespace StepModel

variable {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- The rows of `X_h` annihilate constants. -/
lemma X_ker_tsum (h : ℕ) (i : Fin 4) (u : LatticeSite) : ∑' v, 𝒮.fam.X_ker h (i, u) v = 0 := by
  by_cases hi : (i : ℕ) < 2
  · obtain ⟨j, rfl⟩ := exists_direct hi
    simp_rw [𝒮.fam.X_direct]
    rw [tsum_mul_left, Summable.tsum_sub (summable_of_ne_finset_zero (s := {(u.1 + (unitAxisStep j).1,
        u.2 + (unitAxisStep j).2)}) fun v hv => by simp at hv ⊢; exact hv)
      (summable_of_ne_finset_zero (s := {u}) fun v hv => by simp at hv ⊢; exact hv),
      tsum_ite_eq, tsum_ite_eq, sub_self, mul_zero]
  · obtain ⟨j, rfl⟩ := exists_aux hi
    have hs : ∀ (k : Fin 2) (a : LatticeSite), Summable fun v : LatticeSite => 𝒮.fam.ell h j k (v - a) := fun k a => by
      have h1 : AbsLe (fun v : LatticeSite => 𝒮.fam.ell h j k (v.1 - a.1, v.2 - a.2)) 𝒮.fam.C_M :=
        AbsLe.of_exp 𝒮.fam.hm_op.le (fun v => latDist_nonneg' a v) (ell_weight 𝒮.fam h j k a)
      exact h1.summable
    have ht : ∀ (k : Fin 2) (a : LatticeSite), ∑' v : LatticeSite, 𝒮.fam.ell h j k (v - a) =
        ∑' v : LatticeSite, 𝒮.fam.ell h j k v := fun k a => (Equiv.subRight a).tsum_eq (𝒮.fam.ell h j k)
    have hform : ∀ v : LatticeSite, 𝒮.fam.X_ker h (⟨j.1 + 2, Nat.add_lt_add_right j.2 2⟩, u) v =
        ∑ k : Fin 2, (𝒮.fam.ell h j k (v - (u + unitAxisStep k)) - 𝒮.fam.ell h j k (v - u)) := fun v => by
      rw [𝒮.fam.X_aux]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      ext <;> simp <;> ring
    rw [tsum_congr hform, Summable.tsum_finsetSum fun k _ => (hs k _).sub (hs k _)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Summable.tsum_sub (hs k _) (hs k _), ht, ht, sub_self]

lemma fold_X_sum (n h : ℕ) [NeZero n] (i : Fin 4) (u : LatticeSite) :
    ∑ y : TorusSite n, foldT n (𝒮.fam.X_ker h (i, u)) y = 0 := by
  have h1 : AbsLe (𝒮.fam.X_ker h (i, u)) (2 * (Real.exp 𝒮.fam.m_op + 1) * (𝒮.fam.C_M + 1)) :=
    AbsLe.of_exp 𝒮.fam.hm_op.le (fun v => latDist_nonneg' u v) (X_ker_row 𝒮.fam h i u)
  rw [← tsum_eq_sum_foldT h1.summable, 𝒮.X_ker_tsum]

variable {r : ℝ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r)

include hcut in
lemma kerX_sum_le (hr : 0 ≤ r) (e : Fin 4 × TorusSite (m * L)) :
    |∑ y, 𝒮.kerX m e y| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op r L := by
  have h1 : ∑ y, 𝒮.full.kerX m e y = 0 := by
    rw [Finset.sum_congr rfl fun y _ => 𝒮.kerX_full_eq m e y]
    exact 𝒮.fold_X_sum (m * L) 𝒮.h e.1 (liftSite e.2)
  have h2 : ∑ y, 𝒮.kerX m e y = ∑ y, (𝒮.kerX m e y - 𝒮.full.kerX m e y) := by
    rw [Finset.sum_sub_distrib, h1, sub_zero]
  rw [h2]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (𝒮.kerX_tail m hcut hr e)

include hcut in
lemma kerX'_sum_le (e : Fin 4 × TorusSite m) :
    |∑ y, 𝒮.kerX' m e y| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op r L := by
  have h1 : ∑ y, 𝒮.full.kerX' m e y = 0 := by
    have h3 : ∀ y, 𝒮.full.kerX' m e y = foldT m (𝒮.fam.X_ker (𝒮.h + 1) (e.1, liftSite e.2)) y := fun y => by
      simp [kerX', full, foldT]
    rw [Finset.sum_congr rfl fun y _ => h3 y]
    exact 𝒮.fold_X_sum m (𝒮.h + 1) e.1 (liftSite e.2)
  have h2 : ∑ y, 𝒮.kerX' m e y = ∑ y, (𝒮.kerX' m e y - 𝒮.full.kerX' m e y) := by
    rw [Finset.sum_sub_distrib, h1, sub_zero]
  rw [h2]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (𝒮.kerX'_tail m hcut e)

/-- Two stages of kernels: bounds of the products. -/
lemma two_stage {κ : Type*} [Fintype κ] {A : κ → ℝ} {a τ : ℝ} (hA : ∑ E, |A E| ≤ a)
    (B : κ → TorusSite m → ℝ) {b : ℝ} (hB : ∀ E, ∑ Y, |B E Y| ≤ b) (hB' : ∀ E, |∑ Y, B E Y| ≤ τ)
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) :
    ∑ p : κ × TorusSite m, |rowWeight * (A p.1 * B p.1 p.2)| ≤ a * b ∧
      |∑ p : κ × TorusSite m, rowWeight * (A p.1 * B p.1 p.2)| ≤ a * τ := by
  have hw0 := rowWeight_pos.le
  have hw1 := rowWeight_le_one
  have ha : 0 ≤ a := (Finset.sum_nonneg fun E _ => abs_nonneg _).trans hA
  constructor
  · rw [Fintype.sum_prod_type]
    calc ∑ E, ∑ Y, |rowWeight * (A E * B E Y)| ≤ ∑ E, |A E| * b := by
          refine Finset.sum_le_sum fun E _ => ?_
          calc ∑ Y, |rowWeight * (A E * B E Y)| = rowWeight * (|A E| * ∑ Y, |B E Y|) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun Y _ => by rw [abs_mul, abs_mul, abs_of_nonneg hw0]
            _ ≤ 1 * (|A E| * b) := mul_le_mul hw1 (mul_le_mul_of_nonneg_left (hB E) (abs_nonneg _))
                (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun Y _ => abs_nonneg _)) zero_le_one
            _ = _ := one_mul _
      _ = (∑ E, |A E|) * b := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hb
  · rw [Fintype.sum_prod_type]
    calc |∑ E, ∑ Y, rowWeight * (A E * B E Y)| ≤ ∑ E, |A E| * τ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E _ => ?_)
          rw [← Finset.mul_sum, ← Finset.mul_sum, abs_mul, abs_mul, abs_of_nonneg hw0]
          calc rowWeight * (|A E| * |∑ Y, B E Y|) ≤ 1 * (|A E| * τ) :=
                mul_le_mul hw1 (mul_le_mul_of_nonneg_left (hB' E) (abs_nonneg _)) (by positivity) zero_le_one
            _ = _ := one_mul _
      _ = (∑ E, |A E|) * τ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hτ

end StepModel

end Rows

end PCMMassGap
