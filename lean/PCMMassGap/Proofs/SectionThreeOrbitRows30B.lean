-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitPlane30B
public import PCMMassGap.Proofs.SectionFourFreshNorm30B
import Mathlib

/-!
# Section 3, the canonical orbit: rows of the kernels in the pair norm

For consecutive depths `h`, `h + 1` and a parameter `A` with `A² L ^ (-h) ≤ 1` the rows of the pairs
`(X_h, X_{h+1})`, `(M_h, M_{h+1})` and `(C_h, C_{h+1})` are summable in the norm `pairNorm A` with an
exponential weight in coarse units. The constants do not depend on `h` and `A`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

lemma pairNorm_le_abs {A : ℝ} (a b : ℝ) : pairNorm A (a, b) ≤ |a| + |b| + A * |b - a| := by
  unfold pairNorm
  rw [abs_sub_comm b a]
  have : ‖((a, b) : RPair)‖ ≤ |a| + |b| := by
    rw [Prod.norm_def]
    exact max_le (by simpa using abs_nonneg b) (by simpa using abs_nonneg a)
  simpa using this

/-- A weighted sum of pairs, from the sums of the components and of their difference. -/
lemma sum_pairNorm_le {κ : Type} {a b w : κ → ℝ} {A B D ρ : ℝ} (hA : 0 ≤ A) (hAρ : A * ρ ≤ 1)
    (hD : 0 ≤ D) (S : Finset κ) (ha : ∑ k ∈ S, |a k| * w k ≤ B) (hb : ∑ k ∈ S, |b k| * w k ≤ B)
    (hab : ∑ k ∈ S, |b k - a k| * w k ≤ D * ρ) (hw : ∀ k, 0 ≤ w k) :
    ∑ k ∈ S, pairNorm A (a k, b k) * w k ≤ 2 * B + D := by
  calc ∑ k ∈ S, pairNorm A (a k, b k) * w k
      ≤ ∑ k ∈ S, (|a k| * w k + |b k| * w k + A * (|b k - a k| * w k)) :=
        Finset.sum_le_sum fun k _ => by
          have := mul_le_mul_of_nonneg_right (pairNorm_le_abs (A := A) (a k) (b k)) (hw k)
          linarith
    _ = ∑ k ∈ S, |a k| * w k + ∑ k ∈ S, |b k| * w k + A * ∑ k ∈ S, |b k - a k| * w k := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ B + B + A * (D * ρ) := add_le_add (add_le_add ha hb) (mul_le_mul_of_nonneg_left hab hA)
    _ ≤ 2 * B + D := by nlinarith

section Rows

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

/-- Constant for the rows of `X_h`. -/
noncomputable def rowConst (m C : ℝ) : ℝ := 4 * (1 + C) * Real.exp m

lemma unitAxisStep_norm (k : Fin 2) : |(unitAxisStep k).1| + |(unitAxisStep k).2| = 1 := by
  fin_cases k <;> simp [unitAxisStep]

/-- A difference of two translates of a kernel with exponential moments. -/
lemma sum_diff_kernel_le {m C : ℝ} (hm : 0 ≤ m) {f : LatticeSite → ℝ}
    (hf : ∀ S : Finset LatticeSite, ∑ a ∈ S, |f a| * Real.exp (m * ((|a.1| + |a.2| : ℤ) : ℝ)) ≤ C)
    (k : Fin 2) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, |f (y.1 - x.1 - (unitAxisStep k).1, y.2 - x.2 - (unitAxisStep k).2) -
      f (y.1 - x.1, y.2 - x.2)| * Real.exp (m * latDist x y) ≤ 2 * C * Real.exp m := by
  have hC : 0 ≤ C := by simpa using hf ∅
  have key : ∀ u : LatticeSite, |u.1| + |u.2| ≤ 1 →
      ∑ y ∈ S, |f (y.1 - x.1 - u.1, y.2 - x.2 - u.2)| * Real.exp (m * latDist x y) ≤
        C * Real.exp m := fun u hu => by
    let j : LatticeSite → LatticeSite := fun y => (y.1 - x.1 - u.1, y.2 - x.2 - u.2)
    have hj : Set.InjOn j S := fun a _ b _ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [j] at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    calc _ ≤ ∑ y ∈ S, (|f (j y)| * Real.exp (m * ((|(j y).1| + |(j y).2| : ℤ) : ℝ))) * Real.exp m :=
          Finset.sum_le_sum fun y _ => by
            rw [mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
            have h1 : latDist x y ≤ ((|(j y).1| + |(j y).2| : ℤ) : ℝ) + 1 := by
              unfold latDist
              have h2 : |x.1 - y.1| ≤ |(j y).1| + |u.1| := by
                have := abs_add_le (j y).1 u.1
                have e : (j y).1 + u.1 = -(x.1 - y.1) := by simp only [j]; ring
                rw [e, abs_neg] at this; exact this
              have h3 : |x.2 - y.2| ≤ |(j y).2| + |u.2| := by
                have := abs_add_le (j y).2 u.2
                have e : (j y).2 + u.2 = -(x.2 - y.2) := by simp only [j]; ring
                rw [e, abs_neg] at this; exact this
              exact_mod_cast (by omega : |x.1 - y.1| + |x.2 - y.2| ≤ |(j y).1| + |(j y).2| + 1)
            nlinarith
      _ = (∑ a ∈ S.image j, |f a| * Real.exp (m * ((|a.1| + |a.2| : ℤ) : ℝ))) * Real.exp m := by
          rw [← Finset.sum_mul, Finset.sum_image hj]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf _) (Real.exp_pos _).le
  have h1 := key (unitAxisStep k) (unitAxisStep_norm k).le
  have h2 := key (0, 0) (by simp)
  simp only [sub_zero] at h2
  calc _ ≤ ∑ y ∈ S, (|f (y.1 - x.1 - (unitAxisStep k).1, y.2 - x.2 - (unitAxisStep k).2)| *
          Real.exp (m * latDist x y) + |f (y.1 - x.1, y.2 - x.2)| * Real.exp (m * latDist x y)) :=
        Finset.sum_le_sum fun y _ => by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith

/-- Rows of `X_h` with exponential weight. -/
lemma X_row_le (h : ℕ) (e : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, |fam.X_ker h (e, x) y| * Real.exp (fam.m_op * latDist x y) ≤
      rowConst fam.m_op fam.C_M := by
  have hm := fam.hm_op
  have hCM := fam.hC_M
  have hexp : 1 ≤ Real.exp fam.m_op := Real.one_le_exp hm.le
  by_cases he : (e : ℕ) < 2
  · -- the direct rows
    have h1 := fun u v => fam.X_direct h ⟨e, he⟩ u v
    have e0 : (⟨((⟨e, he⟩ : Fin 2) : ℕ), Nat.lt_add_right 2 (⟨e, he⟩ : Fin 2).2⟩ : Fin 4) = e := rfl
    simp only [e0] at h1
    set x' : LatticeSite := (x.1 + (unitAxisStep ⟨e, he⟩).1, x.2 + (unitAxisStep ⟨e, he⟩).2)
    have hsq : 0 ≤ Real.sqrt fam.c0 ∧ Real.sqrt fam.c0 ≤ 1 :=
      ⟨Real.sqrt_nonneg _, by
        have := Real.sqrt_le_sqrt fam.hc0_le_one
        rwa [Real.sqrt_one] at this⟩
    have hx' : latDist x x' = 1 := by
      have := unitAxisStep_norm ⟨e, he⟩
      unfold latDist
      simp only [x', sub_add_cancel_left, abs_neg]
      exact_mod_cast this
    calc _ ≤ ∑ y ∈ S, ((if y = x' then Real.exp fam.m_op else 0) + (if y = x then 1 else 0)) :=
          Finset.sum_le_sum fun y _ => by
            rw [h1, abs_mul, abs_of_nonneg hsq.1]
            have h2 : |(if y = x' then (1 : ℝ) else 0) - (if y = x then (1 : ℝ) else 0)| ≤
                (if y = x' then 1 else 0) + (if y = x then 1 else 0) := by
              split_ifs <;> norm_num
            calc _ ≤ 1 * ((if y = x' then (1 : ℝ) else 0) + (if y = x then 1 else 0)) *
                  Real.exp (fam.m_op * latDist x y) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hsq.2 h2 (abs_nonneg _) zero_le_one)
                    (Real.exp_pos _).le
              _ ≤ _ := by
                  rw [one_mul, add_mul]
                  refine add_le_add ?_ ?_
                  · split_ifs with hy
                    · rw [hy, hx']; simp
                    · simp
                  · split_ifs with hy
                    · rw [hy, latDist_self_oc]; simp
                    · simp
      _ ≤ Real.exp fam.m_op + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          refine add_le_add ?_ ?_ <;> split_ifs <;> first | exact le_rfl | positivity
      _ ≤ _ := by unfold rowConst; nlinarith
  · -- the auxiliary rows
    have he2 : (e : ℕ) - 2 < 2 := by omega
    have h1 := fun u v => fam.X_aux h ⟨(e : ℕ) - 2, he2⟩ u v
    have e0 : (⟨((⟨(e : ℕ) - 2, he2⟩ : Fin 2) : ℕ) + 2,
        Nat.add_lt_add_right (⟨(e : ℕ) - 2, he2⟩ : Fin 2).2 2⟩ : Fin 4) = e :=
      Fin.ext (by simp only; omega)
    simp only [e0] at h1
    calc _ ≤ ∑ y ∈ S, ∑ k : Fin 2, |fam.ell h ⟨(e : ℕ) - 2, he2⟩ k
            (y.1 - x.1 - (unitAxisStep k).1, y.2 - x.2 - (unitAxisStep k).2) -
            fam.ell h ⟨(e : ℕ) - 2, he2⟩ k (y.1 - x.1, y.2 - x.2)| * Real.exp (fam.m_op * latDist x y) :=
          Finset.sum_le_sum fun y _ => by
            rw [h1, ← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ ≤ ∑ _k : Fin 2, 2 * fam.C_M * Real.exp fam.m_op := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun k _ =>
            sum_diff_kernel_le hm.le (fam.ell_moment h ⟨(e : ℕ) - 2, he2⟩ k) k x S
      _ ≤ _ := by simp [rowConst]; nlinarith

/-- History differences of the rows of `X_h`. -/
lemma X_row_hist (h : ℕ) (e : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, |fam.X_ker (h + 1) (e, x) y - fam.X_ker h (e, x) y| *
      Real.exp (fam.m_op * latDist x y) ≤ rowConst fam.m_op fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
  have hm := fam.hm_op
  have hCh := fam.hC_hist
  have hz : 0 ≤ (L : ℝ) ^ (-(h : ℤ)) := by positivity
  by_cases he : (e : ℕ) < 2
  · have e0 : (⟨((⟨e, he⟩ : Fin 2) : ℕ), Nat.lt_add_right 2 (⟨e, he⟩ : Fin 2).2⟩ : Fin 4) = e := rfl
    have h1 : ∀ y, fam.X_ker (h + 1) (e, x) y - fam.X_ker h (e, x) y = 0 := fun y => by
      have h2 := fam.X_direct (h + 1) ⟨e, he⟩ x y
      have h3 := fam.X_direct h ⟨e, he⟩ x y
      simp only [e0] at h2 h3
      rw [h2, h3, sub_self]
    simp only [h1, abs_zero, zero_mul, Finset.sum_const_zero]
    unfold rowConst; positivity
  · have he2 : (e : ℕ) - 2 < 2 := by omega
    have e0 : (⟨((⟨(e : ℕ) - 2, he2⟩ : Fin 2) : ℕ) + 2,
        Nat.add_lt_add_right (⟨(e : ℕ) - 2, he2⟩ : Fin 2).2 2⟩ : Fin 4) = e :=
      Fin.ext (by simp only; omega)
    have h1 := fun h' u v => fam.X_aux h' ⟨(e : ℕ) - 2, he2⟩ u v
    simp only [e0] at h1
    let f : Fin 2 → LatticeSite → ℝ := fun k a =>
      fam.ell (h + 1) ⟨(e : ℕ) - 2, he2⟩ k a - fam.ell h ⟨(e : ℕ) - 2, he2⟩ k a
    calc _ ≤ ∑ y ∈ S, ∑ k : Fin 2, |f k
            (y.1 - x.1 - (unitAxisStep k).1, y.2 - x.2 - (unitAxisStep k).2) -
            f k (y.1 - x.1, y.2 - x.2)| * Real.exp (fam.m_op * latDist x y) :=
          Finset.sum_le_sum fun y _ => by
            rw [h1, h1, ← Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ => le_of_eq ?_)) (Real.exp_pos _).le
            simp only [f]; congr 1; ring
      _ ≤ ∑ _k : Fin 2, 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp fam.m_op := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun k _ => sum_diff_kernel_le hm.le
            (fam.ell_history h (h + 1) (Nat.le_succ h) ⟨(e : ℕ) - 2, he2⟩ k) k x S
      _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold rowConst
          have h4 : 0 ≤ Real.exp fam.m_op * (L : ℝ) ^ (-(h : ℤ)) := by positivity
          push_cast; nlinarith

lemma X_row_summable (h : ℕ) (e : Fin 4) (x : LatticeSite) :
    Summable fun y => |fam.X_ker h (e, x) y| := by
  refine summable_of_sum_le (c := rowConst fam.m_op fam.C_M) (fun y => abs_nonneg _) fun S => ?_
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (X_row_le fam h e x S)
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg_oc _ _)))

/-- Reflection of the lattice at a site. -/
def reflE (x : LatticeSite) : LatticeSite ≃ LatticeSite where
  toFun y := (x.1 + x.1 - y.1, x.2 + x.2 - y.2)
  invFun y := (x.1 + x.1 - y.1, x.2 + x.2 - y.2)
  left_inv y := by simp
  right_inv y := by simp

/-- A column of `X_h` is a reflected row. -/
lemma X_col_eq_row (h : ℕ) (e : Fin 4) (x y : LatticeSite) :
    fam.X_ker h (e, y) x = fam.X_ker h (e, x) (reflE x y) := by
  have h1 := X_shift fam h e y x (x.1 - y.1, x.2 - y.2)
  have h2 : latAdd y (x.1 - y.1, x.2 - y.2) = x := by simp [latAdd]
  have h3 : latAdd x (x.1 - y.1, x.2 - y.2) = reflE x y := by
    simp only [latAdd, reflE, Equiv.coe_fn_mk]; ext <;> simp only <;> ring
  rw [h2, h3] at h1
  exact h1.symm

lemma latDist_refl (x y : LatticeSite) : latDist x (reflE x y) = latDist x y := by
  unfold latDist reflE
  simp only [Equiv.coe_fn_mk]
  have h1 : x.1 - (x.1 + x.1 - y.1) = -(x.1 - y.1) := by ring
  have h2 : x.2 - (x.2 + x.2 - y.2) = -(x.2 - y.2) := by ring
  rw [h1, h2, abs_neg, abs_neg]

/-- A coarse site seen from a fine site. -/
lemma latDist_coarse_le [NeZero L] (x Y : LatticeSite) :
    latDist x (latScale L Y) / L ≤ siteDistToCoarse L x Y + 1 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hc : 0 ≤ blockCenterOffset L / L ∧ blockCenterOffset L / L ≤ 1 / 2 := by
    unfold blockCenterOffset
    have : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    constructor
    · exact div_nonneg (by linarith) hL.le
    · rw [div_le_iff₀ hL]; linarith
  have key : ∀ a b : ℤ, |(a : ℝ) - L * b| / L ≤ |((a : ℝ) - blockCenterOffset L) / L - b| + 1 / 2 := by
    intro a b
    have h1 : |(a : ℝ) - L * b| / L = |(((a : ℝ) - blockCenterOffset L) / L - b) +
        blockCenterOffset L / L| := by
      rw [← abs_of_pos hL, ← abs_div, abs_of_pos hL]; congr 1; field_simp; ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hc.1]; linarith [hc.2]
  have h1 := key x.1 Y.1
  have h2 := key x.2 Y.2
  unfold latDist latScale siteDistToCoarse
  push_cast
  rw [add_div]
  linarith

lemma M_row_le [NeZero L] (h : ℕ) (e e' : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ Y ∈ S, |fam.M_fine h (e, x) (e', Y)| * Real.exp (fam.m_op * (latDist x (latScale L Y) / L)) ≤
      rowConst fam.m_op fam.C_M := by
  have hm := fam.hm_op
  have hCM := fam.hC_M
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hinj : Set.InjOn (fun Y : LatticeSite => ((e', Y) : Fin 4 × LatticeSite)) S :=
    fun a _ b _ h => (Prod.ext_iff.mp h).2
  have h1 := (fam.M_asym_bounds h).1 e x (S.image fun Y => (e', Y))
  rw [Finset.sum_image hinj] at h1
  calc _ ≤ ∑ Y ∈ S, (|fam.M_fine h (e, x) (e', Y)| * Real.exp (fam.m_op * siteDistToCoarse L x Y)) *
          Real.exp fam.m_op := Finset.sum_le_sum fun Y _ => by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        have := latDist_coarse_le (L := L) x Y
        nlinarith
    _ ≤ fam.C_M / L * Real.exp fam.m_op := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := by
        have h2 : fam.C_M / L ≤ fam.C_M := div_le_self hCM hL1
        unfold rowConst; nlinarith [Real.exp_pos fam.m_op]

lemma M_row_hist [NeZero L] (h : ℕ) (e e' : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ Y ∈ S, |fam.M_fine (h + 1) (e, x) (e', Y) - fam.M_fine h (e, x) (e', Y)| *
      Real.exp (fam.m_op * (latDist x (latScale L Y) / L)) ≤
      rowConst fam.m_op fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
  have hm := fam.hm_op
  have hCh := fam.hC_hist
  have hinj : Set.InjOn (fun Y : LatticeSite => ((e', Y) : Fin 4 × LatticeSite)) S :=
    fun a _ b _ h => (Prod.ext_iff.mp h).2
  have h1 := (fam.MN_history h (h + 1) (Nat.le_succ h)).1 e x (S.image fun Y => (e', Y))
  rw [Finset.sum_image hinj] at h1
  calc _ ≤ ∑ Y ∈ S, (|fam.M_fine (h + 1) (e, x) (e', Y) - fam.M_fine h (e, x) (e', Y)| *
          Real.exp (fam.m_op * siteDistToCoarse L x Y)) * Real.exp fam.m_op :=
        Finset.sum_le_sum fun Y _ => by
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          have := latDist_coarse_le (L := L) x Y
          nlinarith
    _ ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * Real.exp fam.m_op := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := by
        have h4 : 0 ≤ Real.exp fam.m_op * (L : ℝ) ^ (-(h : ℤ)) := by positivity
        unfold rowConst; nlinarith

lemma M_row_summable [NeZero L] (h : ℕ) (e e' : Fin 4) (x : LatticeSite) :
    Summable fun Y => |fam.M_fine h (e, x) (e', Y)| := by
  refine summable_of_sum_le (c := rowConst fam.m_op fam.C_M) (fun y => abs_nonneg _) fun S => ?_
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (M_row_le fam h e e' x S)
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le
    (div_nonneg (latDist_nonneg_oc _ _) (Nat.cast_nonneg _))))

/-- Entries of the pair of covariances. -/
theorem C_pair_le (hL : 6 ≤ L) {ε S : ℝ} (hS : 0 ≤ S)
    (hC : ∀ h x y, |fam.C_ker h x y| ≤ S * Real.exp (-ε * (latDist x y / L))) (hε : 0 ≤ ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ x y,
      pairNorm A (fam.C_ker h x y, fam.C_ker (h + 1) x y) ≤
        K * Real.exp (-(ε / 2) * (latDist x y / L)) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨B, hB, hhist⟩ := hsc_C_sff hL fam
  refine ⟨2 * S + (B + 2 * S) + 1, by linarith, fun h A hA hAh x y => ?_⟩
  set E := Real.exp (-(ε / 2) * (latDist x y / L)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hd : 0 ≤ latDist x y / L := div_nonneg (latDist_nonneg_oc _ _) (Nat.cast_nonneg _)
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hE2 : Real.exp (-ε * (latDist x y / L)) = E * E := by
    rw [hE, ← Real.exp_add]; congr 1; ring
  have h1 : ∀ h', |fam.C_ker h' x y| ≤ S * (E * E) := fun h' => by rw [← hE2]; exact hC h' x y
  have h2 : ∀ h', |fam.C_ker h' x y| ≤ S * E := fun h' =>
    (h1 h').trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hE0.le hE1) hS)
  -- the difference is small for two reasons, and the geometric mean uses both
  set D := |fam.C_ker (h + 1) x y - fam.C_ker h x y| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have hD1 : D ≤ B * (L : ℝ) ^ (-(h : ℤ)) := (hhist x y).2 h (h + 1) (Nat.le_succ h)
  have hD2 : D ≤ 2 * S * (E * E) := (abs_sub _ _).trans (by linarith [h1 (h + 1), h1 h])
  have hAD : A * D ≤ (B + 2 * S) * E := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (A * D) ^ 2 = A ^ 2 * (D * D) := by ring
      _ ≤ A ^ 2 * ((B * (L : ℝ) ^ (-(h : ℤ))) * (2 * S * (E * E))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hD1 hD2 hD0 (by positivity)) (sq_nonneg _)
      _ = (A ^ 2 * (L : ℝ) ^ (-(h : ℤ))) * (B * (2 * S)) * (E * E) := by ring
      _ ≤ 1 * (B * (2 * S)) * (E * E) := by gcongr
      _ ≤ ((B + 2 * S) * E) ^ 2 := by
          have h5 : B * (2 * S) ≤ (B + 2 * S) ^ 2 := by nlinarith [mul_nonneg hB hS, sq_nonneg B, sq_nonneg S]
          calc _ = B * (2 * S) * (E * E) := by ring
            _ ≤ (B + 2 * S) ^ 2 * (E * E) := mul_le_mul_of_nonneg_right h5 (by positivity)
            _ = _ := by ring
  refine (pairNorm_le_abs _ _).trans ?_
  have h3 := h2 h
  have h4 := h2 (h + 1)
  nlinarith

end Rows

end PCMMassGap
