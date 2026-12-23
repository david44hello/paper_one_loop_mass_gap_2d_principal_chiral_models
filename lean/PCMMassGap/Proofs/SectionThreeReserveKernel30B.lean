-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveFold30B
import Mathlib

/-!
# Section 3, the core reserve: bounds of the operators `X_h, M_h, N_h` on the torus

Row and column bounds of the folded kernels, `[SharpO4, Lemma 4.2]`, for the complete kernels and for the
kernels cut at a finite range. All constants come from the family and do not depend on `L`, on the depth
or on the period.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

/-! ### 1. Bounds on `ℤ²` -/

lemma latDist_nonneg' (x y : LatticeSite) : 0 ≤ latDist x y := by unfold latDist; positivity

lemma latDist_comm' (x y : LatticeSite) : latDist x y = latDist y x := by
  unfold latDist; rw [abs_sub_comm x.1, abs_sub_comm x.2]

lemma latDist_shift (x y a : LatticeSite) : latDist (latAdd x a) (latAdd y a) = latDist x y := by
  unfold latDist latAdd; simp

section Lattice

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

/-- One constant for all rows and columns of the operators. -/
noncomputable def opC : ℝ := 8 * (Real.exp fam.m_op + 1) * (fam.C_M + 1)

lemma one_le_opC : 1 ≤ opC fam := by
  unfold opC
  have h1 := Real.exp_pos fam.m_op
  have h2 := fam.hC_M
  nlinarith [mul_nonneg h1.le h2]

lemma opC_pos : 0 < opC fam := zero_lt_one.trans_le (one_le_opC fam)

lemma four_C_M_le_opC : 5 * fam.C_M ≤ opC fam := by
  unfold opC
  have h1 := Real.exp_pos fam.m_op
  have h2 := fam.hC_M
  nlinarith [mul_nonneg h1.le h2]

lemma X_ker_shift (h : ℕ) (i : Fin 4) (u v a : LatticeSite) :
    fam.X_ker h (i, latAdd u a) (latAdd v a) = fam.X_ker h (i, u) v := by
  have hd : ∀ k : Fin 2, fam.X_ker h (⟨k.1, by omega⟩, latAdd u a) (latAdd v a) =
      fam.X_ker h (⟨k.1, by omega⟩, u) v := by
    intro k
    rw [fam.X_direct h k, fam.X_direct h k]
    have h1 : latAdd v a = ((latAdd u a).1 + (unitAxisStep k).1, (latAdd u a).2 + (unitAxisStep k).2) ↔
        v = (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) := by
      unfold latAdd; rw [Prod.ext_iff, Prod.ext_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> simp only at h1 h2 ⊢ <;> omega
    have h2 : latAdd v a = latAdd u a ↔ v = u := by
      unfold latAdd; rw [Prod.ext_iff, Prod.ext_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> simp only at h1 h2 ⊢ <;> omega
    simp only [h1, h2]
  have ha : ∀ j : Fin 2, fam.X_ker h (⟨j.1 + 2, by omega⟩, latAdd u a) (latAdd v a) =
      fam.X_ker h (⟨j.1 + 2, by omega⟩, u) v := by
    intro j
    rw [fam.X_aux h j, fam.X_aux h j]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold latAdd
    congr 2 <;> refine Prod.ext ?_ ?_ <;> simp only <;> ring
  fin_cases i
  · exact hd 0
  · exact hd 1
  · exact ha 0
  · exact ha 1

lemma ell_weight (h : ℕ) (j k : Fin 2) (u : LatticeSite) (S : Finset LatticeSite) :
    ∑ v ∈ S, |fam.ell h j k (v.1 - u.1, v.2 - u.2)| * Real.exp (fam.m_op * latDist u v) ≤ fam.C_M := by
  have hinj : Function.Injective fun v : LatticeSite => ((v.1 - u.1, v.2 - u.2) : LatticeSite) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (by simpa using hab.1) (by simpa using hab.2)
  have := fam.ell_moment h j k (S.image fun v => (v.1 - u.1, v.2 - u.2))
  rw [Finset.sum_image fun a _ b _ hab => hinj hab] at this
  refine (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)).trans this
  unfold latDist
  rw [abs_sub_comm u.1, abs_sub_comm u.2]

lemma latDist_unit_le (u v : LatticeSite) (k : Fin 2) :
    latDist u v ≤ 1 + latDist (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) v := by
  have h : ∀ a b c : ℤ, |c| ≤ 1 → |a - b| ≤ |c| + |a + c - b| := fun a b c _ => by
    have := abs_add_le (-c) (a + c - b)
    rw [abs_neg] at this
    convert this using 2; ring
  have h1 := h u.1 v.1 (unitAxisStep k).1 (by fin_cases k <;> simp [unitAxisStep])
  have h2 := h u.2 v.2 (unitAxisStep k).2 (by fin_cases k <;> simp [unitAxisStep])
  have h3 : |(unitAxisStep k).1| + |(unitAxisStep k).2| = 1 := by fin_cases k <;> simp [unitAxisStep]
  unfold latDist
  have : (|u.1 - v.1| + |u.2 - v.2| : ℤ) ≤ 1 + (|u.1 + (unitAxisStep k).1 - v.1| +
      |u.2 + (unitAxisStep k).2 - v.2|) := by omega
  exact_mod_cast this

/-- Rows of `X_h`. -/
lemma X_ker_row (h : ℕ) (i : Fin 4) (u : LatticeSite) (S : Finset LatticeSite) :
    ∑ v ∈ S, |fam.X_ker h (i, u) v| * Real.exp (fam.m_op * latDist u v) ≤
      2 * (Real.exp fam.m_op + 1) * (fam.C_M + 1) := by
  have hμ := fam.hm_op
  have he := Real.exp_pos fam.m_op
  have hC := fam.hC_M
  have hs1 : Real.sqrt fam.c0 ≤ 1 := Real.sqrt_le_one.mpr fam.hc0_le_one
  have hd : ∀ k : Fin 2, ∑ v ∈ S, |fam.X_ker h (⟨k.1, by omega⟩, u) v| *
      Real.exp (fam.m_op * latDist u v) ≤ Real.exp fam.m_op + 1 := by
    intro k
    set u' : LatticeSite := (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) with hu'
    calc ∑ v ∈ S, |fam.X_ker h (⟨k.1, by omega⟩, u) v| * Real.exp (fam.m_op * latDist u v)
        ≤ ∑ v ∈ S, ((if v = u' then Real.exp fam.m_op else 0) + if v = u then 1 else 0) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [fam.X_direct h k, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hcase : |((if v = u' then (1 : ℝ) else 0) - if v = u then 1 else 0)| ≤
              (if v = u' then 1 else 0) + if v = u then 1 else 0 := by
            split_ifs <;> norm_num
          calc _ ≤ 1 * ((if v = u' then (1 : ℝ) else 0) + if v = u then 1 else 0) *
                Real.exp (fam.m_op * latDist u v) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                exact mul_le_mul hs1 hcase (abs_nonneg _) zero_le_one
            _ = (if v = u' then Real.exp (fam.m_op * latDist u v) else 0) +
                if v = u then Real.exp (fam.m_op * latDist u v) else 0 := by
                split_ifs <;> ring
            _ ≤ _ := by
                refine add_le_add ?_ ?_
                · split_ifs with hv
                  · rw [hv, hu', latDist_axis, mul_one]
                  · exact le_rfl
                · split_ifs with hv
                  · rw [hv, latDist_self, mul_zero, Real.exp_zero]
                  · exact le_rfl
      _ ≤ Real.exp fam.m_op + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          refine add_le_add ?_ ?_ <;> split_ifs <;> first | exact le_rfl | positivity
  have ha : ∀ j : Fin 2, ∑ v ∈ S, |fam.X_ker h (⟨j.1 + 2, by omega⟩, u) v| *
      Real.exp (fam.m_op * latDist u v) ≤ 2 * (Real.exp fam.m_op + 1) * fam.C_M := by
    intro j
    calc ∑ v ∈ S, |fam.X_ker h (⟨j.1 + 2, by omega⟩, u) v| * Real.exp (fam.m_op * latDist u v)
        ≤ ∑ v ∈ S, ∑ k : Fin 2,
            (Real.exp fam.m_op * (|fam.ell h j k (v.1 - (u.1 + (unitAxisStep k).1),
                v.2 - (u.2 + (unitAxisStep k).2))| *
              Real.exp (fam.m_op * latDist (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) v)) +
              |fam.ell h j k (v.1 - u.1, v.2 - u.2)| * Real.exp (fam.m_op * latDist u v)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [fam.X_aux h j]
          refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le).trans ?_
          rw [add_mul]
          refine add_le_add ?_ le_rfl
          rw [mul_left_comm, ← Real.exp_add, sub_sub, sub_sub]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          have := mul_le_mul_of_nonneg_left (latDist_unit_le u v k) hμ.le
          linarith
      _ ≤ ∑ _k : Fin 2, (Real.exp fam.m_op * fam.C_M + fam.C_M) := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (ell_weight fam h j k (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) S) he.le)
            (ell_weight fam h j k u S)
      _ = 2 * (Real.exp fam.m_op + 1) * fam.C_M := by simp; ring
  have h1 : Real.exp fam.m_op + 1 ≤ 2 * (Real.exp fam.m_op + 1) * (fam.C_M + 1) := by
    nlinarith [mul_nonneg he.le hC]
  have h2 : 2 * (Real.exp fam.m_op + 1) * fam.C_M ≤ 2 * (Real.exp fam.m_op + 1) * (fam.C_M + 1) := by
    nlinarith
  fin_cases i
  · exact (hd 0).trans h1
  · exact (hd 1).trans h1
  · exact (ha 0).trans h2
  · exact (ha 1).trans h2

/-- Columns of `X_h`. -/
lemma X_ker_col (h : ℕ) (i : Fin 4) (v : LatticeSite) (S : Finset LatticeSite) :
    ∑ u ∈ S, |fam.X_ker h (i, u) v| * Real.exp (fam.m_op * latDist v u) ≤
      2 * (Real.exp fam.m_op + 1) * (fam.C_M + 1) := by
  let f : LatticeSite → LatticeSite := fun u => (v.1 + (v.1 - u.1), v.2 + (v.2 - u.2))
  have hinj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab
    simp only [f, Prod.mk.injEq] at hab
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  have h1 := X_ker_row fam h i v (S.image f)
  rw [Finset.sum_image fun a _ b _ hab => hinj hab] at h1
  refine (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)).trans h1
  have h2 := X_ker_shift fam h i u v (v.1 - u.1, v.2 - u.2)
  have h3 : latAdd u (v.1 - u.1, v.2 - u.2) = v := by unfold latAdd; ext <;> simp
  have h4 : latAdd v (v.1 - u.1, v.2 - u.2) = f u := rfl
  rw [h3, h4] at h2
  rw [← h2]
  congr 2
  unfold latDist
  simp only [f]
  congr 3 <;> rw [abs_sub_comm] <;> congr 1 <;> ring

lemma siteDistToCoarse_nonneg (x y : LatticeSite) : 0 ≤ siteDistToCoarse L x y := by
  unfold siteDistToCoarse; positivity

lemma siteDistToCoarse_shift [NeZero L] (x y a : LatticeSite) :
    siteDistToCoarse L (latAdd x (latScale (L : ℤ) a)) (latAdd y a) = siteDistToCoarse L x y := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  unfold siteDistToCoarse latAdd latScale
  congr 2 <;> push_cast <;> field_simp <;> ring

/-- Rows of the fine part of `M_h`. -/
lemma M_fine_row (h : ℕ) (i j : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ z ∈ S, |fam.M_fine h (i, x) (j, z)| * Real.exp (fam.m_op * siteDistToCoarse L x z) ≤
      fam.C_M / L := by
  have h1 := (fam.M_asym_bounds h).1 i x (S.image fun z => (j, z))
  rwa [Finset.sum_image fun a _ b _ hab => (Prod.ext_iff.mp hab).2] at h1

/-- Columns of the fine part of `M_h`. -/
lemma M_fine_col (h : ℕ) (i j : Fin 4) (z : LatticeSite) (S : Finset LatticeSite) :
    ∑ x ∈ S, |fam.M_fine h (i, x) (j, z)| * Real.exp (fam.m_op * siteDistToCoarse L x z) ≤
      fam.C_M * L := by
  have h1 := (fam.M_asym_bounds h).2.1 j z (S.image fun x => (i, x))
  rwa [Finset.sum_image fun a _ b _ hab => (Prod.ext_iff.mp hab).2] at h1

lemma N_ker_row (h : ℕ) (s : Fin 5) (j : Fin 4) (w : LatticeSite) (S : Finset LatticeSite) :
    ∑ z ∈ S, |fam.N_ker h (s, w) (j, z)| * Real.exp (fam.m_op * latDist w z) ≤ fam.C_M := by
  have h1 := (fam.M_asym_bounds h).2.2.2.2.2.2 (s, w) (S.image fun z => (j, z))
  rwa [Finset.sum_image fun a _ b _ hab => (Prod.ext_iff.mp hab).2] at h1

lemma N_ker_col (h : ℕ) (s : Fin 5) (j : Fin 4) (z : LatticeSite) (S : Finset LatticeSite) :
    ∑ w ∈ S, |fam.N_ker h (s, w) (j, z)| * Real.exp (fam.m_op * latDist w z) ≤ fam.C_M := by
  have h1 := fam.N_col_moment h (j, z) (S.image fun w => (s, w))
  rwa [Finset.sum_image fun a _ b _ hab => (Prod.ext_iff.mp hab).2] at h1

end Lattice

lemma AbsLe.of_exp {A : LatticeSite → ℝ} {d : LatticeSite → ℝ} {μ C : ℝ} (hμ : 0 ≤ μ) (hd : ∀ z, 0 ≤ d z)
    (h : ∀ S : Finset LatticeSite, ∑ z ∈ S, |A z| * Real.exp (μ * d z) ≤ C) : AbsLe A C :=
  AbsLe.of_weight h fun z => Real.one_le_exp (mul_nonneg hμ (hd z))

end PCMMassGap
