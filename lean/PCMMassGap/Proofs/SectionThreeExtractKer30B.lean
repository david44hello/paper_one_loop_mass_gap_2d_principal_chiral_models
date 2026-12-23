-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractGeom30B
import Mathlib

/-!
# Section 3, extraction: the kernel of the kinetic energy

* `auxKer`: the rows `ℓ_h d` as functions of the displacement, with exponential moments and total sum zero.
* `kinCoeff`: the coefficient of the pair `(y, z)` in the quadratic form of the retained energy. The affine
  Hessian of the energy is one: `∑ kinCoeff (y, z) (y · z) = 1`. This follows from the second moment of
  `K_h` and `X_h* X_h = K_h`.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix
open Classical

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

/-! ### 1. Kernels as functions of the displacement -/

/-- All four rows of `X_h` at the origin. -/
noncomputable def rowKer (h : ℕ) (j : Fin 4) (y : LatticeSite) : ℝ := fam.X_ker h (j, (0, 0)) y

/-- The two rows `ℓ_h d`. -/
noncomputable def auxKer (h : ℕ) (j : Fin 2) (y : LatticeSite) : ℝ := rowKer fam h ⟨j.1 + 2, by omega⟩ y

/-- Unit step of a direction. -/
abbrev ax (k : Fin 2) : LatticeSite := unitAxisStep k

lemma len_ax (k : Fin 2) : len (ax k) = 1 := by fin_cases k <;> simp [ax, unitAxisStep, len]

lemma auxKer_eq (h : ℕ) (j : Fin 2) (y : LatticeSite) :
    auxKer fam h j y = ∑ k : Fin 2, (fam.ell h j k (y - ax k) - fam.ell h j k y) := by
  unfold auxKer rowKer
  rw [fam.X_aux h j (0, 0) y]
  simp only [sub_zero]
  exact Finset.sum_congr rfl fun k _ => rfl

lemma rowKer_direct (h : ℕ) (k : Fin 2) (y : LatticeSite) :
    rowKer fam h ⟨k.1, by omega⟩ y =
      Real.sqrt fam.c0 * ((if y = ax k then (1 : ℝ) else 0) - if y = (0, 0) then 1 else 0) := by
  unfold rowKer
  rw [fam.X_direct h k (0, 0) y]
  simp only [zero_add]

/-- Translation invariance of all rows. -/
lemma X_ker_eq (h : ℕ) (j : Fin 4) (u v : LatticeSite) : fam.X_ker h (j, u) v = rowKer fam h j (v - u) := by
  have hj : (∃ k : Fin 2, j = ⟨k.1, by omega⟩) ∨ ∃ k : Fin 2, j = ⟨k.1 + 2, by omega⟩ := by
    fin_cases j
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
  rcases hj with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [fam.X_direct h k u v, rowKer_direct]
    have e1 : (v = (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2)) ↔ v - u = ax k := by
      rw [sub_eq_iff_eq_add', Prod.ext_iff, Prod.ext_iff]; rfl
    have e2 : v = u ↔ v - u = (0, 0) := by
      rw [show ((0, 0) : LatticeSite) = 0 from rfl, sub_eq_zero]
    simp only [e1, e2]
  · rw [fam.X_aux h k u v]
    change _ = auxKer fam h k (v - u)
    rw [auxKer_eq]
    rfl

/-- Exponential moment bound. -/
def Mom (a : LatticeSite → ℝ) (m W : ℝ) : Prop :=
  ∀ S : Finset LatticeSite, ∑ y ∈ S, |a y| * Real.exp (m * latNorm y) ≤ W

lemma latNorm_sub_le (y z : LatticeSite) : latNorm y ≤ latNorm (y - z) + latNorm z := by
  rw [latNorm_eq_len, latNorm_eq_len, latNorm_eq_len]
  have : len y ≤ len (y - z) + len z := by
    unfold len; simp only [Prod.fst_sub, Prod.snd_sub]; omega
  exact_mod_cast this

lemma ell_mom (h : ℕ) (j k : Fin 2) : Mom (fam.ell h j k) fam.m_op fam.C_M := fun S => fam.ell_moment h j k S

lemma Mom.shift {a : LatticeSite → ℝ} {m W : ℝ} (hm : 0 ≤ m) (ha : Mom a m W) (z : LatticeSite) :
    Mom (fun y => a (y - z)) m (Real.exp (m * latNorm z) * W) := fun S => by
  have h1 : ∑ y ∈ S, |a (y - z)| * Real.exp (m * latNorm y) ≤
      ∑ y ∈ S, Real.exp (m * latNorm z) * (|a (y - z)| * Real.exp (m * latNorm (y - z))) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have h2 : Real.exp (m * latNorm y) ≤ Real.exp (m * latNorm z) * Real.exp (m * latNorm (y - z)) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [latNorm_sub_le y z]) hm)
    calc |a (y - z)| * Real.exp (m * latNorm y) ≤
        |a (y - z)| * (Real.exp (m * latNorm z) * Real.exp (m * latNorm (y - z))) := by gcongr
      _ = _ := by ring
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h3 := ha (S.map (Equiv.subRight z).toEmbedding)
  rwa [Finset.sum_map] at h3

/-- Bound of the moments of `ℓ_h d`. -/
noncomputable def auxBound (m C : ℝ) : ℝ := 2 * (Real.exp m * C + C)

lemma auxKer_mom (h : ℕ) (j : Fin 2) : Mom (auxKer fam h j) fam.m_op (auxBound fam.m_op fam.C_M) := fun S => by
  have h1 : ∀ k : Fin 2, ∑ y ∈ S, |fam.ell h j k (y - ax k) - fam.ell h j k y| * Real.exp (fam.m_op * latNorm y) ≤
      Real.exp fam.m_op * fam.C_M + fam.C_M := fun k => by
    have h2 := (ell_mom fam h j k).shift fam.hm_op.le (ax k) S
    have h3 := ell_mom fam h j k S
    rw [latNorm_eq_len (ax k), len_ax, Nat.cast_one, mul_one] at h2
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) ((Finset.sum_add_distrib).trans_le (add_le_add h2 h3))
    rw [← add_mul]
    gcongr
    exact abs_sub _ _
  calc ∑ y ∈ S, |auxKer fam h j y| * Real.exp (fam.m_op * latNorm y)
      ≤ ∑ y ∈ S, ∑ k : Fin 2, |fam.ell h j k (y - ax k) - fam.ell h j k y| * Real.exp (fam.m_op * latNorm y) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [auxKer_eq, ← Finset.sum_mul]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 2, ∑ y ∈ S, |fam.ell h j k (y - ax k) - fam.ell h j k y| * Real.exp (fam.m_op * latNorm y) :=
        Finset.sum_comm
    _ ≤ ∑ _k : Fin 2, (Real.exp fam.m_op * fam.C_M + fam.C_M) := Finset.sum_le_sum fun k _ => h1 k
    _ = auxBound fam.m_op fam.C_M := by simp [auxBound]; ring

/-! ### 2. Sums over sites and pairs -/

lemma Mom.nonneg {a : LatticeSite → ℝ} {m W : ℝ} (ha : Mom a m W) : 0 ≤ W := by simpa using ha ∅

lemma Mom.summable_of_le {a w : LatticeSite → ℝ} {m W C : ℝ} (ha : Mom a m W)
    (h : ∀ y, |w y| ≤ C * Real.exp (m * latNorm y)) : Summable fun y => a y * w y := by
  have h1 : Summable fun y => |a y| * Real.exp (m * latNorm y) :=
    summable_of_sum_le (fun y => by positivity) ha
  refine Summable.of_norm_bounded (h1.mul_left C) fun y => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |a y| * |w y| ≤ |a y| * (C * Real.exp (m * latNorm y)) := by gcongr; exact h y
    _ = _ := by ring

lemma Mom.summable {a : LatticeSite → ℝ} {m W : ℝ} (hm : 0 ≤ m) (ha : Mom a m W) : Summable a := by
  have h := ha.summable_of_le (w := fun _ => 1) (C := 1) fun y => by
    rw [abs_one, one_mul]; exact Real.one_le_exp (mul_nonneg hm (latNorm_nonneg y))
  simpa using h

lemma exists_sq_le_exp {m : ℝ} (hm : 0 < m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ 2 ≤ C * Real.exp (m * u) := by
  refine ⟨2 * (2 / m ^ 2) + 2, by positivity, fun u hu => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (m * u) (by positivity) 2
  have h2 : u ^ 2 ≤ 2 / m ^ 2 * Real.exp (m * u) := by
    have h3 : u ^ 2 = 2 / m ^ 2 * ((m * u) ^ 2 / (Nat.factorial 2 : ℕ)) := by
      rw [mul_pow]; simp [Nat.factorial]; field_simp
    rw [h3]; gcongr
  have h4 : 1 ≤ Real.exp (m * u) := Real.one_le_exp (by positivity)
  nlinarith [sq_nonneg (1 - u)]

lemma sum_shift (a : LatticeSite → ℝ) (z : LatticeSite) : ∑' y, a (y - z) = ∑' y, a y :=
  (Equiv.subRight z).tsum_eq a

lemma auxKer_sum (h : ℕ) (j : Fin 2) : ∑' y, auxKer fam h j y = 0 := by
  have hs : ∀ k : Fin 2, Summable (fam.ell h j k) := fun k => (ell_mom fam h j k).summable fam.hm_op.le
  have hs' : ∀ k : Fin 2, Summable fun y => fam.ell h j k (y - ax k) := fun k =>
    (Equiv.subRight (ax k)).summable_iff.mpr (hs k)
  simp_rw [auxKer_eq]
  rw [Summable.tsum_finsetSum fun k _ => (hs' k).sub (hs k)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [(hs' k).tsum_sub (hs k), sum_shift (fam.ell h j k), sub_self]

/-- Scalar product of two sites. -/
def dot (p : LatticeSite × LatticeSite) : ℝ := ((p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ) : ℝ)

/-- Euclidean square of a site. -/
def sqn (y : LatticeSite) : ℝ := (y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2

lemma sqn_le (y : LatticeSite) : |sqn y| ≤ (1 + latNorm y) ^ 2 := by
  have e : latNorm y = |(y.1 : ℝ)| + |(y.2 : ℝ)| := by unfold latNorm; push_cast; rfl
  unfold sqn
  rw [abs_of_nonneg (by positivity), e, ← sq_abs (y.1 : ℝ), ← sq_abs (y.2 : ℝ)]
  nlinarith [abs_nonneg (y.1 : ℝ), abs_nonneg (y.2 : ℝ)]

lemma dot_le (p : LatticeSite × LatticeSite) : |dot p| ≤ (1 + latNorm p.1) ^ 2 * (1 + latNorm p.2) ^ 2 := by
  have e : ∀ y : LatticeSite, latNorm y = |(y.1 : ℝ)| + |(y.2 : ℝ)| := fun y => by unfold latNorm; push_cast; rfl
  have h1 : |dot p| ≤ |(p.1.1 : ℝ)| * |(p.2.1 : ℝ)| + |(p.1.2 : ℝ)| * |(p.2.2 : ℝ)| := by
    unfold dot; push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have h2 := latNorm_nonneg p.1
  have h3 := latNorm_nonneg p.2
  have h4 : |dot p| ≤ (1 + latNorm p.1) * (1 + latNorm p.2) := by
    refine h1.trans ?_
    rw [e, e]
    nlinarith [abs_nonneg (p.1.1 : ℝ), abs_nonneg (p.1.2 : ℝ), abs_nonneg (p.2.1 : ℝ), abs_nonneg (p.2.2 : ℝ),
      mul_nonneg (abs_nonneg (p.1.1 : ℝ)) (abs_nonneg (p.2.2 : ℝ)),
      mul_nonneg (abs_nonneg (p.1.2 : ℝ)) (abs_nonneg (p.2.1 : ℝ))]
  exact h4.trans (mul_le_mul (le_self_pow₀ (by linarith) (by norm_num)) (le_self_pow₀ (by linarith) (by norm_num))
    (by positivity) (by positivity))

section Pairs

variable {a : LatticeSite → ℝ} {m W : ℝ}

/-- Pair sums with weights bounded by a product of exponentials. -/
lemma Mom.summable_pair (ha : Mom a m W) {w : LatticeSite × LatticeSite → ℝ} {C : ℝ}
    (h : ∀ p, |w p| ≤ C * (Real.exp (m * latNorm p.1) * Real.exp (m * latNorm p.2))) :
    Summable fun p : LatticeSite × LatticeSite => a p.1 * a p.2 * w p := by
  have h1 : Summable fun y => |a y| * Real.exp (m * latNorm y) :=
    summable_of_sum_le (fun y => by positivity) ha
  have h2 := h1.mul_of_nonneg h1 (fun y => by positivity) fun y => by positivity
  refine Summable.of_norm_bounded (h2.mul_left C) fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |a p.1| * |a p.2| * |w p| ≤ |a p.1| * |a p.2| *
        (C * (Real.exp (m * latNorm p.1) * Real.exp (m * latNorm p.2))) := by gcongr; exact h p
    _ = _ := by ring

/-- The second moment of the autocorrelation of `a`. -/
lemma second_moment (hm : 0 < m) (ha : Mom a m W) (h0 : ∑' y, a y = 0) :
    (Summable fun p : LatticeSite × LatticeSite => a p.1 * a p.2 * dot p) ∧
    Summable (fun p : LatticeSite × LatticeSite => a (-p.2) * a (p.1 - p.2) * sqn p.1) ∧
    ∑' p : LatticeSite × LatticeSite, a (-p.2) * a (p.1 - p.2) * sqn p.1 =
      -2 * ∑' p : LatticeSite × LatticeSite, a p.1 * a p.2 * dot p := by
  obtain ⟨C, hC, hexp⟩ := exists_sq_le_exp hm
  have hone : ∀ y, 1 ≤ C * Real.exp (m * latNorm y) := fun y =>
    (one_le_pow₀ (by linarith [latNorm_nonneg y])).trans (hexp _ (latNorm_nonneg y))
  have hsq : ∀ y, |sqn y| ≤ C * Real.exp (m * latNorm y) := fun y =>
    (sqn_le y).trans (hexp _ (latNorm_nonneg y))
  have sa : Summable a := ha.summable hm.le
  have sb : Summable fun y => a y * sqn y := ha.summable_of_le hsq
  have sd : Summable fun p : LatticeSite × LatticeSite => a p.1 * a p.2 * dot p := by
    refine ha.summable_pair (C := C * C) fun p => (dot_le p).trans ?_
    have h1 := hexp _ (latNorm_nonneg p.1)
    have h2 := hexp _ (latNorm_nonneg p.2)
    calc _ ≤ (C * Real.exp (m * latNorm p.1)) * (C * Real.exp (m * latNorm p.2)) := by gcongr
      _ = _ := by ring
  have s1 : Summable fun p : LatticeSite × LatticeSite => a p.1 * sqn p.1 * a p.2 :=
    summable_mul_of_summable_norm (f := fun y => a y * sqn y) (g := a) sb.norm sa.norm
  have s2 : Summable fun p : LatticeSite × LatticeSite => a p.1 * (a p.2 * sqn p.2) :=
    summable_mul_of_summable_norm (f := a) (g := fun y => a y * sqn y) sa.norm sb.norm
  let e : LatticeSite × LatticeSite ≃ LatticeSite × LatticeSite :=
    { toFun := fun p => (-p.2, p.1 - p.2)
      invFun := fun p => (p.2 - p.1, -p.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  let Φ : LatticeSite × LatticeSite → ℝ := fun p => a p.1 * sqn p.1 * a p.2 + a p.1 * (a p.2 * sqn p.2) -
    2 * (a p.1 * a p.2 * dot p)
  have hΦ : ∀ p : LatticeSite × LatticeSite, a (-p.2) * a (p.1 - p.2) * sqn p.1 = Φ (e p) := fun p => by
    simp only [Φ, e, Equiv.coe_fn_mk, sqn, dot, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have sΦ : Summable Φ := (s1.add s2).sub (sd.mul_left 2)
  refine ⟨sd, ?_, ?_⟩
  · simp only [hΦ]; exact e.summable_iff.mpr sΦ
  · simp only [hΦ]
    rw [e.tsum_eq Φ, (s1.add s2).tsum_sub (sd.mul_left 2), s1.tsum_add s2, tsum_mul_left]
    have h1 : ∑' p : LatticeSite × LatticeSite, a p.1 * sqn p.1 * a p.2 = 0 := by
      have h2 := tsum_mul_tsum_of_summable_norm (f := fun y => a y * sqn y) (g := a) sb.norm sa.norm
      rw [h0, mul_zero] at h2
      exact h2.symm
    have h3 : ∑' p : LatticeSite × LatticeSite, a p.1 * (a p.2 * sqn p.2) = 0 := by
      have h2 := tsum_mul_tsum_of_summable_norm (f := a) (g := fun y => a y * sqn y) sa.norm sb.norm
      rw [h0, zero_mul] at h2
      exact h2.symm
    rw [h1, h3]; ring

end Pairs

/-! ### 3. The affine Hessian of the energy is one -/

/-- Quadratic moment of a row. -/
noncomputable def rowMoment (h : ℕ) (j : Fin 4) : ℝ :=
  ∑' p : LatticeSite × LatticeSite, rowKer fam h j p.1 * rowKer fam h j p.2 * dot p

lemma rowKer_mom (h : ℕ) (j : Fin 4) : ∃ W, Mom (rowKer fam h j) fam.m_op W := by
  have hj : (∃ k : Fin 2, j = ⟨k.1, by omega⟩) ∨ ∃ k : Fin 2, j = ⟨k.1 + 2, by omega⟩ := by
    fin_cases j
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
  rcases hj with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · let w : LatticeSite → ℝ := fun y => |rowKer fam h ⟨k.1, by omega⟩ y| * Real.exp (fam.m_op * latNorm y)
    refine ⟨∑ y ∈ {ax k, (0, 0)}, w y, fun S => ?_⟩
    have h1 : ∀ y ∉ ({ax k, (0, 0)} : Finset LatticeSite), w y = 0 := fun y hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp only [w, rowKer_direct, ite_eq_right hy.1, ite_eq_right hy.2]
      simp
    have h2 : ∑ y ∈ S, w y ≤ ∑ y ∈ S ∪ {ax k, (0, 0)}, w y :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun y _ _ => by positivity
    refine h2.trans (le_of_eq ?_)
    exact (Finset.sum_subset Finset.subset_union_right fun y _ hy => h1 y hy).symm
  · exact ⟨_, auxKer_mom fam h k⟩

lemma ax_ne_zero (k : Fin 2) : ax k ≠ (0, 0) := by fin_cases k <;> simp [ax, unitAxisStep]

lemma rowKer_direct_sum (h : ℕ) (k : Fin 2) : ∑' y, rowKer fam h ⟨k.1, by omega⟩ y = 0 := by
  rw [tsum_eq_sum (s := {ax k, (0, 0)}) fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [rowKer_direct, ite_eq_right hy.1, ite_eq_right hy.2]; simp]
  rw [Finset.sum_pair (ax_ne_zero k), rowKer_direct, rowKer_direct]
  simp [ax_ne_zero k, (ax_ne_zero k).symm]

lemma rowMoment_direct (h : ℕ) (k : Fin 2) : rowMoment fam h ⟨k.1, by omega⟩ = fam.c0 := by
  unfold rowMoment
  rw [tsum_eq_single (ax k, ax k)]
  · rw [rowKer_direct, ite_eq_left rfl, ite_eq_right (ax_ne_zero k)]
    have h1 : dot (ax k, ax k) = 1 := by fin_cases k <;> simp [dot, ax, unitAxisStep]
    rw [h1, sub_zero, mul_one, mul_one, Real.mul_self_sqrt fam.hc0.le]
  · rintro ⟨y, z⟩ hp
    simp only [rowKer_direct]
    by_cases hy : y = ax k
    · by_cases hz : z = ax k
      · exact absurd (by rw [hy, hz]) hp
      · by_cases hz0 : z = (0, 0)
        · rw [hz0]; simp [dot]
        · simp [hz, hz0]
    · by_cases hy0 : y = (0, 0)
      · rw [hy0]; simp [dot]
      · simp [hy, hy0]

lemma rowKer_sum (h : ℕ) (j : Fin 4) : ∑' y, rowKer fam h j y = 0 := by
  fin_cases j
  · exact rowKer_direct_sum fam h 0
  · exact rowKer_direct_sum fam h 1
  · exact auxKer_sum fam h 0
  · exact auxKer_sum fam h 1

lemma sum_rowMoment (hL : 6 ≤ L) (h : ℕ) : ∑ j, rowMoment fam h j = 2 := by
  have hK := (fam_K_second_moment_tensor hL fam h).2.2.2
  have hj : ∀ j : Fin 4, _ := fun j => second_moment fam.hm_op (rowKer_mom fam h j).choose_spec (rowKer_sum fam h j)
  -- the kernel as a sum over the rows
  have hsu : ∀ (j : Fin 4) (y : LatticeSite), Summable fun u => rowKer fam h j (-u) * rowKer fam h j (y - u) :=
    fun j y => by
      have s1 : Summable fun u => rowKer fam h j (-u) :=
        (Equiv.neg LatticeSite).summable_iff.mpr ((rowKer_mom fam h j).choose_spec.summable fam.hm_op.le)
      obtain ⟨W, hW⟩ := rowKer_mom fam h j
      refine Summable.of_norm_bounded (s1.norm.mul_left W) fun u => ?_
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := hW {y - u}
      rw [Finset.sum_singleton] at h1
      exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le
        (latNorm_nonneg _)))).trans h1
  have hker : ∀ y, fam.K h (0, 0) y = ∑ j, ∑' u, rowKer fam h j (-u) * rowKer fam h j (y - u) := fun y => by
    rw [← fam.XstarX_eq_K h (0, 0) y]
    have h1 : ∀ e : Fin 4 × LatticeSite, fam.X_ker h e (0, 0) * fam.X_ker h e y =
        rowKer fam h e.1 (-e.2) * rowKer fam h e.1 (y - e.2) := fun e => by
      rw [show e = (e.1, e.2) from rfl, X_ker_eq, X_ker_eq]
      congr 2
      rw [show ((0, 0) : LatticeSite) = 0 from rfl, zero_sub]
    simp only [h1]
    have h2 : Summable fun e : Fin 4 × LatticeSite => rowKer fam h e.1 (-e.2) * rowKer fam h e.1 (y - e.2) := by
      refine Summable.of_norm ?_
      rw [summable_prod_of_nonneg fun e => norm_nonneg _]
      exact ⟨fun j => (hsu j y).norm, (hasSum_fintype _).summable⟩
    rw [h2.tsum_prod, tsum_fintype]
  have hterm : ∀ j : Fin 4, Summable (fun y => (∑' u, rowKer fam h j (-u) * rowKer fam h j (y - u)) * sqn y) ∧
      ∑' y, (∑' u, rowKer fam h j (-u) * rowKer fam h j (y - u)) * sqn y = -2 * rowMoment fam h j := fun j => by
    obtain ⟨-, h1, h2⟩ := hj j
    have h3 : ∀ y, ∑' u, rowKer fam h j (-u) * rowKer fam h j (y - u) * sqn y =
        (∑' u, rowKer fam h j (-u) * rowKer fam h j (y - u)) * sqn y := fun y => tsum_mul_right
    have h4 := h1.prod
    have h5 := h1.tsum_prod
    simp only [h3] at h4 h5
    exact ⟨h4, h5.symm.trans h2⟩
  have hfin : ∑' z : LatticeSite, fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) =
      ∑ j, -2 * rowMoment fam h j := by
    have hs : ∀ z : LatticeSite, (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 = sqn z := fun z => rfl
    simp only [hs, hker, Finset.sum_mul]
    rw [Summable.tsum_finsetSum fun j _ => (hterm j).1]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2
  rw [hfin, ← Finset.mul_sum] at hK
  linarith

/-- Coefficient of the pair `(y, z)` in the quadratic form of the retained energy. -/
noncomputable def kinCoeff (h : ℕ) (p : LatticeSite × LatticeSite) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 2, auxKer fam h j p.1 * auxKer fam h j p.2 + if p = (ax 0, ax 0) then fam.c0 else 0

/-- Majorant of the coefficient. -/
noncomputable def kinMaj (h : ℕ) (p : LatticeSite × LatticeSite) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 2, |auxKer fam h j p.1| * |auxKer fam h j p.2| + if p = (ax 0, ax 0) then 1 else 0

lemma kinMaj_nonneg (h : ℕ) (p : LatticeSite × LatticeSite) : 0 ≤ kinMaj fam h p := by
  unfold kinMaj; split_ifs <;> positivity

lemma abs_kinCoeff_le (h : ℕ) (p : LatticeSite × LatticeSite) : |kinCoeff fam h p| ≤ kinMaj fam h p := by
  unfold kinCoeff kinMaj
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
  · split_ifs
    · rw [abs_of_pos fam.hc0]; exact fam.hc0_le_one
    · rw [abs_zero]

/-- The affine Hessian of the energy is one. -/
theorem tsum_kinCoeff_dot (hL : 6 ≤ L) (h : ℕ) : ∑' p, kinCoeff fam h p * dot p = 1 := by
  have h1 := sum_rowMoment fam hL h
  rw [Fin.sum_univ_four] at h1
  have e0 : rowMoment fam h 0 = fam.c0 := rowMoment_direct fam h 0
  have e1 : rowMoment fam h 1 = fam.c0 := rowMoment_direct fam h 1
  have hs : ∀ j : Fin 2, Summable fun p : LatticeSite × LatticeSite =>
      auxKer fam h j p.1 * auxKer fam h j p.2 * dot p := fun j =>
    (second_moment fam.hm_op (auxKer_mom fam h j) (auxKer_sum fam h j)).1
  have hr : ∀ j : Fin 2, ∑' p : LatticeSite × LatticeSite, auxKer fam h j p.1 * auxKer fam h j p.2 * dot p =
      rowMoment fam h ⟨j.1 + 2, by omega⟩ := fun j => rfl
  have h2 : ∀ p, kinCoeff fam h p * dot p = (1 / 2 : ℝ) * ∑ j : Fin 2, auxKer fam h j p.1 * auxKer fam h j p.2 * dot p +
      if p = (ax 0, ax 0) then fam.c0 else 0 := fun p => by
    unfold kinCoeff
    rw [add_mul, mul_assoc, Finset.sum_mul]
    congr 1
    split_ifs with hp
    · rw [hp]; simp [dot, ax, unitAxisStep]
    · rw [zero_mul]
  simp only [h2]
  rw [Summable.tsum_add ((summable_sum fun j _ => hs j).mul_left _) (summable_of_ne_finset_zero
    (s := {(ax 0, ax 0)}) fun p hp => by rw [ite_eq_right (by simpa using hp)]), tsum_mul_left,
    Summable.tsum_finsetSum fun j _ => hs j, tsum_ite_eq, Fin.sum_univ_two, hr, hr]
  have e2 : rowMoment fam h ⟨((0 : Fin 2) : ℕ) + 2, by omega⟩ = rowMoment fam h 2 := rfl
  have e3 : rowMoment fam h ⟨((1 : Fin 2) : ℕ) + 2, by omega⟩ = rowMoment fam h 3 := rfl
  rw [e2, e3]
  linarith

end Extract

end PCMMassGap
