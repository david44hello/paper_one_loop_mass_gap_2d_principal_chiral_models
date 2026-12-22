-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitListsPack30B
public import PCMMassGap.Proofs.SectionThreeOrbitListsKin30B
import Mathlib

/-!
# Section 3, the canonical orbit: the affine trace of the kinetic energy

`lst_row_moment`: the first moments of the four rows of `X_h` have squares with sum one in each direction. This follows from
`X_h* X_h = K_h` and the second moment of `K_h`. `lst_aff_kin`: the affine trace of the kinetic energy is one.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}

section Moment

variable (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)

lemma lst_row_poly (e : Fin 4) : Summable fun y => |fam.X_ker h (e, 0) y| * (2 + latDist 0 y) ^ 2 := by
  have hs : Summable fun y => |fam.X_ker h (e, 0) y| * Real.exp (fam.m_op * latDist 0 y) :=
    summable_of_sum_le (fun y => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (X_row_le fam h e 0)
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun y => ?_)
    (hs.mul_left ((2 + 2 / fam.m_op) ^ 2))
  calc _ ≤ |fam.X_ker h (e, 0) y| * ((2 + 2 / fam.m_op) ^ 2 * Real.exp (fam.m_op * latDist 0 y)) :=
        mul_le_mul_of_nonneg_left (lst_sq_le fam.hm_op (latDist_nonneg_oc _ _)) (abs_nonneg _)
    _ = _ := by ring

lemma lst_row_mom (e : Fin 4) {φ : LatticeSite → ℝ} (hφ : ∀ y, |φ y| ≤ (2 + latDist 0 y) ^ 2) :
    Summable fun y => ‖fam.X_ker h (e, 0) y * φ y‖ := by
  refine Summable.of_nonneg_of_le (fun y => norm_nonneg _) (fun y => ?_) (lst_row_poly fam h e)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hφ y) (abs_nonneg _)

/-- **First moments of the rows.** -/
theorem lst_row_moment {φ : LatticeSite → ℝ} (hsub : ∀ u w, φ (w - u) = φ w - φ u) (habs : ∀ y, |φ y| ≤ latDist 0 y)
    (hK : ∑' y, fam.K h 0 y * φ y ^ 2 = -2) : ∑ e : Fin 4, (∑' y, fam.X_ker h (e, 0) y * φ y) ^ 2 = 1 := by
  have hd : ∀ y : LatticeSite, 0 ≤ latDist 0 y := fun y => latDist_nonneg_oc _ _
  have hs0 : ∀ e, Summable fun y => ‖fam.X_ker h (e, 0) y‖ := fun e => by
    have h1 := lst_row_mom fam h e (φ := fun _ => 1) fun y => by rw [abs_one]; nlinarith [hd y]
    simpa using h1
  have hs1 : ∀ e, Summable fun y => ‖fam.X_ker h (e, 0) y * φ y‖ := fun e =>
    lst_row_mom fam h e fun y => (habs y).trans (by nlinarith [hd y])
  have hs2 : ∀ e, Summable fun y => ‖fam.X_ker h (e, 0) y * φ y ^ 2‖ := fun e =>
    lst_row_mom fam h e fun y => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((habs y).trans (by linarith)) 2
  have hz : ∀ e, ∑' y, fam.X_ker h (e, 0) y = 0 := fun e => X_row_sum_zero fam h e 0
  set m : Fin 4 → ℝ := fun e => ∑' y, fam.X_ker h (e, 0) y * φ y with hm
  have h1 : ∀ e, HasSum (fun p : LatticeSite × LatticeSite => fam.X_ker h (e, 0) p.1 * fam.X_ker h (e, 0) p.2 *
      (φ p.2 - φ p.1) ^ 2) (-2 * m e ^ 2) := fun e => by
    have a1 := (summable_mul_of_summable_norm (hs2 e) (hs0 e)).hasSum
    have a2 := (summable_mul_of_summable_norm (hs1 e) (hs1 e)).hasSum
    have a3 := (summable_mul_of_summable_norm (hs0 e) (hs2 e)).hasSum
    rw [← tsum_mul_tsum_of_summable_norm (hs2 e) (hs0 e), hz, mul_zero] at a1
    rw [← tsum_mul_tsum_of_summable_norm (hs1 e) (hs1 e)] at a2
    rw [← tsum_mul_tsum_of_summable_norm (hs0 e) (hs2 e), hz, zero_mul] at a3
    have a4 := (a1.sub (a2.mul_left 2)).add a3
    have a5 : (0 : ℝ) - 2 * (m e * m e) + 0 = -2 * m e ^ 2 := by ring
    rw [← a5]
    exact (lst_hasSum_congr fun p => by ring).mpr a4
  let ψ : LatticeSite × LatticeSite ≃ LatticeSite × LatticeSite :=
    { toFun := fun p => (-p.2, p.1 - p.2)
      invFun := fun q => (q.2 - q.1, -q.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hshift : ∀ (e : Fin 4) (z y : LatticeSite), fam.X_ker h (e, z) y = fam.X_ker h (e, 0) (y - z) := fun e z y => by
    have h2 := X_shift fam h e 0 (y - z) z
    rwa [latAdd_eq_add, latAdd_eq_add, zero_add, sub_add_cancel] at h2
  have h2 : ∀ e, HasSum (fun p : LatticeSite × LatticeSite => fam.X_ker h (e, p.2) 0 * fam.X_ker h (e, p.2) p.1 * φ p.1 ^ 2)
      (-2 * m e ^ 2) := fun e => by
    refine (lst_hasSum_congr fun p => ?_).mpr (ψ.hasSum_iff.mpr (h1 e))
    change _ = fam.X_ker h (e, 0) (-p.2) * fam.X_ker h (e, 0) (p.1 - p.2) * (φ (p.1 - p.2) - φ (-p.2)) ^ 2
    rw [← hsub, hshift e p.2 0, hshift e p.2 p.1, zero_sub, sub_neg_eq_add, sub_add_cancel]
  have h3 : ∀ e, HasSum (fun y => ∑' z, fam.X_ker h (e, z) 0 * fam.X_ker h (e, z) y * φ y ^ 2) (-2 * m e ^ 2) := fun e =>
    (h2 e).prod_fiberwise fun y => ((h2 e).summable.prod_factor y).hasSum
  have h4 := hasSum_sum fun e (_ : e ∈ (Finset.univ : Finset (Fin 4))) => h3 e
  have h5 : ∀ y, ∑ e : Fin 4, ∑' z, fam.X_ker h (e, z) 0 * fam.X_ker h (e, z) y * φ y ^ 2 = fam.K h 0 y * φ y ^ 2 := fun y => by
    have hs : Summable fun p : Fin 4 × LatticeSite => fam.X_ker h p 0 * fam.X_ker h p y * φ y ^ 2 := by
      refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).mpr ⟨fun e => ?_, Summable.of_finite⟩)
      exact ((h2 e).summable.prod_factor y).norm
    rw [← fam.XstarX_eq_K h 0 y, ← tsum_mul_right, hs.tsum_prod, tsum_fintype]
  simp only [h5] at h4
  have h6 := h4.tsum_eq
  rw [hK, ← Finset.mul_sum] at h6
  linarith

end Moment

section Trace

variable [NeZero L] {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ}

/-- Coefficients of the kinetic energy per color. -/
noncomputable def lst_kc (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (r s : LatticeSite) : ℝ :=
  (1 / 16 : ℝ) * ∑ g : Fin 8, ∑ e : Fin 4, fam.X_ker h (e, 0) (tC (gInv g) r) * fam.X_ker h (e, 0) (tC (gInv g) s)

omit [NeZero L] in
/-- The kinetic energy at a field with two letters of the same color. -/
lemma lst_kin_two (h : ℕ) (r s : LatticeSite) (a : Fin M.dim) (t : Fin 2 → ℝ) :
    lst_kin M fam h (lst_fld t ![(r, a), (s, a)]) = t 0 * t 0 * lst_kc fam h r r + t 0 * t 1 * (2 * lst_kc fam h r s) +
      t 1 * t 1 * lst_kc fam h s s := by
  have h0 : ∀ (g : Fin 8) (y z : LatticeSite), tC g y = z ↔ y = tC (gInv g) z := fun g y z =>
    ⟨fun h => by rw [← h, tC_inv], fun h => by rw [h, tC_inv']⟩
  have h1 : ∀ (g : Fin 8) (e : Fin 4) (b : Fin M.dim), ∑' y, fam.X_ker h (e, 0) y * lst_fld t ![(r, a), (s, a)] (tC g y, b) =
      if a = b then t 0 * fam.X_ker h (e, 0) (tC (gInv g) r) + t 1 * fam.X_ker h (e, 0) (tC (gInv g) s) else 0 := fun g e b => by
    simp only [lst_fld_two, h0]
    by_cases hab : a = b
    · simp only [hab, ite_true]
      have h2 := (hasSum_ite_eq (tC (gInv g) r) (t 0 * fam.X_ker h (e, 0) (tC (gInv g) r))).add
        (hasSum_ite_eq (tC (gInv g) s) (t 1 * fam.X_ker h (e, 0) (tC (gInv g) s)))
      refine ((lst_hasSum_congr fun y => ?_).mpr h2).tsum_eq
      rw [mul_add]
      congr 1
      · split_ifs with hy
        · rw [hy, mul_comm]
        · rw [mul_zero]
      · split_ifs with hy
        · rw [hy, mul_comm]
        · rw [mul_zero]
    · simp [hab]
  unfold lst_kin
  simp only [h1]
  have h3 : ∀ (g : Fin 8) (e : Fin 4), ∑ b : Fin M.dim, (StepModel.rowWeight * if a = b then
      t 0 * fam.X_ker h (e, 0) (tC (gInv g) r) + t 1 * fam.X_ker h (e, 0) (tC (gInv g) s) else 0) ^ 2 =
      (1 / 8 : ℝ) * (t 0 * t 0 * (fam.X_ker h (e, 0) (tC (gInv g) r) * fam.X_ker h (e, 0) (tC (gInv g) r)) +
        t 0 * t 1 * (2 * (fam.X_ker h (e, 0) (tC (gInv g) r) * fam.X_ker h (e, 0) (tC (gInv g) s))) +
        t 1 * t 1 * (fam.X_ker h (e, 0) (tC (gInv g) s) * fam.X_ker h (e, 0) (tC (gInv g) s))) := fun g e => by
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right fun h => hb h.symm, mul_zero, sq, mul_zero]) (by simp),
      ite_eq_left rfl, mul_pow, sq StepModel.rowWeight, rowWeight_sq]
    ring
  simp only [h3]
  unfold lst_kc
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  ring

omit [NeZero L] in
lemma lst_raw_kin (h : ℕ) (rs : LatticeSite × LatticeSite) :
    lst_raw M (lst_kin M fam h) rs * lst_dot rs = lst_kc fam h rs.1 rs.2 * lst_dot rs := by
  obtain ⟨r, s⟩ := rs
  by_cases hrs : r ≠ 0 ∧ s ≠ 0
  · have h1 : ∀ a : Fin M.dim, lst_coef (lst_kin M fam h) ![(r, a), (s, a)] = lst_kc fam h r s := fun a => by
      unfold lst_coef
      rw [ite_eq_left (fun j => by fin_cases j; exacts [hrs.1, hrs.2])]
      simp only [lst_kin_two]
      rw [lst_polar_two]
      norm_num
      ring
    unfold lst_raw
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc ((M.dim : ℝ)⁻¹), inv_mul_cancel₀ (lst_dim_pos M).ne', one_mul]
  · have h1 : lst_dot (r, s) = 0 := by
      rcases not_and_or.mp hrs with h | h
      · rw [not_not.mp h]; unfold lst_dot; simp
      · rw [not_not.mp h]; unfold lst_dot; simp
    rw [h1, mul_zero, mul_zero]

omit [NeZero L] in
/-- **The affine trace of the kinetic energy is one.** -/
theorem lst_aff_kin (H : StepCtx M T L fam spec τ) (h : ℕ) : lst_aff M (lst_kin M fam h) = 1 := by
  have hK := fam_K_second_moment_tensor H.six fam h
  have c1 : ∀ y : LatticeSite, |(y.1 : ℝ)| ≤ latDist 0 y := fun y => by
    rw [lst_latDist_zero]; push_cast; linarith [abs_nonneg (y.2 : ℝ)]
  have c2 : ∀ y : LatticeSite, |(y.2 : ℝ)| ≤ latDist 0 y := fun y => by
    rw [lst_latDist_zero]; push_cast; linarith [abs_nonneg (y.1 : ℝ)]
  have m1 := lst_row_moment fam h (φ := fun y => (y.1 : ℝ)) (fun u w => by simp) c1 hK.1
  have m2 := lst_row_moment fam h (φ := fun y => (y.2 : ℝ)) (fun u w => by simp) c2 hK.2.1
  have hd : ∀ y : LatticeSite, 0 ≤ latDist 0 y := fun y => latDist_nonneg_oc _ _
  -- moments of the turned rows
  have hturn : ∀ (g : Fin 8) (y : LatticeSite), latDist 0 (tC g y) = latDist 0 y := fun g y => by
    have := latDist_tC g 0 y; rwa [tC_zero] at this
  have hs : ∀ (g : Fin 8) (e : Fin 4) {φ : LatticeSite → ℝ}, (∀ y, |φ y| ≤ latDist 0 y) →
      (Summable fun r => ‖fam.X_ker h (e, 0) (tC (gInv g) r) * φ r‖) ∧
        ∑' r, fam.X_ker h (e, 0) (tC (gInv g) r) * φ r = ∑' y, fam.X_ker h (e, 0) y * φ (tC g y) := fun g e φ hφ => by
    constructor
    · refine (tCE g).summable_iff.mp ((lst_row_mom fam h e (φ := fun y => φ (tC g y)) fun y => ?_).congr fun y => ?_)
      · exact ((hφ _).trans (hturn g y).le).trans (by nlinarith [hd y])
      · change _ = ‖fam.X_ker h (e, 0) (tC (gInv g) (tC g y)) * φ (tC g y)‖
        rw [tC_inv]
    · rw [← (tCE g).tsum_eq]
      refine tsum_congr fun y => ?_
      change fam.X_ker h (e, 0) (tC (gInv g) (tC g y)) * φ (tC g y) = _
      rw [tC_inv]
  have hrot : ∀ (g : Fin 8) (e : Fin 4), (∑' y, fam.X_ker h (e, 0) y * ((tC g y).1 : ℝ)) ^ 2 +
      (∑' y, fam.X_ker h (e, 0) y * ((tC g y).2 : ℝ)) ^ 2 =
        (∑' y, fam.X_ker h (e, 0) y * (y.1 : ℝ)) ^ 2 + (∑' y, fam.X_ker h (e, 0) y * (y.2 : ℝ)) ^ 2 := fun g e => by
    fin_cases g <;> simp [tC, squareAct, tsum_neg] <;> ring
  have h1 : ∀ (g : Fin 8) (e : Fin 4), HasSum (fun rs : LatticeSite × LatticeSite =>
      fam.X_ker h (e, 0) (tC (gInv g) rs.1) * fam.X_ker h (e, 0) (tC (gInv g) rs.2) * lst_dot rs)
      ((∑' y, fam.X_ker h (e, 0) y * (y.1 : ℝ)) ^ 2 + (∑' y, fam.X_ker h (e, 0) y * (y.2 : ℝ)) ^ 2) := fun g e => by
    obtain ⟨s1, t1⟩ := hs g e c1
    obtain ⟨s2, t2⟩ := hs g e c2
    have a1 := (summable_mul_of_summable_norm s1 s1).hasSum
    have a2 := (summable_mul_of_summable_norm s2 s2).hasSum
    rw [← tsum_mul_tsum_of_summable_norm s1 s1, t1, ← sq] at a1
    rw [← tsum_mul_tsum_of_summable_norm s2 s2, t2, ← sq] at a2
    rw [← hrot g e]
    refine (lst_hasSum_congr fun rs => ?_).mpr (a1.add a2)
    unfold lst_dot
    push_cast; ring
  have h2 := (hasSum_sum fun g (_ : g ∈ (Finset.univ : Finset (Fin 8))) =>
    hasSum_sum fun e (_ : e ∈ (Finset.univ : Finset (Fin 4))) => h1 g e).mul_left (1 / 16 : ℝ)
  unfold lst_aff
  simp only [lst_raw_kin]
  refine ((lst_hasSum_congr fun rs => ?_).mpr h2).tsum_eq.trans ?_
  · unfold lst_kc
    simp only [Finset.sum_mul, mul_assoc]
  · simp only [Finset.sum_add_distrib, m1, m2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

end Trace

end PCMMassGap
