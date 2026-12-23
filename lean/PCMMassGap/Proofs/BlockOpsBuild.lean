-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsToFamily

/-!
# Block operators, part 8: the family

`RingFam.toFamily`: a `ScalarBlockOperatorFamily` from the ring data of all depths and a covariance kernel. All constants except the two of
the covariance are functions of the rate `m` and the bound `C` of the ring data.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-- **The covariance of all depths at one block size** (`[SharpO4, (4.4)]`): symmetric, inverse to `K_h + Q* Q`, exponentially decaying. The
constants may depend on the block size. -/
structure CovData (prof : SmoothL5Profile1D) (L : ℕ) (K : ℕ → BKer) (mC Cc : ℝ) (Ck : ℕ → LatticeSite → LatticeSite → ℝ) : Prop where
  hm : 0 < mC
  hC : 0 ≤ Cc
  symm : ∀ h x y, Ck h x y = Ck h y x
  inv : ∀ h x y, (∑' z, K h (z - x) * Ck h z y) +
    (∑' z, (∑' w, blockAvgKernel prof L w x * blockAvgKernel prof L w z) * Ck h z y) = if x = y then 1 else 0
  decay : ∀ h x y, |Ck h x y| ≤ Cc * Real.exp (-mC * nrm (x - y))

lemma Xk_direct (c0 : ℝ) (ell : Matrix (Fin 2) (Fin 2) BKer) (k : Fin 2) (u v : LatticeSite) :
    Xk c0 ell ⟨k.1, Nat.lt_add_right 2 k.2⟩ 0 (v - u) =
      Real.sqrt c0 * ((if v = (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) then (1 : ℝ) else 0) - (if v = u then (1 : ℝ) else 0)) := by
  have h1 : Xk c0 ell ⟨k.1, Nat.lt_add_right 2 k.2⟩ 0 = cst (Real.sqrt c0) * dd k := by
    fin_cases k <;> simp [Xk, Matrix.mul_apply, Fin.sum_univ_two, Am, Dm]
  rw [h1, cst_mul_apply, dd, sub_apply, sh_apply, one_apply]
  have h2 : v - u = unitAxisStep k ↔ v = (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) := by
    rw [sub_eq_iff_eq_add', show u + unitAxisStep k = (u.1 + (unitAxisStep k).1, u.2 + (unitAxisStep k).2) from rfl]
  simp only [h2, sub_eq_zero]

lemma Xk_aux (c0 : ℝ) (ell : Matrix (Fin 2) (Fin 2) BKer) (j : Fin 2) (u v : LatticeSite) :
    Xk c0 ell ⟨j.1 + 2, Nat.add_lt_add_right j.2 2⟩ 0 (v - u) =
      ∑ k : Fin 2, (ell j k (v.1 - u.1 - (unitAxisStep k).1, v.2 - u.2 - (unitAxisStep k).2) - ell j k (v.1 - u.1, v.2 - u.2)) := by
  have h1 : Xk c0 ell ⟨j.1 + 2, Nat.add_lt_add_right j.2 2⟩ 0 = ∑ k, dd k * ell j k := by
    fin_cases j <;> simp [Xk, Matrix.mul_apply, Fin.sum_univ_two, Am, Dm, mul_comm]
  rw [h1, sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [dd_mul_apply]; rfl

lemma nrm_int' (x y : LatticeSite) : ((|x.1 - y.1| + |x.2 - y.2| : ℤ) : ℝ) = nrm (x - y) := by simp [nrm]

namespace RingFam

variable {prof : SmoothL5Profile1D} {L : ℕ} {m C c0 : ℝ} {K π : ℕ → BKer} {ell : ℕ → Matrix (Fin 2) (Fin 2) BKer}
  {n : ℕ → Matrix (Fin 4) (Fin 4) BKer} {ν : ℕ → Matrix (Fin 5) (Fin 4) BKer}

/-- **The family of `[SharpO4, Lemmas 4.1 and 4.2]` from the ring data.** -/
noncomputable def toFamily (R : RingFam prof L m C c0 K π ell n ν) {mC Cc : ℝ} {Ck : ℕ → LatticeSite → LatticeSite → ℝ}
    (hCk : CovData prof L K mC Cc Ck) : ScalarBlockOperatorFamily prof L where
  K h x y := K h (y - x)
  P h x y := π h (pos L y - x)
  C_ker := Ck
  X_ker h e v := Xk c0 (ell h) e.1 0 (v - e.2)
  M_fine h f e := n h f.1 e.1 (pos L e.2 - f.2)
  M_coarse h w e := Xk c0 (ell (h + 1)) e.1 0 (w - e.2)
  N_ker h s e := ν h s.1 e.1 (e.2 - s.2)
  m_op := m / 2
  hm_op := half_pos R.hm
  m_C := mC
  hm_C := hCk.hm
  C0 := C * rowC m
  C1 := C * rowC m
  C2 := C * rowC m
  hC0 := mul_nonneg R.C_nonneg (zero_le_one.trans (one_le_rowC R.hm))
  hC1 := mul_nonneg R.C_nonneg (zero_le_one.trans (one_le_rowC R.hm))
  hC2 := mul_nonneg R.C_nonneg (zero_le_one.trans (one_le_rowC R.hm))
  C_M := 5 * (C * rowC m)
  hC_M := R.C_nonneg.trans (R.cM_le le_rfl)
  C_hist := 5 * (C * rowC m)
  hC_hist := R.C_nonneg.trans (R.cM_le le_rfl)
  C_cov := Cc
  hC_cov := hCk.hC
  K_zero x y := by rw [R.K_zero, lap_apply]
  K_symm h x y := by rw [← neg_sub y x, ← star_apply, R.K_star]
  C_symm := hCk.symm
  KP_eq_Qstar_Knext h x y := R.f_KP h x y
  I_sub_QP_eq_Knext h w y := R.f_QP h w y
  KC_plus_QstarQC_eq_I h x y := hCk.inv h x y
  XstarX_eq_K h x y := R.f_XX h x y
  completion_4_7 h e₁ e₂ := R.f_47 h e₁ e₂
  completion_4_8_u h e x := R.f_48 h e x
  completion_4_8_V _ _ _ := rfl
  completion_4_9_fine h f y := R.f_49 h f y
  completion_4_9_coarse h w y := by rw [R.f_QP]; exact R.f_XX (h + 1) w y
  completion_4_10 h s y := R.f_410 h s y
  P_row_bounds h := R.P_rows h
  M_asym_bounds h := by
    refine ⟨fun e₁ x S => ?_, fun e₂ y S => ?_, fun e₁ x δ hδ S => ?_, fun e₁ x δ₁ hδ₁ δ₂ hδ₂ S => ?_, fun w S => ?_, fun ez S => ?_, fun sy S => ?_⟩
    · exact (R.row_n (s := 1) (f := fun i => n h e₁ i) (fun i => ((R.n_sm e₁ i).1 h).pt) le_rfl x S).trans (le_of_eq (by rw [pow_one]))
    · exact R.col_n (f := fun i => n h i e₂) (fun i => ((R.n_sm i e₂).1 h).pt) le_rfl y S
    · obtain ⟨k, rfl⟩ := mem_steps hδ
      simp only [shift_one]
      exact R.row_n (s := 2) (f := fun i => dd k * n h e₁ i) (fun i => ((R.n_sm e₁ i).1 h).pt_one k) le_rfl x S
    · obtain ⟨k, rfl⟩ := mem_steps hδ₁
      obtain ⟨l, rfl⟩ := mem_steps hδ₂
      simp only [shift_two]
      exact R.row_n (s := 3) (f := fun i => dd k * (dd l * n h e₁ i)) (fun i => ((R.n_sm e₁ i).1 h).pt_two k l) le_rfl x S
    · simp only [nrm_int']
      refine (sum_fin_prod_le (fun _ => by positivity) (fun i S' =>
        (((R.X_bd i).1 (h + 1)).mono R.half_le le_rfl).col w S') S).trans ?_
      exact R.row_le 4 (by norm_num) R.const_le
    · simp only [nrm_int']
      exact ((((R.X_bd ez.1).1 (h + 1)).mono R.half_le le_rfl).row ez.2 S).trans (R.cM_le le_rfl)
    · simp only [nrm_int']
      refine (sum_fin_prod_le (fun _ => by positivity) (fun i S' =>
        (((R.ν_bd sy.1 i).1 h).mono R.half_le le_rfl).row' sy.2 S') S).trans ?_
      exact R.row_le 4 (by norm_num) R.const_le
  history_diff_bounds h h' hh := by
    refine ⟨fun x S => R.hist_P h h' hh x S, fun x S => ?_⟩
    simp only [nrm_int', ← sub_apply]
    rw [← pow_eq_zpow]
    exact (((R.K_bd.2 h h' hh).mono R.half_le le_rfl).row' x S).trans (R.hist_scale h (R.cM_le le_rfl))
  C_decay h x y := by rw [nrm_int']; exact hCk.decay h x y
  P_constant_one := R.pi_one
  P_affine_x := R.pi_aff1
  P_affine_y := R.pi_aff2
  c0 := c0
  hc0 := R.hc0
  hc0_le_one := R.hc1
  ell h j k a := ell h j k a
  X_direct h k u v := Xk_direct c0 (ell h) k u v
  X_aux h j u v := Xk_aux c0 (ell h) j u v
  ell_zero j k a := by
    rw [R.ell_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hjk : j = k
    · simp only [hjk, ite_true, true_and, mul_one, cst_apply]; rfl
    · simp [hjk]
  ell_moment h j k S := by
    simp only [nrm_int]
    exact (((R.ell_bd j k).1 h).mono R.half_le le_rfl S).trans (R.cM_le le_rfl)
  ell_history h h' hh j k S := by
    simp only [nrm_int, ← sub_apply]
    rw [← pow_eq_zpow]
    exact (((R.ell_bd j k).2 h h' hh).mono R.half_le le_rfl S).trans (R.hist_scale h (R.cM_le le_rfl))
  N_col_moment h ez S := by
    simp only [nrm_int']
    refine (sum_fin_prod_le (fun _ => by positivity) (fun i S' =>
      (((R.ν_bd i ez.1).1 h).mono R.half_le le_rfl).col' ez.2 S') S).trans ?_
    exact R.row_le 5 le_rfl R.const_le
  MN_history h h' hh := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero R.hL
    have hr := (zero_le_one.trans (one_le_rowC R.hm))
    have hC := R.C_nonneg
    have hLi := (inv_nat_mem L).2
    refine ⟨fun e₁ x S => ?_, fun e₂ y S => ?_, fun sy S => ?_, fun ez S => ?_⟩
    · simp only [← sub_apply]
      rw [← pow_eq_zpow]
      refine (sum_fin_prod_le (fun _ => by positivity) (fun i S' =>
        coarse_sum R.hL R.hm ((R.n_sm e₁ i).2 h h' hh).pt x S') S).trans ?_
      have h1 := R.row_le 4 (by norm_num) (le_refl (C * rowC m))
      calc ((4 : ℕ) : ℝ) * (C * (1 / (L : ℝ)) ^ h * (1 / (L : ℝ)) ^ 1 * rowC m)
          = ((4 : ℕ) : ℝ) * (C * rowC m) * (1 / (L : ℝ)) ^ h * (1 / (L : ℝ)) := by ring
        _ ≤ ((4 : ℕ) : ℝ) * (C * rowC m) * (1 / (L : ℝ)) ^ h * 1 := mul_le_mul_of_nonneg_left hLi (by positivity)
        _ ≤ _ := by rw [mul_one]; exact R.hist_scale h h1
    · simp only [← sub_apply]
      rw [← pow_eq_zpow]
      refine (sum_fin_prod_le (fun _ => by positivity) (fun i S' =>
        fine_sum R.hL R.hm ((R.n_sm i e₂).2 h h' hh).pt y S') S).trans ?_
      have h1 := R.row_le 4 (by norm_num) (le_refl (C * rowC m))
      calc ((4 : ℕ) : ℝ) * (C * (1 / (L : ℝ)) ^ h * (1 / (L : ℝ)) ^ 1 * rowC m * (L : ℝ) ^ 2)
          = ((4 : ℕ) : ℝ) * (C * rowC m) * (1 / (L : ℝ)) ^ h * L := by field_simp
        _ ≤ 5 * (C * rowC m) * (1 / (L : ℝ)) ^ h * L := mul_le_mul_of_nonneg_right (R.hist_scale h h1) hL0.le
        _ = _ := by ring
    · simp only [nrm_int', ← sub_apply]
      rw [← pow_eq_zpow]
      refine (sum_fin_prod_le (fun _ => by positivity) (fun i S' =>
        (((R.ν_bd sy.1 i).2 h h' hh).mono R.half_le le_rfl).row' sy.2 S') S).trans ?_
      rw [← mul_assoc]; exact R.hist_scale h (R.row_le 4 (by norm_num) R.const_le)
    · simp only [nrm_int', ← sub_apply]
      rw [← pow_eq_zpow]
      refine (sum_fin_prod_le (fun _ => by positivity) (fun i S' =>
        (((R.ν_bd i ez.1).2 h h' hh).mono R.half_le le_rfl).col' ez.2 S') S).trans ?_
      rw [← mul_assoc]; exact R.hist_scale h (R.row_le 5 le_rfl R.const_le)
  M_translation h e₁ e₂ x y a := by
    congr 1
    ext <;> simp [pos] <;> ring
  N_translation h s e w y a := by
    congr 1
    ext <;> simp

end RingFam

end BKer

end PCMMassGap
