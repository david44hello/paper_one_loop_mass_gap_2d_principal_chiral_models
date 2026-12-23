-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSlotsDef30B
public import PCMMassGap.Proofs.SectionThreeOrbitLists30B
import Mathlib

/-!
# Section 3, the canonical orbit: the value of the substituted packets

`v1.tex` lines 1190-1225.

* `slq_form_hasSum`: the form of one packet in the field `P_h Y` is a quadratic form in `Y` with the kernel `quadSubstKernel`.
* `slq_value`: the substituted packets are the quadratic form of the list with the coefficients `fullQuadSubstCoeff`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Sums over the kernel -/

section Sums

variable {P : LatticeSite → LatticeSite → ℝ} {b : ℝ}

lemma slq_diff_sum (hP : ∀ (x : LatticeSite) (S : Finset LatticeSite), ∑ y ∈ S, |P x y| ≤ b) (o r : LatticeSite)
    (S : Finset LatticeSite) : ∑ y ∈ S, |substKerDiff P o r y| ≤ 2 * b := by
  calc _ ≤ ∑ y ∈ S, (|P (o.1 + r.1, o.2 + r.2) y| + |P o y|) := Finset.sum_le_sum fun y _ => abs_sub _ _
    _ ≤ b + b := by rw [Finset.sum_add_distrib]; exact add_le_add (hP _ S) (hP _ S)
    _ = _ := by ring

lemma slq_prod_sum {f g : LatticeSite → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf : ∀ S : Finset LatticeSite, ∑ y ∈ S, |f y| ≤ a)
    (hg : ∀ S : Finset LatticeSite, ∑ y ∈ S, |g y| ≤ a) (S : Finset (LatticeSite × LatticeSite)) :
    ∑ uu ∈ S, |f uu.1 * g uu.2| ≤ a * a := by
  classical
  calc _ ≤ ∑ uu ∈ S.image Prod.fst ×ˢ S.image Prod.snd, |f uu.1 * g uu.2| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun uu hu => Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩) fun _ _ _ => abs_nonneg _
    _ = (∑ y ∈ S.image Prod.fst, |f y|) * ∑ y ∈ S.image Prod.snd, |g y| := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
        simp only [abs_mul]
    _ ≤ _ := mul_le_mul (hf _) (hg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _) ha

/-- The kernel at the anchor `0`. -/
lemma slq_kernel_zero (P : LatticeSite → LatticeSite → ℝ) (o : LatticeSite) (rs uu : LatticeSite × LatticeSite) :
    quadSubstKernel P (0, 0) o rs uu =
      (1 / 8 : ℝ) * ∑ g : Fin 8, substKerDiff P o (squareSym g rs.1) uu.1 * substKerDiff P o (squareSym g rs.2) uu.2 -
        lst_dot rs * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, substKerDiff P o e uu.1 * substKerDiff P o e uu.2) := by
  unfold quadSubstKernel lst_dot
  simp only [zero_add]
  rw [mul_assoc]

lemma slq_card_steps : (unitSteps2D.card : ℝ) = 4 := by
  have : unitSteps2D.card = 4 := by decide
  rw [this]; norm_num

lemma slq_kernel_sum (hb : 0 ≤ b) (hP : ∀ (x : LatticeSite) (S : Finset LatticeSite), ∑ y ∈ S, |P x y| ≤ b)
    (o : LatticeSite) (rs : LatticeSite × LatticeSite) (S : Finset (LatticeSite × LatticeSite)) :
    ∑ uu ∈ S, |quadSubstKernel P (0, 0) o rs uu| ≤ (1 + |lst_dot rs|) * (2 * b * (2 * b)) := by
  have h2b : 0 ≤ 2 * b := by linarith
  have hd := fun r => slq_diff_sum hP o r
  have h1 : ∑ uu ∈ S, ∑ g : Fin 8, |substKerDiff P o (squareSym g rs.1) uu.1 * substKerDiff P o (squareSym g rs.2) uu.2| ≤
      8 * (2 * b * (2 * b)) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun g _ => slq_prod_sum h2b (hd _) (hd _) S).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have h2 : ∑ uu ∈ S, ∑ e ∈ unitSteps2D, |substKerDiff P o e uu.1 * substKerDiff P o e uu.2| ≤ 4 * (2 * b * (2 * b)) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun e _ => slq_prod_sum h2b (hd _) (hd _) S).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, slq_card_steps]
  have ha := abs_nonneg (lst_dot rs)
  calc _ ≤ ∑ uu ∈ S, ((1 / 8 : ℝ) * ∑ g : Fin 8, |substKerDiff P o (squareSym g rs.1) uu.1 *
            substKerDiff P o (squareSym g rs.2) uu.2| +
          |lst_dot rs| * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, |substKerDiff P o e uu.1 * substKerDiff P o e uu.2|)) :=
        Finset.sum_le_sum fun uu _ => by
          rw [slq_kernel_zero]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ha
    _ = (1 / 8 : ℝ) * ∑ uu ∈ S, ∑ g : Fin 8, |substKerDiff P o (squareSym g rs.1) uu.1 *
            substKerDiff P o (squareSym g rs.2) uu.2| +
          |lst_dot rs| * ((1 / 4 : ℝ) * ∑ uu ∈ S, ∑ e ∈ unitSteps2D, |substKerDiff P o e uu.1 * substKerDiff P o e uu.2|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / 8 : ℝ) * (8 * (2 * b * (2 * b))) + |lst_dot rs| * ((1 / 4 : ℝ) * (4 * (2 * b * (2 * b)))) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) ha)
    _ = _ := by ring

end Sums

/-! ### 2. Sites of a block -/

lemma slq_block_sum {L : ℕ} (f : LatticeSite → ℝ) :
    ∑ p : Fin L × Fin L, f (bSite L 0 p) = ∑ o ∈ blockAnchorSites L (0, 0), f o := by
  have hb : ∀ p : Fin L × Fin L, bSite L 0 p = ((p.1.val : ℤ), (p.2.val : ℤ)) := fun p => by
    unfold bSite latAdd latScale
    simp
  refine Finset.sum_bij (fun p _ => bSite L 0 p) (fun p _ => ?_) (fun p _ q _ h => ?_) (fun o ho => ?_) fun _ _ => rfl
  · rw [hb]
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ?_, Finset.mem_Ico.mpr ?_⟩ <;> simp only [mul_zero, zero_add, mul_one] <;> omega
  · simp only [hb, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · obtain ⟨h1, h2, h3, h4⟩ := mem_blockAnchorSites ho
    simp only [mul_zero, zero_add, mul_one] at h1 h2 h3 h4
    refine ⟨(⟨o.1.toNat, by omega⟩, ⟨o.2.toNat, by omega⟩), Finset.mem_univ _, ?_⟩
    rw [hb]
    exact Prod.ext (by simp only; omega) (by simp only; omega)

/-! ### 3. Values -/

section Value

variable {L : ℕ} {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {h : ℕ} {M : PCMGroupRep} {σ R : ℝ}
  {Y : CLeg M.dim → ℝ}

lemma slq_P_row (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, |fam.P h x y| ≤ fam.C0 := by
  refine (Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le ?_))).trans
    ((fam.P_row_bounds h).1 x S)
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma slq_field_summable {f : LatticeSite → ℝ} {b : ℝ} (hf : ∀ S : Finset LatticeSite, ∑ y ∈ S, |f y| ≤ b)
    (hY : ∀ y, |Y y| ≤ R) (a : Fin M.dim) : Summable fun y : LatticeSite => ‖f y * Y (y, a)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_)
    ((summable_of_sum_le (fun y => abs_nonneg (f y)) hf).mul_right R)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hY _) (abs_nonneg _)

lemma slq_dif_hasSum (hY : ∀ y, |Y y| ≤ R) (o r : LatticeSite) (a : Fin M.dim) :
    HasSum (fun y => substKerDiff (fam.P h) o r y * Y (y, a)) (slt_dif fam h Y o r a) := by
  have h1 := (slq_field_summable (slq_P_row fam h (latAdd o r)) hY a).of_norm.hasSum
  have h2 := (slq_field_summable (slq_P_row fam h o) hY a).of_norm.hasSum
  refine (lst_hasSum_congr fun y => ?_).mpr (h1.sub h2)
  rw [← sub_mul]; rfl

/-- **One packet in the field `P_h Y`.** -/
lemma slq_form_hasSum (hY : ∀ y, |Y y| ≤ R) (o : LatticeSite) (rs : LatticeSite × LatticeSite) :
    HasSum (fun uu : LatticeSite × LatticeSite => quadSubstKernel (fam.P h) (0, 0) o rs uu * ∑ a, Y (uu.1, a) * Y (uu.2, a))
      (slt_form fam h Y o rs) := by
  have hd := fun r (a : Fin M.dim) => slq_dif_hasSum (fam := fam) (h := h) hY o r a
  have hn := fun r (a : Fin M.dim) => slq_field_summable (slq_diff_sum (slq_P_row fam h) o r) hY a
  have hm : ∀ r s (a : Fin M.dim), HasSum (fun uu : LatticeSite × LatticeSite =>
      (substKerDiff (fam.P h) o r uu.1 * Y (uu.1, a)) * (substKerDiff (fam.P h) o s uu.2 * Y (uu.2, a)))
      (slt_dif fam h Y o r a * slt_dif fam h Y o s a) := fun r s a =>
    (hd r a).mul (hd s a) (summable_mul_of_summable_norm (hn r a) (hn s a))
  have h1 := (hasSum_sum fun (g : Fin 8) (_ : g ∈ Finset.univ) => hasSum_sum fun (a : Fin M.dim) (_ : a ∈ Finset.univ) =>
    hm (squareSym g rs.1) (squareSym g rs.2) a).mul_left (1 / 8 : ℝ)
  have h2 := ((hasSum_sum fun (e : LatticeSite) (_ : e ∈ unitSteps2D) => hasSum_sum fun (a : Fin M.dim) (_ : a ∈ Finset.univ) =>
    hm e e a).mul_left (1 / 4 : ℝ)).mul_left (lst_dot rs)
  have h3 : slt_form fam h Y o rs = (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, slt_dif fam h Y o (squareSym g rs.1) a *
      slt_dif fam h Y o (squareSym g rs.2) a -
        lst_dot rs * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, slt_dif fam h Y o e a * slt_dif fam h Y o e a) := by
    unfold slt_form
    simp only [sq]; rfl
  rw [h3]
  refine (lst_hasSum_congr fun uu => ?_).mpr (h1.sub h2)
  have h4 : ∀ r s, ∑ a : Fin M.dim, (substKerDiff (fam.P h) o r uu.1 * Y (uu.1, a)) *
      (substKerDiff (fam.P h) o s uu.2 * Y (uu.2, a)) =
        substKerDiff (fam.P h) o r uu.1 * substKerDiff (fam.P h) o s uu.2 * ∑ a, Y (uu.1, a) * Y (uu.2, a) := fun r s => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [slq_kernel_zero]
  simp only [h4, ← Finset.sum_mul]
  ring

/-- The double sum over the packets and the letters converges. -/
lemma slq_joint (hσ : 0 ≤ σ) (hY : ∀ y, |Y y| ≤ R) (o : LatticeSite) (c : FullQuadCoeffSpace σ) :
    Summable (Function.uncurry fun (rs uu : LatticeSite × LatticeSite) =>
      c.coeff rs * (quadSubstKernel (fam.P h) (0, 0) o rs uu * ∑ a, Y (uu.1, a) * Y (uu.2, a))) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (hY ((0, 0), ⟨0, M.dim_pos⟩))
  have hC0 := fam.hC0
  have hyy : ∀ uu : LatticeSite × LatticeSite, |∑ a : Fin M.dim, Y (uu.1, a) * Y (uu.2, a)| ≤ M.dim * (R * R) := fun uu => by
    calc _ ≤ ∑ a : Fin M.dim, |Y (uu.1, a) * Y (uu.2, a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin M.dim, R * R := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]; exact mul_le_mul (hY _) (hY _) (abs_nonneg _) hR
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set K : ℝ := 2 * fam.C0 * (2 * fam.C0) * (M.dim * (R * R)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hS : ∀ rs (S : Finset (LatticeSite × LatticeSite)), ∑ uu ∈ S, ‖c.coeff rs * (quadSubstKernel (fam.P h) (0, 0) o rs uu *
      ∑ a, Y (uu.1, a) * Y (uu.2, a))‖ ≤ (|c.coeff rs| * quadPacketWeight σ rs) * (2 * K) := fun rs S => by
    calc _ ≤ ∑ uu ∈ S, |c.coeff rs| * (M.dim * (R * R)) * |quadSubstKernel (fam.P h) (0, 0) o rs uu| :=
          Finset.sum_le_sum fun uu _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, mul_comm |quadSubstKernel _ _ _ _ _|]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hyy uu) (abs_nonneg _)) (abs_nonneg _)
      _ ≤ |c.coeff rs| * (M.dim * (R * R)) * ((1 + |lst_dot rs|) * (2 * fam.C0 * (2 * fam.C0))) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (slq_kernel_sum hC0 (slq_P_row fam h) o rs S) (by positivity)
      _ = |c.coeff rs| * (1 + |lst_dot rs|) * K := by rw [hK]; ring
      _ ≤ |c.coeff rs| * (2 * quadPacketWeight σ rs) * K := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hK0
          have h1 : 1 ≤ quadPacketWeight σ rs := le_trans (one_le_mul_of_one_le_of_one_le
            (Real.one_le_exp (mul_nonneg hσ (latDist_nonneg_oc _ _))) (Real.one_le_exp (mul_nonneg hσ (latDist_nonneg_oc _ _))))
            (lst_exp_le_qw hσ rs)
          linarith [lst_dot_le_qpw hσ rs]
      _ = _ := by ring
  refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun rs => ?_, ?_⟩)
  · exact summable_of_sum_le (fun _ => norm_nonneg _) (hS rs)
  · exact Summable.of_nonneg_of_le (fun rs => tsum_nonneg fun _ => norm_nonneg _)
      (fun rs => Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (hS rs)) (c.summable.mul_right (2 * K))

/-- **The substituted packets as a quadratic form** of the coarse field. -/
theorem slq_value (hσ : 0 ≤ σ) (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) (c Q : FullQuadCoeffSpace σ)
    (hQ : Q.coeff = fullQuadSubstCoeff L (fam.P h) (0, 0) fun _ => c) : slt_qua fam h c Y = lst_qval Q Y := by
  obtain ⟨R, hR⟩ := hY
  have hj := fun o => slq_joint (fam := fam) (h := h) hσ hR o c
  unfold slt_qua lst_qval
  rw [slq_block_sum fun o => ∑' rs : LatticeSite × LatticeSite, c.coeff rs * slt_form fam h Y o rs]
  have h1 : ∀ o, ∑' rs : LatticeSite × LatticeSite, c.coeff rs * slt_form fam h Y o rs =
      ∑' uu : LatticeSite × LatticeSite, ∑' rs : LatticeSite × LatticeSite,
        c.coeff rs * (quadSubstKernel (fam.P h) (0, 0) o rs uu * ∑ a, Y (uu.1, a) * Y (uu.2, a)) := fun o => by
    rw [(hj o).tsum_comm]
    exact tsum_congr fun rs => by rw [← (slq_form_hasSum hR o rs).tsum_eq, tsum_mul_left]
  have h2 : ∀ o, Summable fun uu : LatticeSite × LatticeSite => ∑' rs : LatticeSite × LatticeSite,
      c.coeff rs * (quadSubstKernel (fam.P h) (0, 0) o rs uu * ∑ a, Y (uu.1, a) * Y (uu.2, a)) := fun o => (hj o).prod_symm.prod
  simp only [h1]
  rw [← Summable.tsum_finsetSum fun o _ => h2 o, hQ]
  refine tsum_congr fun uu => ?_
  unfold fullQuadSubstCoeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun rs => by ring

end Value

end PCMMassGap
