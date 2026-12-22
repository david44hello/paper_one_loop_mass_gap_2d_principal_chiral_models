-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorCovarExt30B
public import PCMMassGap.Proofs.SectionThreeGasSectorCovarFacts30B
public import PCMMassGap.Proofs.SectionThreeGasSectorDet30B
import Mathlib

/-!
# Sector identity: from facts on the exterior to `SecWin`

`v1.tex` lines 1017-1042, `[SharpO4, (5.18)-(5.21)]`. The matrices of a pattern are extensions by zero of matrices on
the exterior. So `ratioMat` on all sites is `C_s⁻¹ - A`, the quadratic letters are small, and the two parts of the
determinant add up.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### Generic lemmas for every decision procedure of equality -/

section Inst

variable {A : Type*} [Fintype A] [inst : DecidableEq A]

theorem secr_unit_inst (E : Matrix A A ℝ) {ρ : ℝ} (hρ1 : ρ < 1) (hE : ∀ x, ∑ y, |E x y| ≤ ρ) :
    IsUnit (1 + E).det := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact secw_unit E hρ1 hE

theorem secr_ratio_eq_inst (E B : Matrix A A ℝ) (h : IsUnit (1 + E).det) :
    ((1 + E)⁻¹ - 1) * B = -(E * B) - E * (((1 + E)⁻¹ - 1) * B) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact secw_ratio_eq E B h

theorem secr_moeb_inst (E B : Matrix A A ℝ) {ρ a : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hE : SecrNorm E ρ)
    (hB : SecrNorm B a) (z : A → ℝ) :
    ∑ J, ∑ x, ∑ y, |moeb (fun I => (((1 + cutMat I E)⁻¹ - 1) * cutMat I B) x y) J| * (|z x| * |z y|) ≤
      ρ * a / (1 - ρ) * ∑ x, z x ^ 2 := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact sec_moeb_ratio E B hρ hρ1 hE.1 hE.2 hB.1 hB.2 z

/-- The determinant formula `sec_logdet`. -/
theorem secr_logdet_inst (C : Matrix A A ℝ) (hC : C.PosDef)
    (Win : A → Finset A) (hW : ∀ x, x ∈ Win x)
    (hinv : ∀ u : ℝ, 0 < u → IsUnit ((C + u • (1 : Matrix A A ℝ)) *
      principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win).det) :
    Real.log C.det =
      (∑ x, ∫ u in Set.Ioi (0 : ℝ), ((1 + u)⁻¹ - principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win x x)) +
      -∫ u in Set.Ioi (0 : ℝ), (principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win *
        (((C + u • (1 : Matrix A A ℝ)) * principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win)⁻¹ - 1)).trace := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact sec_logdet C hC Win hW hinv

end Inst

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))

theorem secr_extend_norm {Hole : Finset (TorusSite (m * 𝒟.L))} {a : ℝ} (ha : 0 ≤ a)
    {B : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ} (h : SecrNorm B a) : SecrNorm (𝒟.extend m Hole B) a := by
  constructor
  · intro x
    by_cases hx : x ∈ Hole
    · simpa only [𝒟.secr_extend_left m B hx, abs_zero, Finset.sum_const_zero] using ha
    · rw [𝒟.secr_sum_ext m _ fun y hy => by rw [𝒟.secr_extend_right m B x hy, abs_zero]]
      refine le_trans (le_of_eq ?_) (h.1 ⟨x, (𝒟.secr_mem_ext m).mpr hx⟩)
      exact Finset.sum_congr rfl fun y _ => congrArg abs
        (𝒟.secr_extend_in m B ⟨x, (𝒟.secr_mem_ext m).mpr hx⟩ y)
  · intro y
    by_cases hy : y ∈ Hole
    · simpa only [𝒟.secr_extend_right m B _ hy, abs_zero, Finset.sum_const_zero] using ha
    · rw [𝒟.secr_sum_ext m _ fun x hx => by rw [𝒟.secr_extend_left m B hx y, abs_zero]]
      refine le_trans (le_of_eq ?_) (h.2 ⟨y, (𝒟.secr_mem_ext m).mpr hy⟩)
      exact Finset.sum_congr rfl fun x _ => congrArg abs
        (𝒟.secr_extend_in m B x ⟨y, (𝒟.secr_mem_ext m).mpr hy⟩)

/-- The residual `A C_s - 1` as an extension. -/
theorem secr_resid_extend : 𝒟.quadMat m Pt * 𝒟.winCov m Pt - 𝒟.extId m Pt =
    𝒟.extend m (𝒟.hole m Pt) (𝒟.secrQuad m Pt * 𝒟.exCov m Pt - 1) := by
  rw [𝒟.secr_quad_extend, 𝒟.secr_cov_extend, 𝒟.secr_extend_one, 𝒟.secr_extend_mul, 𝒟.secr_extend_sub]

/-- On all sites `ratioMat` is `C_s⁻¹ - A` on the exterior. -/
theorem secr_ratio_univ (h : IsUnit (𝒟.secrQuad m Pt * 𝒟.exCov m Pt).det) :
    𝒟.ratioMat m Pt Finset.univ = 𝒟.extend m (𝒟.hole m Pt) ((𝒟.exCov m Pt)⁻¹ - 𝒟.secrQuad m Pt) := by
  have hQ : IsUnit (𝒟.secrQuad m Pt).det := by
    rw [Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h1 : ((𝒟.secrQuad m Pt * 𝒟.exCov m Pt)⁻¹ - 1) * 𝒟.secrQuad m Pt = (𝒟.exCov m Pt)⁻¹ - 𝒟.secrQuad m Pt := by
    rw [Matrix.mul_inv_rev, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ,
      Matrix.mul_one]
  unfold ratioMat
  rw [secr_cut_univ, secr_cut_univ, 𝒟.secr_resid_extend, 𝒟.secr_extend_inv m _ (by rwa [add_sub_cancel]),
    add_sub_cancel, 𝒟.secr_quad_extend, 𝒟.secr_extend_mul, h1]

/-- The quadratic letters add up to `Z · (C_s⁻¹ - A) Z / 2`. -/
theorem secr_quad_sum (h : IsUnit (𝒟.secrQuad m Pt * 𝒟.exCov m Pt).det) (Z : Field M m 𝒟.L) :
    1 / 2 * ∑ x, ∑ y, 𝒟.ratioMat m Pt Finset.univ x y * ∑ a, Z (x, a) * Z (y, a) =
      1 / 2 * 𝒟.exQuad m Pt Z - 1 / 2 * ∑ x, ∑ y, 𝒟.quadMat m Pt x y * ∑ a, Z (x, a) * Z (y, a) := by
  rw [𝒟.secr_ratio_univ m Pt h, 𝒟.secr_quad_extend, 𝒟.secr_extend_sum m _ fun x y => ∑ a, Z (x, a) * Z (y, a),
    𝒟.secr_extend_sum m _ fun x y => ∑ a, Z (x, a) * Z (y, a), exQuad, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [Matrix.sub_apply, sub_mul]

/-! ### The quadratic letters are small -/

theorem secr_ratio_right (I : Finset (TorusSite (m * 𝒟.L))) (x : TorusSite (m * 𝒟.L)) {y : TorusSite (m * 𝒟.L)}
    (hy : y ∈ 𝒟.hole m Pt) : 𝒟.ratioMat m Pt I x y = 0 := by
  unfold ratioMat
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun z _ => by simp [cutMat, 𝒟.secr_quad_right m Pt z hy]

theorem secr_ratio_left {ρ : ℝ} (hρ1 : ρ < 1)
    (hE : ∀ x, ∑ y, |(𝒟.quadMat m Pt * 𝒟.winCov m Pt - 𝒟.extId m Pt) x y| ≤ ρ) (I : Finset (TorusSite (m * 𝒟.L)))
    {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.hole m Pt) (y : TorusSite (m * 𝒟.L)) : 𝒟.ratioMat m Pt I x y = 0 := by
  have hu : IsUnit (1 + cutMat I (𝒟.quadMat m Pt * 𝒟.winCov m Pt - 𝒟.extId m Pt)).det := secr_unit_inst _ hρ1 fun a =>
    (Finset.sum_le_sum fun b _ => by
      simp only [cutMat, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · simp).trans (hE a)
  have h0 : ∀ z, cutMat I (𝒟.quadMat m Pt * 𝒟.winCov m Pt - 𝒟.extId m Pt) x z = 0 := fun z => by
    rw [𝒟.secr_resid_extend]
    simp [cutMat, 𝒟.secr_extend_left m _ hx z]
  unfold ratioMat
  rw [secr_ratio_eq_inst _ _ hu, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp [h0]

/-- One quadratic letter as a sum over the colors, with the field restricted to the exterior. -/
theorem secr_quadAt_le {ρ : ℝ} (hρ1 : ρ < 1)
    (hE : ∀ x, ∑ y, |(𝒟.quadMat m Pt * 𝒟.winCov m Pt - 𝒟.extId m Pt) x y| ≤ ρ) (Z : Field M m 𝒟.L)
    (J : Finset (TorusSite (m * 𝒟.L))) :
    |𝒟.quadAt m Pt Z J| ≤ 1 / 2 * ∑ a, ∑ x, ∑ y, |moeb (fun I => 𝒟.ratioMat m Pt I x y) J| *
      (|if x ∈ 𝒟.hole m Pt then 0 else Z (x, a)| * |if y ∈ 𝒟.hole m Pt then 0 else Z (y, a)|) := by
  have hpt : ∀ x y, |moeb (fun I => 𝒟.ratioMat m Pt I x y) J * ∑ a, Z (x, a) * Z (y, a)| ≤
      ∑ a, |moeb (fun I => 𝒟.ratioMat m Pt I x y) J| *
        (|if x ∈ 𝒟.hole m Pt then 0 else Z (x, a)| * |if y ∈ 𝒟.hole m Pt then 0 else Z (y, a)|) := by
    intro x y
    by_cases hx : x ∈ 𝒟.hole m Pt
    · have h0 : moeb (fun I => 𝒟.ratioMat m Pt I x y) J = 0 := by
        simp [moeb, 𝒟.secr_ratio_left m Pt hρ1 hE _ hx y]
      simp [h0]
    by_cases hy : y ∈ 𝒟.hole m Pt
    · have h0 : moeb (fun I => 𝒟.ratioMat m Pt I x y) J = 0 := by
        simp [moeb, 𝒟.secr_ratio_right m Pt _ x hy]
      simp [h0]
    simp only [hx, hy, ite_false]
    rw [abs_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => abs_mul _ _)
  unfold quadAt
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc _ ≤ ∑ x, ∑ y, |moeb (fun I => 𝒟.ratioMat m Pt I x y) J * ∑ a, Z (x, a) * Z (y, a)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, ∑ a, |moeb (fun I => 𝒟.ratioMat m Pt I x y) J| *
        (|if x ∈ 𝒟.hole m Pt then 0 else Z (x, a)| * |if y ∈ 𝒟.hole m Pt then 0 else Z (y, a)|) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = _ := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M.dim)))]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- The square of the exterior field. -/
theorem secr_sq (Z : Field M m 𝒟.L) :
    ∑ a, ∑ x, (if x ∈ 𝒟.hole m Pt then 0 else Z (x, a)) ^ 2 = 𝒟.exSq m Pt Z := by
  unfold exSq
  rw [Finset.sum_comm (s := (Finset.univ : Finset (𝒟.SecExt m Pt)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [𝒟.secr_sum_ext m _ fun x (hx : x ∈ 𝒟.hole m Pt) => by simp [hx]]
  exact Finset.sum_congr rfl fun x _ => by rw [ite_eq_right ((𝒟.secr_mem_ext m).mp x.2)]

/-- All quadratic letters together are far below the Gaussian weight. -/
theorem secr_small (h : SecrFacts (𝒟.exCov m Pt) (𝒟.secrQuad m Pt)) :
    ∃ κ : ℝ, 0 ≤ κ ∧ (∀ Z : Field M m 𝒟.L, ∑ J, |𝒟.quadAt m Pt Z J| ≤ κ * 𝒟.exSq m Pt Z) ∧
      ∀ Z : Field M m 𝒟.L, 4 * κ * 𝒟.exSq m Pt Z ≤ 𝒟.exQuad m Pt Z := by
  obtain ⟨ρ, a', κ, hρ, hρ1, ha, hκ, hE, hB, hle, hlow⟩ := h.ratio
  have hE' : SecrNorm (𝒟.quadMat m Pt * 𝒟.winCov m Pt - 𝒟.extId m Pt) ρ := by
    rw [𝒟.secr_resid_extend]; exact 𝒟.secr_extend_norm m hρ hE
  have hB' : SecrNorm (𝒟.quadMat m Pt) a' := by
    rw [𝒟.secr_quad_extend]; exact 𝒟.secr_extend_norm m ha hB
  have hsq : ∀ Z : Field M m 𝒟.L, 0 ≤ 𝒟.exSq m Pt Z := fun Z =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  refine ⟨κ, hκ, fun Z => ?_, fun Z => ?_⟩
  · set z : Fin M.dim → TorusSite (m * 𝒟.L) → ℝ := fun a x => if x ∈ 𝒟.hole m Pt then 0 else Z (x, a) with hz
    calc ∑ J, |𝒟.quadAt m Pt Z J|
        ≤ ∑ J, 1 / 2 * ∑ a, ∑ x, ∑ y, |moeb (fun I => 𝒟.ratioMat m Pt I x y) J| * (|z a x| * |z a y|) :=
          Finset.sum_le_sum fun J _ => 𝒟.secr_quadAt_le m Pt hρ1 hE'.1 Z J
      _ = 1 / 2 * ∑ a, ∑ J, ∑ x, ∑ y, |moeb (fun I => 𝒟.ratioMat m Pt I x y) J| * (|z a x| * |z a y|) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 1 / 2 * ∑ a, ρ * a' / (1 - ρ) * ∑ x, z a x ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
          exact secr_moeb_inst _ _ hρ hρ1 hE' hB' (z a)
      _ = 1 / 2 * (ρ * a' / (1 - ρ)) * 𝒟.exSq m Pt Z := by
          rw [← Finset.mul_sum, 𝒟.secr_sq m Pt Z, mul_assoc]
      _ ≤ κ * 𝒟.exSq m Pt Z := mul_le_mul_of_nonneg_right hle (hsq Z)
  · have h1 : 𝒟.exQuad m Pt Z = ∑ a, ∑ x : 𝒟.SecExt m Pt, ∑ y : 𝒟.SecExt m Pt,
        Z (x.1, a) * (𝒟.exCov m Pt)⁻¹ x y * Z (y.1, a) := by
      unfold exQuad
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M.dim)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M.dim)))]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h2 : 𝒟.exSq m Pt Z = ∑ a, ∑ x : 𝒟.SecExt m Pt, Z (x.1, a) ^ 2 := Finset.sum_comm
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hlow fun x => Z (x.1, a)

/-! ### The determinant -/

/-- The two parts of the determinant. -/
theorem secr_logdet (hC : (𝒟.exCov m Pt).PosDef)
    (hinv : ∀ u : ℝ, 0 < u → IsUnit ((𝒟.exCov m Pt + u • (1 : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ)) *
      𝒟.secrRes m Pt u).det) :
    Real.log (𝒟.exCov m Pt).det = ∑ x, 𝒟.detLead m Pt x + 𝒟.detRest m Pt Finset.univ := by
  have hW : ∀ x : 𝒟.SecExt m Pt, x ∈ holeExtWindow m 𝒟.L (𝒟.hole m Pt) (𝒟.R : ℝ) x := fun x => by
    simp [holeExtWindow, torusL1Dist_self]
  rw [secr_logdet_inst (𝒟.exCov m Pt) hC (holeExtWindow m 𝒟.L (𝒟.hole m Pt) (𝒟.R : ℝ)) hW hinv]
  congr 1
  · rw [𝒟.secr_sum_ext m _ fun x (hx : x ∈ 𝒟.hole m Pt) => by simp [detLead, hx]]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [detLead, ite_eq_right ((𝒟.secr_mem_ext m).mp x.2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [𝒟.secr_res_extend, 𝒟.secr_extend_in]
    rfl
  · unfold detRest
    refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_)
    have hu' : (0 : ℝ) < u := hu
    have h1 := hinv u hu'
    rw [secr_cut_univ, secr_cut_univ, 𝒟.secr_res_extend, 𝒟.secr_cov_extend, 𝒟.secr_extend_one, 𝒟.secr_extend_smul,
      𝒟.secr_extend_add, 𝒟.secr_extend_mul, 𝒟.secr_extend_sub, 𝒟.secr_extend_inv m _ (by rwa [add_sub_cancel]),
      add_sub_cancel, 𝒟.secr_extend_mul, 𝒟.secr_extend_trace]
    rfl

/-- **The window facts from the facts on the exterior.** -/
theorem secr_win (h : ∀ Pt, SecrFacts (𝒟.exCov m Pt) (𝒟.secrQuad m Pt))
    (hinv : ∀ Pt, ∀ u : ℝ, 0 < u → IsUnit ((𝒟.exCov m Pt + u • (1 : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ)) *
      𝒟.secrRes m Pt u).det) : 𝒟.SecWin m where
  pos Pt := (h Pt).pos
  quad Pt Z := by
    obtain ⟨ρ, a, κ, -, hρ1, -, -, hE, -⟩ := (h Pt).ratio
    refine 𝒟.secr_quad_sum m Pt ?_ Z
    have h1 : IsUnit (1 + (𝒟.secrQuad m Pt * 𝒟.exCov m Pt - 1)).det := secr_unit_inst _ hρ1 hE.1
    rwa [add_sub_cancel] at h1
  small Pt := 𝒟.secr_small m Pt (h Pt)
  logdet Pt := 𝒟.secr_logdet m Pt (h Pt).pos (hinv Pt)

end GasData

end PCMMassGap
