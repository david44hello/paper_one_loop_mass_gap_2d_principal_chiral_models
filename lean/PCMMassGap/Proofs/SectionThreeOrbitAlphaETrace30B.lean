-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaEQuart30B
import all PCMMassGap.Proofs.PhysicalOrder2FullClosure30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the color trace of one contraction

The trace of `aleContr` over the colors is a sum with the two color constants `J = |∑ T_a²|²` and `W = ∑ |T_a T_b + T_b T_a|²`
(`ale_contr_trace`). With the covariance of the plane it is the list `quarticToQuadContr` (`ale_contr_bulk`), and the
covariance of the torus differs from it by a winding error (`ale_contr_cmp`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L}

/-! ### 1. Color sums -/

/-- One contraction with the colors traced out. -/
noncomputable def aleTr (J W : ℝ) (x : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ) : ℝ :=
  J * (x 0 * x 1 * D 2 3 + x 2 * x 3 * D 0 1) +
    W / 4 * (x 0 * x 2 * D 1 3 + x 1 * x 3 * D 0 2 + x 0 * x 3 * D 1 2 + x 1 * x 2 * D 0 3)

lemma ale_sum4 {d : ℕ} (G : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ a : Fin 4 → Fin d, G (a 0) (a 1) (a 2) (a 3) = ∑ p, ∑ q, ∑ r, ∑ s, G p q r s := by
  let e4 : (Fin 4 → Fin d) ≃ Fin d × Fin d × Fin d × Fin d :=
    { toFun := fun a => (a 0, a 1, a 2, a 3)
      invFun := fun t k => match k with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2
      left_inv := fun a => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [← e4.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  rfl

lemma ale_colors_pair (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∑ a : Fin 4 → Fin M.dim, aleS T a * ((if a 0 = a 1 then 1 else 0) * (if a 2 = a 3 then 1 else 0)) =
      lieCasimirSqNorm T := by
  have h1 := ale_sum4 fun p q r s : Fin M.dim => symQuarticTensor (T p) (T q) (T r) (T s) *
    ((if p = q then (1 : ℝ) else 0) * (if r = s then 1 else 0))
  refine h1.trans ?_
  have h2 : ∀ p r : Fin M.dim, symQuarticTensor (T p) (T p) (T r) (T r) = frobInner (T p ^ 2) (T r ^ 2) := fun p r => by
    unfold symQuarticTensor
    rw [symProd_self_pfc, symProd_self_pfc]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_univ, ite_true, h2]
  unfold lieCasimirSqNorm frobNormSq lieCasimirMat
  rw [frobInner_sum_left_sff]
  exact Finset.sum_congr rfl fun p _ => (frobInner_sum_right_sff _ _ _).symm

lemma ale_symProd_norm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (symProd A B) (symProd A B) = frobNormSq (A * B + B * A) / 4 := by
  unfold symProd frobNormSq
  rw [frobInner_smul_left_sff, frobInner_smul_right_sff]; ring

lemma ale_colors_cross (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∑ a : Fin 4 → Fin M.dim, aleS T a * ((if a 0 = a 2 then 1 else 0) * (if a 1 = a 3 then 1 else 0)) =
      lieAnticommSqSum T / 4 := by
  have h1 := ale_sum4 fun p q r s : Fin M.dim => symQuarticTensor (T p) (T q) (T r) (T s) *
    ((if p = r then (1 : ℝ) else 0) * (if q = s then 1 else 0))
  refine h1.trans ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold lieAnticommSqSum symQuarticTensor
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun q _ => ale_symProd_norm _ _

lemma ale_colors_cross' (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∑ a : Fin 4 → Fin M.dim, aleS T a * ((if a 0 = a 3 then 1 else 0) * (if a 1 = a 2 then 1 else 0)) =
      lieAnticommSqSum T / 4 := by
  have h1 := ale_sum4 fun p q r s : Fin M.dim => symQuarticTensor (T p) (T q) (T r) (T s) *
    ((if p = s then (1 : ℝ) else 0) * (if q = r then 1 else 0))
  refine h1.trans ?_
  have h3 : ∀ p q : Fin M.dim, symProd (T q) (T p) = symProd (T p) (T q) := fun p q => by
    unfold symProd; rw [add_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_univ, ite_true]
  unfold lieAnticommSqSum symQuarticTensor
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h3 p q]
  exact ale_symProd_norm _ _

/-- The trace over the colors of one contraction at fixed legs. -/
lemma ale_trace_legs (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → ℝ) :
    ∑ b : Fin M.dim, ∑ a : Fin 4 → Fin M.dim, aleS T a * aleSix (fun k => if a k = b then x k else 0)
      (fun k l => if a k = a l then D k l else 0) = aleTr (lieCasimirSqNorm T) (lieAnticommSqSum T) x D := by
  have hb : ∀ (p q r s : Fin M.dim) (u v w : ℝ), ∑ b, (if p = b then u else 0) * (if q = b then v else 0) *
      (if r = s then w else 0) = u * v * w * ((if p = q then 1 else 0) * (if r = s then 1 else 0)) := fun p q r s u v w => by
    rw [← Finset.sum_mul]
    have h1 : ∑ b, (if p = b then u else 0) * (if q = b then v else 0) = if p = q then u * v else 0 := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_zero]
    rw [h1]
    split_ifs <;> ring
  rw [Finset.sum_comm]
  have h1 : ∀ a : Fin 4 → Fin M.dim, ∑ b : Fin M.dim, aleS T a * aleSix (fun k => if a k = b then x k else 0)
      (fun k l => if a k = a l then D k l else 0) =
      (x 0 * x 1 * D 2 3 + x 2 * x 3 * D 0 1) * (aleS T a * ((if a 0 = a 1 then 1 else 0) * (if a 2 = a 3 then 1 else 0))) +
      (x 0 * x 2 * D 1 3 + x 1 * x 3 * D 0 2) * (aleS T a * ((if a 0 = a 2 then 1 else 0) * (if a 1 = a 3 then 1 else 0))) +
      (x 0 * x 3 * D 1 2 + x 1 * x 2 * D 0 3) * (aleS T a * ((if a 0 = a 3 then 1 else 0) * (if a 1 = a 2 then 1 else 0))) :=
    fun a => by
      rw [← Finset.mul_sum]
      unfold aleSix
      simp only [Finset.sum_add_distrib, hb]
      ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ale_colors_pair, ale_colors_cross, ale_colors_cross']
  unfold aleTr
  ring

/-- The trace of one contraction over the colors. -/
lemma ale_contr_trace {σ : ℝ} (hσ : 0 ≤ σ) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n] (c : FullPathCoeffSpace 4 σ)
    (w : TorusSite (n * L) → ℝ) :
    ∑ b : Fin M.dim, aleContr T fam h n c (fun x a => if a = b then w x else 0) =
      ∑ O : TorusSite (n * L), ∑' r : Fin 4 → LatticeSite, c.coeff r * aleTr (lieCasimirSqNorm T) (lieAnticommSqSum T)
        (fun k => w (O + projTorus (n * L) (r k)) - w O)
        (fun k l => aleD fam h n O (projTorus (n * L) (r k)) (projTorus (n * L) (r l))) := by
  have hc := fullPath4_abs_summable_sfq hσ c
  unfold aleContr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [← Summable.tsum_finsetSum fun b _ => ale_fiber_summable hc (fun (r : Fin 4 → LatticeSite) k => projTorus (n * L) (r k))
    fun x => ∑ a : Fin 4 → Fin M.dim, aleS T a * aleSix (aleInc (fun x a => if a = b then w x else 0) O x a)
      (fun k l => if a k = a l then aleD fam h n O (x k) (x l) else 0)]
  refine tsum_congr fun r => ?_
  rw [← Finset.mul_sum, ← ale_trace_legs]
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  congr 2
  funext k
  change (if a k = b then w (O + projTorus (n * L) (r k)) else 0) - (if a k = b then w O else 0) = _
  by_cases hk : a k = b <;> simp [hk]

/-! ### 2. The plane -/

/-- Increments of the interpolated field around the block over `O`. -/
lemma ale_lrep_diff (hL : 6 ≤ L) (h n : ℕ) [NeZero n] (f : TorusSite n → ℝ) (O : TorusSite n) (o r : LatticeSite) :
    LRep (fun u => f (O + projTorus n u) - f O) (fun u => substKerDiff (fam.P h) o r u)
      (torY fam h n f (blkSite L n O o + projTorus (n * L) r) - torY fam h n f (blkSite L n O o)) := by
  have h1 := (lrep_P_sff fam h n hL f O (latAdd o r)).sub (lrep_P_sff fam h n hL f O o)
  have h2 : blkSite L n O (latAdd o r) = blkSite L n O o + projTorus (n * L) r := by
    unfold blkSite
    rw [← projTorus_add_sff]
    congr 1
    unfold latAdd; ext <;> simp <;> ring
  rw [h2, sub_sub_sub_cancel_right] at h1
  exact h1

/-- One packet, paired with the increments of the field. -/
lemma ale_packet (hL : 6 ≤ L) (h n : ℕ) [NeZero n] (f : TorusSite n → ℝ) {F : ℝ} (hf : ∀ y, |f y| ≤ F) (O : TorusSite n)
    (o r₁ r₂ r₃ r₄ : LatticeSite) :
    QRep (fun u => f (O + projTorus n u) - f O) (fun p => (anchoredQuarticPacket fam h (0, 0) o r₁ r₂ r₃ r₄).coeff p)
      (covDoubleDiff fam h o r₁ r₂ *
        ((torY fam h n f (blkSite L n O o + projTorus (n * L) r₃) - torY fam h n f (blkSite L n O o)) *
          (torY fam h n f (blkSite L n O o + projTorus (n * L) r₄) - torY fam h n f (blkSite L n O o)))) := by
  have h1 := ((ale_lrep_diff (fam := fam) hL h n f O o r₃).tensor (norm_increment_le_sff n hf O)
    (ale_lrep_diff (fam := fam) hL h n f O o r₄)).smul (covDoubleDiff fam h o r₁ r₂)
  have hlat : ∀ x : LatticeSite, latAdd (0, 0) x = x := fun ⟨_, _⟩ => by simp [latAdd]
  have h2 : (fun p : LatticeSite × LatticeSite => (anchoredQuarticPacket fam h (0, 0) o r₁ r₂ r₃ r₄).coeff p) =
      fun p => covDoubleDiff fam h o r₁ r₂ * (substKerDiff (fam.P h) o r₃ p.1 * substKerDiff (fam.P h) o r₄ p.2) := by
    funext p
    rw [anchoredQuarticPacket_coeff, hlat, hlat, mul_assoc]
  rw [h2]
  have h3 : ∀ x y : ℝ, inner ℝ x y = x * y := fun x y => mul_comm y x
  rw [h3] at h1
  exact h1

/-- **The contraction in the plane** is the list `quarticToQuadContr`. -/
lemma ale_contr_bulk (hL : 6 ≤ L) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (h n : ℕ) [NeZero n] (c : FullPathCoeffSpace 4 (fam.m_op / 4)) (f : TorusSite n → ℝ) {F : ℝ} (hf : ∀ y, |f y| ≤ F) :
    M.dim * evalTorusQuadRaw n (quarticToQuadContr M T hL fam h c) f =
      ∑ O : TorusSite n, ∑ o ∈ blockAnchorSites L (0, 0), ∑' r : Fin 4 → LatticeSite,
        c.coeff r * aleTr (lieCasimirSqNorm T) (lieAnticommSqSum T)
          (fun k => torY fam h n f (blkSite L n O o + projTorus (n * L) (r k)) - torY fam h n f (blkSite L n O o))
          (fun k l => covDoubleDiff fam h o (r k) (r l)) := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hf 0)
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  set J := lieCasimirSqNorm T with hJ
  set W := lieAnticommSqSum T with hW
  have h6 := (sixPair_packet_weighted_sum M T hL fam h c).1
  dsimp only at h6
  unfold evalTorusQuadRaw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  let d : LatticeSite → ℝ := fun u => f (O + projTorus n u) - f O
  have hd : ∀ u, ‖d u‖ ≤ 2 * F := norm_increment_le_sff n hf O
  let dw : LatticeSite → LatticeSite → ℝ := fun o r =>
    torY fam h n f (blkSite L n O o + projTorus (n * L) r) - torY fam h n f (blkSite L n O o)
  let pkt : LatticeSite → (Fin 4 → LatticeSite) → (LatticeSite × LatticeSite) → ℝ := fun o rr uu =>
    J / (M.dim : ℝ) * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu +
        (anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu) +
      W / (4 * (M.dim : ℝ)) * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
        (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
        (anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu +
        (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu)
  let V : LatticeSite → (Fin 4 → LatticeSite) → ℝ := fun o rr =>
    aleTr J W (fun k => dw o (rr k)) (fun k l => covDoubleDiff fam h o (rr k) (rr l)) / (M.dim : ℝ)
  -- the six packets at fixed displacements
  have hpk : ∀ o rr, QRep d (pkt o rr) (V o rr) := fun o rr => by
    have hp := fun r₁ r₂ r₃ r₄ => ale_packet (fam := fam) hL h n f hf O o r₁ r₂ r₃ r₄
    have h1 := (((hp (rr 0) (rr 1) (rr 2) (rr 3)).add (hp (rr 2) (rr 3) (rr 0) (rr 1))).smul (J / (M.dim : ℝ))).add
      ((((hp (rr 0) (rr 2) (rr 1) (rr 3)).add (hp (rr 1) (rr 3) (rr 0) (rr 2))).add
        (hp (rr 0) (rr 3) (rr 1) (rr 2))).add (hp (rr 1) (rr 2) (rr 0) (rr 3)) |>.smul (W / (4 * (M.dim : ℝ))))
    convert h1 using 1
    dsimp only [V, dw, aleTr]
    field_simp
    ring
  -- summation over the displacements
  have hsum : ∀ o ∈ blockAnchorSites L (0, 0), HasSum (fun uu : LatticeSite × LatticeSite =>
      (∑' rr : Fin 4 → LatticeSite, c.coeff rr * pkt o rr uu) * inner ℝ (d uu.1) (d uu.2))
      (∑' rr : Fin 4 → LatticeSite, c.coeff rr * V o rr) := fun o ho => by
    let g : (Fin 4 → LatticeSite) × (LatticeSite × LatticeSite) → ℝ := fun p =>
      c.coeff p.1 * pkt o p.1 p.2 * inner ℝ (d p.2.1) (d p.2.2)
    have hs : Summable g := by
      refine Summable.of_norm_bounded ((h6 o ho).mul_right (2 * F * (2 * F))) fun p => ?_
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hd _) (hd _) (norm_nonneg _) (by positivity))) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_quadPacketWeight_sfq (by linarith [fam.hm_op]) p.2)
    have h1 : HasSum (fun rr => c.coeff rr * V o rr) (∑' q, g q) := hs.hasSum.prod_fiberwise fun rr => by
      have h2 := HasSum.mul_left (c.coeff rr) (hpk o rr)
      simpa only [g, mul_assoc] using h2
    have h5 : HasSum (fun q : (LatticeSite × LatticeSite) × (Fin 4 → LatticeSite) => g q.swap) (∑' q, g q) :=
      (Equiv.prodComm _ _).hasSum_iff.mpr hs.hasSum
    rw [h1.tsum_eq]
    refine h5.prod_fiberwise fun uu => ?_
    have h4 := (hs.prod_symm.prod_factor uu).hasSum
    rw [← tsum_mul_right]; exact h4
  have htot := (hasSum_sum hsum).tsum_eq
  have hcoef : ∀ uu : LatticeSite × LatticeSite, (quarticToQuadContr M T hL fam h c).coeff uu *
      ((f (O + projTorus n uu.1) - f O) * (f (O + projTorus n uu.2) - f O)) =
      ∑ o ∈ blockAnchorSites L (0, 0), (∑' rr : Fin 4 → LatticeSite, c.coeff rr * pkt o rr uu) *
        inner ℝ (d uu.1) (d uu.2) := fun uu => by
    rw [← Finset.sum_mul]
    have h3 : ∀ x y : ℝ, inner ℝ x y = x * y := fun x y => mul_comm y x
    rw [h3]
    rfl
  rw [tsum_congr hcoef, htot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun rr => ?_
  dsimp only [V]
  field_simp
  rfl

/-! ### 3. The winding error -/

lemma ale_tr_sub_le {J W X E : ℝ} (hJ : 0 ≤ J) (hW : 0 ≤ W) (hX : 0 ≤ X) (hE : 0 ≤ E) {x : Fin 4 → ℝ}
    {D₁ D₂ : Fin 4 → Fin 4 → ℝ} (hx : ∀ k, |x k| ≤ X) (hD : ∀ k l, k ≠ l → |D₁ k l - D₂ k l| ≤ E) :
    |aleTr J W x D₁ - aleTr J W x D₂| ≤ (2 * J + W) * (X ^ 2 * E) := by
  have h1 : ∀ i j k l, k ≠ l → |x i * x j * (D₁ k l - D₂ k l)| ≤ X ^ 2 * E := fun i j k l hkl => by
    rw [abs_mul, abs_mul, pow_two]
    exact mul_le_mul (mul_le_mul (hx i) (hx j) (abs_nonneg _) hX) (hD k l hkl) (abs_nonneg _) (by positivity)
  have e : aleTr J W x D₁ - aleTr J W x D₂ = J * (x 0 * x 1 * (D₁ 2 3 - D₂ 2 3) + x 2 * x 3 * (D₁ 0 1 - D₂ 0 1)) +
      W / 4 * (x 0 * x 2 * (D₁ 1 3 - D₂ 1 3) + x 1 * x 3 * (D₁ 0 2 - D₂ 0 2) + x 0 * x 3 * (D₁ 1 2 - D₂ 1 2) +
        x 1 * x 2 * (D₁ 0 3 - D₂ 0 3)) := by unfold aleTr; ring
  have a1 := abs_le.mp (h1 0 1 2 3 (by decide))
  have a2 := abs_le.mp (h1 2 3 0 1 (by decide))
  have a3 := abs_le.mp (h1 0 2 1 3 (by decide))
  have a4 := abs_le.mp (h1 1 3 0 2 (by decide))
  have a5 := abs_le.mp (h1 0 3 1 2 (by decide))
  have a6 := abs_le.mp (h1 1 2 0 3 (by decide))
  rw [e, abs_le]
  constructor
  · have m1 := mul_le_mul_of_nonneg_left (add_le_add a1.1 a2.1) hJ
    have m2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add a3.1 a4.1) a5.1) a6.1) (by positivity : 0 ≤ W / 4)
    linarith
  · have m1 := mul_le_mul_of_nonneg_left (add_le_add a1.2 a2.2) hJ
    have m2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add a3.2 a4.2) a5.2) a6.2) (by positivity : 0 ≤ W / 4)
    linarith

/-- **The trace of one contraction** is the list `quarticToQuadContr` at the coarse field, up to a winding error. -/
theorem ale_contr_cmp (hL : 6 ≤ L) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (c : FullPathCoeffSpace 4 (fam.m_op / 4)) {lam : ℝ}
    (hlam : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op / 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) [NeZero n] (f : TorusSite n → ℝ) (F : ℝ), (∀ x, |f x| ≤ F) →
      |∑ b : Fin M.dim, aleContr T fam h n c (alpPred fam h n fun x a => if a = b then f x else 0) -
          M.dim * evalTorusQuadRaw n (quarticToQuadContr M T hL fam h c) f| ≤
        C * ((n : ℝ) ^ 2 * F ^ 2 * Real.exp (-lam * n)) := by
  have hσ4 : 0 ≤ fam.m_op / 4 := by linarith [fam.hm_op]
  set J := lieCasimirSqNorm T with hJ
  set W := lieAnticommSqSum T with hW
  have hJ_nn : 0 ≤ J := frobNormSq_nonneg_pfc (lieCasimirMat T)
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    frobNormSq_nonneg_pfc (T a * T b + T b * T a)
  have hH := covEnvConst_nonneg fam
  have hC0 := fam.hC0
  have hNc : 0 ≤ weightedL1Norm c := weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos (fam.m_op / 4) r).le) _
  refine ⟨(L : ℝ) ^ 2 * ((2 * J + W) * ((2 * fam.C0) ^ 2 * (4 * covEnvConst fam)) * weightedL1Norm c), by positivity,
    fun n _ f F hf => ?_⟩
  have hF : 0 ≤ F := (abs_nonneg _).trans (hf 0)
  have hpred : ∀ b : Fin M.dim, (alpPred fam h n fun x a => if a = b then f x else 0) =
      fun x a => if a = b then torY fam h n f x else 0 := fun b => by
    funext x a
    unfold alpPred torY
    by_cases hab : a = b <;> simp [hab]
  simp only [hpred]
  rw [ale_contr_trace hσ4, sum_fine_eq_sff, ale_contr_bulk hL T h n c f hf, ← Finset.sum_sub_distrib]
  have hw : ∀ x, |torY fam h n f x| ≤ fam.C0 * F := fun x => by
    unfold torY
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ y, |torusP fam h n x y| * F := Finset.sum_le_sum fun y _ => by
          rw [smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (torusP_row_abs_sum_le fam h n x) hF
  have hdw : ∀ x y, |torY fam h n f x - torY fam h n f y| ≤ 2 * fam.C0 * F := fun x y =>
    (abs_sub _ _).trans (by linarith [hw x, hw y])
  set ε : ℝ := Real.exp (-lam * ((n * L : ℕ) : ℝ)) with hε
  set K : ℝ := (2 * J + W) * ((2 * fam.C0 * F) ^ 2 * (4 * covEnvConst fam * ε)) with hK
  have hK_nn : 0 ≤ K := by positivity
  have hc := fullPath4_abs_summable_sfq hσ4 c
  -- one fine site
  have hsite : ∀ (O : TorusSite n) (o : LatticeSite),
      |(∑' r : Fin 4 → LatticeSite, c.coeff r * aleTr J W
          (fun k => torY fam h n f (blkSite L n O o + projTorus (n * L) (r k)) - torY fam h n f (blkSite L n O o))
          (fun k l => aleD fam h n (blkSite L n O o) (projTorus (n * L) (r k)) (projTorus (n * L) (r l)))) -
        (∑' r : Fin 4 → LatticeSite, c.coeff r * aleTr J W
          (fun k => torY fam h n f (blkSite L n O o + projTorus (n * L) (r k)) - torY fam h n f (blkSite L n O o))
          (fun k l => covDoubleDiff fam h o (r k) (r l)))| ≤ K * weightedL1Norm c := fun O o => by
    have hs1 : Summable fun r : Fin 4 → LatticeSite => c.coeff r * aleTr J W
          (fun k => torY fam h n f (blkSite L n O o + projTorus (n * L) (r k)) - torY fam h n f (blkSite L n O o))
          (fun k l => aleD fam h n (blkSite L n O o) (projTorus (n * L) (r k)) (projTorus (n * L) (r l))) :=
      ale_fiber_summable hc (fun (r : Fin 4 → LatticeSite) k => projTorus (n * L) (r k)) fun x => aleTr J W
        (fun k => torY fam h n f (blkSite L n O o + x k) - torY fam h n f (blkSite L n O o))
        (fun k l => aleD fam h n (blkSite L n O o) (x k) (x l))
    have hpt : ∀ r : Fin 4 → LatticeSite, |c.coeff r * aleTr J W
          (fun k => torY fam h n f (blkSite L n O o + projTorus (n * L) (r k)) - torY fam h n f (blkSite L n O o))
          (fun k l => aleD fam h n (blkSite L n O o) (projTorus (n * L) (r k)) (projTorus (n * L) (r l))) -
        c.coeff r * aleTr J W
          (fun k => torY fam h n f (blkSite L n O o + projTorus (n * L) (r k)) - torY fam h n f (blkSite L n O o))
          (fun k l => covDoubleDiff fam h o (r k) (r l))| ≤
        K * (|c.coeff r| * pathWeight (fam.m_op / 4) (pathParam r)) := fun r => by
      have hp0 := (pathWeight_pathParam_pos (fam.m_op / 4) r).le
      have hE : ∀ k l : Fin 4, k ≠ l →
          |aleD fam h n (blkSite L n O o) (projTorus (n * L) (r k)) (projTorus (n * L) (r l)) -
            covDoubleDiff fam h o (r k) (r l)| ≤ 4 * covEnvConst fam * ε * pathWeight (fam.m_op / 4) (pathParam r) :=
        fun k l hkl => by
          refine (D_tor_sub_covDoubleDiff_le_pfc hL fam h n hlam hlam_C O o (r k) (r l)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hS : latDist (0, 0) (r k) + latDist (0, 0) (r l) ≤ pathParam r := by
            unfold pathParam latDist; simp only [zero_sub, abs_neg]
            have hsub : ({k, l} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity :
              ∀ j ∈ Finset.univ, j ∉ ({k, l} : Finset (Fin 4)) → (0 : ℝ) ≤ ((|(r j).1| + |(r j).2| : ℤ) : ℝ))
            rw [Finset.sum_pair hkl] at hsum; linarith
          have hp : 0 ≤ pathParam r := by linarith [pathParam_ge_one r]
          refine (Real.exp_le_exp.mpr (?_ : _ ≤ (fam.m_op / 4) * pathParam r)).trans ?_
          · exact (mul_le_mul_of_nonneg_left hS hlam.le).trans (mul_le_mul_of_nonneg_right hlam_op hp)
          · unfold pathWeight; exact le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)
      rw [← mul_sub, abs_mul]
      refine (mul_le_mul_of_nonneg_left (ale_tr_sub_le hJ_nn hW_nn (X := 2 * fam.C0 * F) (by positivity)
        (by positivity) (fun k => hdw _ _) hE) (abs_nonneg _)).trans_eq ?_
      rw [hK]; ring
    have hsd : Summable fun r : Fin 4 → LatticeSite => c.coeff r * aleTr J W
          (fun k => torY fam h n f (blkSite L n O o + projTorus (n * L) (r k)) - torY fam h n f (blkSite L n O o))
          (fun k l => aleD fam h n (blkSite L n O o) (projTorus (n * L) (r k)) (projTorus (n * L) (r l))) -
        c.coeff r * aleTr J W
          (fun k => torY fam h n f (blkSite L n O o + projTorus (n * L) (r k)) - torY fam h n f (blkSite L n O o))
          (fun k l => covDoubleDiff fam h o (r k) (r l)) :=
      Summable.of_norm_bounded (c.summable.mul_left K) hpt
    have hs2 : Summable fun r : Fin 4 → LatticeSite => c.coeff r * aleTr J W
          (fun k => torY fam h n f (blkSite L n O o + projTorus (n * L) (r k)) - torY fam h n f (blkSite L n O o))
          (fun k l => covDoubleDiff fam h o (r k) (r l)) :=
      (hs1.sub hsd).congr fun r => by ring
    rw [← hs1.tsum_sub hs2, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (c.summable.mul_left K).hasSum hpt).trans_eq ?_
    rw [tsum_mul_left]; rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard_n : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 2 := by
    simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
  have hcard_L : ((blockAnchorSites L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := card_blockAnchorSites_pfc L
  have hO : ∀ O : TorusSite n, |(∑ o ∈ blockAnchorSites L (0, 0), _) - (∑ o ∈ blockAnchorSites L (0, 0), _)| ≤
      (L : ℝ) ^ 2 * (K * weightedL1Norm c) := fun O => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun o _ => hsite O o).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hcard_L]
  refine (Finset.sum_le_sum fun O _ => hO O).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_n]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hεle : ε ≤ Real.exp (-lam * n) := by
    rw [hε]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hlam.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
    linarith
  calc _ = (L : ℝ) ^ 2 * ((2 * J + W) * ((2 * fam.C0) ^ 2 * (4 * covEnvConst fam)) * weightedL1Norm c) *
        ((n : ℝ) ^ 2 * F ^ 2 * ε) := by rw [hK]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεle (by positivity)) (by positivity)

end PCMMassGap
