-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsMean30B
public import PCMMassGap.Proofs.SectionThreeGasSectorGramRows30B
public import PCMMassGap.Proofs.SectionThreeGasSectorCovarPrec30B
public import PCMMassGap.Proofs.SectionThreeVacuumLaw30B
public import PCMMassGap.Proofs.PhysicalOrder2LayerTelescope30B
public import PCMMassGap.Proofs.WickContractionWinding30B
import Mathlib

/-!
# The linear response of the prediction is the interpolation `P_h`

`[SharpO4, Lemma 4.1, (4.8)]`. For a scalar field `w` on the output torus let `β = w ∘ block`. With complete kernels
the coarse rows cancel in the gradient, since `M* X = M* Q` (`torus_MX`): the gradient of the affine rows is `K_h β`.
With `A = K_h + Q* Q` one has `A P_h = Q*` and `Q β = w`, hence `A (β - P_h w) = K_h β`. The window covariance is the
inverse of `A` up to an exponentially small error, so `β - C K_h β = P_h w` up to this error.

* `oldl_cross`: the cancellation of the coarse rows for cut kernels.
* `oldl_grad`: the gradient of the affine rows.
* `oldl_exact`: the exact identity.
* `oldl_window`: the window covariance of the empty pattern.
* `oldl_core`: the estimate.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

section Kernels

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

omit [NeZero L] in
lemma oldl_abs_sum {ι : Type*} [Fintype ι] {a : ι → ℝ} {f : ι → ℝ} {A B : ℝ} (ha : ∑ i, |a i| ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ B) : |∑ i, a i * f i| ≤ A * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |a i * f i| ≤ ∑ i, |a i| * B := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
    _ = (∑ i, |a i|) * B := by rw [Finset.sum_mul]
    _ ≤ A * B := mul_le_mul_of_nonneg_right ha hB

omit [NeZero L] in
lemma oldl_sum_abs {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : ι → κ → ℝ) {A B : ℝ} (hB : 0 ≤ B)
    (ha : ∑ i, |a i| ≤ A) (hb : ∀ i, ∑ E, |b i E| ≤ B) : ∑ E, |∑ i, a i * b i E| ≤ A * B := by
  calc ∑ E, |∑ i, a i * b i E| ≤ ∑ E, ∑ i, |a i| * |b i E| := Finset.sum_le_sum fun E _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _))
    _ = ∑ i, |a i| * ∑ E, |b i E| := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, |a i| * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ = (∑ i, |a i|) * B := by rw [Finset.sum_mul]
    _ ≤ A * B := mul_le_mul_of_nonneg_right ha hB

/-- The average reads each site with total weight at most one. -/
lemma oldl_torusQ_col (hL : 6 ≤ L) (x : TorusSite (m * L)) :
    ∑ Y, |torusQ smoothL5Profile1D L m Y x| ≤ 1 := by
  have h0 : ∀ Y, 0 ≤ torusQ smoothL5Profile1D L m Y x := fun Y => by
    rw [torusQ_eq_sum hL]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (smoothL5BumpWeight_nonneg L hL p) (by split_ifs <;> norm_num)
  rw [Finset.sum_congr rfl fun Y _ => abs_of_nonneg (h0 Y)]
  simp only [torusQ_eq_sum hL]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (smoothL5BumpWeight_sum L hL).le
  rw [Finset.sum_eq_single (blockOfFine m L x)]
  · exact mul_le_of_le_one_right (smoothL5BumpWeight_nonneg L hL p) (by split_ifs <;> norm_num)
  · intro Y _ hY
    rw [ite_eq_right fun h => hY (by rw [← h, blockOf_blockPt]), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The block average of a field that is constant on blocks. -/
lemma oldl_torusQ_block (hL : 6 ≤ L) (w : TorusSite m → ℝ) (Y : TorusSite m) :
    ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * w (blockOfFine m L x) = w Y := by
  simp only [torusQ_eq_sum hL, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ p, smoothL5BumpWeight L p * w Y := Finset.sum_congr rfl fun p _ => by
        rw [Finset.sum_eq_single (blockPt m L Y p)]
        · rw [ite_eq_left rfl, mul_one, blockOf_blockPt]
        · intro x _ hx; rw [ite_eq_right (Ne.symm hx), mul_zero, zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
    _ = w Y := by rw [← Finset.sum_mul, smoothL5BumpWeight_sum L hL, one_mul]

variable {r : ℝ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r) (hr : 0 ≤ r)

include hcut hr in
/-- **The coarse rows cancel**, up to the tails of the cut kernels. -/
lemma oldl_cross (hL : 6 ≤ L) (z : TorusSite (m * L)) :
    ∑ E, |(∑ Y, torusQ smoothL5Profile1D L m Y z * 𝒮.kerMc m Y E) - ∑ e, 𝒮.kerX m e z * 𝒮.kerMf m e E| ≤
      (opC 𝒮.fam + 2 * opC 𝒮.fam ^ 2) * cutTail 𝒮.fam.m_op r L := by
  set C := opC 𝒮.fam with hC
  set τ := cutTail 𝒮.fam.m_op r L with hτ
  have hC0 : 0 < C := opC_pos 𝒮.fam
  have hτ0 : 0 < τ := cutTail_pos _ _ _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hCL : C / L ≤ C := div_le_self hC0.le hL1
  have hcol : ∑ e, |𝒮.full.kerX m e z| ≤ C := 𝒮.full.secg_kerX_col m z
  have h1 : ∀ E, (∑ Y, torusQ smoothL5Profile1D L m Y z * 𝒮.kerMc m Y E) - ∑ e, 𝒮.kerX m e z * 𝒮.kerMf m e E =
      (∑ Y, torusQ smoothL5Profile1D L m Y z * (𝒮.kerX' m E Y - 𝒮.full.kerX' m E Y)) -
        ((∑ e, (𝒮.kerX m e z - 𝒮.full.kerX m e z) * 𝒮.kerMf m e E) +
          ∑ e, 𝒮.full.kerX m e z * (𝒮.kerMf m e E - 𝒮.full.kerMf m e E)) := fun E => by
    have h2 := 𝒮.torus_MX m hL E z
    have h3 : ∑ e, 𝒮.full.kerX m e z * 𝒮.full.kerMf m e E =
        ∑ Y, torusQ smoothL5Profile1D L m Y z * 𝒮.full.kerX' m E Y := by
      calc _ = ∑ f, 𝒮.full.kerMf m f E * 𝒮.full.kerX m f z := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = _ := h2
        _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [𝒮.kerMc_eq, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h3]; ring
  have b1 := oldl_sum_abs (fun Y => torusQ smoothL5Profile1D L m Y z) (fun Y E => 𝒮.kerX' m E Y - 𝒮.full.kerX' m E Y)
    (mul_pos hC0 hτ0).le (oldl_torusQ_col m hL z) fun Y => 𝒮.kerX'_col_tail m hcut Y
  have b2 := oldl_sum_abs (fun e => 𝒮.kerX m e z - 𝒮.full.kerX m e z) (fun e E => 𝒮.kerMf m e E) hC0.le
    (𝒮.secg_kerX_col_tail m hcut hr z) fun e => (𝒮.kerMf_row m e).trans hCL
  have b3 := oldl_sum_abs (fun e => 𝒮.full.kerX m e z) (fun e E => 𝒮.kerMf m e E - 𝒮.full.kerMf m e E)
    (mul_pos hC0 hτ0).le hcol fun e =>
      (𝒮.kerMf_row_tail m hcut e).trans (mul_le_mul_of_nonneg_right hCL hτ0.le)
  calc ∑ E, |(∑ Y, torusQ smoothL5Profile1D L m Y z * 𝒮.kerMc m Y E) - ∑ e, 𝒮.kerX m e z * 𝒮.kerMf m e E|
      ≤ ∑ E, (|∑ Y, torusQ smoothL5Profile1D L m Y z * (𝒮.kerX' m E Y - 𝒮.full.kerX' m E Y)| +
          (|∑ e, (𝒮.kerX m e z - 𝒮.full.kerX m e z) * 𝒮.kerMf m e E| +
            |∑ e, 𝒮.full.kerX m e z * (𝒮.kerMf m e E - 𝒮.full.kerMf m e E)|)) := Finset.sum_le_sum fun E _ => by
        rw [h1 E]
        exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ 1 * (C * τ) + (C * τ * C + C * (C * τ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact add_le_add b1 (add_le_add b2 b3)
    _ = (C + 2 * C ^ 2) * τ := by ring

end Kernels

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The affine rows for a scalar field. -/
noncomputable def oldlRow (w : TorusSite m → ℝ) : Row m 𝒟.L → ℝ
  | .inl f => StepModel.rowWeight * ((∑ y, 𝒟.model.kerX m f.2 y * w (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 y))) -
      ∑ E, 𝒟.model.kerMf m f.2 E * ∑ Y, 𝒟.model.kerX' m E Y * w (coarseTurn m f.1 Y))
  | .inr o => -(StepModel.rowWeight * ∑ E, 𝒟.model.kerMc m o.2 E * ∑ Y, 𝒟.model.kerX' m E Y * w (coarseTurn m o.1 Y))

/-- Size of the error of the gradient. -/
noncomputable def oldlGradC : ℝ := 2 * opC 𝒟.fam ^ 2 + (opC 𝒟.fam + 2 * opC 𝒟.fam ^ 2) * opC 𝒟.fam

/-- **The gradient of the affine rows is `K_h β`.** -/
lemma oldl_grad (hL : 6 ≤ 𝒟.L) {w : TorusSite m → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ Y, |w Y| ≤ B)
    (x : TorusSite (m * 𝒟.L)) :
    |(∑ i, 𝒟.rowMat m i x * 𝒟.oldlRow m w i) -
        ∑ y, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) x y * w (blockOfFine m 𝒟.L y)| ≤
      𝒟.oldlGradC * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L * B := by
  set C := opC 𝒟.fam with hC
  set τ := cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L with hτ
  have hC0 : 0 < C := opC_pos 𝒟.fam
  have hτ0 : 0 < τ := cutTail_pos _ _ _
  have hr0 : (0 : ℝ) ≤ (kernelRange 𝒟.R : ℝ) := Nat.cast_nonneg _
  -- one turn
  let u : Fin 8 → Fin 4 × TorusSite m → ℝ := fun g E => ∑ Y, 𝒟.model.kerX' m E Y * w (coarseTurn m g Y)
  let β : Fin 8 → TorusSite (m * 𝒟.L) → ℝ := fun g y => w (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y))
  let s : Fin 8 → TorusSite (m * 𝒟.L) → ℝ := fun g z =>
    (∑ e, 𝒟.model.kerX m e z * ((∑ y, 𝒟.model.kerX m e y * β g y) - ∑ E, 𝒟.model.kerMf m e E * u g E)) +
      ∑ Y, torusQ smoothL5Profile1D 𝒟.L m Y z * ∑ E, 𝒟.model.kerMc m Y E * u g E
  have hu : ∀ g E, |u g E| ≤ C * B := fun g E =>
    oldl_abs_sum (𝒟.model.kerX'_row m E) hB fun Y => hw _
  have hs : ∀ g z, |s g z - ∑ y, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) z y * β g y| ≤ 𝒟.oldlGradC * τ * B := fun g z => by
    have h1 : s g z - ∑ y, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) z y * β g y =
        (∑ y, ((∑ e, 𝒟.model.kerX m e z * 𝒟.model.kerX m e y) - torusK 𝒟.fam 𝒟.h (m * 𝒟.L) z y) * β g y) +
          ∑ E, ((∑ Y, torusQ smoothL5Profile1D 𝒟.L m Y z * 𝒟.model.kerMc m Y E) -
            ∑ e, 𝒟.model.kerX m e z * 𝒟.model.kerMf m e E) * u g E := by
      simp only [s, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun e y => 𝒟.model.kerX m e z * (𝒟.model.kerX m e y * β g y)),
        Finset.sum_comm (f := fun e E => 𝒟.model.kerX m e z * (𝒟.model.kerMf m e E * u g E)),
        Finset.sum_comm (f := fun Y E => torusQ smoothL5Profile1D 𝒟.L m Y z * (𝒟.model.kerMc m Y E * u g E))]
      simp only [mul_assoc]
      ring
    rw [h1]
    have b1 := oldl_abs_sum (𝒟.model.secg_gram_row m 𝒟.secg_model_cut hr0 z) hB fun y => hw (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g y))
    have b2 := oldl_abs_sum (oldl_cross 𝒟.model m 𝒟.secg_model_cut hr0 hL z) (mul_nonneg hC0.le hB) (hu g)
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    change 2 * C ^ 2 * τ * B + (C + 2 * C ^ 2) * τ * (C * B) = (2 * C ^ 2 + (C + 2 * C ^ 2) * C) * τ * B
    ring
  -- the average over the turns
  have hS : ∑ i, 𝒟.rowMat m i x * 𝒟.oldlRow m w i = 1 / 8 * ∑ g, s g (secg_back m 𝒟.L g x) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [s, mul_add, Finset.mul_sum (s := (Finset.univ : Finset (Fin 4 × TorusSite (m * 𝒟.L)))),
      Finset.mul_sum (s := (Finset.univ : Finset (TorusSite m)))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) (Finset.sum_congr rfl fun Y _ => ?_)
    · rw [secg_rowMat_fine, ← secg_rowWeight_sq]
      simp only [oldlRow, β, u]; ring
    · have h2 : 𝒟.rowMat m (.inr (g, Y)) x =
          -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m Y (secg_back m 𝒟.L g x)) := by
        rw [← vac_torusQ_turn hL g Y (secg_back m 𝒟.L g x), secg_turn_back]; rfl
      rw [h2, ← secg_rowWeight_sq]
      simp only [oldlRow, u]; ring
  have hK : ∀ g, ∑ y, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) (secg_back m 𝒟.L g x) y * β g y =
      ∑ y, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) x y * w (blockOfFine m 𝒟.L y) := fun g => by
    rw [← (fineTurn_bijective m 𝒟.L g).sum_comp fun y => torusK 𝒟.fam 𝒟.h (m * 𝒟.L) x y * w (blockOfFine m 𝒟.L y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : torusK 𝒟.fam 𝒟.h (m * 𝒟.L) x (fineTurn m 𝒟.L g y) =
        torusK 𝒟.fam 𝒟.h (m * 𝒟.L) (secg_back m 𝒟.L g x) y := by
      conv_lhs => rw [← secg_turn_back m 𝒟.L g x]
      exact vac_torusK_turn hL 𝒟.fam 𝒟.h (m * 𝒟.L) _ g _ _
    rw [h2]
  have hfin : (∑ i, 𝒟.rowMat m i x * 𝒟.oldlRow m w i) - ∑ y, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) x y * w (blockOfFine m 𝒟.L y) =
      1 / 8 * ∑ g, (s g (secg_back m 𝒟.L g x) - ∑ y, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) (secg_back m 𝒟.L g x) y * β g y) := by
    rw [hS, Finset.sum_sub_distrib]
    simp only [hK]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hfin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have h3 : |∑ g, (s g (secg_back m 𝒟.L g x) - ∑ y, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) (secg_back m 𝒟.L g x) y * β g y)| ≤
      ∑ _g : Fin 8, 𝒟.oldlGradC * τ * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => hs g _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

/-- **The exact identity** `(K_h + Q* Q) (β - P_h w) = K_h β`. -/
lemma oldl_exact (hL : 6 ≤ 𝒟.L) (w : TorusSite m → ℝ) (x : TorusSite (m * 𝒟.L)) :
    ∑ y, (torusK 𝒟.fam 𝒟.h (m * 𝒟.L) x y + torusQstarQ 𝒟.L m x y) *
        (w (blockOfFine m 𝒟.L y) - ∑ Y, torusP 𝒟.fam 𝒟.h m y Y * w Y) =
      ∑ y, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) x y * w (blockOfFine m 𝒟.L y) := by
  have h1 : ∑ y, torusQstarQ 𝒟.L m x y * w (blockOfFine m 𝒟.L y) = ∑ Y, torusQ smoothL5Profile1D 𝒟.L m Y x * w Y := by
    simp only [torusQstarQ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, oldl_torusQ_block m hL w Y]
  have h2 : ∑ y, (torusK 𝒟.fam 𝒟.h (m * 𝒟.L) x y + torusQstarQ 𝒟.L m x y) * ∑ Y, torusP 𝒟.fam 𝒟.h m y Y * w Y =
      ∑ Y, torusQ smoothL5Profile1D 𝒟.L m Y x * w Y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← torus_AP_eq_Qstar hL 𝒟.fam 𝒟.h m x Y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h2]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h1]; ring

end GasData

end PCMMassGap
