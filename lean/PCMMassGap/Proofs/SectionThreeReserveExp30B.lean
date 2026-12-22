-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveCtx30B
import PCMMassGap.Proofs.SectionThreeStepTests30B
import PCMMassGap.Proofs.ConcreteJointScore
import PCMMassGap.Proofs.ConcreteCellHigherDerivs29
import Mathlib

/-!
# Section 3, the core reserve: tools for the selected rows

* `exists_expG_remainder`: `exp X = 1 + X + O(|X|²)` on the group, for all angles.
* `bessel_frame`: the coordinates of a matrix in an orthonormal frame.
* `sq_compare`: a square of a matrix dominates the square of nearby coordinates.
* `chord_path`: chords add along paths of the torus.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

/-! ### 1. The exponential -/

/-- Elementary second-order remainder bound for matrix exponential in Frobenius norm on the
unit operator-norm ball `‖X‖ ≤ 1`: `‖exp X - (1 + X)‖_HS ≤ 3 * N * ‖X‖²`. -/
lemma fnorm_exp_remainder_unit {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX_le : @Norm.norm (Matrix (Fin N) (Fin N) ℂ)
      (Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)).toNorm X ≤ 1) :
    Real.sqrt (frobNormSq (NormedSpace.exp X - (1 + X))) ≤
      3 * (N : ℝ) * (@Norm.norm (Matrix (Fin N) (Fin N) ℂ)
        (Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)).toNorm X) ^ 2 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  have hfrob_le_linfty : ∀ A : Matrix (Fin N) (Fin N) ℂ,
      Real.sqrt (frobNormSq A) ≤ (N : ℝ) * ‖A‖ := by
    intro A
    have hsq : frobNormSq A ≤ ((N : ℝ) * ‖A‖) ^ 2 := by
      have hentry : ∀ i j : Fin N, (A i j).re ^ 2 + (A i j).im ^ 2 ≤ ‖A‖ ^ 2 := by
        intro i j
        have h1 : ‖A i j‖ ≤ ‖A‖ := by
          have ha : ‖A i j‖ ≤ ∑ c : Fin N, ‖A i c‖ :=
            Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
          have hb : ∑ c : Fin N, ‖A i c‖ ≤ ‖A‖ := by
            rw [Matrix.linfty_opNorm_def]
            have hsup : (∑ c : Fin N, ‖A i c‖₊) ≤
                Finset.univ.sup (fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) :=
              Finset.le_sup (f := fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) (Finset.mem_univ i)
            simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
          linarith
        have h2 : ‖A i j‖ ^ 2 = (A i j).re ^ 2 + (A i j).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [← h2]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      unfold frobNormSq frobInner
      rw [Matrix.trace, Complex.re_sum]
      calc ∑ i : Fin N, (Matrix.diag (Aᴴ * A) i).re
          = ∑ i : Fin N, ∑ k : Fin N, ((A k i).re ^ 2 + (A k i).im ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
              Complex.conj_re, Complex.conj_im]
            ring
        _ ≤ ∑ _i : Fin N, ∑ _k : Fin N, ‖A‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hentry k i
        _ = ((N : ℝ) * ‖A‖) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg A)))
  -- Direct tail bound on `exp X - (1 + X) = ∑' k, ((k + 2)!⁻¹) • X^(k + 2)`
  have hop : ‖NormedSpace.exp X - (1 + X)‖ ≤ 3 * ‖X‖ ^ 2 := by
    have hs : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) :=
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) X).congr fun n => by simp
    have hexp_eq : NormedSpace.exp X = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • X ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℂ) X
    have hsplit : NormedSpace.exp X - (1 + X) =
        ∑' k : ℕ, ((((k + 2).factorial : ℂ)⁻¹)) • X ^ (k + 2) := by
      have h2 := hs.sum_add_tsum_nat_add 2
      have hsum2 : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹) • X ^ i = 1 + X := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_one,
          inv_one, one_smul]
      rw [hsum2, ← hexp_eq] at h2
      exact sub_eq_of_eq_add' h2.symm
    have hsum_maj : Summable (fun k : ℕ => ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹)) :=
      (Real.summable_pow_div_factorial 1).congr (fun k => by simp [div_eq_mul_inv]) |>.mul_left _
    have hterm_bd : ∀ k : ℕ,
        ‖((((k + 2).factorial : ℂ)⁻¹)) • X ^ (k + 2)‖ ≤ ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹) := by
      intro k
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have hpow1 : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_le' X (by omega)
      have hpow2 : ‖X‖ ^ (k + 2) ≤ ‖X‖ ^ 2 := by
        rw [pow_add]
        have hk_le : ‖X‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg X) hX_le
        nlinarith [sq_nonneg ‖X‖]
      have hfac_le : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hinv_le : (((k + 2).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
        inv_anti₀ hfac_pos hfac_le
      calc (((k + 2).factorial : ℝ)⁻¹) * ‖X ^ (k + 2)‖
          ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ 2 :=
            mul_le_mul hinv_le (hpow1.trans hpow2) (norm_nonneg _) (inv_nonneg.mpr hfac_pos.le)
        _ = ‖X‖ ^ 2 * (k.factorial : ℝ)⁻¹ := mul_comm _ _
    have htsum_norm : ‖∑' k : ℕ, ((((k + 2).factorial : ℂ)⁻¹)) • X ^ (k + 2)‖ ≤
        ∑' k : ℕ, ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹) := by
      have h1 := norm_tsum_le_tsum_norm (hs.comp_injective (add_left_injective 2) |>.norm)
      exact h1.trans (Summable.tsum_le_tsum hterm_bd
        (hs.comp_injective (add_left_injective 2) |>.norm) hsum_maj)
    have hsum_val : ∑' k : ℕ, ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹) = ‖X‖ ^ 2 * Real.exp 1 := by
      rw [tsum_mul_left]
      congr 1
      have h1 : Real.exp 1 = NormedSpace.exp (1 : ℝ) := congrFun Real.exp_eq_exp_ℝ 1
      rw [NormedSpace.exp_eq_tsum_div] at h1
      simpa [div_eq_mul_inv] using h1.symm
    rw [hsplit]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc ‖∑' k : ℕ, ((((k + 2).factorial : ℂ)⁻¹)) • X ^ (k + 2)‖
        ≤ ‖X‖ ^ 2 * Real.exp 1 := hsum_val ▸ htsum_norm
      _ ≤ ‖X‖ ^ 2 * 3 := mul_le_mul_of_nonneg_left he3 (sq_nonneg _)
      _ = 3 * ‖X‖ ^ 2 := mul_comm _ _
  calc Real.sqrt (frobNormSq (NormedSpace.exp X - (1 + X)))
      ≤ (N : ℝ) * ‖NormedSpace.exp X - (1 + X)‖ := hfrob_le_linfty _
    _ ≤ (N : ℝ) * (3 * ‖X‖ ^ 2) := mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg N)
    _ = 3 * (N : ℝ) * ‖X‖ ^ 2 := by ring

lemma fnorm_one (M : PCMGroupRep) :
    fnorm (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = Real.sqrt M.repDim := by
  rw [← map_one M.ρ, fnorm_rho]

lemma fnorm_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : fnorm (A * B) ≤ fnorm A * fnorm B := by
  unfold fnorm
  rw [← Real.sqrt_mul (frobNormSq_nonneg_def A)]
  exact Real.sqrt_le_sqrt (frobNormSq_mul_le A B)

/-- `exp X = 1 + X + O(|X|²)` for all angles, because the group is bounded. -/
lemma exists_expG_remainder {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hT : IsLieFrame M T) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ y : Fin M.dim → ℝ,
      fnorm (M.ρ (expG M T y) - (1 + ∑ a, (y a : ℂ) • T a)) ≤ CE * ∑ a, y a ^ 2 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin M.repDim) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.repDim) (R := ℂ) (α := ℂ)
  set KT : ℝ := (∑ a, ‖T a‖) + 1 with hKT
  have hKT1 : 1 ≤ KT := by
    have : 0 ≤ ∑ a, ‖T a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  set sN := Real.sqrt (M.repDim : ℝ) with hsN
  have hsN0 : 0 ≤ sN := Real.sqrt_nonneg _
  refine ⟨3 * M.repDim * KT ^ 2 + 2 * sN * KT ^ 2 + KT, by positivity, fun y => ?_⟩
  set X := ∑ a, (y a : ℂ) • T a with hX
  set s := Real.sqrt (∑ a, y a ^ 2) with hs
  have hsum0 : 0 ≤ ∑ a, y a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ∑ a, y a ^ 2 := Real.sq_sqrt hsum0
  have hXf : fnorm X = s := by unfold fnorm; rw [hX, frobNormSq_linComb T hT.orth]
  have hXn : ‖X‖ ≤ KT * s := by
    calc ‖X‖ ≤ ∑ a, ‖(y a : ℂ) • T a‖ := norm_sum_le _ _
      _ ≤ ∑ a, s * ‖T a‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg (y b)) (Finset.mem_univ a))
      _ = s * ∑ a, ‖T a‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ KT * s := by rw [mul_comm KT]; exact mul_le_mul_of_nonneg_left (by linarith) hs0
  rw [← hs2]
  have hN0 : (0 : ℝ) ≤ M.repDim := Nat.cast_nonneg _
  by_cases h1 : ‖X‖ ≤ 1
  · have h2 : fnorm (M.ρ (expG M T y) - (1 + X)) ≤ 3 * (M.repDim : ℝ) * ‖X‖ ^ 2 := by
      rw [hT.rho_expG]; exact fnorm_exp_remainder_unit X h1
    refine h2.trans ?_
    have h3 : ‖X‖ ^ 2 ≤ (KT * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hXn 2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 * (M.repDim : ℝ))
    have h5 : 0 ≤ (2 * sN * KT ^ 2 + KT) * s ^ 2 := by positivity
    calc _ ≤ _ := h4
      _ ≤ _ := by linarith
  · have h2 : 1 ≤ KT * s := (not_le.mp h1).le.trans hXn
    have h3 : 1 ≤ KT ^ 2 * s ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ h2
    have h4 : s ≤ KT * s ^ 2 := by
      calc s = 1 * s := (one_mul s).symm
        _ ≤ KT * s * s := mul_le_mul_of_nonneg_right h2 hs0
        _ = KT * s ^ 2 := by ring
    have h5 : fnorm (M.ρ (expG M T y) - (1 + X)) ≤ 2 * sN + s := by
      refine (fnorm_sub_le _ _).trans ?_
      have := fnorm_add_le (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) X
      rw [fnorm_one, hXf] at this
      rw [fnorm_rho]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * sN)
    have h7 : 0 ≤ 3 * (M.repDim : ℝ) * KT ^ 2 * s ^ 2 := by positivity
    linarith

/-! ### 2. Coordinates in a frame -/

section Frame

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

lemma fnorm_frame (hT : IsLieFrame M T) (a : Fin M.dim) : fnorm (T a) = 1 := by
  have h : frobNormSq (T a) = 1 := by
    change frobInner (T a) (T a) = 1
    rw [hT.orth, ite_eq_left rfl]
  unfold fnorm; rw [h, Real.sqrt_one]

lemma abs_coord_le (hT : IsLieFrame M T) (a : Fin M.dim) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    |frobInner (T a) A| ≤ fnorm A := by
  have := abs_frobInner_le (T a) A
  rwa [fnorm_frame hT, one_mul] at this

lemma coord_lin (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) (a : Fin M.dim) :
    frobInner (T a) (∑ b, (y b : ℂ) • T b) = y a := by
  rw [frobInner_sum_right_t, Finset.sum_eq_single a]
  · rw [frobInner_smul_right_t, hT.orth, ite_eq_left rfl, mul_one]
  · intro b _ hb; rw [frobInner_smul_right_t, hT.orth, ite_eq_right (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Bessel inequality for the frame. -/
lemma bessel_frame (hT : IsLieFrame M T) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∑ a, frobInner (T a) A ^ 2 ≤ frobNormSq A := by
  set P := ∑ a, (frobInner (T a) A : ℂ) • T a with hP
  have h1 : frobNormSq P = ∑ a, frobInner (T a) A ^ 2 := frobNormSq_linComb T hT.orth _
  have h2 : frobInner P A = ∑ a, frobInner (T a) A ^ 2 := by
    rw [hP, frobInner_sum_left_t]
    exact Finset.sum_congr rfl fun a _ => by rw [frobInner_smul_left_t]; ring
  have h3 := frobNormSq_nonneg_def (A - P)
  rw [frobNormSq_sub_t, h1, h2] at h3
  linarith

/-- The square of a matrix dominates the square of nearby coordinates. -/
lemma sq_compare (hT : IsLieFrame M T) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y : Fin M.dim → ℝ)
    {e₁ e₂ : ℝ} (h1 : ∀ a, |frobInner (T a) A - y a| ≤ e₁) (h2 : fnorm A ≤ e₂) :
    (∑ a, y a ^ 2) / 2 - M.dim * (2 * e₂ * e₁ + e₁ ^ 2) / 2 ≤ frobNormSq A / 2 := by
  have hterm : ∀ a, y a ^ 2 ≤ frobInner (T a) A ^ 2 + (2 * e₂ * e₁ + e₁ ^ 2) := by
    intro a
    have h3 := abs_le.mp (h1 a)
    have h4 := (abs_coord_le hT a A).trans h2
    have he1 : 0 ≤ e₁ := (abs_nonneg _).trans (h1 a)
    set z := frobInner (T a) A
    have h5 : |y a| ≤ |z| + e₁ := by
      have : y a = z - (z - y a) := by ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add le_rfl (h1 a))
    have h6 : y a ^ 2 ≤ (|z| + e₁) ^ 2 := by
      rw [← sq_abs (y a)]; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    have h7 : (|z| + e₁) ^ 2 = z ^ 2 + 2 * |z| * e₁ + e₁ ^ 2 := by rw [add_sq, sq_abs]
    have h8 := mul_le_mul_of_nonneg_right h4 he1
    linarith
  have h3 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin M.dim))) => hterm a
  rw [Finset.sum_add_distrib] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 := bessel_frame hT A
  linarith

end Frame

/-! ### 3. Paths on the torus -/

lemma zmod_val_sub_one {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) : (x - 1).val = x.val - 1 := by
  have h1 : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).mp h)
  have h2 : x - 1 = ((x.val - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub h1, ZMod.natCast_zmod_val]; simp
  rw [h2, ZMod.val_natCast_of_lt (by have := x.val_lt; omega)]

lemma zmodDist_step {n : ℕ} [NeZero n] {a b : ZMod n} (h : a ≠ b) :
    ∃ a', zmodDist n a' b + 1 ≤ zmodDist n a b ∧ (a' = a + 1 ∨ a = a' + 1) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr h
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have p1 : 0 < (a - b).val := Nat.pos_of_ne_zero fun hz => h1 ((ZMod.val_eq_zero _).mp hz)
  have p2 : 0 < (b - a).val := Nat.pos_of_ne_zero fun hz => h2 ((ZMod.val_eq_zero _).mp hz)
  unfold zmodDist
  rcases le_total (a - b).val (b - a).val with hle | hle
  · refine ⟨a - 1, ?_, Or.inr (by ring)⟩
    have e : a - 1 - b = (a - b) - 1 := by ring
    have h3 := zmod_val_sub_one h1
    rw [← e] at h3
    have := min_le_left (a - 1 - b).val (b - (a - 1)).val
    omega
  · refine ⟨a + 1, ?_, Or.inl rfl⟩
    have e : b - (a + 1) = (b - a) - 1 := by ring
    have h3 := zmod_val_sub_one h2
    rw [← e] at h3
    have := min_le_right (a + 1 - b).val (b - (a + 1)).val
    omega

lemma zmodDist_eq_zero {n : ℕ} [NeZero n] {a b : ZMod n} (h : zmodDist n a b = 0) : a = b := by
  by_contra hne
  obtain ⟨a', h1, _⟩ := zmodDist_step hne
  omega

lemma torus_step {n : ℕ} [NeZero n] {a b : TorusSite n} (h : 0 < torusSiteDist n a b) :
    ∃ (a' : TorusSite n) (d : Bool), torusSiteDist n a' b + 1 ≤ torusSiteDist n a b ∧
      (a' = a + bondStep n d ∨ a = a' + bondStep n d) := by
  by_cases h1 : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := by
      intro h2
      rw [Prod.ext h1 h2, torusSiteDist_self] at h; exact lt_irrefl _ h
    obtain ⟨c, hc, hstep⟩ := zmodDist_step h2
    refine ⟨(a.1, c), true, ?_, ?_⟩
    · unfold torusSiteDist; simp only; omega
    · rcases hstep with hs | hs
      · left; ext <;> simp [bondStep, stepY, hs]
      · right; ext <;> simp [bondStep, stepY, hs]
  · obtain ⟨c, hc, hstep⟩ := zmodDist_step h1
    refine ⟨(c, a.2), false, ?_, ?_⟩
    · unfold torusSiteDist; simp only; omega
    · rcases hstep with hs | hs
      · left; ext <;> simp [bondStep, stepX, hs]
      · right; ext <;> simp [bondStep, stepX, hs]

/-- Chords add along a path: if all bonds close to `b` have chord at most `t`, two sites at distance `k`
have chord at most `k t`. -/
lemma chord_path {M : PCMGroupRep} {n : ℕ} [NeZero n] (q : TorusConfig M n) {t : ℝ} (ht : 0 ≤ t)
    (b : TorusSite n) (k₀ : ℕ)
    (hb : ∀ (z : TorusSite n) (d : Bool), torusSiteDist n z b ≤ k₀ → torusBondChord M n q (z, d) ≤ t) :
    ∀ k : ℕ, k ≤ k₀ → ∀ a : TorusSite n, torusSiteDist n a b ≤ k → M.chordDist (q a) (q b) ≤ k * t := by
  intro k
  induction k with
  | zero =>
    intro _ a ha
    have h0 : torusSiteDist n a b = 0 := Nat.le_zero.mp ha
    unfold torusSiteDist at h0
    have h1 := zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_right h0)
    have h2 := zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_left h0)
    rw [Prod.ext h1 h2, chordDist_self']; simp
  | succ k ih =>
    intro hk a ha
    by_cases hle : torusSiteDist n a b ≤ k
    · refine (ih (by omega) a hle).trans ?_
      push_cast; nlinarith
    · obtain ⟨a', d, h1, h2⟩ := torus_step (n := n) (a := a) (b := b) (by omega)
      have h3 := ih (by omega) a' (by omega)
      have h4 : M.chordDist (q a) (q a') ≤ t := by
        rcases h2 with rfl | h2
        · exact hb a d (by omega)
        · have := hb a' d (by omega)
          rw [torusBondChord_eq] at this
          rw [h2, chordDist_symm_def]; exact this
      have h5 := chordDist_triangle M (q a) (q a') (q b)
      push_cast; linarith

end PCMMassGap
