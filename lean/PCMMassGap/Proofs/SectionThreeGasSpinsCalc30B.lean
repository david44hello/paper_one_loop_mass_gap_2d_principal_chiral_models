-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeLogCurve30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAlong30B
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Matrix.Normed
import Mathlib

/-!
# Section 3, the gas of one step: the exponential at a large angle and the logarithm along a curve

* `spin_exp_growth`: the derivatives of `y ↦ exp y` at `ξ` are at most `C exp(C |ξ|)`, from
  `exp ξ = exp(ξ / n) ^ n`.
* `spin_log_curve`: `exp(ξ θ) exp(w θ) = exp(y θ) exp(ξ θ₀)` near `θ₀` for an angle `ξ θ₀` of any size. The
  derivatives of `y` keep the factor `s` of the derivatives of `ξ` and `w`.
-/

@[expose] public section

namespace PCMMassGap

namespace LogCurve

open scoped BigOperators Matrix ContDiff Topology
open Classical Filter

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section General

variable {E F G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedRing A] [NormedAlgebra ℝ A]

/-- Derivatives of a product: geometric bounds multiply, and the rates add. -/
lemma spin_mul_deriv {f g : E → A} (hf : ContDiff ℝ 8 f) (hg : ContDiff ℝ 8 g) {x : E} {a b α β : ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hfb : ∀ j ≤ 8, ‖iteratedFDeriv ℝ j f x‖ ≤ a * α ^ j)
    (hgb : ∀ j ≤ 8, ‖iteratedFDeriv ℝ j g x‖ ≤ b * β ^ j) {i : ℕ} (hi : i ≤ 8) :
    ‖iteratedFDeriv ℝ i (fun y => f y * g y) x‖ ≤ a * b * (α + β) ^ i := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := i) (by exact_mod_cast hi)).trans ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ i := by rw [Finset.mem_range] at hk; omega
  calc _ ≤ (i.choose k : ℝ) * (a * α ^ k) * (b * β ^ (i - k)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hfb k (hk'.trans hi)) (Nat.cast_nonneg _))
          (hgb (i - k) (by omega)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Derivatives of a power. -/
lemma spin_pow_deriv {f : E → A} (hf : ContDiff ℝ 8 f) {x : E} {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hfb : ∀ j ≤ 8, ‖iteratedFDeriv ℝ j f x‖ ≤ a * α ^ j) : ∀ (n i : ℕ), i ≤ 8 →
    ‖iteratedFDeriv ℝ i (fun y => f y ^ (n + 1)) x‖ ≤ a ^ (n + 1) * ((n + 1 : ℕ) * α) ^ i := by
  intro n
  induction n with
  | zero => intro i hi; simpa using hfb i hi
  | succ n ih =>
    intro i hi
    have h1 := spin_mul_deriv (hf.pow (n + 1)) hf (x := x) (a := a ^ (n + 1)) (α := (n + 1 : ℕ) * α) (by positivity)
      (by positivity) ih hfb hi
    have h2 : (fun y => f y ^ (n + 1 + 1)) = fun y => f y ^ (n + 1) * f y := funext fun y => pow_succ _ _
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    rw [pow_succ a (n + 1)]
    congr 2
    push_cast; ring

/-- Derivatives of a pair. -/
lemma spin_pair_deriv {f : E → F} {g : E → G} {x : E} (hf : ContDiffAt ℝ 8 f x) (hg : ContDiffAt ℝ 8 g x)
    {j : ℕ} (hj : j ≤ 8) {K : ℝ} (hfb : ‖iteratedFDeriv ℝ j f x‖ ≤ K) (hgb : ‖iteratedFDeriv ℝ j g x‖ ≤ K) :
    ‖iteratedFDeriv ℝ j (fun y => (f y, g y)) x‖ ≤ K := by
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
  refine ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans hfb) fun m => ?_
  have h1 := (ContinuousLinearMap.fst ℝ F G).iteratedFDeriv_comp_left (hf.prodMk hg) hj'
  have h2 := (ContinuousLinearMap.snd ℝ F G).iteratedFDeriv_comp_left (hf.prodMk hg) hj'
  have h3 : (iteratedFDeriv ℝ j (fun y => (f y, g y)) x m).1 = iteratedFDeriv ℝ j f x m :=
    (congrFun (congrArg DFunLike.coe h1) m).symm
  have h4 : (iteratedFDeriv ℝ j (fun y => (f y, g y)) x m).2 = iteratedFDeriv ℝ j g x m :=
    (congrFun (congrArg DFunLike.coe h2) m).symm
  have hP : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [Prod.norm_def, h3, h4]
  exact max_le ((ContinuousMultilinearMap.le_opNorm _ m).trans (mul_le_mul_of_nonneg_right hfb hP))
    ((ContinuousMultilinearMap.le_opNorm _ m).trans (mul_le_mul_of_nonneg_right hgb hP))

/-- A common bound of nine numbers. -/
lemma spin_common (B : ℕ → ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ k ≤ 8, B k ≤ C := by
  refine ⟨1 + ∑ k ∈ Finset.range 9, |B k|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun k hk => ?_⟩
  have h1 := Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega : k < 9))
  have h2 := le_abs_self (B k)
  linarith

end General

/-- The exponential in coordinates. -/
noncomputable def spinExp (T : Fin M.dim → Mat M) (y : Fin M.dim → ℝ) : Mat M := NormedSpace.exp (lieL T y)

lemma spin_contDiff_exp (T : Fin M.dim → Mat M) : ContDiff ℝ 8 (spinExp T) :=
  (contDiff_expMat.of_le le_top).comp (lieL T).contDiff

lemma spin_exp_zero (T : Fin M.dim → Mat M) : spinExp T 0 = 1 := by
  unfold spinExp; rw [map_zero, NormedSpace.exp_zero]

lemma spin_exp_nsmul (T : Fin M.dim → Mat M) (n : ℕ) (y : Fin M.dim → ℝ) :
    spinExp T ((n : ℝ) • y) = spinExp T y ^ n := by
  unfold spinExp
  rw [map_smul, Nat.cast_smul_eq_nsmul]
  exact Matrix.exp_nsmul n _

/-- **Derivatives of the exponential at an angle of any size.** -/
theorem spin_exp_growth (T : Fin M.dim → Mat M) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ξ : Fin M.dim → ℝ), ∀ j ≤ 8,
    ‖iteratedFDeriv ℝ j (spinExp T) ξ‖ ≤ C * Real.exp (C * ‖ξ‖) := by
  have hbd : ∀ k : ℕ, ∃ B : ℝ, k ≤ 8 → ∀ ζ ∈ Metric.closedBall (0 : Fin M.dim → ℝ) 1,
      ‖iteratedFDeriv ℝ k (spinExp T) ζ‖ ≤ B := by
    intro k
    by_cases hk : k ≤ 8
    · obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin M.dim → ℝ) 1).exists_bound_of_continuousOn
        ((spin_contDiff_exp T).continuous_iteratedFDeriv (m := k) (by exact_mod_cast hk)).continuousOn
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose B hB using hbd
  obtain ⟨A, hA1, hA⟩ := spin_common B
  have hA0 : 0 < A := by linarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  refine ⟨A ^ 2, hA1.trans hA2, fun ξ j hj => ?_⟩
  set n := ⌈‖ξ‖⌉₊ with hn
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hξn : ‖ξ‖ ≤ n := Nat.le_ceil _
  have hnξ : (n : ℝ) < ‖ξ‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg _)
  let J : (Fin M.dim → ℝ) →L[ℝ] (Fin M.dim → ℝ) := (((n + 1 : ℕ) : ℝ)⁻¹) • ContinuousLinearMap.id ℝ _
  have hJ : ∀ y, J y = ((n + 1 : ℕ) : ℝ)⁻¹ • y := fun y => rfl
  have hJn : ‖J‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    rw [hJ, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hJξ : J ξ ∈ Metric.closedBall (0 : Fin M.dim → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, hJ, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hN]
    push_cast; linarith
  have hroot : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i (spinExp T ∘ J) ξ‖ ≤ A * (((n + 1 : ℕ) : ℝ)⁻¹) ^ i := fun i hi =>
    (spin_comp_linear J (spin_contDiff_exp T).contDiffAt hi).trans
      (mul_le_mul ((hB i hi _ hJξ).trans (hA i hi)) (pow_le_pow_left₀ (norm_nonneg _) hJn i) (by positivity) hA0.le)
  have hpow : spinExp T = fun y => (spinExp T ∘ J) y ^ (n + 1) := by
    funext y
    rw [Function.comp_apply, ← spin_exp_nsmul, hJ, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
  rw [hpow]
  refine (spin_pow_deriv ((spin_contDiff_exp T).comp J.contDiff) hA0.le (by positivity) hroot n j hj).trans ?_
  rw [mul_inv_cancel₀ hN.ne', one_pow, mul_one]
  have hlog : Real.log A ≤ A := (Real.log_le_sub_one_of_pos hA0).trans (by linarith)
  have hlog0 : 0 ≤ Real.log A := Real.log_nonneg hA1
  calc A ^ (n + 1) = Real.exp (Real.log A * ((n : ℝ) + 1)) := by
        rw [← Real.rpow_natCast A (n + 1), Real.rpow_def_of_pos hA0]; push_cast; rfl
    _ ≤ Real.exp (Real.log A * 2 + A ^ 2 * ‖ξ‖) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : Real.log A * ((n : ℝ) + 1) ≤ Real.log A * (‖ξ‖ + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hlog0
        have h2 : Real.log A * ‖ξ‖ ≤ A ^ 2 * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (hlog.trans hA2) (norm_nonneg _)
        linarith
    _ = A ^ 2 * Real.exp (A ^ 2 * ‖ξ‖) := by
        rw [Real.exp_add, show Real.log A * 2 = Real.log A + Real.log A by ring, Real.exp_add, Real.exp_log hA0, sq]

/-! ### The product of the three exponentials -/

/-- The matrix `exp(ξ₀ + a) exp(c) exp(-ξ₀)`. -/
noncomputable def spinOuter (T : Fin M.dim → Mat M) (ξ₀ : Fin M.dim → ℝ)
    (p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ)) : Mat M :=
  spinExp T (ξ₀ + p.1) * (spinExp T p.2 * spinExp T (-ξ₀))

lemma spin_contDiff_outer (T : Fin M.dim → Mat M) (ξ₀ : Fin M.dim → ℝ) : ContDiff ℝ 8 (spinOuter T ξ₀) :=
  ((spin_contDiff_exp T).comp (contDiff_const.add contDiff_fst)).mul
    (((spin_contDiff_exp T).comp contDiff_snd).mul contDiff_const)

lemma spin_outer_zero (T : Fin M.dim → Mat M) (ξ₀ : Fin M.dim → ℝ) : spinOuter T ξ₀ 0 = 1 := by
  unfold spinOuter
  rw [Prod.fst_zero, Prod.snd_zero, add_zero, spin_exp_zero, one_mul]
  unfold spinExp
  rw [map_neg, ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl (lieL T ξ₀))), add_neg_cancel,
    NormedSpace.exp_zero]

lemma spin_outer_eq (hT : IsLieFrame M T) (ξ₀ a c : Fin M.dim → ℝ) :
    spinOuter T ξ₀ (a, c) = M.ρ (expG M T (ξ₀ + a) * expG M T c * (expG M T ξ₀)⁻¹) := by
  rw [map_mul, map_mul, rho_expG hT, rho_expG hT, rho_inv_expG hT, mul_assoc]
  rfl

lemma spin_outer_growth (T : Fin M.dim → Mat M) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (ξ₀ : Fin M.dim → ℝ), ∀ j ≤ 8,
    ‖iteratedFDeriv ℝ j (spinOuter T ξ₀) 0‖ ≤ C * Real.exp (C * ‖ξ₀‖) := by
  obtain ⟨C, hC1, hC⟩ := spin_exp_growth T
  have hC0 : 0 < C := by linarith
  have hfst : ‖ContinuousLinearMap.fst ℝ (Fin M.dim → ℝ) (Fin M.dim → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  have hsnd : ‖ContinuousLinearMap.snd ℝ (Fin M.dim → ℝ) (Fin M.dim → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_snd_le _ _ _
  refine ⟨2 ^ 8 * C ^ 3 + 2 * C, by nlinarith [pow_pos hC0 3], fun ξ₀ j hj => ?_⟩
  set K := C * Real.exp (C * ‖ξ₀‖) with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i
      (fun p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) => spinExp T (ξ₀ + p.1)) 0‖ ≤ K * 1 ^ i := fun i hi => by
    have hg : ContDiff ℝ 8 fun y => spinExp T (ξ₀ + y) := (spin_contDiff_exp T).comp (contDiff_const.add contDiff_id)
    have h2 := spin_comp_linear (ContinuousLinearMap.fst ℝ (Fin M.dim → ℝ) (Fin M.dim → ℝ)) (x := 0)
      (hg.contDiffAt) hi
    rw [map_zero, iteratedFDeriv_comp_add_left, add_zero] at h2
    exact h2.trans (mul_le_mul (hC ξ₀ i hi) (pow_le_pow_left₀ (norm_nonneg _) hfst i) (by positivity) hK0)
  have h2 : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i
      (fun p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) => spinExp T p.2) 0‖ ≤ C * 1 ^ i := fun i hi => by
    have h2 := spin_comp_linear (ContinuousLinearMap.snd ℝ (Fin M.dim → ℝ) (Fin M.dim → ℝ)) (x := 0)
      ((spin_contDiff_exp T).contDiffAt) hi
    have h3 := hC 0 i hi
    rw [norm_zero, mul_zero, Real.exp_zero, mul_one] at h3
    rw [map_zero] at h2
    exact h2.trans (mul_le_mul h3 (pow_le_pow_left₀ (norm_nonneg _) hsnd i) (by positivity) hC0.le)
  have h3 : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i
      (fun _ : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) => spinExp T (-ξ₀)) 0‖ ≤ K * 0 ^ i := fun i _ => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h4 := hC (-ξ₀) 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero, norm_neg] at h4
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]; exact h4
    · rw [iteratedFDeriv_const_of_ne hi0.ne', Pi.zero_apply, norm_zero]; positivity
  have h4 : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i
      (fun p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) => spinExp T p.2 * spinExp T (-ξ₀)) 0‖ ≤
        C * K * (1 + 0) ^ i := fun i hi =>
    spin_mul_deriv ((spin_contDiff_exp T).comp contDiff_snd) contDiff_const hC0.le zero_le_one h2 h3 hi
  have h5 := spin_mul_deriv (f := fun p : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) => spinExp T (ξ₀ + p.1))
    ((spin_contDiff_exp T).comp (contDiff_const.add contDiff_fst))
    (((spin_contDiff_exp T).comp contDiff_snd).mul contDiff_const) hK0 zero_le_one h1 h4 hj
  refine (h5 : ‖iteratedFDeriv ℝ j (spinOuter T ξ₀) 0‖ ≤ _).trans ?_
  have h6 : ((1 : ℝ) + (1 + 0)) ^ j ≤ 2 ^ 8 := by
    rw [show (1 : ℝ) + (1 + 0) = 2 by norm_num]; exact pow_le_pow_right₀ (by norm_num) hj
  calc K * (C * K) * (1 + (1 + 0)) ^ j ≤ K * (C * K) * 2 ^ 8 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 2 ^ 8 * C ^ 3 * Real.exp (2 * C * ‖ξ₀‖) := by
        have h7 : Real.exp (2 * C * ‖ξ₀‖) = Real.exp (C * ‖ξ₀‖) * Real.exp (C * ‖ξ₀‖) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hK, h7]; ring
    _ ≤ (2 ^ 8 * C ^ 3 + 2 * C) * Real.exp ((2 ^ 8 * C ^ 3 + 2 * C) * ‖ξ₀‖) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hC0 3]) (norm_nonneg _)

/-! ### The logarithm along a curve at an angle of any size -/

/-- **The logarithm along a curve, at an angle of any size.** The derivatives of `y` keep the factor `s`. -/
theorem spin_log_curve (hT : IsLieFrame M T) (ch : LieChart M T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ₀ : E)
      (ξ w : E → Fin M.dim → ℝ), ContDiffAt ℝ 8 ξ θ₀ → ContDiffAt ℝ 8 w θ₀ → w θ₀ = 0 →
      ∀ D s : ℝ, 0 ≤ D → 0 < s → s ≤ 1 →
      (∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i ξ θ₀‖ ≤ D ^ i * s) →
      (∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i w θ₀‖ ≤ D ^ i * s) →
      ∃ y : E → EuclideanSpace ℝ (Fin M.dim), ContDiffAt ℝ 8 y θ₀ ∧ y θ₀ = 0 ∧
        (∀ᶠ θ in 𝓝 θ₀, expG M T (ξ θ) * expG M T (w θ) = expG M T (y θ) * expG M T (ξ θ₀)) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ 8 →
          ‖iteratedFDeriv ℝ i y θ₀‖ ≤ C * Real.exp (C * ‖ξ θ₀‖) * D ^ i * s := by
  obtain ⟨F, hF, hFe⟩ := exists_smooth_log hT ch
  obtain ⟨C₁, hC₁1, hC₁⟩ := spin_outer_growth T
  have hC₁0 : 0 < C₁ := by linarith
  let L : (Fin M.dim → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin M.dim) :=
    ((EuclideanSpace.equiv (Fin M.dim) ℝ).symm : (Fin M.dim → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin M.dim))
  have hLF : ContDiffAt ℝ 8 (L ∘ F) 1 := L.contDiff.contDiffAt.comp (1 : Mat M) hF
  obtain ⟨C₂, hC₂1, hC₂⟩ := spin_common fun k => ‖iteratedFDeriv ℝ k (L ∘ F) (1 : Mat M)‖
  have hC₂0 : 0 < C₂ := by linarith
  have h8 : ∀ i ≤ 8, (i.factorial : ℝ) ≤ (8 : ℕ).factorial := fun i hi => by
    exact_mod_cast Nat.factorial_le hi
  have h81 : (1 : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 8)
  set f8 : ℝ := ((8 : ℕ).factorial : ℝ) with hf8
  have hf80 : 0 < f8 := by linarith
  have hF1 : F 1 = 0 := by
    have h1 := hFe.self_of_nhds
    rw [map_one] at h1
    rw [← h1]
    have h2 := (ch.psi_exp 0 (Metric.mem_ball_self ch.r₀_pos)).2
    rwa [expG_zero] at h2
  refine ⟨f8 * (f8 * C₂ * C₁ ^ 8) + 8 * C₁, by nlinarith [mul_pos hf80 (mul_pos (mul_pos hf80 hC₂0) (pow_pos hC₁0 8))],
    ?_⟩
  intro E _ _ θ₀ ξ w hξ hw hw0 D s hD hs hs1 hξD hwD
  set ξ₀ := ξ θ₀ with hξ₀
  -- the outer function
  let Φ : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) → EuclideanSpace ℝ (Fin M.dim) := (L ∘ F) ∘ spinOuter T ξ₀
  have hLF' : ContDiffAt ℝ 8 (L ∘ F) (spinOuter T ξ₀ 0) := by rw [spin_outer_zero]; exact hLF
  have hΦ : ContDiffAt ℝ 8 Φ 0 := hLF'.comp 0 (spin_contDiff_outer T ξ₀).contDiffAt
  have hΦ0 : Φ 0 = 0 := by
    change L (F (spinOuter T ξ₀ 0)) = 0
    rw [spin_outer_zero, hF1, map_zero]
  set K₁ := C₁ * Real.exp (C₁ * ‖ξ₀‖) with hK₁
  have hK₁1 : 1 ≤ K₁ := by
    have := Real.one_le_exp (by positivity : 0 ≤ C₁ * ‖ξ₀‖)
    nlinarith
  set K := f8 * C₂ * K₁ ^ 8 with hK
  have hK0 : 0 < K := by positivity
  have hΦD : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k Φ 0‖ ≤ K := fun k hk => by
    have h1 := norm_iteratedFDeriv_comp_le_at hLF' (spin_contDiff_outer T ξ₀).contDiffAt hk (C := C₂) (D := K₁)
      (fun j hj => by rw [spin_outer_zero]; exact hC₂ j (hj.trans hk))
      fun j hj1 hj => (hC₁ ξ₀ j (hj.trans hk)).trans (le_self_pow₀ hK₁1 (by omega))
    refine h1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (h8 k hk) hC₂0.le) (pow_le_pow_right₀ hK₁1 hk) (by positivity)
      (by positivity)
  -- the scaled curve
  let S : (Fin M.dim → ℝ) × (Fin M.dim → ℝ) →L[ℝ] (Fin M.dim → ℝ) × (Fin M.dim → ℝ) :=
    s • ContinuousLinearMap.id ℝ _
  have hSn : ‖S‖ ≤ s := by
    refine ContinuousLinearMap.opNorm_le_bound _ hs.le fun p => le_of_eq ?_
    change ‖s • p‖ = _
    rw [norm_smul, Real.norm_of_nonneg hs.le]
  let a : E → Fin M.dim → ℝ := fun θ => ξ θ - ξ₀
  have ha : ContDiffAt ℝ 8 a θ₀ := hξ.sub contDiffAt_const
  let c : E → (Fin M.dim → ℝ) × (Fin M.dim → ℝ) := fun θ => ((s⁻¹ • a) θ, (s⁻¹ • w) θ)
  have ha' : ContDiffAt ℝ 8 (s⁻¹ • a) θ₀ := ha.const_smul s⁻¹
  have hw' : ContDiffAt ℝ 8 (s⁻¹ • w) θ₀ := hw.const_smul s⁻¹
  have hc : ContDiffAt ℝ 8 c θ₀ := ha'.prodMk hw'
  have hSc : ∀ θ, S (c θ) = (a θ, w θ) := fun θ => by
    change s • c θ = _
    simp only [c, Pi.smul_apply, Prod.smul_mk, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hc0 : c θ₀ = 0 := by
    simp only [c, a, Pi.smul_apply, hw0, ← hξ₀, sub_self, smul_zero]; rfl
  have hS0 : S (c θ₀) = 0 := by rw [hc0, map_zero]
  let G := Φ ∘ S
  have hG : ContDiffAt ℝ 8 G (c θ₀) := by
    refine ContDiffAt.comp (c θ₀) ?_ S.contDiff.contDiffAt
    rw [hS0]; exact hΦ
  have hGD : ∀ k ≤ 8, ‖iteratedFDeriv ℝ k G (c θ₀)‖ ≤ K * s := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [norm_iteratedFDeriv_zero]
      change ‖Φ (S (c θ₀))‖ ≤ _
      rw [hS0, hΦ0, norm_zero]; positivity
    · have h1 := spin_comp_linear S (x := c θ₀) (g := Φ) (by rw [hS0]; exact hΦ) hk
      rw [hS0] at h1
      refine h1.trans (mul_le_mul (hΦD k hk) ?_ (by positivity) hK0.le)
      calc ‖S‖ ^ k ≤ s ^ k := pow_le_pow_left₀ (norm_nonneg _) hSn k
        _ ≤ s := pow_le_of_le_one hs.le hs1 hk0.ne'
  have hone : ∀ (u : E → Fin M.dim → ℝ) (j : ℕ), j ≤ 8 → ContDiffAt ℝ 8 u θ₀ →
      ‖iteratedFDeriv ℝ j u θ₀‖ ≤ D ^ j * s → ‖iteratedFDeriv ℝ j (s⁻¹ • u) θ₀‖ ≤ D ^ j := by
    intro u j hj hu hb
    rw [iteratedFDeriv_const_smul_apply (hu.of_le (by exact_mod_cast hj)), norm_smul, norm_inv,
      Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, mul_comm]
    exact hb
  have haD : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j a θ₀‖ ≤ D ^ j * s := fun j hj1 hj => by
    have h1 : a = ξ + fun _ => -ξ₀ := funext fun θ => sub_eq_add_neg _ _
    have h2 := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (x := θ₀) (f := ξ) (g := fun _ => -ξ₀)
      (hξ.of_le (by exact_mod_cast hj)) contDiffAt_const
    rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, add_zero] at h2
    rw [h1, h2]
    exact hξD j hj1 hj
  have hcD : ∀ j : ℕ, 1 ≤ j → j ≤ 8 → ‖iteratedFDeriv ℝ j c θ₀‖ ≤ D ^ j := fun j hj1 hj =>
    spin_pair_deriv ha' hw' hj (hone a j hj ha (haD j hj1 hj))
      (hone w j hj hw (hwD j hj1 hj))
  refine ⟨G ∘ c, hG.comp θ₀ hc, ?_, ?_, fun i hi1 hi8 => ?_⟩
  · change Φ (S (c θ₀)) = 0
    rw [hS0, hΦ0]
  · let γ : E → M.G := fun θ => expG M T (ξ θ) * expG M T (w θ) * (expG M T ξ₀)⁻¹
    have hγc : Tendsto γ (𝓝 θ₀) (𝓝 1) := by
      have h1 : ContinuousAt γ θ₀ :=
        ((ch.exp_cont.continuousAt.comp hξ.continuousAt).mul
          (ch.exp_cont.continuousAt.comp hw.continuousAt)).mul continuousAt_const
      have h2 : γ θ₀ = 1 := by simp only [γ, hw0, expG_zero, mul_one, ← hξ₀, mul_inv_cancel]
      rw [← h2]; exact h1
    filter_upwards [hγc.eventually hFe, hγc.eventually (ch.W₀_open.mem_nhds ch.one_mem)] with θ h1 h2
    have h3 : (G ∘ c) θ = L (ch.psi (γ θ)) := by
      change L (F (spinOuter T ξ₀ (S (c θ)))) = _
      rw [hSc, spin_outer_eq hT, h1]
      have h5 : ξ₀ + a θ = ξ θ := add_sub_cancel _ _
      rw [h5]
    have h4 : expG M T ((G ∘ c) θ) = γ θ := by
      rw [h3]; exact (ch.exp_psi _ h2).2
    rw [h4]
    simp only [γ, inv_mul_cancel_right]
  · have h1 := norm_iteratedFDeriv_comp_le_at hG hc hi8 (C := K * s) (D := D)
      (fun j hj => hGD j (hj.trans hi8)) fun j hj1 hj => hcD j hj1 (hj.trans hi8)
    refine h1.trans ?_
    set Q := f8 * (f8 * C₂ * C₁ ^ 8) with hQ
    have hQ0 : 0 < Q := by positivity
    have h2 : f8 * K ≤ (Q + 8 * C₁) * Real.exp ((Q + 8 * C₁) * ‖ξ₀‖) := by
      have h3 : f8 * K = Q * Real.exp (8 * C₁ * ‖ξ₀‖) := by
        have h4 : Real.exp (8 * C₁ * ‖ξ₀‖) = Real.exp (C₁ * ‖ξ₀‖) ^ 8 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hK, hK₁, hQ, h4]; ring
      rw [h3]
      refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc (i.factorial : ℝ) * (K * s) * D ^ i ≤ f8 * (K * s) * D ^ i := by
          have := h8 i hi8
          gcongr
      _ = f8 * K * D ^ i * s := by ring
      _ ≤ _ := by gcongr

end LogCurve

end PCMMassGap
