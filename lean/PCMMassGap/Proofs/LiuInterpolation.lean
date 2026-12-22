-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import PCMMassGap.Defs.LiuStatements
import PCMMassGap.Proofs.ConcreteHessianOrder1AndRes29
import PCMMassGap.Proofs.ConcreteScoreDeriv
import Mathlib

/-!
# From `C¹` fields to values on the edges

`[Liu, Prop. 5.1]` bounds the current of a `C¹` field on the unit square. Values on the edges are the midpoint values of a `C¹` field,
interpolated by the clamped cubic `3t² - 2t³` in each coordinate and constant beyond the outer midpoints. Its `C¹` norm is at most a
constant times the discrete norm `staggeredCellC1Norm`.
-/

namespace PCMMassGap

/-! ### 1. The clamped cubic -/

/-- The derivative `6u(1 - u)` of the cubic, cut off outside `[0, 1]`. -/
noncomputable def linPhi (u : ℝ) : ℝ := max 0 (6 * u * (1 - u))

/-- The clamped cubic: `0` for `t ≤ 0`, `3t² - 2t³` on `[0, 1]`, `1` for `t ≥ 1`, written as an integral of its derivative. -/
noncomputable def linStep (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, linPhi u

lemma lin_phi_cont : Continuous linPhi := by unfold linPhi; fun_prop

lemma lin_phi_nonneg (u : ℝ) : 0 ≤ linPhi u := le_max_left _ _

lemma lin_phi_le (u : ℝ) : linPhi u ≤ 3 / 2 := max_le (by norm_num) (by nlinarith [sq_nonneg (2 * u - 1)])

lemma lin_phi_of_nonpos {u : ℝ} (h : u ≤ 0) : linPhi u = 0 :=
  max_eq_left (by nlinarith [mul_nonneg (neg_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 1 - u)])

lemma lin_phi_of_one_le {u : ℝ} (h : 1 ≤ u) : linPhi u = 0 :=
  max_eq_left (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 1)])

lemma lin_step_hasDerivAt (t : ℝ) : HasDerivAt linStep (linPhi t) t :=
  (lin_phi_cont.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma lin_step_contDiff : ContDiff ℝ 1 linStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (lin_step_hasDerivAt t).differentiableAt, ?_⟩
  rw [show deriv linStep = linPhi from funext fun t => (lin_step_hasDerivAt t).deriv]
  exact lin_phi_cont

lemma lin_step_of_nonpos {t : ℝ} (h : t ≤ 0) : linStep t = 0 := by
  have h1 : ∫ u in (0 : ℝ)..t, linPhi u = ∫ _u in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_ge h] at hu; exact lin_phi_of_nonpos hu.2
  unfold linStep; rw [h1]; simp

/-- On `[0, 1]` the step is `3t² - 2t³`. -/
lemma lin_step_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : linStep t = 3 * t ^ 2 - 2 * t ^ 3 := by
  have h : ∫ u in (0 : ℝ)..t, linPhi u = (3 * t ^ 2 - 2 * t ^ 3) - (3 * (0 : ℝ) ^ 2 - 2 * (0 : ℝ) ^ 3) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => 3 * u ^ 2 - 2 * u ^ 3) (fun u hu => ?_)
      (lin_phi_cont.intervalIntegrable _ _)
    rw [Set.uIcc_of_le h0] at hu
    have hphi : linPhi u = 6 * u * (1 - u) :=
      max_eq_right (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2]))
    have hd := ((hasDerivAt_pow 2 u).const_mul 3).sub ((hasDerivAt_pow 3 u).const_mul 2)
    refine hd.congr_deriv ?_
    rw [hphi]; push_cast; ring
  unfold linStep; rw [h]; ring

lemma lin_step_of_one_le {t : ℝ} (h : 1 ≤ t) : linStep t = 1 := by
  have h1 : ∫ u in (1 : ℝ)..t, linPhi u = ∫ _u in (1 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le h] at hu; exact lin_phi_of_one_le hu.1
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (lin_phi_cont.intervalIntegrable 0 1) (lin_phi_cont.intervalIntegrable 1 t)
  have h3 := lin_step_eq zero_le_one le_rfl
  unfold linStep at h3 ⊢
  rw [← h2, h1, h3]; simp; norm_num

lemma lin_step_mem (t : ℝ) : 0 ≤ linStep t ∧ linStep t ≤ 1 := by
  rcases le_total t 0 with h | h
  · rw [lin_step_of_nonpos h]; exact ⟨le_rfl, zero_le_one⟩
  rcases le_total 1 t with h1 | h1
  · rw [lin_step_of_one_le h1]; exact ⟨zero_le_one, le_rfl⟩
  rw [lin_step_eq h h1]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 3 - 2 * t)]
  · nlinarith [mul_nonneg (sq_nonneg (1 - t)) (by linarith : (0 : ℝ) ≤ 1 + 2 * t)]

/-! ### 2. Interpolation in one variable -/

section OneVariable

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Interpolation of the values `f 0, ..., f n` at the points `0, ..., n`, constant outside `[0, n]`. -/
noncomputable def linI (n : ℕ) (f : ℕ → E) (x : ℝ) : E :=
  f 0 + ∑ i ∈ Finset.range n, linStep (x - i) • (f (i + 1) - f i)

/-- The derivative of `linI`. -/
noncomputable def linD (n : ℕ) (f : ℕ → E) (x : ℝ) : E :=
  ∑ i ∈ Finset.range n, linPhi (x - i) • (f (i + 1) - f i)

lemma lin_I_succ (n : ℕ) (f : ℕ → E) (x : ℝ) :
    linI (n + 1) f x = linI n f x + linStep (x - n) • (f (n + 1) - f n) := by
  unfold linI; rw [Finset.sum_range_succ, add_assoc]

lemma lin_I_of_le (n : ℕ) (f : ℕ → E) {x : ℝ} (h : (n : ℝ) ≤ x) : linI n f x = f n := by
  induction n with
  | zero => simp [linI]
  | succ n ih =>
    push_cast at h
    rw [lin_I_succ, ih (by linarith), lin_step_of_one_le (by linarith), one_smul]; abel

lemma lin_I_node {n k : ℕ} (h : k ≤ n) (f : ℕ → E) : linI n f (k : ℝ) = f k := by
  induction n, h using Nat.le_induction with
  | base => exact lin_I_of_le k f le_rfl
  | succ n hn ih =>
    have hc : (k : ℝ) ≤ n := by exact_mod_cast hn
    rw [lin_I_succ, ih, lin_step_of_nonpos (by linarith), zero_smul, add_zero]

/-- The interpolated value lies in every convex set that contains the given values. -/
lemma lin_I_mem (P : E → Prop) (hP : ∀ (A B : E) (t : ℝ), 0 ≤ t → t ≤ 1 → P A → P B → P (A + t • (B - A)))
    (n : ℕ) (f : ℕ → E) (hf : ∀ i ≤ n, P (f i)) (x : ℝ) : P (linI n f x) := by
  induction n with
  | zero => simpa [linI] using hf 0 le_rfl
  | succ n ih =>
    rw [lin_I_succ]
    rcases le_total x n with h | h
    · rw [lin_step_of_nonpos (by linarith), zero_smul, add_zero]
      exact ih fun i hi => hf i (by omega)
    · rw [lin_I_of_le n f h]
      exact hP _ _ _ (lin_step_mem _).1 (lin_step_mem _).2 (hf n (by omega)) (hf (n + 1) le_rfl)

lemma lin_I_sub (n : ℕ) (f g : ℕ → E) (x : ℝ) : linI n f x - linI n g x = linI n (fun i => f i - g i) x := by
  unfold linI
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_sub]; congr 1; exact sub_sub_sub_comm _ _ _ _

/-- At each point at most one term of the derivative is not zero. -/
lemma lin_D_cases (n : ℕ) (f : ℕ → E) (x : ℝ) :
    linD n f x = 0 ∨ ∃ i < n, linD n f x = linPhi (x - i) • (f (i + 1) - f i) := by
  by_cases h : ∃ i < n, linPhi (x - i) ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    refine Or.inr ⟨i, hi, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j _ hj => ?_⟩
    have hi0 : 0 < x - i := by by_contra hc; exact hne (lin_phi_of_nonpos (not_lt.1 hc))
    have hi1 : x - i < 1 := by by_contra hc; exact hne (lin_phi_of_one_le (not_lt.1 hc))
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      rw [lin_phi_of_one_le (by linarith), zero_smul]
    · have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      rw [lin_phi_of_nonpos (by linarith), zero_smul]
  · push Not at h
    exact Or.inl (Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.1 hi), zero_smul])

end OneVariable

section OneVariableDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma lin_I_hasDerivAt (n : ℕ) (f : ℕ → E) (x : ℝ) : HasDerivAt (linI n f) (linD n f x) x := by
  unfold linI linD
  refine HasDerivAt.const_add _ (HasDerivAt.fun_sum fun i _ => ?_)
  exact ((lin_step_hasDerivAt (x - i)).comp_sub_const x (i : ℝ)).smul_const _

lemma lin_I_hasDerivAt_param (n : ℕ) (g : ℕ → ℝ → E) (g' : ℕ → E) (x t : ℝ)
    (hg : ∀ i, HasDerivAt (g i) (g' i) t) : HasDerivAt (fun s => linI n (fun i => g i s) x) (linI n g' x) t := by
  unfold linI
  exact (hg 0).fun_add (HasDerivAt.fun_sum fun i _ => ((hg (i + 1)).fun_sub (hg i)).fun_const_smul _)

lemma lin_I_contDiff (n : ℕ) (g : ℕ → ℝ × ℝ → E) (x : ℝ × ℝ → ℝ) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hx : ContDiff ℝ 1 x) : ContDiff ℝ 1 fun z => linI n (fun i => g i z) (x z) := by
  unfold linI
  exact (hg 0).add (ContDiff.sum fun i _ =>
    (lin_step_contDiff.comp (hx.sub contDiff_const)).smul ((hg (i + 1)).sub (hg i)))

end OneVariableDeriv

/-! ### 3. Partial derivatives -/

lemma lin_fderiv_fst {g : ℝ × ℝ → ℂ} {z : ℝ × ℝ} {d : ℂ} (hg : DifferentiableAt ℝ g z)
    (h : HasDerivAt (fun t => g (t, z.2)) d z.1) : fderiv ℝ g z (1, 0) = d := by
  have h1 : HasDerivAt (fun t : ℝ => (t, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hg' : HasFDerivAt g (fderiv ℝ g z) (z.1, z.2) := hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt z.1 h1).unique h

lemma lin_fderiv_snd {g : ℝ × ℝ → ℂ} {z : ℝ × ℝ} {d : ℂ} (hg : DifferentiableAt ℝ g z)
    (h : HasDerivAt (fun t => g (z.1, t)) d z.2) : fderiv ℝ g z (0, 1) = d := by
  have h1 : HasDerivAt (fun t : ℝ => (z.1, t)) ((0 : ℝ), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hg' : HasFDerivAt g (fderiv ℝ g z) (z.1, z.2) := hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt z.2 h1).unique h

/-! ### 4. The interpolated matrix field -/

section Field

variable {N : ℕ}

lemma lin_I_apply (n : ℕ) (f : ℕ → Matrix (Fin N) (Fin N) ℂ) (x : ℝ) (a b : Fin N) :
    linI n f x a b = linI n (fun i => f i a b) x := by
  simp [linI, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply]

lemma lin_D_apply (n : ℕ) (f : ℕ → Matrix (Fin N) (Fin N) ℂ) (x : ℝ) (a b : Fin N) :
    linD n f x a b = linD n (fun i => f i a b) x := by
  simp [linD, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply]

/-- The product interpolation of the values `f i j`, `i ≤ n`, `j ≤ m`, in the coordinates `x = S z₁ - c₁`, `y = S z₂ - c₂`. -/
noncomputable def linField (n m : ℕ) (f : ℕ → ℕ → Matrix (Fin N) (Fin N) ℂ) (S c₁ c₂ : ℝ) (z : ℝ × ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  linI n (fun i => linI m (f i) (S * z.2 - c₂)) (S * z.1 - c₁)

lemma lin_field_apply (n m : ℕ) (f : ℕ → ℕ → Matrix (Fin N) (Fin N) ℂ) (S c₁ c₂ : ℝ) (z : ℝ × ℝ) (a b : Fin N) :
    linField n m f S c₁ c₂ z a b = linI n (fun i => linI m (fun j => f i j a b) (S * z.2 - c₂)) (S * z.1 - c₁) := by
  unfold linField
  rw [lin_I_apply]
  simp only [lin_I_apply]

lemma lin_field_contDiff (n m : ℕ) (f : ℕ → ℕ → Matrix (Fin N) (Fin N) ℂ) (S c₁ c₂ : ℝ) (a b : Fin N) :
    ContDiff ℝ 1 fun z => linField n m f S c₁ c₂ z a b := by
  simp only [lin_field_apply]
  refine lin_I_contDiff n (fun i z => linI m (fun j => f i j a b) (S * z.2 - c₂)) (fun z => S * z.1 - c₁) (fun i => ?_)
    ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  exact lin_I_contDiff m (fun j _ => f i j a b) (fun z => S * z.2 - c₂) (fun j => contDiff_const)
    ((contDiff_const.mul contDiff_snd).sub contDiff_const)

lemma lin_field_node {n m i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) (f : ℕ → ℕ → Matrix (Fin N) (Fin N) ℂ)
    {S c₁ c₂ : ℝ} {z : ℝ × ℝ} (h1 : S * z.1 - c₁ = i) (h2 : S * z.2 - c₂ = j) :
    linField n m f S c₁ c₂ z = f i j := by
  unfold linField
  rw [h1, h2, lin_I_node hi, lin_I_node hj]

lemma lin_field_mem (P : Matrix (Fin N) (Fin N) ℂ → Prop)
    (hP : ∀ (A B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ), 0 ≤ t → t ≤ 1 → P A → P B → P (A + t • (B - A)))
    (n m : ℕ) (f : ℕ → ℕ → Matrix (Fin N) (Fin N) ℂ) (hf : ∀ i ≤ n, ∀ j ≤ m, P (f i j)) (S c₁ c₂ : ℝ) (z : ℝ × ℝ) :
    P (linField n m f S c₁ c₂ z) :=
  lin_I_mem P hP n _ (fun i hi => lin_I_mem P hP m _ (hf i hi) _) _

lemma lin_affine_hasDerivAt (S c t : ℝ) : HasDerivAt (fun s : ℝ => S * s - c) S t := by
  simpa using ((hasDerivAt_id t).const_mul S).sub_const c

lemma lin_partial_fst (n m : ℕ) (f : ℕ → ℕ → Matrix (Fin N) (Fin N) ℂ) (S c₁ c₂ : ℝ) (z : ℝ × ℝ) :
    matPartial (linField n m f S c₁ c₂) (1, 0) z =
      S • linD n (fun i => linI m (f i) (S * z.2 - c₂)) (S * z.1 - c₁) := by
  ext a b
  rw [Matrix.smul_apply, lin_D_apply]
  refine lin_fderiv_fst ((lin_field_contDiff n m f S c₁ c₂ a b).differentiable one_ne_zero z) ?_
  simp only [lin_field_apply, lin_I_apply]
  exact HasDerivAt.scomp (g₁ := linI n fun i => linI m (fun j => f i j a b) (S * z.2 - c₂)) z.1
    (lin_I_hasDerivAt n _ (S * z.1 - c₁)) (lin_affine_hasDerivAt S c₁ z.1)

lemma lin_partial_snd (n m : ℕ) (f : ℕ → ℕ → Matrix (Fin N) (Fin N) ℂ) (S c₁ c₂ : ℝ) (z : ℝ × ℝ) :
    matPartial (linField n m f S c₁ c₂) (0, 1) z =
      linI n (fun i => S • linD m (f i) (S * z.2 - c₂)) (S * z.1 - c₁) := by
  ext a b
  rw [lin_I_apply]
  refine lin_fderiv_snd ((lin_field_contDiff n m f S c₁ c₂ a b).differentiable one_ne_zero z) ?_
  simp only [lin_field_apply, Matrix.smul_apply, lin_D_apply]
  exact lin_I_hasDerivAt_param n (fun i t => linI m (fun j => f i j a b) (S * t - c₂)) _ _ z.2 fun i =>
    HasDerivAt.scomp (g₁ := linI m fun j => f i j a b) z.2
      (lin_I_hasDerivAt m _ (S * z.2 - c₂)) (lin_affine_hasDerivAt S c₂ z.2)

/-! ### 5. Norms -/

lemma lin_norm_smul (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (r • A)) = |r| * Real.sqrt (frobNormSq A) := by
  rw [show r • A = (r : ℂ) • A by ext a b; simp]
  exact sqrt_frobNormSq_smul r A

lemma lin_norm_convex (D : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hA : Real.sqrt (frobNormSq A) ≤ D) (hB : Real.sqrt (frobNormSq B) ≤ D) :
    Real.sqrt (frobNormSq (A + t • (B - A))) ≤ D := by
  rw [show A + t • (B - A) = (1 - t) • A + t • B by rw [smul_sub, sub_smul, one_smul]; abel]
  refine (sqrt_frobNormSq_add_le _ _).trans ?_
  rw [lin_norm_smul, lin_norm_smul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
  nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hB h0]

lemma lin_norm_D_le {D : ℝ} (hD : 0 ≤ D) (n : ℕ) (f : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (hf : ∀ i < n, Real.sqrt (frobNormSq (f (i + 1) - f i)) ≤ D) (x : ℝ) :
    Real.sqrt (frobNormSq (linD n f x)) ≤ 3 / 2 * D := by
  rcases lin_D_cases n f x with h | ⟨i, hi, h⟩
  · rw [h]
    have h0 : Real.sqrt (frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ)) = 0 := by simp [frobNormSq, frobInner]
    rw [h0]; positivity
  · rw [h, lin_norm_smul, abs_of_nonneg (lin_phi_nonneg _)]
    exact mul_le_mul (lin_phi_le _) (hf i hi) (Real.sqrt_nonneg _) (by norm_num)

lemma lin_norm_partial_fst {D S : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) (n m : ℕ) (f : ℕ → ℕ → Matrix (Fin N) (Fin N) ℂ)
    (hf : ∀ i < n, ∀ j ≤ m, Real.sqrt (frobNormSq (f (i + 1) j - f i j)) ≤ D) (c₁ c₂ : ℝ) (z : ℝ × ℝ) :
    Real.sqrt (frobNormSq (matPartial (linField n m f S c₁ c₂) (1, 0) z)) ≤ S * (3 / 2 * D) := by
  rw [lin_partial_fst, lin_norm_smul, abs_of_nonneg hS]
  refine mul_le_mul_of_nonneg_left (lin_norm_D_le hD n _ (fun i hi => ?_) _) hS
  rw [lin_I_sub]
  exact lin_I_mem (fun A => Real.sqrt (frobNormSq A) ≤ D) (lin_norm_convex D) m _ (hf i hi) _

lemma lin_norm_partial_snd {D S : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) (n m : ℕ) (f : ℕ → ℕ → Matrix (Fin N) (Fin N) ℂ)
    (hf : ∀ i ≤ n, ∀ j < m, Real.sqrt (frobNormSq (f i (j + 1) - f i j)) ≤ D) (c₁ c₂ : ℝ) (z : ℝ × ℝ) :
    Real.sqrt (frobNormSq (matPartial (linField n m f S c₁ c₂) (0, 1) z)) ≤ S * (3 / 2 * D) := by
  rw [lin_partial_snd]
  refine lin_I_mem (fun A => Real.sqrt (frobNormSq A) ≤ S * (3 / 2 * D)) (lin_norm_convex _) n _ (fun i hi => ?_) _
  rw [lin_norm_smul, abs_of_nonneg hS]
  exact mul_le_mul_of_nonneg_left (lin_norm_D_le hD m _ (hf i hi) _) hS

end Field

/-- The Lie algebra is closed under real convex combinations. -/
lemma lin_lie_convex (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (t : ℝ) (_h0 : 0 ≤ t) (_h1 : t ≤ 1)
    (hA : IsInLieAlg M A) (hB : IsInLieAlg M B) : IsInLieAlg M (A + t • (B - A)) := by
  obtain ⟨T, hskew, horth, hexp, hspan, -⟩ := hM.has_orthonormal_lie_basis
  have hA' := hspan A hA.1 hA.2
  exact mem_span_isInLieAlg M T hskew horth hexp
    (Submodule.add_mem _ hA' (Submodule.smul_mem _ t (Submodule.sub_mem _ (hspan B hB.1 hB.2) hA')))

lemma lin_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

end PCMMassGap

@[expose] public section

namespace PCMMassGap

/-- **The discrete form of `[Liu, Prop. 5.1]`.** -/
theorem liu_discrete_of_print (hL : LiuCurrentMoments) :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
    ∀ (p : ℕ), 1 ≤ p →
      ∃ C_p : ℝ, 0 < C_p ∧
        ∀ (β : ℝ), 0 < β → ∀ (S : ℕ), 1 ≤ S →
        ∀ (C : PinnedCellData M β S)
          (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          (∀ e, IsInLieAlg M (F₁ e)) →
          (∀ e, IsInLieAlg M (F₂ e)) →
          (pinnedCellExpect M C (fun ω => |pinnedCellCurrentOfField M C F₁ F₂ ω| ^ p)) ^
              (1 / (p : ℝ)) ≤
            C_p * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
              staggeredCellC1Norm S F₁ F₂ := by
  intro M hM p hp
  obtain ⟨C_p, hC, hbound⟩ := hL M hM p hp
  refine ⟨5 / 2 * C_p, by positivity, fun β hβ S hS C F₁ F₂ hF₁ hF₂ => ?_⟩
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  -- the six maxima of the discrete norm
  set a₁ := finsetSupNonneg (cellHorizEdges S) (fun p => Real.sqrt (frobNormSq (F₁ p))) with ha₁
  set a₂ := finsetSupNonneg (cellVertEdges S) (fun p => Real.sqrt (frobNormSq (F₂ p))) with ha₂
  set d₁₁ := finsetSupNonneg (validGridNeighbors (cellHorizEdges S) (1, 0))
      (fun p => Real.sqrt (frobNormSq (F₁ (p.1 + 1, p.2) - F₁ p))) with hd₁₁
  set d₁₂ := finsetSupNonneg (validGridNeighbors (cellHorizEdges S) (0, 1))
      (fun p => Real.sqrt (frobNormSq (F₁ (p.1, p.2 + 1) - F₁ p))) with hd₁₂
  set d₂₁ := finsetSupNonneg (validGridNeighbors (cellVertEdges S) (1, 0))
      (fun p => Real.sqrt (frobNormSq (F₂ (p.1 + 1, p.2) - F₂ p))) with hd₂₁
  set d₂₂ := finsetSupNonneg (validGridNeighbors (cellVertEdges S) (0, 1))
      (fun p => Real.sqrt (frobNormSq (F₂ (p.1, p.2 + 1) - F₂ p))) with hd₂₂
  have ha₁0 : 0 ≤ a₁ := finsetSupNonneg_nonneg _ _
  have ha₂0 : 0 ≤ a₂ := finsetSupNonneg_nonneg _ _
  have h₁₁0 : 0 ≤ d₁₁ := finsetSupNonneg_nonneg _ _
  have h₁₂0 : 0 ≤ d₁₂ := finsetSupNonneg_nonneg _ _
  have h₂₁0 : 0 ≤ d₂₁ := finsetSupNonneg_nonneg _ _
  have h₂₂0 : 0 ≤ d₂₂ := finsetSupNonneg_nonneg _ _
  have hN : staggeredCellC1Norm S F₁ F₂ = a₁ + a₂ + (S : ℝ) * (d₁₁ + d₁₂ + d₂₁ + d₂₂) := rfl
  -- the values on the two grids
  let f₁ : ℕ → ℕ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i j => F₁ ((i : ℤ), (j : ℤ))
  let f₂ : ℕ → ℕ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i j => F₂ ((i : ℤ), (j : ℤ))
  have hv₁ : ∀ i ≤ S - 1, ∀ j ≤ S, Real.sqrt (frobNormSq (f₁ i j)) ≤ a₁ := fun i hi j hj =>
    le_finsetSupNonneg (f := fun p => Real.sqrt (frobNormSq (F₁ p))) (a := ((i : ℤ), (j : ℤ)))
      (by simp only [cellHorizEdges, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]; omega)
  have hv₂ : ∀ i ≤ S, ∀ j ≤ S - 1, Real.sqrt (frobNormSq (f₂ i j)) ≤ a₂ := fun i hi j hj =>
    le_finsetSupNonneg (f := fun p => Real.sqrt (frobNormSq (F₂ p))) (a := ((i : ℤ), (j : ℤ)))
      (by simp only [cellVertEdges, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]; omega)
  have hw₁₁ : ∀ i < S - 1, ∀ j ≤ S, Real.sqrt (frobNormSq (f₁ (i + 1) j - f₁ i j)) ≤ d₁₁ := fun i hi j hj => by
    have h := le_finsetSupNonneg (s := validGridNeighbors (cellHorizEdges S) (1, 0))
      (f := fun p => Real.sqrt (frobNormSq (F₁ (p.1 + 1, p.2) - F₁ p))) (a := ((i : ℤ), (j : ℤ)))
      (by simp only [validGridNeighbors, cellHorizEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
            Finset.mem_Icc]; omega)
    simpa [f₁] using h
  have hw₁₂ : ∀ i ≤ S - 1, ∀ j < S, Real.sqrt (frobNormSq (f₁ i (j + 1) - f₁ i j)) ≤ d₁₂ := fun i hi j hj => by
    have h := le_finsetSupNonneg (s := validGridNeighbors (cellHorizEdges S) (0, 1))
      (f := fun p => Real.sqrt (frobNormSq (F₁ (p.1, p.2 + 1) - F₁ p))) (a := ((i : ℤ), (j : ℤ)))
      (by simp only [validGridNeighbors, cellHorizEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
            Finset.mem_Icc]; omega)
    simpa [f₁] using h
  have hw₂₁ : ∀ i < S, ∀ j ≤ S - 1, Real.sqrt (frobNormSq (f₂ (i + 1) j - f₂ i j)) ≤ d₂₁ := fun i hi j hj => by
    have h := le_finsetSupNonneg (s := validGridNeighbors (cellVertEdges S) (1, 0))
      (f := fun p => Real.sqrt (frobNormSq (F₂ (p.1 + 1, p.2) - F₂ p))) (a := ((i : ℤ), (j : ℤ)))
      (by simp only [validGridNeighbors, cellVertEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
            Finset.mem_Icc]; omega)
    simpa [f₂] using h
  have hw₂₂ : ∀ i ≤ S, ∀ j < S - 1, Real.sqrt (frobNormSq (f₂ i (j + 1) - f₂ i j)) ≤ d₂₂ := fun i hi j hj => by
    have h := le_finsetSupNonneg (s := validGridNeighbors (cellVertEdges S) (0, 1))
      (f := fun p => Real.sqrt (frobNormSq (F₂ (p.1, p.2 + 1) - F₂ p))) (a := ((i : ℤ), (j : ℤ)))
      (by simp only [validGridNeighbors, cellVertEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
            Finset.mem_Icc]; omega)
    simpa [f₂] using h
  -- the two interpolated fields
  let G₁ := linField (S - 1) S f₁ (S : ℝ) (1 / 2) 0
  let G₂ := linField S (S - 1) f₂ (S : ℝ) 0 (1 / 2)
  have key := hbound β hβ S hS C G₁ G₂ (lin_field_contDiff _ _ _ _ _ _) (lin_field_contDiff _ _ _ _ _ _)
    (fun z _ => ⟨lin_field_mem (IsInLieAlg M) (lin_lie_convex M hM) _ _ _ (fun i _ j _ => hF₁ _) _ _ _ z,
      lin_field_mem (IsInLieAlg M) (lin_lie_convex M hM) _ _ _ (fun i _ j _ => hF₂ _) _ _ _ z⟩)
    (a₁ + a₂) (3 / 2 * ((S : ℝ) * (d₁₁ + d₁₂ + d₂₁ + d₂₂)))
    (fun z _ => by
      refine (lin_sqrt_add_le (frobNormSq_nonneg_hd _) (frobNormSq_nonneg_hd _)).trans (add_le_add ?_ ?_)
      · exact lin_field_mem (fun A => Real.sqrt (frobNormSq A) ≤ a₁) (lin_norm_convex a₁) _ _ _ hv₁ _ _ _ z
      · exact lin_field_mem (fun A => Real.sqrt (frobNormSq A) ≤ a₂) (lin_norm_convex a₂) _ _ _ hv₂ _ _ _ z)
    (fun z _ => by
      have n1 := frobNormSq_nonneg_hd (matPartial G₁ (1, 0) z)
      have n2 := frobNormSq_nonneg_hd (matPartial G₁ (0, 1) z)
      have n3 := frobNormSq_nonneg_hd (matPartial G₂ (1, 0) z)
      have n4 := frobNormSq_nonneg_hd (matPartial G₂ (0, 1) z)
      have e1 := lin_sqrt_add_le (add_nonneg (add_nonneg n1 n2) n3) n4
      have e2 := lin_sqrt_add_le (add_nonneg n1 n2) n3
      have e3 := lin_sqrt_add_le n1 n2
      have b1 : Real.sqrt (frobNormSq (matPartial G₁ (1, 0) z)) ≤ S * (3 / 2 * d₁₁) :=
        lin_norm_partial_fst h₁₁0 hS0.le _ _ _ hw₁₁ _ _ z
      have b2 : Real.sqrt (frobNormSq (matPartial G₁ (0, 1) z)) ≤ S * (3 / 2 * d₁₂) :=
        lin_norm_partial_snd h₁₂0 hS0.le _ _ _ hw₁₂ _ _ z
      have b3 : Real.sqrt (frobNormSq (matPartial G₂ (1, 0) z)) ≤ S * (3 / 2 * d₂₁) :=
        lin_norm_partial_fst h₂₁0 hS0.le _ _ _ hw₂₁ _ _ z
      have b4 : Real.sqrt (frobNormSq (matPartial G₂ (0, 1) z)) ≤ S * (3 / 2 * d₂₂) :=
        lin_norm_partial_snd h₂₂0 hS0.le _ _ _ hw₂₂ _ _ z
      nlinarith)
  -- the current sees only the values on the edges
  have hcur : ∀ ω, pinnedCellCurrentOfField M C (fun e => G₁ (((e.1 : ℝ) + 1 / 2) / S, (e.2 : ℝ) / S))
      (fun e => G₂ ((e.1 : ℝ) / S, ((e.2 : ℝ) + 1 / 2) / S)) ω = pinnedCellCurrentOfField M C F₁ F₂ ω := by
    intro ω
    unfold pinnedCellCurrentOfField
    congr 2
    · refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨x, y⟩ := e
      simp only [cellHorizEdges, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at he
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le he.1.1
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le he.2.1
      have hG : G₁ ((((i : ℤ) : ℝ) + 1 / 2) / S, ((j : ℤ) : ℝ) / S) = F₁ ((i : ℤ), (j : ℤ)) :=
        lin_field_node (i := i) (j := j) (by omega) (by omega) f₁
          (by push_cast; field_simp; ring) (by push_cast; field_simp; ring)
      simp only [hG]
    · refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨x, y⟩ := e
      simp only [cellVertEdges, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at he
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le he.1.1
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le he.2.1
      have hG : G₂ (((i : ℤ) : ℝ) / S, (((j : ℤ) : ℝ) + 1 / 2) / S) = F₂ ((i : ℤ), (j : ℤ)) :=
        lin_field_node (i := i) (j := j) (by omega) (by omega) f₂
          (by push_cast; field_simp; ring) (by push_cast; field_simp; ring)
      simp only [hG]
  simp only [hcur] at key
  refine key.trans ?_
  have hlog : 0 ≤ Real.log (2 + (S : ℝ)) := Real.log_nonneg (by linarith)
  have hK : 0 ≤ C_p * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) := by positivity
  have hsum : a₁ + a₂ + 3 / 2 * ((S : ℝ) * (d₁₁ + d₁₂ + d₂₁ + d₂₂)) ≤ 5 / 2 * staggeredCellC1Norm S F₁ F₂ := by
    rw [hN]
    have : 0 ≤ (S : ℝ) * (d₁₁ + d₁₂ + d₂₁ + d₂₂) := by positivity
    linarith
  calc _ ≤ C_p * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) * (5 / 2 * staggeredCellC1Norm S F₁ F₂) :=
        mul_le_mul_of_nonneg_left hsum hK
    _ = _ := by ring

/-- The printed statements give the inputs in the form that the proofs use. -/
theorem LiuStatements.toPinnedCellInputs (h : LiuStatements) : LiuPinnedCellInputs :=
  ⟨liu_discrete_of_print h.liu_prop_5_1, h.liu_short_step, h.liu_prop_7_5⟩

end PCMMassGap
