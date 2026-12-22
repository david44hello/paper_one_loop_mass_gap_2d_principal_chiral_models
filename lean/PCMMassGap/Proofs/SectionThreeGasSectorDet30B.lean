-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
import Mathlib

/-!
# Sector identity: the determinant as an integral of window inverses

`v1.tex` lines 1036-1042, `[SharpO4, (5.20)]`. `log det C = ∫ Tr ((1 + u)⁻¹ - (C + u)⁻¹) du`, and
`(C + u)⁻¹ = Π_u (1 + E_u)⁻¹` for every approximate inverse `Π_u` with `E_u = (C + u) Π_u - 1`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- The derivative of `log (1 + u) - log (l + u)`. -/
theorem secw_log_deriv {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) :
    HasDerivAt (fun s => Real.log (1 + s) - Real.log (l + s)) ((1 + u)⁻¹ - (l + u)⁻¹) u := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 u := (hasDerivAt_id u).const_add 1
  have h2 : HasDerivAt (fun s : ℝ => l + s) 1 u := (hasDerivAt_id u).const_add l
  have h := (h1.log (by positivity)).fun_sub (h2.log (by positivity))
  simpa only [one_div] using h

/-- `log (1 + u) - log (l + u)` tends to `0`. -/
theorem secw_log_tendsto {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun s => Real.log (1 + s) - Real.log (l + s)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun s : ℝ => (l + s)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left _ l Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun s : ℝ => 1 + (1 - l) * (l + s)⁻¹) Filter.atTop (nhds 1) := by
    simpa using (h1.const_mul (1 - l)).const_add 1
  have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
  rw [Real.log_one] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
  have hls : 0 < l + s := by linarith
  have h1s : 0 < 1 + s := by linarith
  rw [Function.comp_apply, ← Real.log_div h1s.ne' hls.ne']
  congr 1
  field_simp
  ring

/-- `(1 + u)⁻¹ - (l + u)⁻¹` is integrable on the half line. -/
theorem secw_scalar_int {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - (l + u)⁻¹) (Set.Ioi 0) := by
  rcases le_total 1 l with h | h
  · refine integrableOn_Ioi_deriv_of_nonneg' (fun u hu => secw_log_deriv hl hu) (fun u hu => ?_)
      (secw_log_tendsto hl)
    have hu' : (0 : ℝ) < u := hu
    exact sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith))
  · refine integrableOn_Ioi_deriv_of_nonpos' (fun u hu => secw_log_deriv hl hu) (fun u hu => ?_)
      (secw_log_tendsto hl)
    have hu' : (0 : ℝ) < u := hu
    exact sub_nonpos.mpr (inv_anti₀ (by linarith) (by linarith))

/-- `∫ ((1 + u)⁻¹ - (l + u)⁻¹) du = log l`. -/
theorem secw_scalar_eq {l : ℝ} (hl : 0 < l) :
    ∫ u in Set.Ioi (0 : ℝ), ((1 + u)⁻¹ - (l + u)⁻¹) = Real.log l := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u hu => secw_log_deriv hl hu) (secw_scalar_int hl)
    (secw_log_tendsto hl)]
  simp

/-- Spectral form of the resolvent: weights `p x i ≥ 0` with sum `1` over `i` and also over `x`. -/
theorem secw_resolvent {A : Type*} [Fintype A] [DecidableEq A] (C : Matrix A A ℝ) (hC : C.PosDef) :
    ∃ (l : A → ℝ) (p : A → A → ℝ), (∀ i, 0 < l i) ∧ (∀ x, ∑ i, p x i = 1) ∧ (∀ i, ∑ x, p x i = 1) ∧
      C.det = ∏ i, l i ∧ ∀ u : ℝ, 0 ≤ u → IsUnit (C + u • (1 : Matrix A A ℝ)).det ∧
        ∀ x, (C + u • (1 : Matrix A A ℝ))⁻¹ x x = ∑ i, p x i * (l i + u)⁻¹ := by
  let U : Matrix A A ℝ := (hC.1.eigenvectorUnitary : Matrix A A ℝ)
  let l : A → ℝ := hC.1.eigenvalues
  have hl : ∀ i, 0 < l i := fun i => hC.eigenvalues_pos i
  have hstar : star U = Uᵀ := by
    ext a b
    simp [Matrix.star_apply]
  have hspec : C = U * Matrix.diagonal l * Uᵀ := by
    rw [← hstar]
    simpa [U, l, Unitary.conjStarAlgAut_apply, Function.comp_def] using hC.1.spectral_theorem
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hC.1.eigenvectorUnitary
    rwa [← hstar]
  have hUTU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hC.1.eigenvectorUnitary
    rwa [← hstar]
  refine ⟨l, fun x i => U x i ^ 2, hl, fun x => ?_, fun i => ?_, ?_, fun u hu => ?_⟩
  · have h := congrFun (congrFun hUU x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.transpose_apply, sq]
  · have h := congrFun (congrFun hUTU i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [← h]
    exact Finset.sum_congr rfl fun x _ => by simp only [Matrix.transpose_apply, sq]
  · simpa using hC.1.det_eq_prod_eigenvalues
  · have hpos : ∀ i, 0 < l i + u := fun i => by linarith [hl i]
    have hshift : C + u • (1 : Matrix A A ℝ) = U * Matrix.diagonal (fun i => l i + u) * Uᵀ := by
      have h1 : Matrix.diagonal (fun i => l i + u) = Matrix.diagonal l + u • (1 : Matrix A A ℝ) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [h1, Matrix.mul_add, Matrix.add_mul, ← hspec, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    have hmul : (C + u • (1 : Matrix A A ℝ)) * (U * Matrix.diagonal (fun i => (l i + u)⁻¹) * Uᵀ) = 1 := by
      have hd : Matrix.diagonal (fun i => l i + u) * Matrix.diagonal (fun i => (l i + u)⁻¹) =
          (1 : Matrix A A ℝ) := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext i
        exact mul_inv_cancel₀ (hpos i).ne'
      rw [hshift]
      calc U * Matrix.diagonal (fun i => l i + u) * Uᵀ * (U * Matrix.diagonal (fun i => (l i + u)⁻¹) * Uᵀ)
          = U * Matrix.diagonal (fun i => l i + u) * (Uᵀ * U) * Matrix.diagonal (fun i => (l i + u)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => l i + u) * Matrix.diagonal (fun i => (l i + u)⁻¹)) * Uᵀ := by
            rw [hUTU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hd, Matrix.mul_one, hUU]
    refine ⟨Matrix.isUnit_det_of_right_inverse hmul, fun x => ?_⟩
    rw [Matrix.inv_eq_right_inv hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring

/-- The difference of the free diagonal entry and the one of a resolvent, in spectral form. -/
theorem secw_diag_form {A : Type*} [Fintype A] {l : A → ℝ} {p : A → A → ℝ} (hp : ∀ x, ∑ i, p x i = 1) (x : A)
    (u : ℝ) : (1 + u)⁻¹ - ∑ i, p x i * (l i + u)⁻¹ = ∑ i, p x i * ((1 + u)⁻¹ - (l i + u)⁻¹) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hp, one_mul]

/-- The diagonal entries of a resolvent, compared with the free one, are integrable. -/
theorem secw_diag_int {A : Type*} [Fintype A] [DecidableEq A] (C : Matrix A A ℝ) (hC : C.PosDef) (x : A) :
    IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - (C + u • (1 : Matrix A A ℝ))⁻¹ x x) (Set.Ioi 0) := by
  obtain ⟨l, p, hl, hp, -, -, hres⟩ := secw_resolvent C hC
  have h : IntegrableOn (fun u : ℝ => ∑ i, p x i * ((1 + u)⁻¹ - (l i + u)⁻¹)) (Set.Ioi 0) :=
    integrable_finsetSum _ fun i _ => (secw_scalar_int (hl i)).const_mul _
  refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu' : (0 : ℝ) < u := hu
  rw [(hres u hu'.le).2 x, secw_diag_form hp]

/-- The logarithm of the determinant as an integral of traces. -/
theorem secw_logdet_exact {A : Type*} [Fintype A] (C : Matrix A A ℝ) (hC : C.PosDef) :
    Real.log C.det = ∫ u in Set.Ioi (0 : ℝ), ∑ x, ((1 + u)⁻¹ - (C + u • (1 : Matrix A A ℝ))⁻¹ x x) := by
  obtain ⟨l, p, hl, hp, hp', hdet, hres⟩ := secw_resolvent C hC
  have h : ∫ u in Set.Ioi (0 : ℝ), ∑ x, ((1 + u)⁻¹ - (C + u • (1 : Matrix A A ℝ))⁻¹ x x) =
      ∫ u in Set.Ioi (0 : ℝ), ∑ i, ((1 + u)⁻¹ - (l i + u)⁻¹) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : (0 : ℝ) < u := hu
    rw [Finset.sum_congr rfl fun x _ => by rw [(hres u hu'.le).2 x, secw_diag_form hp], Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hp', one_mul]
  rw [h, integral_finsetSum _ fun i _ => secw_scalar_int (hl i), hdet, Real.log_prod fun i _ => (hl i).ne']
  exact Finset.sum_congr rfl fun i _ => (secw_scalar_eq (hl i)).symm

/-- A principal submatrix of a positive matrix is positive. -/
theorem secw_sub_posDef {A : Type*} [Fintype A] (C : Matrix A A ℝ) (hC : C.PosDef) (W : Finset A) :
    (Matrix.of fun a b : {z // z ∈ W} => C a.1 b.1).PosDef :=
  hC.submatrix (e := fun a : {z // z ∈ W} => a.1) Subtype.val_injective

/-- The diagonal of the window inverses is a diagonal entry of the resolvent of the window. -/
theorem secw_window_diag {A : Type*} [Fintype A] (C : Matrix A A ℝ) (Win : A → Finset A) (x : A)
    (hx : x ∈ Win x) (u : ℝ) :
    principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win x x =
      ((Matrix.of fun a b : {z // z ∈ Win x} => C a.1 b.1) +
        u • (1 : Matrix {z // z ∈ Win x} {z // z ∈ Win x} ℝ))⁻¹ ⟨x, hx⟩ ⟨x, hx⟩ := by
  have hshift : (Matrix.of fun a b : {z // z ∈ Win x} => (C + u • (1 : Matrix A A ℝ)) a.1 b.1) =
      (Matrix.of fun a b : {z // z ∈ Win x} => C a.1 b.1) +
        u • (1 : Matrix {z // z ∈ Win x} {z // z ∈ Win x} ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp
    · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hab']
  rw [← hshift]
  simp [principalWindowInvMat, hx]

/-- The diagonal of the window inverses, compared with the free one, is integrable. -/
theorem secw_window_int {A : Type*} [Fintype A] (C : Matrix A A ℝ) (hC : C.PosDef) (Win : A → Finset A) (x : A)
    (hx : x ∈ Win x) :
    IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win x x)
      (Set.Ioi 0) := by
  simp only [secw_window_diag C Win x hx]
  exact secw_diag_int _ (secw_sub_posDef C hC (Win x)) ⟨x, hx⟩

/-- The resolvent from an approximate inverse `P`: `(M)⁻¹ = P + P ((M P)⁻¹ - 1)`. -/
theorem secw_inv_split {A : Type*} [Fintype A] (M P : Matrix A A ℝ)
    (hMP : IsUnit (M * P).det) : M⁻¹ = P + P * ((M * P)⁻¹ - 1) := by
  rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ hMP

/-- **The determinant.** -/
theorem sec_logdet {A : Type*} [Fintype A] (C : Matrix A A ℝ) (hC : C.PosDef) (Win : A → Finset A)
    (hW : ∀ x, x ∈ Win x)
    (hinv : ∀ u : ℝ, 0 < u → IsUnit ((C + u • (1 : Matrix A A ℝ)) *
      principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win).det) :
    Real.log C.det =
      (∑ x, ∫ u in Set.Ioi (0 : ℝ), ((1 + u)⁻¹ - principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win x x)) +
      -∫ u in Set.Ioi (0 : ℝ), (principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win *
        (((C + u • (1 : Matrix A A ℝ)) * principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win)⁻¹ - 1)).trace := by
  let P : ℝ → Matrix A A ℝ := fun u => principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) Win
  have hPint : ∀ x, IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - P u x x) (Set.Ioi 0) := fun x =>
    secw_window_int C hC Win x (hW x)
  have hCint : ∀ x, IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - (C + u • (1 : Matrix A A ℝ))⁻¹ x x) (Set.Ioi 0) :=
    secw_diag_int C hC
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
      (P u * (((C + u • (1 : Matrix A A ℝ)) * P u)⁻¹ - 1)).trace =
        ∑ x, ((1 + u)⁻¹ - P u x x) - ∑ x, ((1 + u)⁻¹ - (C + u • (1 : Matrix A A ℝ))⁻¹ x x) := by
    intro u hu
    have hu' : (0 : ℝ) < u := hu
    have h := secw_inv_split _ (P u) (hinv u hu')
    rw [← Finset.sum_sub_distrib]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := congrFun (congrFun h x) x
    rw [Matrix.add_apply] at hx
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub (integrable_finsetSum _ fun x _ => hPint x)
    (integrable_finsetSum _ fun x _ => hCint x), ← secw_logdet_exact C hC,
    integral_finsetSum _ fun x _ => hPint x]
  ring

end PCMMassGap
