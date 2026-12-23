-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundFam

/-!
# The convolution step

The crossed term contains products of two directions. In both real phases together the second moments
of a product of two modes are half the sum of the second moments at the total frequencies `n ± l`.
The second property of the weight then bounds the crossed term by the weight sum times the same
weighted sum of second moments, plus frequencies beyond the band, where the weight is exponentially
small (TeX lines 341 to 346).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

/-- The second moment of the current of `g · φ_N · A`, summed over both real phases. -/
noncomputable def pw (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : Fin 2 → ℝ → ℝ → ℝ)
    (N : ℤ × ℤ) : ℝ :=
  ∑ σ : Bool, ∫ p, X.J A (fun μ x z => g μ x z * tbMode σ N x z) p ^ 2 ∂X.mu

lemma pw_nonneg (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : Fin 2 → ℝ → ℝ → ℝ) (N : ℤ × ℤ) :
    0 ≤ X.pw A g N := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

lemma int_J_sq (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : Fin 2 → ℝ → ℝ → ℝ) :
    Integrable (fun p => X.J A g p ^ 2) X.mu := X.alg.smooth_integrable (X.smooth_sq (X.J_smooth A g))

lemma pw_crude {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie)
    {g : Fin 2 → ℝ → ℝ → ℝ} {V : ℝ} (hV : ∀ μ x y, |g μ x y| ≤ V) (N : ℤ × ℤ) :
    X.pw A g N ≤ 640 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 * (nrm A * V) ^ 2 := by
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV 0 0 0)
  have h1 : ∀ σ, ∫ p, X.J A (fun μ x z => g μ x z * tbMode σ N x z) p ^ 2 ∂X.mu ≤
      320 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 * (nrm A * V) ^ 2 := fun σ =>
    X.integral_J_sq_crude hA fun μ x y => by
      rw [abs_mul]
      calc _ ≤ V * 1 := mul_le_mul (hV μ x y) (abs_tbMode_le_one σ N x y) (abs_nonneg _) hV0
        _ = V := mul_one V
  unfold pw
  rw [Fintype.sum_bool]
  linarith [h1 true, h1 false]

/-- The weighted sum of the second moments over the directions. -/
lemma sum_phi_sq (m : ℕ) {Mc H : ℝ} (hM : 1 ≤ Mc) (K : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (f : Fin 2 → ℝ → ℝ → ℝ) :
    ∑ i : Idx K, ∫ p, X.J A (fun μ x z => f μ x z * phi m Mc H K i x z) p ^ 2 ∂X.mu =
      ∑ n ∈ intFreqDisk2Pi K, tbW Mc H n * X.pw A (fun μ x z => f μ x z * tbPsi m x z) n := by
  have h1 : ∀ i : Idx K, ∫ p, X.J A (fun μ x z => f μ x z * phi m Mc H K i x z) p ^ 2 ∂X.mu =
      tbW Mc H i.1.1 * ∫ p, X.J A (fun μ x z => f μ x z * tbPsi m x z * tbMode i.2 i.1.1 x z) p ^ 2 ∂X.mu := by
    intro i
    have e : (fun μ x z => f μ x z * phi m Mc H K i x z) = fun μ x z =>
        sz Mc H i.1.1 * (f μ x z * tbPsi m x z * tbMode i.2 i.1.1 x z) := by
      funext μ x z; unfold phi ang; ring
    rw [e]
    simp_rw [X.J_smul, mul_pow, sz_sq hM]
    rw [integral_const_mul]
  simp_rw [h1]
  rw [sum_idx K fun n σ => tbW Mc H n *
    ∫ p, X.J A (fun μ x z => f μ x z * tbPsi m x z * tbMode σ n x z) p ^ 2 ∂X.mu]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold pw
  rw [Finset.mul_sum]

/-- Two real modes multiplied: the second moments at the two total frequencies. -/
lemma sum_mode_mul (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : Fin 2 → ℝ → ℝ → ℝ) (n l : ℤ × ℤ) :
    ∑ σ : Bool, ∑ τ : Bool,
        ∫ p, X.J A (fun μ x z => g μ x z * tbMode σ n x z * tbMode τ l x z) p ^ 2 ∂X.mu =
      1 / 2 * (X.pw A g (n + l) + X.pw A g (n + -l)) := by
  set cp : X.Om → ℝ := X.J A (fun μ x z => g μ x z * tbMode false (n + l) x z)
  set cm : X.Om → ℝ := X.J A (fun μ x z => g μ x z * tbMode false (n + -l) x z)
  set sp : X.Om → ℝ := X.J A (fun μ x z => g μ x z * tbMode true (n + l) x z)
  set sm : X.Om → ℝ := X.J A (fun μ x z => g μ x z * tbMode true (n + -l) x z)
  have hlin : ∀ (u v : Fin 2 → ℝ → ℝ → ℝ) (s t : ℝ) (p : X.Om),
      X.J A (fun μ x z => s * u μ x z + t * v μ x z) p = s * X.J A u p + t * X.J A v p := by
    intro u v s t p
    rw [X.J_add A (fun μ x z => s * u μ x z) (fun μ x z => t * v μ x z) p, X.J_smul, X.J_smul]
  have e1 : ∀ p, X.J A (fun μ x z => g μ x z * tbMode false n x z * tbMode false l x z) p =
      1 / 2 * cp p + 1 / 2 * cm p := by
    intro p
    rw [← hlin]; congr 1; funext μ x z
    simp only [tbMode, Bool.false_eq_true, ite_false, tbArg_add_left, tbArg_neg_left, Real.cos_add,
      Real.cos_neg, Real.sin_neg]; ring
  have e2 : ∀ p, X.J A (fun μ x z => g μ x z * tbMode true n x z * tbMode true l x z) p =
      (-(1 / 2)) * cp p + 1 / 2 * cm p := by
    intro p
    rw [← hlin]; congr 1; funext μ x z
    simp only [tbMode, Bool.false_eq_true, ite_false, ite_true, tbArg_add_left, tbArg_neg_left,
      Real.cos_add, Real.cos_neg, Real.sin_neg]; ring
  have e3 : ∀ p, X.J A (fun μ x z => g μ x z * tbMode true n x z * tbMode false l x z) p =
      1 / 2 * sp p + 1 / 2 * sm p := by
    intro p
    rw [← hlin]; congr 1; funext μ x z
    simp only [tbMode, Bool.false_eq_true, ite_false, ite_true, tbArg_add_left, tbArg_neg_left,
      Real.sin_add, Real.cos_neg, Real.sin_neg]; ring
  have e4 : ∀ p, X.J A (fun μ x z => g μ x z * tbMode false n x z * tbMode true l x z) p =
      1 / 2 * sp p + (-(1 / 2)) * sm p := by
    intro p
    rw [← hlin]; congr 1; funext μ x z
    simp only [tbMode, Bool.false_eq_true, ite_false, ite_true, tbArg_add_left, tbArg_neg_left,
      Real.sin_add, Real.cos_neg, Real.sin_neg]; ring
  have i1 := X.int_J_sq A (fun μ x z => g μ x z * tbMode false (n + l) x z)
  have i2 := X.int_J_sq A (fun μ x z => g μ x z * tbMode false (n + -l) x z)
  have i3 := X.int_J_sq A (fun μ x z => g μ x z * tbMode true (n + l) x z)
  have i4 := X.int_J_sq A (fun μ x z => g μ x z * tbMode true (n + -l) x z)
  have j1 := X.int_J_sq A (fun μ x z => g μ x z * tbMode false n x z * tbMode false l x z)
  have j2 := X.int_J_sq A (fun μ x z => g μ x z * tbMode true n x z * tbMode true l x z)
  have j3 := X.int_J_sq A (fun μ x z => g μ x z * tbMode true n x z * tbMode false l x z)
  have j4 := X.int_J_sq A (fun μ x z => g μ x z * tbMode false n x z * tbMode true l x z)
  unfold pw
  simp only [Fintype.sum_bool]
  have h1 : (∫ p, X.J A (fun μ x z => g μ x z * tbMode false n x z * tbMode false l x z) p ^ 2 ∂X.mu) +
      (∫ p, X.J A (fun μ x z => g μ x z * tbMode true n x z * tbMode true l x z) p ^ 2 ∂X.mu) =
      1 / 2 * (∫ p, cp p ^ 2 ∂X.mu) + 1 / 2 * ∫ p, cm p ^ 2 ∂X.mu := by
    rw [← integral_add j1 j2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [e1, e2]; ring
  have h2 : (∫ p, X.J A (fun μ x z => g μ x z * tbMode true n x z * tbMode false l x z) p ^ 2 ∂X.mu) +
      (∫ p, X.J A (fun μ x z => g μ x z * tbMode false n x z * tbMode true l x z) p ^ 2 ∂X.mu) =
      1 / 2 * (∫ p, sp p ^ 2 ∂X.mu) + 1 / 2 * ∫ p, sm p ^ 2 ∂X.mu := by
    rw [← integral_add j3 j4, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i3.const_mul _) (i4.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [e3, e4]; ring
  linarith

/-- One extra factor `ψ` costs a bounded average over shifted frequencies. -/
lemma pw_psi_le (m : ℕ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : Fin 2 → ℝ → ℝ → ℝ)
    (N : ℤ × ℤ) :
    X.pw A (fun μ x z => g μ x z * tbPsi m x z) N ≤
      4 * ∑ j ∈ tbIdx m, |tbCoef m j| * X.pw A g (N + tbShift m j) := by
  have h1 : ∀ σ, ∫ p, X.J A (fun μ x z => g μ x z * tbPsi m x z * tbMode σ N x z) p ^ 2 ∂X.mu ≤
      4 * ∑ j ∈ tbIdx m, |tbCoef m j| *
        ∫ p, X.J A (fun μ x z => g μ x z * tbMode σ (N + tbShift m j) x z) p ^ 2 ∂X.mu := by
    intro σ
    have e : (fun μ x z => g μ x z * tbPsi m x z * tbMode σ N x z) = fun μ x z =>
        ∑ j ∈ tbIdx m, tbCoef m j * (g μ x z * tbMode σ (N + tbShift m j) x z) := by
      funext μ x z
      rw [mul_assoc, tbPsi_mul_tbMode, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have hpt : ∀ p, X.J A (fun μ x z => ∑ j ∈ tbIdx m, tbCoef m j *
        (g μ x z * tbMode σ (N + tbShift m j) x z)) p ^ 2 ≤
        4 * ∑ j ∈ tbIdx m, |tbCoef m j| *
          X.J A (fun μ x z => g μ x z * tbMode σ (N + tbShift m j) x z) p ^ 2 := by
      intro p
      rw [X.J_sum (tbIdx m) A (tbCoef m) (fun j μ x z => g μ x z * tbMode σ (N + tbShift m j) x z) p]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (tbIdx m) (fun j => Real.sqrt |tbCoef m j|)
        (fun j => Real.sqrt |tbCoef m j| *
          |X.J A (fun μ x z => g μ x z * tbMode σ (N + tbShift m j) x z) p|)
      have e1 : ∀ j, Real.sqrt |tbCoef m j| * (Real.sqrt |tbCoef m j| *
          |X.J A (fun μ x z => g μ x z * tbMode σ (N + tbShift m j) x z) p|) =
          |tbCoef m j * X.J A (fun μ x z => g μ x z * tbMode σ (N + tbShift m j) x z) p| := by
        intro j; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
      have e2 : ∀ j, Real.sqrt |tbCoef m j| ^ 2 = |tbCoef m j| := fun j => Real.sq_sqrt (abs_nonneg _)
      simp only [e1, e2, mul_pow, sq_abs] at h2
      have h3 := Finset.abs_sum_le_sum_abs (fun j => tbCoef m j *
        X.J A (fun μ x z => g μ x z * tbMode σ (N + tbShift m j) x z) p) (tbIdx m)
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h4
      refine h4.trans (h2.trans (mul_le_mul_of_nonneg_right (sum_abs_tbCoef_le m) ?_))
      exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have hsm : ∀ j ∈ tbIdx m, X.alg.Smooth (fun p => |tbCoef m j| *
        X.J A (fun μ x z => g μ x z * tbMode σ (N + tbShift m j) x z) p ^ 2) := fun j _ =>
      X.alg.smooth_smul _ (X.smooth_sq (X.J_smooth _ _))
    refine (integral_mono (X.int_J_sq A _) ((X.alg.smooth_integrable
      (X.alg.smooth_sum _ hsm)).const_mul 4) hpt).trans (le_of_eq ?_)
    rw [integral_const_mul, X.alg.integral_sum' _ hsm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  unfold pw
  refine (Finset.sum_le_sum fun σ _ => h1 σ).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]

lemma tbW_neg (Mc H : ℝ) (n : ℤ × ℤ) : tbW Mc H (-n) = tbW Mc H n := by
  unfold tbW; rw [norm2Pi_neg']

lemma disk_mono {K K' : ℝ} (hK : 0 ≤ K) (h : K ≤ K') : intFreqDisk2Pi K ⊆ intFreqDisk2Pi K' :=
  fun _ hn => (mem_disk_iff (hK.trans h)).mpr (((mem_disk_iff hK).mp hn).trans h)

/-- The crossed term as a double sum over frequencies. -/
lemma sum_phi_phi_sq (m : ℕ) {Mc H : ℝ} (hM : 1 ≤ Mc) {K : ℝ} (hK : 0 ≤ K)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (f : Fin 2 → ℝ → ℝ → ℝ) :
    ∑ l : Idx K, ∑ i : Idx K, ∫ p, X.J A (fun μ x z => f μ x z * phi m Mc H K i x z *
        phi m Mc H K l x z) p ^ 2 ∂X.mu =
      ∑ n ∈ intFreqDisk2Pi K, ∑ l ∈ intFreqDisk2Pi K, tbW Mc H n * tbW Mc H l *
        X.pw A (fun μ x z => f μ x z * tbPsi m x z * tbPsi m x z) (n + l) := by
  set g : Fin 2 → ℝ → ℝ → ℝ := fun μ x z => f μ x z * tbPsi m x z * tbPsi m x z with hg
  have h1 : ∀ l i : Idx K, ∫ p, X.J A (fun μ x z => f μ x z * phi m Mc H K i x z *
      phi m Mc H K l x z) p ^ 2 ∂X.mu = tbW Mc H i.1.1 * tbW Mc H l.1.1 *
        ∫ p, X.J A (fun μ x z => g μ x z * tbMode i.2 i.1.1 x z * tbMode l.2 l.1.1 x z) p ^ 2 ∂X.mu := by
    intro l i
    have e : (fun μ x z => f μ x z * phi m Mc H K i x z * phi m Mc H K l x z) = fun μ x z =>
        (sz Mc H i.1.1 * sz Mc H l.1.1) * (g μ x z * tbMode i.2 i.1.1 x z * tbMode l.2 l.1.1 x z) := by
      funext μ x z; rw [hg]; unfold phi ang; ring
    rw [e]
    simp_rw [X.J_smul, mul_pow, sz_sq hM]
    rw [integral_const_mul]
  simp_rw [h1]
  have h2 : ∀ l : Idx K, ∑ i : Idx K, tbW Mc H i.1.1 * tbW Mc H l.1.1 *
      ∫ p, X.J A (fun μ x z => g μ x z * tbMode i.2 i.1.1 x z * tbMode l.2 l.1.1 x z) p ^ 2 ∂X.mu =
      ∑ n ∈ intFreqDisk2Pi K, ∑ σ : Bool, tbW Mc H n * tbW Mc H l.1.1 *
        ∫ p, X.J A (fun μ x z => g μ x z * tbMode σ n x z * tbMode l.2 l.1.1 x z) p ^ 2 ∂X.mu :=
    fun l => sum_idx K fun n σ => tbW Mc H n * tbW Mc H l.1.1 *
        ∫ p, X.J A (fun μ x z => g μ x z * tbMode σ n x z * tbMode l.2 l.1.1 x z) p ^ 2 ∂X.mu
  simp_rw [h2]
  rw [sum_idx K fun l τ => ∑ n ∈ intFreqDisk2Pi K, ∑ σ : Bool, tbW Mc H n * tbW Mc H l *
        ∫ p, X.J A (fun μ x z => g μ x z * tbMode σ n x z * tbMode τ l x z) p ^ 2 ∂X.mu]
  have h3 : ∀ l ∈ intFreqDisk2Pi K, ∑ τ : Bool, ∑ n ∈ intFreqDisk2Pi K, ∑ σ : Bool,
      tbW Mc H n * tbW Mc H l *
        ∫ p, X.J A (fun μ x z => g μ x z * tbMode σ n x z * tbMode τ l x z) p ^ 2 ∂X.mu =
      ∑ n ∈ intFreqDisk2Pi K, tbW Mc H n * tbW Mc H l *
        (1 / 2 * (X.pw A g (n + l) + X.pw A g (n + -l))) := by
    intro l _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← X.sum_mode_mul A g n l, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl h3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h4 : ∑ l ∈ intFreqDisk2Pi K, tbW Mc H n * tbW Mc H l * X.pw A g (n + -l) =
      ∑ l ∈ intFreqDisk2Pi K, tbW Mc H n * tbW Mc H l * X.pw A g (n + l) := by
    refine Finset.sum_nbij' (fun l => -l) (fun l => -l) ?_ ?_ ?_ ?_ ?_
    · intro l hl; rw [mem_disk_iff hK] at hl ⊢; rwa [norm2Pi_neg']
    · intro l hl; rw [mem_disk_iff hK] at hl ⊢; rwa [norm2Pi_neg']
    · intro l _; exact neg_neg l
    · intro l _; exact neg_neg l
    · intro l _; rw [tbW_neg]
  have h5 : ∀ l, tbW Mc H n * tbW Mc H l * (1 / 2 * (X.pw A g (n + l) + X.pw A g (n + -l))) =
      1 / 2 * (tbW Mc H n * tbW Mc H l * X.pw A g (n + l)) +
        1 / 2 * (tbW Mc H n * tbW Mc H l * X.pw A g (n + -l)) := fun l => by ring
  simp_rw [h5]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h4]
  ring

/-- The convolution step. The crossed term is bounded by the weight sum times the weighted sum of
second moments over the directions, plus a tail. -/
theorem crossed_le {m : ℕ} {Mc H K κ : ℝ} (P : X.Par m Mc H K κ)
    {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie) {f : Fin 2 → ℝ → ℝ → ℝ} {V : ℝ}
    (hV : ∀ μ x y, |f μ x y| ≤ V) :
    ∑ l : Idx K, ∑ i : Idx K, ∫ p, X.J A (fun μ x z => f μ x z * phi m Mc H K i x z *
        phi m Mc H K l x z) p ^ 2 ∂X.mu ≤
      3072 * (X.h + 1) * (∑ i : Idx K, ∫ p, X.J A (fun μ x z => f μ x z * phi m Mc H K i x z) p ^ 2 ∂X.mu +
        72 * K ^ 2 * Real.exp (-(K / H)) *
          (640 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 * (nrm A * V) ^ 2)) := by
  have hM := P.hM
  have hH0 := P.H0
  have hK1 := P.K1
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV 0 0 0)
  have hh := X.hh
  have hMH := P.hH
  have hMK : Mc ≤ K := P.hH.trans P.hHK
  rw [X.sum_phi_phi_sq m hM hK0, X.sum_phi_sq m hM]
  set g1 : Fin 2 → ℝ → ℝ → ℝ := fun μ x z => f μ x z * tbPsi m x z with hg1
  set T' : ℝ := ∑ n ∈ intFreqDisk2Pi K, (Mc + norm2Pi n)⁻¹ ^ 2 with hT'
  have hT0 : 0 ≤ T' := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT1 : T' ≤ 2 * (X.h + 1) := by
    have := sum_inv_sq_disk_le hM hK1; have := P.hlog; linarith
  set W3 : ℝ := ∑ N ∈ intFreqDisk2Pi (3 * K), tbW Mc H N * X.pw A g1 N with hW3
  have hW30 : 0 ≤ W3 := Finset.sum_nonneg fun N _ => mul_nonneg (tbW_pos hM N).le (X.pw_nonneg _ _ _)
  -- the convolution inequality for the weight
  have s1 := tbW_conv_sum_le hM hH0 (intFreqDisk2Pi K) (intFreqDisk2Pi (2 * K))
    (fun n hn l hl => by
      rw [mem_disk_iff hK0] at hn hl
      rw [mem_disk_iff (by linarith)]
      exact (norm2Pi_add_le' n l).trans (by linarith))
    (X.pw A (fun μ x z => g1 μ x z * tbPsi m x z)) (fun N => X.pw_nonneg _ _ N)
  -- one factor of the cutoff
  have s2 : ∑ N ∈ intFreqDisk2Pi (2 * K), tbW Mc H N * X.pw A (fun μ x z => g1 μ x z * tbPsi m x z) N ≤
      192 * W3 := by
    have h1 : ∀ N ∈ intFreqDisk2Pi (2 * K),
        tbW Mc H N * X.pw A (fun μ x z => g1 μ x z * tbPsi m x z) N ≤
          ∑ j ∈ tbIdx m, 48 * |tbCoef m j| * (tbW Mc H (N + tbShift m j) * X.pw A g1 (N + tbShift m j)) := by
      intro N _
      refine (mul_le_mul_of_nonneg_left (X.pw_psi_le m A g1 N) (tbW_pos hM N).le).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have h2 := tbW_shift_le hM hMH N (tbShift m j) ((norm2Pi_tbShift_le m hj).trans P.hm)
      have h3 : 0 ≤ |tbCoef m j| * X.pw A g1 (N + tbShift m j) :=
        mul_nonneg (abs_nonneg _) (X.pw_nonneg _ _ _)
      calc _ = 4 * (tbW Mc H N * (|tbCoef m j| * X.pw A g1 (N + tbShift m j))) := by ring
        _ ≤ 4 * (12 * tbW Mc H (N + tbShift m j) * (|tbCoef m j| * X.pw A g1 (N + tbShift m j))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) (by norm_num)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_comm]
    have h2 : ∀ j ∈ tbIdx m, ∑ N ∈ intFreqDisk2Pi (2 * K), 48 * |tbCoef m j| *
        (tbW Mc H (N + tbShift m j) * X.pw A g1 (N + tbShift m j)) ≤ 48 * |tbCoef m j| * W3 := by
      intro j hj
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun N : ℤ × ℤ => N + tbShift m j) (intFreqDisk2Pi (2 * K) : Set (ℤ × ℤ)) :=
        fun a _ b _ h => add_right_cancel h
      rw [← Finset.sum_image (f := fun N => tbW Mc H N * X.pw A g1 N) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ =>
        mul_nonneg (tbW_pos hM N).le (X.pw_nonneg _ _ _)
      intro N hN
      obtain ⟨N', hN', rfl⟩ := Finset.mem_image.mp hN
      rw [mem_disk_iff (by linarith)] at hN' ⊢
      have := norm2Pi_tbShift_le m hj; have := P.hm
      exact (norm2Pi_add_le' _ _).trans (by linarith)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_right (sum_abs_tbCoef_le m) hW30
    nlinarith
  -- the tail beyond the band
  set G : ℝ := 640 * (X.h + 1) * X.Q ^ 2 * (X.S : ℝ) ^ 2 * (nrm A * V) ^ 2 with hG
  have hG0 : 0 ≤ G := by have := X.Q_pos; positivity
  have hE := Real.exp_pos (-(K / H))
  have s3 : W3 ≤ ∑ n ∈ intFreqDisk2Pi K, tbW Mc H n * X.pw A g1 n +
      72 * K ^ 2 * Real.exp (-(K / H)) * G := by
    rw [hW3, ← Finset.sum_sdiff (disk_mono hK0 (by linarith : K ≤ 3 * K)), add_comm]
    refine add_le_add le_rfl ?_
    have h1 : ∀ N ∈ intFreqDisk2Pi (3 * K) \ intFreqDisk2Pi K, tbW Mc H N * X.pw A g1 N ≤
        Real.exp (-(K / H)) * G := by
      intro N hN
      have h2 : K ≤ norm2Pi N := by
        have := (Finset.mem_sdiff.mp hN).2
        rw [mem_disk_iff hK0] at this; exact (not_le.mp this).le
      refine mul_le_mul (tbW_tail_le hM hH0 h2) (X.pw_crude hA (fun μ x y => ?_) N) (X.pw_nonneg _ _ _) hE.le
      have hp := tbPsi_nonneg_le_one m x y
      rw [hg1]
      dsimp only
      rw [abs_mul, abs_of_nonneg hp.1]
      calc _ ≤ V * 1 := mul_le_mul (hV μ x y) hp.2 hp.1 hV0
        _ = V := mul_one V
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (((intFreqDisk2Pi (3 * K) \ intFreqDisk2Pi K).card : ℕ) : ℝ) ≤ 72 * K ^ 2 := by
      have h4 : (((intFreqDisk2Pi (3 * K) \ intFreqDisk2Pi K).card : ℕ) : ℝ) ≤
          (intFreqDisk2Pi (3 * K)).card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have h5 := card_disk_le (K := 3 * K) (by linarith)
      refine h4.trans (h5.trans (le_of_eq (by ring)))
    calc _ ≤ 72 * K ^ 2 * (Real.exp (-(K / H)) * G) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  have hW2nn : 0 ≤ ∑ N ∈ intFreqDisk2Pi (2 * K),
      tbW Mc H N * X.pw A (fun μ x z => g1 μ x z * tbPsi m x z) N :=
    Finset.sum_nonneg fun N _ => mul_nonneg (tbW_pos hM N).le (X.pw_nonneg _ _ _)
  calc _ ≤ 8 * T' * ∑ N ∈ intFreqDisk2Pi (2 * K),
        tbW Mc H N * X.pw A (fun μ x z => g1 μ x z * tbPsi m x z) N := s1
    _ ≤ 8 * (2 * (X.h + 1)) * (192 * W3) :=
        mul_le_mul (by linarith) s2 hW2nn (by positivity)
    _ = 3072 * (X.h + 1) * W3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s3 (by positivity)

/-- The second moment of a score is at most `C v` times the square of its gradient. -/
theorem grad_sq_le (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ (X : TBCell M) {B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (_ : B ∈ X.lie)
      {φ : ℝ → ℝ → ℝ} (_ : X.Vanish φ) {κ V : ℝ}, 0 ≤ κ → κ ≤ 1 → 0 ≤ V →
      X.CellBd (tbCd X.S φ) (fun _ => V) (fun _ => κ * V) →
        ∫ p, X.J B (tbCd X.S φ) p ^ 2 ∂X.mu ≤
          (nrm B * V) ^ 2 * (2 * (X.h + 1) + Cg * (X.Q ^ 3 * κ)) := by
  obtain ⟨C₂, hC₂, h2⟩ := abs_Rdet_le hM hLiu
  refine ⟨3 * C₂, by positivity, fun X B hB φ hφ κ V hκ0 hκ1 hV hc => ?_⟩
  have hL := X.L_pos
  have hQ := X.Q_pos
  have hnB := nrm_nonneg B
  have hZ := X.score_dir hB hφ
  have hsZ := X.J_smooth B (tbCd X.S φ)
  have h1 : ∫ p, X.J B (tbCd X.S φ) p ^ 2 ∂X.mu =
      ∫ p, X.alg.D (X.dir hB hφ) (X.J B (tbCd X.S φ)) p ∂X.mu := by
    rw [X.alg.ibp (X.dir hB hφ) hsZ, hZ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => sq _)
  have hBB : frobInner B B = nrm B ^ 2 := (nrm_sq B).symm
  have h3 : ∀ p, X.alg.D (X.dir hB hφ) (X.J B (tbCd X.S φ)) p =
      ((X.h + 1) * (nrm B ^ 2 * X.cornerMean (tbCd X.S φ) (tbCd X.S φ)) +
        X.Rdet hB hφ B (tbCd X.S φ) p.1) + X.noiseErr hB hφ B (tbCd X.S φ) p := by
    intro p
    rw [X.D_J hB hφ hB, matAd_self', X.J_zero, X.ringErr_self hB hφ, hBB, add_zero]
  have hsn := X.noiseErr_smooth hB hφ B (tbCd X.S φ)
  have h0 : ∫ p, X.noiseErr hB hφ B (tbCd X.S φ) p ∂X.mu = 0 := by
    refine X.integral_odd (fun p => ?_) hsn
    rw [X.noiseErr_eq, X.noiseErr_eq]
    simp only [mul_neg, Finset.sum_neg_distrib]
  have hsr : X.alg.Smooth (fun p => (X.h + 1) * (nrm B ^ 2 * X.cornerMean (tbCd X.S φ) (tbCd X.S φ)) +
      X.Rdet hB hφ B (tbCd X.S φ) p.1) := by
    have e : (fun p : X.Om => (X.h + 1) * (nrm B ^ 2 * X.cornerMean (tbCd X.S φ) (tbCd X.S φ)) +
        X.Rdet hB hφ B (tbCd X.S φ) p.1) = fun p =>
        X.alg.D (X.dir hB hφ) (X.J B (tbCd X.S φ)) p - X.noiseErr hB hφ B (tbCd X.S φ) p := by
      funext p; rw [h3 p]; ring
    rw [e]; exact X.alg.smooth_sub (X.alg.smooth_D _ hsZ) hsn
  rw [h1]
  simp_rw [h3]
  rw [integral_add (X.alg.smooth_integrable hsr) (X.alg.smooth_integrable hsn), h0, add_zero]
  refine X.integral_le_of_le hsr fun p => ?_
  have hG : X.cornerMean (tbCd X.S φ) (tbCd X.S φ) ≤ 2 * V ^ 2 := by
    unfold cornerMean
    rw [inv_mul_le_iff₀ (by positivity)]
    have e3 : ∀ c : Fin X.L × Fin X.L, ∑ μ : Fin 2, tbCd X.S φ μ ((c.1.1 : ℝ) / (X.L : ℝ))
        ((c.2.1 : ℝ) / (X.L : ℝ)) * tbCd X.S φ μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) ≤
        2 * V ^ 2 := by
      intro c
      have a0 := sq_le_sq.mpr ((hc.corner c 0).trans (le_abs_self _))
      have a1 := sq_le_sq.mpr ((hc.corner c 1).trans (le_abs_self _))
      rw [Fin.sum_univ_two]
      simp only [← sq]
      linarith
    refine (Finset.sum_le_sum fun c _ => e3 c).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hR := (le_abs_self _).trans (h2 X hB hB hφ hc hc p.1)
  have hR2 : ((X.L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin X.L × Fin X.L,
      (κ * V * (V + κ * V) + V * (κ * V)) ≤ 3 * (κ * V ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have e : ((X.L : ℝ) ^ 2)⁻¹ * ((X.L : ℝ) * X.L * (κ * V * (V + κ * V) + V * (κ * V))) =
        κ * V * (V + κ * V) + V * (κ * V) := by field_simp
    rw [e]
    have : κ * (κ * V ^ 2) ≤ κ * V ^ 2 := mul_le_of_le_one_left (by positivity) hκ1
    nlinarith
  have hR3 := hR.trans (mul_le_mul_of_nonneg_left hR2 (by positivity))
  have hh := X.hh
  have hG2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (sq_nonneg (nrm B)))
    (by linarith : 0 ≤ X.h + 1)
  calc _ ≤ (X.h + 1) * (nrm B ^ 2 * (2 * V ^ 2)) +
        C₂ * X.Q ^ 3 * (nrm B * nrm B) * (3 * (κ * V ^ 2)) := add_le_add hG2 hR3
    _ = _ := by ring

end TBCell

end PCMMassGap
