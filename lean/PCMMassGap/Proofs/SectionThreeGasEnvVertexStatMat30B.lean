-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexForm30B
public import PCMMassGap.Proofs.SectionThreeGasEnvVertexBase30B
public import PCMMassGap.Proofs.SectionThreeGasEnvGaussRows30B
import Mathlib

/-!
# Section 3, the gas of one step: the matrices in the prediction

* `envv_winCov_row`: rows of the window covariance, for every pattern of seeds, without a power of `R`.
* `envv_rowMat_col`: columns of the matrix `D` of the rows.
* `envv_mean_split`: if the rows near a site are `F = -D ξ* + e`, the prediction there is `ξ*` plus the residual
  `A C_s - 1` applied to `ξ*` minus `C_s D* e`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Rows of the window covariance. -/
lemma envv_winCov_row (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hprec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2) (Pt : Finset (Seed m 𝒟.L))
    (x : TorusSite (m * 𝒟.L)) : ∑ y, |𝒟.winCov m Pt x y| ≤ envqK2 𝒟.fam := by
  have hc1 := envq_C1_pos hL
  have hK1 := envq_K1_pos 𝒟.fam
  have hμ1 := holeCTRate_pos hL 𝒟.fam
  have hR1 := envq_R1_pos 𝒟.fam hL
  have hS1 := envq_S1_pos 𝒟.fam hL
  have hK2 := envq_K2_pos 𝒟.fam hL
  let d : 𝒟.SecExt m Pt → 𝒟.SecExt m Pt → ℝ := fun a b => torusL1Dist (m * 𝒟.L) a.1 b.1
  have d_self : ∀ x, d x x = 0 := fun x => torusL1Dist_self _ _
  have d_symm : ∀ x y, d x y = d y x := fun x y => torusL1Dist_symm _ _ _
  have d_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z => torusL1Dist_tri _ _ _ _
  have d_nonneg : ∀ x y, 0 ≤ d x y := fun x y => torusL1Dist_nonneg _ _ _
  have sum_le : ∀ (f : TorusSite (m * 𝒟.L) → ℝ), (∀ y, 0 ≤ f y) → ∑ y : 𝒟.SecExt m Pt, f y.1 ≤ ∑ y, f y :=
    fun f hf => by
      rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L (𝒟.hole m Pt)) f]
      exact Finset.sum_le_univ_sum_of_nonneg hf
  have hvol : ∀ α, 0 < α → ∀ x : 𝒟.SecExt m Pt, ∑ y, Real.exp (-α * d x y) ≤ envqS α := fun α hα x =>
    (sum_le (fun y => Real.exp (-α * torusL1Dist (m * 𝒟.L) x.1 y)) fun y => (Real.exp_pos _).le).trans
      (envq_exp_sum (m * 𝒟.L) hα x.1)
  let P : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ := fun a b => 𝒟.prec m a.1 b.1
  have hP : P.IsHermitian := by
    ext a b
    exact cutPrec_symm 𝒟.fam 𝒟.h m 𝒟.R hL b.1 a.1
  have hlo : ∀ v : 𝒟.SecExt m Pt → ℝ, envqC1 𝒟.L * ∑ x, v x ^ 2 ≤ dotProduct v (P *ᵥ v) := fun v => by
    refine ((cutPrec_coercive 𝒟.fam 𝒟.h m 𝒟.R hL hhist hprec).submatrix
      (Subtype.val_injective (p := fun z => z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt))) v).trans (le_of_eq ?_)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  have hmom : ∀ y, ∑ z, |P y z| * Real.exp (holeCTRate 𝒟.fam * d y z) ≤ envqK1 𝒟.fam := fun y =>
    (sum_le (fun z => |𝒟.prec m y.1 z| * Real.exp (holeCTRate 𝒟.fam * torusL1Dist (m * 𝒟.L) y.1 z))
      fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (envq_prec_moment hL 𝒟.fam 𝒟.h m 𝒟.R y.1)
  let C : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ := (1 / 2 : ℝ) •
    (principalWindowInvMat P (fun x => Finset.univ.filter fun y => d x y ≤ (kernelRange 𝒟.R : ℝ)) +
      (principalWindowInvMat P (fun x => Finset.univ.filter fun y => d x y ≤ (kernelRange 𝒟.R : ℝ)))ᵀ)
  have hwin : 𝒟.winCov m Pt = 𝒟.extend m (𝒟.hole m Pt) C := rfl
  obtain ⟨-, -, hCrow, -, -⟩ := envq_abs_cov d d_self d_symm d_tri d_nonneg P hP hc1 hK1 hμ1 hlo hmom
    hS1.le (hvol _ (half_pos hR1)) (Nat.cast_nonneg (kernelRange 𝒟.R)) C rfl
  rw [hwin]
  exact 𝒟.envq_extend_row m hK2.le hCrow x

lemma envv_winCov_symm (Pt : Finset (Seed m 𝒟.L)) (x y : TorusSite (m * 𝒟.L)) :
    𝒟.winCov m Pt x y = 𝒟.winCov m Pt y x := by
  unfold winCov extend
  simp only [Matrix.of_apply]
  by_cases hx : x ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt) <;>
    by_cases hy : y ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt) <;>
      simp only [hx, hy, dite_true, dite_false, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
  rw [add_comm]

lemma envv_quadMat_symm (Pt : Finset (Seed m 𝒟.L)) (x y : TorusSite (m * 𝒟.L)) :
    𝒟.quadMat m Pt x y = 𝒟.quadMat m Pt y x := by
  unfold quadMat
  simp only [Matrix.of_apply]
  by_cases h : x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · ring
    · rfl

/-- Columns of the matrix of the rows. -/
lemma envv_rowMat_col (hL : 6 ≤ 𝒟.L) (y : TorusSite (m * 𝒟.L)) : ∑ i, |𝒟.rowMat m i y| ≤ 16 * opC 𝒟.fam := by
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  have hC1 := one_le_opC 𝒟.fam
  rw [Fintype.sum_sum_type]
  have h1 : ∑ f : FineRow m 𝒟.L, |𝒟.rowMat m (.inl f) y| ≤ 8 * opC 𝒟.fam := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _g : Fin 8, opC 𝒟.fam := Finset.sum_le_sum fun g _ => by
          refine le_trans (Finset.sum_le_sum fun e _ => ?_) (𝒟.model.secg_kerX_col m (secg_back m 𝒟.L g y))
          rw [𝒟.secg_rowMat_fine m, abs_mul, abs_of_nonneg hw0]
          exact mul_le_of_le_one_left (abs_nonneg _) hw1
      _ = _ := by simp
  have h2 : ∑ o : ObsRow m, |𝒟.rowMat m (.inr o) y| ≤ 8 := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _g : Fin 8, (1 : ℝ) := Finset.sum_le_sum fun g _ => by
          have h3 : ∀ Y, |𝒟.rowMat m (.inr (g, Y)) y| ≤ if coarseTurn m g Y = blockOfFine m 𝒟.L y then 1 else 0 :=
            fun Y => by
              refine le_trans ?_ (𝒟.torusQ_le_one m hL (coarseTurn m g Y) y)
              change |-(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m g Y) y)| ≤ _
              rw [abs_neg, abs_mul, abs_of_nonneg hw0]
              exact mul_le_of_le_one_left (abs_nonneg _) hw1
          refine (Finset.sum_le_sum fun Y _ => h3 Y).trans ?_
          refine le_trans (le_of_eq ((Equiv.ofBijective _ (coarseTurn_bijective m g)).sum_comp
            fun Y => if Y = blockOfFine m 𝒟.L y then (1 : ℝ) else 0)) ?_
          simp
      _ = _ := by simp
  linarith

/-- Columns of the residual `A C_s - 1`. -/
lemma envv_E_col {Pt : Finset (Seed m 𝒟.L)} {K ε : ℝ} (h : 𝒟.envqMat m Pt K ε) (hε : 0 ≤ ε)
    (x : TorusSite (m * 𝒟.L)) : ∑ z, |𝒟.envqE m Pt z x| ≤ (4 * (𝒟.R : ℝ) + 1) ^ 2 * ε := by
  have h1 : ∀ z, |𝒟.envqE m Pt z x| ≤ if torusSiteDist (m * 𝒟.L) x z ≤ 2 * 𝒟.R then ε else 0 := fun z => by
    split_ifs with hd
    · exact (Finset.single_le_sum (f := fun y => |𝒟.envqE m Pt z y|) (fun y _ => abs_nonneg _)
        (Finset.mem_univ x)).trans (h.E_row z)
    · have h2 : 𝒟.envqE m Pt z x = 0 := by
        by_contra h0
        have := h.E_rng z x h0
        rw [torusSiteDist_symm] at this
        exact hd this
      rw [h2, abs_zero]
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hε
  have h2 := torusSiteDist_ball_card_le (m * 𝒟.L) x (2 * 𝒟.R)
  have h3 : ((2 * (2 * 𝒟.R) + 1 : ℕ) : ℝ) = 4 * (𝒟.R : ℝ) + 1 := by push_cast; ring
  rw [← h3]; exact_mod_cast h2

/-- **The prediction near a site.** On the rows near `x` that matter let `F_i = e_i - ∑ D_{iz} ξ*_z`, without frozen
sites. Then the prediction at `x` is `ξ*_x` plus the residual applied to `ξ*` minus `C_s D* e`. -/
lemma envv_mean_split {Pt : Finset (Seed m 𝒟.L)} (hL : 6 ≤ 𝒟.L)
    (hr : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (a : Fin M.dim)
    (S : TorusSite (m * 𝒟.L) → ℝ) (e : Row m 𝒟.L → ℝ) {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt)
    (hnear : ∀ y i, 𝒟.winCov m Pt x y ≠ 0 → 𝒟.rowMat m i y ≠ 0 →
      y ∉ 𝒟.hole m Pt ∧ (∀ z, 𝒟.rowMat m i z ≠ 0 → z ∉ 𝒟.hole m Pt) ∧
        𝒟.affRow m V i a = e i - ∑ z, 𝒟.rowMat m i z * S z) :
    𝒟.mean m Pt V u x a = S x + ∑ z, 𝒟.envqE m Pt z x * S z -
      ∑ y, 𝒟.winCov m Pt x y * ∑ i, 𝒟.rowMat m i y * e i := by
  -- the gradient at a site that is read
  have h1 : ∀ y, 𝒟.winCov m Pt x y ≠ 0 → 𝒟.gradRow m (fun i a => if 𝒟.selRow m Pt i then
      𝒟.affRow m V i a + 𝒟.linRow m (𝒟.holeAngle m Pt V u) i a else 0) y a =
      ∑ i, 𝒟.rowMat m i y * e i - ∑ z, 𝒟.quadMat m Pt y z * S z := by
    intro y hy
    have h2 : ∀ i, 𝒟.rowMat m i y * (if 𝒟.selRow m Pt i then
        𝒟.affRow m V i a + 𝒟.linRow m (𝒟.holeAngle m Pt V u) i a else 0) =
        𝒟.rowMat m i y * e i - ∑ z, 𝒟.rowMat m i y * 𝒟.rowMat m i z * S z := fun i => by
      by_cases hi : 𝒟.rowMat m i y = 0
      · simp only [hi, zero_mul, Finset.sum_const_zero, sub_zero]
      obtain ⟨hyh, hz, haff⟩ := hnear y i hy hi
      have h3 : 𝒟.linRow m (𝒟.holeAngle m Pt V u) i a = 0 := by
        rw [𝒟.spin_linRow_eq m]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz0 : 𝒟.rowMat m i z = 0
        · rw [hz0, zero_mul]
        · have : 𝒟.holeAngle m Pt V u z a = 0 := by unfold holeAngle; rw [ite_eq_right (hz z hz0)]
          rw [this, mul_zero]
      rw [ite_eq_left (𝒟.secg_sel_of_ne m hL hr hyh hi), h3, haff, add_zero, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by ring
    unfold gradRow
    simp only [h2, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    by_cases hall : ∀ i, 𝒟.rowMat m i y = 0
    · have h3 : 𝒟.quadMat m Pt y z = 0 := by
        unfold quadMat
        rw [Matrix.of_apply]
        split_ifs
        · rfl
        · exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hall i]
      rw [h3]; exact Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hyh := (hnear y i₀ hy hi₀).1
    by_cases hzh : z ∈ 𝒟.hole m Pt
    · have h3 : 𝒟.quadMat m Pt y z = 0 := by unfold quadMat; rw [Matrix.of_apply, ite_eq_left (Or.inr hzh)]
      rw [h3]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : 𝒟.rowMat m i y = 0
      · rw [hi, zero_mul]
      · have h4 : 𝒟.rowMat m i z = 0 := by
          by_contra h0
          exact (hnear y i hy hi).2.1 z h0 hzh
        rw [h4, mul_zero]
    · rw [𝒟.secg_quadMat_all m hL hr hyh hzh]
  have h5 : 𝒟.mean m Pt V u x a = -∑ y, 𝒟.winCov m Pt x y *
      (∑ i, 𝒟.rowMat m i y * e i - ∑ z, 𝒟.quadMat m Pt y z * S z) := by
    unfold mean
    refine congrArg Neg.neg (Finset.sum_congr rfl fun y _ => ?_)
    by_cases hy : 𝒟.winCov m Pt x y = 0
    · rw [hy, zero_mul, zero_mul]
    · rw [h1 y hy]
  -- `C_s A = 1 + (A C_s - 1)*`
  have h6 : ∑ y, 𝒟.winCov m Pt x y * ∑ z, 𝒟.quadMat m Pt y z * S z = S x + ∑ z, 𝒟.envqE m Pt z x * S z := by
    have h7 : ∀ z, ∑ y, 𝒟.winCov m Pt x y * 𝒟.quadMat m Pt y z = 𝒟.extId m Pt z x + 𝒟.envqE m Pt z x := fun z => by
      unfold envqE
      rw [Matrix.sub_apply, Matrix.mul_apply, add_sub_cancel]
      exact Finset.sum_congr rfl fun y _ => by
        rw [𝒟.envv_winCov_symm m Pt x y, 𝒟.envv_quadMat_symm m Pt y z, mul_comm]
    calc _ = ∑ z, (∑ y, 𝒟.winCov m Pt x y * 𝒟.quadMat m Pt y z) * S z := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by
          simp_rw [h7, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single x (fun z _ hz => by
            unfold extId; rw [Matrix.diagonal_apply_ne _ hz, zero_mul]) fun h => absurd (Finset.mem_univ x) h]
          unfold extId
          rw [Matrix.diagonal_apply_eq, ite_eq_right hx, one_mul]
  rw [h5]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h6]; ring

end GasData

end PCMMassGap
