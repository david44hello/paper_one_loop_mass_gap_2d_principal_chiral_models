-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededCovarAbs30B
public import PCMMassGap.Proofs.SectionThreeGasSeededBase30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsCov30B
import Mathlib

/-!
# Section 3, families with seeds: bounds of the window covariance

* `seeg_prec_moment`: exponential moment of the rows of the cut precision.
* `see_winCov_bounds`: the window covariance of every pattern is symmetric, bounded, and bounded below on the exterior.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

section Moment

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m R : ℕ) [NeZero m]

/-- Exponential moment of the rows of the cut precision. -/
theorem seeg_prec_moment (hL : 6 ≤ L) (x : TorusSite (m * L)) :
    ∑ y, |cutPrec fam h m R x y| * Real.exp (holeCTRate fam * torusL1Dist (m * L) x y) ≤
      famKExpConst fam + Real.exp 1 := by
  set α := holeCTRate fam with hα
  have hα_pos : 0 < α := holeCTRate_pos hL fam
  have hα_m : α ≤ fam.m_op := le_trans (min_le_left _ _) (by linarith [fam.hm_op])
  have hα_L : α ≤ 1 / (2 * (L : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨hQ0, -, hQd, hQ1⟩ := torusQstarQ_props hL m
  set F : LatticeSite → ℝ := fun z => if latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ) then
    fam.K h (liftSite x) z else 0 with hF
  have hK : ∑ y : TorusSite (m * L), |foldT (m * L) F y| * Real.exp (α * torusL1Dist (m * L) x y) ≤
      famKExpConst fam := by
    obtain ⟨hs, hb⟩ := fam_K_exp_rate_sfs fam h (liftSite x) le_rfl
    refine foldT_weighted (w := fun y => Real.exp (α * torusL1Dist (m * L) x y)) (fun y => (Real.exp_pos _).le)
      fun Λ => ?_
    refine (Finset.sum_le_sum fun z _ => ?_).trans ((hs.sum_le_tsum Λ fun z _ => by positivity).trans hb)
    have h1 : |F z| ≤ |fam.K h (liftSite x) z| := by
      simp only [hF]
      split_ifs
      · exact le_rfl
      · simp
    have h2 := torusL1Dist_projTorus_le (n := m * L) (liftSite x) z
    rw [projTorus_lift] at h2
    refine mul_le_mul h1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left h2 hα_pos.le).trans
      (mul_le_mul_of_nonneg_right hα_m ((torusL1Dist_nonneg _ _ _).trans h2))
  have hQ : ∑ y : TorusSite (m * L), torusQstarQ L m x y * Real.exp (α * torusL1Dist (m * L) x y) ≤ Real.exp 1 := by
    calc _ ≤ ∑ y, torusQstarQ L m x y * Real.exp 1 := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : torusQstarQ L m x y = 0
          · simp [hy]
          · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hQ0 x y)
            calc α * torusL1Dist (m * L) x y ≤ (1 / (2 * (L : ℝ))) * (2 * (L : ℝ)) :=
                  mul_le_mul hα_L (hQd x y hy) (torusL1Dist_nonneg _ _ _) (by positivity)
              _ = 1 := by field_simp
      _ ≤ 1 * Real.exp 1 := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hQ1 x) (Real.exp_pos _).le
      _ = Real.exp 1 := one_mul _
  calc ∑ y, |cutPrec fam h m R x y| * Real.exp (α * torusL1Dist (m * L) x y)
      ≤ ∑ y, (|foldT (m * L) F y| * Real.exp (α * torusL1Dist (m * L) x y) +
          torusQstarQ L m x y * Real.exp (α * torusL1Dist (m * L) x y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : cutPrec fam h m R x y = foldT (m * L) F y + torusQstarQ L m x y := rfl
        rw [h1]
        exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (hQ0 x y)])
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hK hQ

end Moment

/-- Window inverses do not depend on the decision procedure of equality. -/
lemma seeg_window_inst {V : Type*} [Fintype V] (i j : DecidableEq V) (B : Matrix V V ℝ) {W W' : V → Finset V}
    (h : ∀ x, W x = W' x) : @principalWindowInvMat V _ i B W = @principalWindowInvMat V _ j B W' := by
  obtain rfl := Subsingleton.elim i j
  rw [funext h]

/-- The symmetric part of a matrix has the same quadratic form. -/
lemma seeg_symm_quad {V : Type*} [Fintype V] (P : Matrix V V ℝ) (w : V → ℝ) :
    w ⬝ᵥ (((1 / 2 : ℝ) • (P + Pᵀ)) *ᵥ w) = w ⬝ᵥ (P *ᵥ w) := by
  have h : w ⬝ᵥ (Pᵀ *ᵥ w) = w ⬝ᵥ (P *ᵥ w) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
  ring

/-! ### The constants -/

section Const

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

/-- Exponential moment of the precision. -/
noncomputable def seegK : ℝ := famKExpConst fam + Real.exp 1

/-- Half of the decay rate of a window inverse. -/
noncomputable def seegRate : ℝ := secRate (holePrecLowerConst L / 2) (seegK fam) (holeCTRate fam) / 2

/-- Sum of the exponential decay over a torus. -/
noncomputable def seegS : ℝ := (2 / (1 - Real.exp (-seegRate fam))) ^ 2

/-- Bound of the residual that the lower bound needs. -/
noncomputable def seegEps : ℝ := min (1 / 2) (holePrecLowerConst L / 2 / (4 * seegK fam))

/-- Upper bound of the covariance. -/
noncomputable def seegUp : ℝ := 2 / (holePrecLowerConst L / 2) * seegS fam

/-- A number so large that `log H` above it gives all bounds. -/
noncomputable def seegMin : ℝ :=
  max 2000 (max (seegUp fam) (max (16 * seegK fam ^ 2 / (holePrecLowerConst L / 2))
    (seegUp fam * seegK fam / seegRate fam / seegEps fam)))

lemma seeg_K_pos : 0 < seegK fam :=
  add_pos_of_nonneg_of_pos (le_trans (sq_nonneg fam.C_M) (le_max_right _ _)) (Real.exp_pos _)

variable (hL : 6 ≤ L)
include hL

lemma seeg_rate_pos : 0 < seegRate fam :=
  half_pos (secw_rate_pos (half_pos (holePrecLowerConst_pos hL)) (seeg_K_pos fam) (holeCTRate_pos hL fam))

lemma seeg_eps_pos : 0 < seegEps fam := by
  have h1 := holePrecLowerConst_pos hL
  have h2 := seeg_K_pos fam
  exact lt_min (by norm_num) (by positivity)

lemma seeg_S_pos : 0 < seegS fam := by
  have h1 := seeg_rate_pos fam hL
  have h2 : 0 < 1 - Real.exp (-seegRate fam) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  unfold seegS
  positivity

lemma seeg_up_pos : 0 < seegUp fam := by
  have h1 := holePrecLowerConst_pos hL
  have h2 := seeg_S_pos fam hL
  unfold seegUp
  positivity

/-- The residual is small when the range is large. -/
lemma seeg_eps_le {r : ℝ} (hr0 : 0 < r) (hr : seegUp fam * seegK fam / seegRate fam / seegEps fam ≤ r) :
    2 / (holePrecLowerConst L / 2) * seegK fam * (seegS fam * Real.exp (-seegRate fam * r)) ≤ seegEps fam := by
  have h1 := seeg_rate_pos fam hL
  have h2 := seeg_eps_pos fam hL
  have h3 := mul_pos (seeg_up_pos fam hL) (seeg_K_pos fam)
  have h4 : Real.exp (-seegRate fam * r) ≤ 1 / (seegRate fam * r) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (seegRate fam * r)])
  calc _ = seegUp fam * seegK fam * Real.exp (-seegRate fam * r) := by unfold seegUp; ring
    _ ≤ seegUp fam * seegK fam * (1 / (seegRate fam * r)) := mul_le_mul_of_nonneg_left h4 h3.le
    _ = seegUp fam * seegK fam / seegRate fam / r := by field_simp
    _ ≤ seegEps fam := by
        rw [div_le_iff₀ h2] at hr
        rw [div_le_iff₀ hr0]
        linarith

end Const

/-! ### The window covariance of a pattern -/

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- A matrix that is extended by zero, as a quadratic form. -/
lemma seeg_extend_quad (Hole : Finset (TorusSite (m * 𝒟.L)))
    (B : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ)
    (w : TorusSite (m * 𝒟.L) → ℝ) :
    w ⬝ᵥ (𝒟.extend m Hole B *ᵥ w) = (fun x => w x.1) ⬝ᵥ (B *ᵥ fun x => w x.1) := by
  have hred : ∀ f : TorusSite (m * 𝒟.L) → ℝ, (∀ z, z ∉ holeExteriorSites m 𝒟.L Hole → f z = 0) →
      ∑ z, f z = ∑ a : {z // z ∈ holeExteriorSites m 𝒟.L Hole}, f a.1 := fun f hf => by
    rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L Hole) f, ← Finset.sum_subset (Finset.subset_univ _)]
    exact fun z _ hz => hf z hz
  simp only [dotProduct, Matrix.mulVec]
  rw [hred _ fun z hz => by simp [extend, hz]]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [hred _ fun z hz => by simp [extend, hz]]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [extend]

/-- The window inverse of the cut precision on the exterior of a pattern. -/
noncomputable def seegPi (Pt : Finset (Seed m 𝒟.L)) : Matrix {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)}
    {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)} ℝ :=
  @principalWindowInvMat _ _ (fun a b => propDecidable (a = b))
    (Matrix.of fun x y : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)} => 𝒟.prec m x.1 y.1)
    (fun x => Finset.univ.filter fun y => torusL1Dist (m * 𝒟.L) x.1 y.1 ≤ (kernelRange 𝒟.R : ℝ))

/-- The window covariance is the symmetrized window inverse, extended by zero. -/
lemma seeg_winCov_extend (Pt : Finset (Seed m 𝒟.L)) :
    𝒟.winCov m Pt = 𝒟.extend m (𝒟.hole m Pt) ((1 / 2 : ℝ) • (𝒟.seegPi m Pt + (𝒟.seegPi m Pt)ᵀ)) := by
  have h : principalWindowInvMat
      (fun x y : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)} => 𝒟.prec m x.1 y.1)
      (holeExtWindow m 𝒟.L (𝒟.hole m Pt) (kernelRange 𝒟.R : ℝ)) = 𝒟.seegPi m Pt := by
    refine seeg_window_inst _ _ _ fun x => ?_
    ext y
    unfold holeExtWindow
    rw [Finset.mem_filter]
  rw [← h]
  rfl

/-- The window covariance has the quadratic form of the window inverse. -/
lemma seeg_winCov_quad (Pt : Finset (Seed m 𝒟.L)) (w : TorusSite (m * 𝒟.L) → ℝ) :
    w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) = (fun x : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)} => w x.1) ⬝ᵥ
      (𝒟.seegPi m Pt *ᵥ fun x => w x.1) := by
  rw [𝒟.seeg_winCov_extend m Pt, 𝒟.seeg_extend_quad m, seeg_symm_quad]

/-- The window covariance is symmetric. -/
lemma seeg_winCov_symm (Pt : Finset (Seed m 𝒟.L)) : (𝒟.winCov m Pt).IsSymm := by
  ext x y
  simp only [winCov, extend, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply]
  split_ifs
  · rw [add_comm]
  all_goals rfl

/-- The window covariance vanishes on the frozen sites. -/
lemma seeg_winCov_zero (Pt : Finset (Seed m 𝒟.L)) {x y : TorusSite (m * 𝒟.L)}
    (h : x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt) : 𝒟.winCov m Pt x y = 0 := by
  rcases h with h | h <;> simp [winCov, extend, holeExteriorSites, h]

/-- Both bounds from the scales. -/
lemma seeg_winCov_bounds (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hprec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2) (hell : seegMin 𝒟.fam ≤ 𝒟.ell)
    (Pt : Finset (Seed m 𝒟.L)) (w : TorusSite (m * 𝒟.L) → ℝ) :
    𝒟.ell⁻¹ * ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 ≤ w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ∧
      w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ≤ 𝒟.ell * ∑ x, w x ^ 2 := by
  have e1 : 2000 ≤ 𝒟.ell := (le_max_left _ _).trans hell
  have e2 : seegUp 𝒟.fam ≤ 𝒟.ell := (le_max_left _ _).trans ((le_max_right _ _).trans hell)
  have e3 : 16 * seegK 𝒟.fam ^ 2 / (holePrecLowerConst 𝒟.L / 2) ≤ 𝒟.ell :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hell))
  have e4 : seegUp 𝒟.fam * seegK 𝒟.fam / seegRate 𝒟.fam / seegEps 𝒟.fam ≤ 𝒟.ell :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hell))
  have hr : 𝒟.ell ≤ (kernelRange 𝒟.R : ℝ) := by
    have h1 : 𝒟.ell ^ 2 ≤ (𝒟.R : ℝ) := Nat.le_ceil _
    have h2 : (𝒟.R : ℝ) < 1000 * ((kernelRange 𝒟.R : ℝ) + 1) := by
      have : 𝒟.R < 1000 * (𝒟.R / 1000 + 1) := by omega
      exact_mod_cast this
    nlinarith
  have hc : 0 < holePrecLowerConst 𝒟.L / 2 := half_pos (holePrecLowerConst_pos hL)
  have hK := seeg_K_pos 𝒟.fam
  have hcoer := (cutPrec_coercive 𝒟.fam 𝒟.h m 𝒟.R hL hhist hprec).submatrix
    (Subtype.val_injective (p := fun z => z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)))
  have hb := seeg_window_bounds
    (fun x y : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)} => torusL1Dist (m * 𝒟.L) x.1 y.1)
    (fun x => torusL1Dist_self _ _) (fun x y => torusL1Dist_symm _ _ _) (fun x y z => torusL1Dist_triangle _ _ _ _)
    (fun x y => torusL1Dist_nonneg _ _ _)
    (Matrix.of fun x y : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)} => 𝒟.prec m x.1 y.1)
    (by
      ext x y
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
      exact cutPrec_symm 𝒟.fam 𝒟.h m 𝒟.R hL y.1 x.1)
    (c := holePrecLowerConst 𝒟.L / 2) (K := seegK 𝒟.fam) (μ := holeCTRate 𝒟.fam) (S := seegS 𝒟.fam)
    (r := (kernelRange 𝒟.R : ℝ)) (ε := seegEps 𝒟.fam) hc hK (holeCTRate_pos hL 𝒟.fam)
    (fun v => (hcoer v).trans (le_of_eq (by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by unfold prec; ring)))
    (fun x => by
      refine le_trans ?_ (seeg_prec_moment 𝒟.fam 𝒟.h m 𝒟.R hL x.1)
      change ∑ y : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)}, |cutPrec 𝒟.fam 𝒟.h m 𝒟.R x.1 y.1| *
        Real.exp (holeCTRate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y.1) ≤ _
      rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L (𝒟.hole m Pt)) fun y => |cutPrec 𝒟.fam 𝒟.h m 𝒟.R x.1 y| *
        Real.exp (holeCTRate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by positivity)
    (fun x => by
      refine le_trans ?_ (torus_exp_l1_sum_le (m * 𝒟.L) x.1 (seeg_rate_pos 𝒟.fam hL))
      change ∑ y : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)},
        Real.exp (-seegRate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y.1) ≤ _
      rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L (𝒟.hole m Pt)) fun y =>
        Real.exp (-seegRate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => (Real.exp_pos _).le)
    (Nat.cast_nonneg _) (seeg_eps_le 𝒟.fam hL (by linarith) (e4.trans hr)) (seeg_eps_pos 𝒟.fam hL).le
    (min_le_left _ _) (min_le_right _ _) fun x => w x.1
  have hsum : ∑ x : {z // z ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)}, w x.1 ^ 2 =
      ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 :=
    Finset.sum_coe_sort (holeExteriorSites m 𝒟.L (𝒟.hole m Pt)) fun x => w x ^ 2
  have h0 : 0 ≤ ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  rw [𝒟.seeg_winCov_quad m Pt w]
  rw [hsum] at hb
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ h0) hb.1, hb.2.trans ?_⟩
  · rw [show holePrecLowerConst 𝒟.L / 2 / (16 * seegK 𝒟.fam ^ 2) =
      (16 * seegK 𝒟.fam ^ 2 / (holePrecLowerConst 𝒟.L / 2))⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) e3
  · refine mul_le_mul e2 ?_ h0 (by linarith)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => sq_nonneg _

end GasData

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hT in
/-- **Bounds of the window covariance** of every pattern: symmetric, bounded, and bounded below on the exterior. -/
theorem see_winCov_bounds : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Pt : Finset (Seed m 𝒟.L), (𝒟.winCov m Pt).IsSymm ∧
      (∀ x y, x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt → 𝒟.winCov m Pt x y = 0) ∧
      ∀ w : TorusSite (m * 𝒟.L) → ℝ, 𝒟.ell⁻¹ * ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 ≤
          w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ∧ w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ≤ 𝒟.ell * ∑ x, w x ^ 2 := by
  refine ((gas_nums M hM T ch K d0 σ 0 fun _ _ => 1).and
    (see_const (hM := hM) (ch := ch) (K := K) (d0 := d0) (fun 𝒟 : GasData M σ => seegMin 𝒟.fam)
      fun _ _ _ _ _ _ _ => rfl)).mono fun 𝒟 h m _ _ Pt => ?_
  exact ⟨𝒟.seeg_winCov_symm m Pt, fun x y => 𝒟.seeg_winCov_zero m Pt,
    𝒟.seeg_winCov_bounds m h.1.six_le h.1.hist h.1.prec h.2 Pt⟩

end

end PCMMassGap
