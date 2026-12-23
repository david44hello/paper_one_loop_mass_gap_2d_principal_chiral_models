-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussCov30B
import Mathlib

/-!
# Section 3, the gas of one step: rows of the residual matrices of a pattern, with constants

`v1.tex` lines 1017-1042, `[SharpO4, (5.18)-(5.21)]`. `envq_mat_rows` gives the rows with explicit constants,
`envq_cov_bounds` collects them in two numbers that depend on `L` and the operators only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. The constants -/

section Constants

/-- Half of the lower bound of the precision. -/
noncomputable def envqC1 (L : ℕ) : ℝ := holePrecLowerConst L / 2

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

/-- Exponential moment of the cut precision. -/
noncomputable def envqK1 : ℝ := famKExpConst fam + Real.exp 1
/-- Decay rate of the first window inverse. -/
noncomputable def envqR1 : ℝ := secRate (envqC1 L) (envqK1 fam) (holeCTRate fam)
/-- Volume sum at half of the first rate. -/
noncomputable def envqS1 : ℝ := envqS (envqR1 fam / 2)
/-- Exponential moment of the window covariance. -/
noncomputable def envqK2 : ℝ := 2 / envqC1 L * envqS1 fam
/-- Decay rate of the second window inverse. -/
noncomputable def envqR2 : ℝ := secRate (1 / (2 * envqK1 fam)) (envqK2 fam) (envqR1 fam / 2)
/-- Volume sum at half of the second rate. -/
noncomputable def envqS2 : ℝ := envqS (envqR2 fam / 2)
/-- Size of the difference between the quadratic of the rows and the cut precision. -/
noncomputable def envqG : ℝ := 2 * opC fam ^ 2 + famKExpConst fam

lemma envq_C1_pos (hL : 6 ≤ L) : 0 < envqC1 L := half_pos (holePrecLowerConst_pos hL)

lemma envq_famK_nonneg : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)

lemma envq_K1_pos : 0 < envqK1 fam := add_pos_of_nonneg_of_pos (envq_famK_nonneg fam) (Real.exp_pos 1)

lemma envq_R1_pos (hL : 6 ≤ L) : 0 < envqR1 fam :=
  secw_rate_pos (envq_C1_pos hL) (envq_K1_pos fam) (holeCTRate_pos hL fam)

lemma envq_S1_pos (hL : 6 ≤ L) : 0 < envqS1 fam := envq_S_pos (half_pos (envq_R1_pos fam hL))

lemma envq_K2_pos (hL : 6 ≤ L) : 0 < envqK2 fam :=
  mul_pos (div_pos two_pos (envq_C1_pos hL)) (envq_S1_pos fam hL)

lemma envq_R2_pos (hL : 6 ≤ L) : 0 < envqR2 fam :=
  secw_rate_pos (by have := envq_K1_pos fam; positivity) (envq_K2_pos fam hL) (half_pos (envq_R1_pos fam hL))

lemma envq_S2_pos (hL : 6 ≤ L) : 0 < envqS2 fam := envq_S_pos (half_pos (envq_R2_pos fam hL))

lemma envq_G_nonneg : 0 ≤ envqG fam := by
  have := envq_famK_nonneg fam
  unfold envqG; positivity

end Constants

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma envq_extend_sub {Hole : Finset (TorusSite (m * 𝒟.L))}
    (B C : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ) :
    𝒟.extend m Hole B - 𝒟.extend m Hole C = 𝒟.extend m Hole (B - C) := by
  refine 𝒟.envq_extend_eq m (fun x y => ?_) fun x y h => ?_
  · rw [Matrix.sub_apply, 𝒟.envq_extend_in m, 𝒟.envq_extend_in m, Matrix.sub_apply]
  · rw [Matrix.sub_apply, 𝒟.envq_extend_out m _ h, 𝒟.envq_extend_out m _ h, sub_zero]

lemma envq_extend_add_smul {Hole : Finset (TorusSite (m * 𝒟.L))}
    (B C : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ) (u : ℝ) :
    𝒟.extend m Hole B + u • 𝒟.extend m Hole C = 𝒟.extend m Hole (B + u • C) := by
  refine 𝒟.envq_extend_eq m (fun x y => ?_) fun x y h => ?_
  · rw [Matrix.add_apply, Matrix.smul_apply, 𝒟.envq_extend_in m, 𝒟.envq_extend_in m, Matrix.add_apply,
      Matrix.smul_apply]
  · rw [Matrix.add_apply, Matrix.smul_apply, 𝒟.envq_extend_out m _ h, 𝒟.envq_extend_out m _ h, smul_zero, add_zero]

/-! ### 2. The rows -/

/-- **Rows with explicit constants.** -/
theorem envq_mat_rows (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hprec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2) (hr : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ))
    (hδ : envqDelta (envqC1 𝒟.L) (envqK1 𝒟.fam) (holeCTRate 𝒟.fam) (envqS1 𝒟.fam) (kernelRange 𝒟.R) ≤
      envqC1 𝒟.L / (2 * envqK1 𝒟.fam)) (Pt : Finset (Seed m 𝒟.L)) :
    (∀ x, ∑ y, |𝒟.envqE m Pt x y| ≤
      envqDelta (envqC1 𝒟.L) (envqK1 𝒟.fam) (holeCTRate 𝒟.fam) (envqS1 𝒟.fam) (kernelRange 𝒟.R) *
        (1 + envqK1 𝒟.fam * envqK2 𝒟.fam) +
        envqG 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L * envqK2 𝒟.fam) ∧
    (∀ x, ∑ y, |𝒟.quadMat m Pt x y| ≤
      envqK1 𝒟.fam + envqG 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L) ∧
    ∀ u, 0 < u →
      (∀ x, ∑ y, |𝒟.resWin m Pt u x y| ≤
        2 * (1 + 1 / (1 / (2 * envqK1 𝒟.fam))) * envqS2 𝒟.fam * (1 + u)⁻¹) ∧
      ∀ x, ∑ y, |𝒟.envqF m Pt u x y| ≤
        2 * (1 + 1 / (1 / (2 * envqK1 𝒟.fam))) * envqK2 𝒟.fam * envqS2 𝒟.fam *
          Real.exp (-(envqR2 𝒟.fam / 2) * 𝒟.R) * (1 + u)⁻¹ := by
  have hc1 := envq_C1_pos hL
  have hK1 := envq_K1_pos 𝒟.fam
  have hμ1 := holeCTRate_pos hL 𝒟.fam
  have hR1 := envq_R1_pos 𝒟.fam hL
  have hS1 := envq_S1_pos 𝒟.fam hL
  have hK2 := envq_K2_pos 𝒟.fam hL
  have hR2 := envq_R2_pos 𝒟.fam hL
  have hS2 := envq_S2_pos 𝒟.fam hL
  have hG := envq_G_nonneg 𝒟.fam
  have hτ := cutTail_pos 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L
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
  -- the first window inverse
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
  obtain ⟨hCh, hCent, hCrow, hres, hpos⟩ := envq_abs_cov d d_self d_symm d_tri d_nonneg P hP hc1 hK1 hμ1 hlo hmom
    hS1.le (hvol _ (half_pos hR1)) (Nat.cast_nonneg (kernelRange 𝒟.R)) C rfl
  have hCpos := hpos hδ
  -- the quadratic of the rows
  let Q : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ := fun a b => 𝒟.quadMat m Pt a.1 b.1
  have hquad : 𝒟.quadMat m Pt = 𝒟.extend m (𝒟.hole m Pt) Q := by
    refine 𝒟.envq_extend_eq m (fun x y => rfl) fun x y h => ?_
    unfold quadMat
    rw [Matrix.of_apply, ite_eq_left]
    simpa only [𝒟.envq_mem_ext m, not_not] using h
  have hgram : ∀ x, ∑ y, |(Q - P) x y| ≤ envqG 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L := fun x => by
    refine le_trans ?_ (sec_gram_close hL hr Pt x.1)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (sum_le _ fun y => abs_nonneg _)
    have hx := (𝒟.envq_mem_ext m).mp x.2
    have hy := (𝒟.envq_mem_ext m).mp y.2
    rw [ite_eq_right (by tauto)]
    rfl
  have hProw : ∀ x, ∑ y, |P x y| ≤ envqK1 𝒟.fam := fun x => (Finset.sum_le_sum fun y _ =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hμ1.le (d_nonneg x y)))).trans (hmom x)
  have hQrow : ∀ x, ∑ y, |Q x y| ≤ envqK1 𝒟.fam + envqG 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L := by
    have h1 : Q = P + (Q - P) := by abel
    rw [h1]
    exact envq_row_add hProw hgram
  have hδ0 : 0 ≤ envqDelta (envqC1 𝒟.L) (envqK1 𝒟.fam) (holeCTRate 𝒟.fam) (envqS1 𝒟.fam) (kernelRange 𝒟.R) := by
    unfold envqDelta; positivity
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · have h1 : 𝒟.envqE m Pt = 𝒟.extend m (𝒟.hole m Pt) (Q * C - 1) := by
      unfold envqE
      rw [hquad, hwin, 𝒟.envq_extId_eq m, 𝒟.envq_extend_mul m, 𝒟.envq_extend_sub m]
    rw [h1]
    refine 𝒟.envq_extend_row m (by positivity) ?_
    have h2 : Q * C - 1 = (P * C - 1) + (Q - P) * C := by rw [Matrix.sub_mul]; abel
    rw [h2]
    exact envq_row_add hres (envq_row_mul hK2.le hgram hCrow)
  · rw [hquad]
    exact 𝒟.envq_extend_row m (by positivity) hQrow
  -- the second window inverse
  · have hmom2 : ∀ y, ∑ z, |C y z| * Real.exp (envqR1 𝒟.fam / 2 * d y z) ≤ envqK2 𝒟.fam := fun y => by
      unfold envqK2
      refine le_trans (Finset.sum_le_sum fun z _ => ?_) ((Finset.mul_sum _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_left (hvol _ (half_pos hR1) y) (by positivity)))
      refine (mul_le_mul_of_nonneg_right (hCent y z) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      change -envqR1 𝒟.fam * d y z + envqR1 𝒟.fam / 2 * d y z = _
      ring
    let W : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ :=
      principalWindowInvMat (C + u • (1 : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ))
        fun x => Finset.univ.filter fun y => d x y ≤ (𝒟.R : ℝ)
    have hresW : 𝒟.resWin m Pt u = 𝒟.extend m (𝒟.hole m Pt) W := by
      unfold resWin
      congr 1
      have h1 : (Matrix.of fun x y : 𝒟.SecExt m Pt => 𝒟.winCov m Pt x.1 y.1 + if x = y then u else 0) =
          C + u • (1 : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ) := by
        ext x y
        rw [Matrix.of_apply, hwin, 𝒟.envq_extend_in m C x y, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
        by_cases hxy : x = y <;> simp [hxy]
      exact congrArg (fun B => principalWindowInvMat B (holeExtWindow m 𝒟.L (𝒟.hole m Pt) (𝒟.R : ℝ))) h1
    have hc2 : 0 < 1 / (2 * envqK1 𝒟.fam) := by positivity
    obtain ⟨h1, h2⟩ := envq_abs_res d d_self d_symm d_tri d_nonneg C hCh hc2 hK2 (half_pos hR1) hCpos hmom2 hS2.le
      (hvol _ (half_pos hR2)) (Nat.cast_nonneg 𝒟.R) hu.le W rfl
    have h1u : 0 < 1 + u := by linarith
    constructor
    · rw [hresW]
      exact 𝒟.envq_extend_row m (by positivity) h1
    · have h3 : 𝒟.envqF m Pt u = 𝒟.extend m (𝒟.hole m Pt)
          ((C + u • (1 : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ)) * W - 1) := by
        unfold envqF
        rw [hresW, hwin, 𝒟.envq_extId_eq m, 𝒟.envq_extend_add_smul m, 𝒟.envq_extend_mul m, 𝒟.envq_extend_sub m]
      rw [h3]
      exact 𝒟.envq_extend_row m (by positivity) h2

/-! ### 3. The ranges -/

lemma envq_resWin_rng {Pt : Finset (Seed m 𝒟.L)} {u : ℝ} {x y : TorusSite (m * 𝒟.L)}
    (h : 𝒟.resWin m Pt u x y ≠ 0) : torusL1Dist (m * 𝒟.L) x y ≤ 𝒟.R := by
  by_contra hcon
  refine h ?_
  unfold resWin
  by_cases hx : x ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)
  swap
  · exact 𝒟.envq_extend_out m _ (.inl hx)
  by_cases hy : y ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)
  swap
  · exact 𝒟.envq_extend_out m _ (.inr hy)
  rw [𝒟.envq_extend_in m _ ⟨x, hx⟩ ⟨y, hy⟩]
  have h1 : (⟨x, hx⟩ : 𝒟.SecExt m Pt) ∉ holeExtWindow m 𝒟.L (𝒟.hole m Pt) (𝒟.R : ℝ) ⟨y, hy⟩ := by
    simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [torusL1Dist_symm]
  unfold principalWindowInvMat
  rw [dite_eq_right h1]

lemma envq_extId_ne {Pt : Finset (Seed m 𝒟.L)} {x y : TorusSite (m * 𝒟.L)} (h : x ≠ y) :
    𝒟.extId m Pt x y = 0 := Matrix.diagonal_apply_ne _ h

lemma envq_E_rng (hL : 6 ≤ 𝒟.L) {Pt : Finset (Seed m 𝒟.L)} {x y : TorusSite (m * 𝒟.L)}
    (h : 𝒟.envqE m Pt x y ≠ 0) : torusL1Dist (m * 𝒟.L) x y ≤ 3 * (kernelRange 𝒟.R : ℝ) + 4 * 𝒟.L := by
  by_cases hxy : x = y
  · rw [hxy, torusL1Dist_self]; positivity
  unfold envqE at h
  rw [Matrix.sub_apply, 𝒟.envq_extId_ne m hxy, sub_zero, Matrix.mul_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := 𝒟.envq_quad_rng m hL (left_ne_zero_of_mul hz)
  have h2 := 𝒟.winCov_supp m (right_ne_zero_of_mul hz)
  have h3 := torusL1Dist_tri (m * 𝒟.L) x z y
  linarith

lemma envq_F_rng {Pt : Finset (Seed m 𝒟.L)} {u : ℝ} {x y : TorusSite (m * 𝒟.L)}
    (h : 𝒟.envqF m Pt u x y ≠ 0) : torusL1Dist (m * 𝒟.L) x y ≤ (kernelRange 𝒟.R : ℝ) + 𝒟.R := by
  by_cases hxy : x = y
  · rw [hxy, torusL1Dist_self]; positivity
  unfold envqF at h
  rw [Matrix.sub_apply, 𝒟.envq_extId_ne m hxy, sub_zero, Matrix.mul_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h2 := 𝒟.envq_resWin_rng m (right_ne_zero_of_mul hz)
  have h1 : torusL1Dist (m * 𝒟.L) x z ≤ (kernelRange 𝒟.R : ℝ) := by
    by_cases hxz : x = z
    · rw [hxz, torusL1Dist_self]; positivity
    · have h4 := left_ne_zero_of_mul hz
      rw [Matrix.add_apply, Matrix.smul_apply, 𝒟.envq_extId_ne m hxz, smul_zero, add_zero] at h4
      exact 𝒟.winCov_supp m h4
  have h3 := torusL1Dist_tri (m * 𝒟.L) x z y
  linarith

end GasData

/-! ### 4. Two numbers -/

/-- A tail in the numerical range `R / 1000` is a tail in `R`. -/
lemma envq_tail_range {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ a / 1000) (R : ℕ) :
    Real.exp (-(a * (kernelRange R : ℝ))) ≤ Real.exp a * Real.exp (-(c * R)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (R : ℝ) ≤ 1000 * ((kernelRange R : ℝ) + 1) := by
    have : R ≤ 1000 * (R / 1000 + 1) := by omega
    exact_mod_cast this
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  have h3 := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
  linarith

/-- **Rows and ranges for every pattern**, with constants that depend on `L` and the operators only. -/
theorem envq_cov_bounds : ∃ (K c : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ),
    (∀ L fam, 1 ≤ K L fam) ∧ (∀ L fam, 6 ≤ L → 0 < c L fam) ∧
    ∀ {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ), 𝒟.envqOK (K 𝒟.L 𝒟.fam) (c 𝒟.L 𝒟.fam) →
      ∀ (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)),
        𝒟.envqMat m Pt (K 𝒟.L 𝒟.fam) (K 𝒟.L 𝒟.fam * Real.exp (-(c 𝒟.L 𝒟.fam * 𝒟.R))) := by
  let D : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L fam =>
    2 / envqC1 L * envqK1 fam * envqS1 fam * Real.exp (envqR1 fam / 2)
  let U : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L fam =>
    2 * (1 + 1 / (1 / (2 * envqK1 fam))) * envqS2 fam
  let k1 : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L fam =>
    D L fam * (2 * envqK1 fam / envqC1 L)
  let k2 : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L fam =>
    D L fam * (1 + envqK1 fam * envqK2 fam) + envqG fam * Real.exp (fam.m_op / L) * envqK2 fam
  let k3 : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L fam => envqK1 fam + envqG fam
  let k5 : ∀ L : ℕ, ScalarBlockOperatorFamily smoothL5Profile1D L → ℝ := fun L fam => U L fam * envqK2 fam
  refine ⟨fun L fam => max 1 (k1 L fam + k2 L fam + k3 L fam + U L fam + k5 L fam),
    fun L fam => min (envqR1 fam / 2000) (min (fam.m_op / (1000 * L)) (envqR2 fam / 2)),
    fun L fam => le_max_left _ _, fun L fam hL => ?_, ?_⟩
  · have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have := fam.hm_op
    exact lt_min (by linarith [envq_R1_pos fam hL]) (lt_min (by positivity) (half_pos (envq_R2_pos fam hL)))
  intro M σ 𝒟 hok m _ Pt
  obtain ⟨hL, hhist, hprec, hrng, hsmall⟩ := hok
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by omega : 0 < 𝒟.L)
  have hm := 𝒟.fam.hm_op
  have hc1 := envq_C1_pos hL
  have hK1 := envq_K1_pos 𝒟.fam
  have hR1 := envq_R1_pos 𝒟.fam hL
  have hS1 := envq_S1_pos 𝒟.fam hL
  have hK2 := envq_K2_pos 𝒟.fam hL
  have hR2 := envq_R2_pos 𝒟.fam hL
  have hS2 := envq_S2_pos 𝒟.fam hL
  have hG := envq_G_nonneg 𝒟.fam
  have hD0 : 0 < D 𝒟.L 𝒟.fam := by simp only [D]; positivity
  have hU0 : 0 < U 𝒟.L 𝒟.fam := by simp only [U]; positivity
  have h10 : 0 ≤ k1 𝒟.L 𝒟.fam := by simp only [k1]; positivity
  have h20 : 0 ≤ k2 𝒟.L 𝒟.fam := by simp only [k2]; positivity
  have h30 : 0 ≤ k3 𝒟.L 𝒟.fam := by simp only [k3]; positivity
  have h50 : 0 ≤ k5 𝒟.L 𝒟.fam := by simp only [k5]; positivity
  set K := max 1 (k1 𝒟.L 𝒟.fam + k2 𝒟.L 𝒟.fam + k3 𝒟.L 𝒟.fam + U 𝒟.L 𝒟.fam + k5 𝒟.L 𝒟.fam) with hK
  set c := min (envqR1 𝒟.fam / 2000) (min (𝒟.fam.m_op / (1000 * 𝒟.L)) (envqR2 𝒟.fam / 2)) with hc
  have hKs : k1 𝒟.L 𝒟.fam + k2 𝒟.L 𝒟.fam + k3 𝒟.L 𝒟.fam + U 𝒟.L 𝒟.fam + k5 𝒟.L 𝒟.fam ≤ K := le_max_right _ _
  set ε := Real.exp (-(c * 𝒟.R)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hc0 : 0 < c := lt_min (by linarith) (lt_min (by positivity) (half_pos hR2))
  have hRn : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have hrngR : 100000 * (𝒟.L : ℝ) ≤ 𝒟.R := by exact_mod_cast hrng
  have hrup : (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R / 1000 := by
    have : 𝒟.R / 1000 * 1000 ≤ 𝒟.R := Nat.div_mul_le_self _ _
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast this
  have hrlo : 𝒟.R / 1000 - 1 ≤ (kernelRange 𝒟.R : ℝ) := by
    have : 𝒟.R ≤ 1000 * (𝒟.R / 1000 + 1) := by omega
    have h1 : (𝒟.R : ℝ) ≤ 1000 * ((kernelRange 𝒟.R : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hL6 : (6 : ℝ) ≤ 𝒟.L := by exact_mod_cast hL
  have hr10 : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ) := by linarith
  have hδle : envqDelta (envqC1 𝒟.L) (envqK1 𝒟.fam) (holeCTRate 𝒟.fam) (envqS1 𝒟.fam) (kernelRange 𝒟.R) ≤
      D 𝒟.L 𝒟.fam * ε := by
    have h1 := envq_tail_range (a := envqR1 𝒟.fam / 2) (c := c) (by positivity)
      ((min_le_left _ _).trans (by linarith)) 𝒟.R
    unfold envqDelta
    change 2 / envqC1 𝒟.L * envqK1 𝒟.fam * (envqS1 𝒟.fam * Real.exp (-(envqR1 𝒟.fam / 2) * _)) ≤ _
    rw [neg_mul]
    calc _ ≤ 2 / envqC1 𝒟.L * envqK1 𝒟.fam * (envqS1 𝒟.fam * (Real.exp (envqR1 𝒟.fam / 2) * ε)) := by gcongr
      _ = _ := by simp only [D]; ring
  have hτle : cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L ≤ Real.exp (𝒟.fam.m_op / 𝒟.L) * ε := by
    have h1 := envq_tail_range (a := 𝒟.fam.m_op / 𝒟.L) (c := c) (by positivity)
      ((min_le_right _ _).trans ((min_le_left _ _).trans (le_of_eq (by field_simp)))) 𝒟.R
    refine le_trans (le_of_eq ?_) h1
    unfold cutTail; congr 2; ring
  have hτ1 : cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L ≤ 1 := by
    unfold cutTail
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hF2 : Real.exp (-(envqR2 𝒟.fam / 2) * 𝒟.R) ≤ ε := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c ≤ envqR2 𝒟.fam / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right h1 hRn
    linarith
  have hδ : envqDelta (envqC1 𝒟.L) (envqK1 𝒟.fam) (holeCTRate 𝒟.fam) (envqS1 𝒟.fam) (kernelRange 𝒟.R) ≤
      envqC1 𝒟.L / (2 * envqK1 𝒟.fam) := by
    refine hδle.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 : k1 𝒟.L 𝒟.fam * ε ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) hε0.le).trans hsmall
    have h2 : D 𝒟.L 𝒟.fam * ε * (2 * envqK1 𝒟.fam) = k1 𝒟.L 𝒟.fam * ε * envqC1 𝒟.L := by
      simp only [k1]; field_simp
    rw [h2]
    exact mul_le_of_le_one_left hc1.le h1
  obtain ⟨hE, hA, hu⟩ := 𝒟.envq_mat_rows m hL hhist hprec hr10 hδ Pt
  have cast_rng : ∀ {x y : TorusSite (m * 𝒟.L)}, torusL1Dist (m * 𝒟.L) x y ≤ 2 * 𝒟.R →
      torusSiteDist (m * 𝒟.L) x y ≤ 2 * 𝒟.R := fun h => by
    rw [torusL1Dist_eq_cast] at h; exact_mod_cast h
  exact
    { E_row := fun x => (hE x).trans (by
        calc _ ≤ D 𝒟.L 𝒟.fam * ε * (1 + envqK1 𝒟.fam * envqK2 𝒟.fam) +
              envqG 𝒟.fam * (Real.exp (𝒟.fam.m_op / 𝒟.L) * ε) * envqK2 𝒟.fam := by gcongr
          _ = k2 𝒟.L 𝒟.fam * ε := by simp only [k2]; ring
          _ ≤ K * ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le)
      E_rng := fun x y h => cast_rng ((𝒟.envq_E_rng m hL h).trans (by linarith))
      A_row := fun x => (hA x).trans (by
        have h1 : envqG 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L ≤ envqG 𝒟.fam :=
          mul_le_of_le_one_right hG hτ1
        have h2 : k3 𝒟.L 𝒟.fam = envqK1 𝒟.fam + envqG 𝒟.fam := rfl
        linarith)
      A_rng := fun x y h => cast_rng ((𝒟.envq_quad_rng m hL h).trans (by linarith))
      P_row := fun u hu0 x => ((hu u hu0).1 x).trans
        (mul_le_mul_of_nonneg_right (by change U 𝒟.L 𝒟.fam ≤ K; linarith) (by positivity))
      P_rng := fun u _ x y h => cast_rng ((𝒟.envq_resWin_rng m h).trans (by linarith))
      F_row := fun u hu0 x => ((hu u hu0).2 x).trans (by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc _ = k5 𝒟.L 𝒟.fam * Real.exp (-(envqR2 𝒟.fam / 2) * 𝒟.R) := by simp only [k5, U]; ring
          _ ≤ K * ε := mul_le_mul (by linarith) hF2 (Real.exp_pos _).le (by linarith))
      F_rng := fun u _ x y h => cast_rng ((𝒟.envq_F_rng m h).trans (by linarith)) }

end PCMMassGap
