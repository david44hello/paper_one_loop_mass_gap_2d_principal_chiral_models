-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PCMMassGap.Proofs.ExpChordAsymptotic
import PCMMassGap.Proofs.LieHaarDensity

/-!
# Haar volume of a small ball in a compact matrix Lie group (§5.1)

For every eligible model `M` there is `c > 0` such that the ball of chord radius `r` about the
identity has Haar measure at least `c * r ^ dim G` for all `0 < r ≤ 1`.

The proof uses the exponential chart. On a small coordinate ball the density of the Haar measure
is at least `c₀ / 2`, and the chord distance from `exp y` to the identity is at most `K ‖y‖`.
So the chord ball of radius `r` contains the image of the coordinate ball of radius `ρ r / K`,
whose Lebesgue measure is `(2 ρ r / K) ^ dim G`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory

/-! ### The Frobenius norm in coordinates -/

/-- The squared Frobenius norm is a sum of squares, so it is nonnegative. -/
private lemma smallBall_frobNormSq_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]

/-- In an orthonormal frame the squared Frobenius norm of `∑ y_a T_a` is `∑ y_a ^ 2`. -/
private lemma smallBall_frobNormSq_coord {N d : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) (y : Fin d → ℝ) :
    frobNormSq (∑ a : Fin d, (y a : ℂ) • T a) = ∑ a : Fin d, y a ^ 2 := by
  have hterm : ∀ a b : Fin d,
      ((((y a : ℂ) • T a)ᴴ * ((y b : ℂ) • T b)).trace).re = y a * (y b * frobInner (T a) (T b)) := by
    intro a b
    simp [frobInner, Matrix.conjTranspose_smul, Matrix.trace_smul]
    ring
  unfold frobNormSq
  conv_lhs => unfold frobInner
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp_rw [hterm, horth]
  simp [sq]

/-- The squared Frobenius norm of `∑ y_a T_a` is at most `d ‖y‖ ^ 2` in the maximum norm. -/
private lemma smallBall_frobNormSq_coord_le {N d : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) (y : Fin d → ℝ) :
    frobNormSq (∑ a : Fin d, (y a : ℂ) • T a) ≤ (d : ℝ) * ‖y‖ ^ 2 := by
  rw [smallBall_frobNormSq_coord T horth y]
  calc ∑ a : Fin d, y a ^ 2 ≤ ∑ _a : Fin d, ‖y‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm y a) 2
    _ = (d : ℝ) * ‖y‖ ^ 2 := by simp

/-! ### The chord distance in the chart -/

/-- For skew-Hermitian `X` the number `Re Tr (X ^ 4)` is the squared Frobenius norm of `X ^ 2`. -/
private lemma smallBall_trace_pow_four_nonneg {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) : 0 ≤ ((X ^ 4).trace).re := by
  have hsq : (X ^ 2)ᴴ = X ^ 2 := by rw [Matrix.conjTranspose_pow, hX, neg_sq]
  have heq : ((X ^ 4).trace).re = frobNormSq (X ^ 2) := by
    unfold frobNormSq frobInner
    rw [hsq, ← pow_add]
  rw [heq]
  exact smallBall_frobNormSq_nonneg _

/-- `‖exp X - 1‖ ^ 2 ≤ K ‖X‖ ^ 2` for skew-Hermitian `X` in the unit ball. -/
private lemma smallBall_exp_sub_one_le (N : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ X : Matrix (Fin N) (Fin N) ℂ, Xᴴ = -X → frobNormSq X ≤ 1 →
      frobNormSq (NormedSpace.exp X - 1) ≤ K * frobNormSq X := by
  rcases exp_chord_fourth_order_uniform_ball (N := N) 1 zero_le_one with ⟨C, hC, hball⟩
  refine ⟨1 + C, by linarith, fun X hX hXle => ?_⟩
  have hF := smallBall_frobNormSq_nonneg X
  have hzero : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobNormSq, frobInner]
  have hneg : frobNormSq (-X) = frobNormSq X := by simp [frobNormSq, frobInner]
  have had : matAd X 0 = 0 := by simp [matAd]
  have h := hball X 0 hX (by simp) (by simpa using hXle) (by rw [hzero]; norm_num)
  rw [NormedSpace.exp_zero, zero_sub, hneg, had, hzero, Real.sqrt_zero, add_zero, zero_add,
    Even.neg_pow (by decide : Even 4)] at h
  have hsix : Real.sqrt (frobNormSq X) ^ 6 = frobNormSq X ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hF]
  rw [hsix] at h
  have hcube : frobNormSq X ^ 3 ≤ frobNormSq X := by
    have hsq : frobNormSq X ^ 2 ≤ 1 := pow_le_one₀ hF hXle
    nlinarith
  have htrace := smallBall_trace_pow_four_nonneg X hX
  have hupper := (abs_le.mp h).2
  have hCcube := mul_le_mul_of_nonneg_left hcube hC
  linarith

/-! ### The volume bound -/

/-- **Haar volume of a small ball (§5.1).** For every eligible model there is a constant
`c_haar > 0` such that the chord ball of radius `r` about the identity has Haar measure at least
`c_haar * r ^ dim G`, for every `0 < r ≤ 1`. -/
theorem compact_lie_small_ball_vol_proof :
    ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
      ∃ c_haar > 0, ∀ r : ℝ, 0 < r → r ≤ 1 →
        c_haar * r ^ M.dim ≤ (M.haarProb {g : M.G | M.chordDist g 1 ≤ r}).toReal := by
  intro M hM
  obtain ⟨T, hskew, horth, hexp, hspan, hclosed, -, -⟩ := hM.has_orthonormal_lie_basis
  obtain ⟨r₀, hr₀, W₀, hW₀, -, ψ, expMap, c₀, hc₀, hψ_meas, -, -, -, -, hexp_spec, -, -,
    hleft, -, -, hmap⟩ := exists_local_exp_haar_chart M T hskew horth hexp hspan hclosed
  obtain ⟨CJ, hCJ, hjac⟩ := haar_jacobian_fourth_order_uniform_ball M hM T hskew horth hexp
    hspan hclosed 1 zero_le_one
  obtain ⟨K, hK, hchord⟩ := smallBall_exp_sub_one_le M.repDim
  set Xc : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => ∑ a : Fin M.dim, (y a : ℂ) • T a with hXc
  have hXc_mem : ∀ y, Xc y ∈ Submodule.span ℝ (Set.range T) := fun y =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (y a) (Submodule.subset_span ⟨a, rfl⟩)
  have hXc_skew : ∀ y, (Xc y)ᴴ = -Xc y := fun y => by
    simp [hXc, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hskew]
  have hd : (1 : ℝ) ≤ (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have hcG := M.cG_pos
  -- `D` controls the Jacobian and the size of the coordinate ball.
  set D : ℝ := (M.dim : ℝ) * (1 + M.cG + 2 * CJ) with hD
  have hD1 : 1 ≤ D := by nlinarith
  have hD0 : 0 < D := by linarith
  set ρ₁ : ℝ := min (r₀ / 2) (1 / D) with hρ₁
  have hρ₁_pos : 0 < ρ₁ := lt_min (by linarith) (by positivity)
  have hρ₁_lt : ρ₁ < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hρ₁_D : D * ρ₁ ≤ 1 := by
    have h : ρ₁ ≤ 1 / D := min_le_right _ _
    calc D * ρ₁ ≤ D * (1 / D) := mul_le_mul_of_nonneg_left h hD0.le
      _ = 1 := by field_simp
  have hρ₁_one : ρ₁ ≤ 1 := by nlinarith
  -- Size of the matrix on the coordinate ball.
  have hF_nonneg : ∀ y, 0 ≤ frobNormSq (Xc y) := fun y => smallBall_frobNormSq_nonneg _
  have hF_le : ∀ y, frobNormSq (Xc y) ≤ (M.dim : ℝ) * ‖y‖ ^ 2 :=
    fun y => smallBall_frobNormSq_coord_le T horth y
  have hF_small : ∀ y, ‖y‖ ≤ ρ₁ → (1 + M.cG + 2 * CJ) * frobNormSq (Xc y) ≤ 1 := by
    intro y hy
    have hy2 : ‖y‖ ^ 2 ≤ ρ₁ := by nlinarith [norm_nonneg y]
    have hcoef : 0 ≤ 1 + M.cG + 2 * CJ := by linarith
    calc (1 + M.cG + 2 * CJ) * frobNormSq (Xc y)
        ≤ (1 + M.cG + 2 * CJ) * ((M.dim : ℝ) * ρ₁) :=
          mul_le_mul_of_nonneg_left
            ((hF_le y).trans (mul_le_mul_of_nonneg_left hy2 (by linarith))) hcoef
      _ = D * ρ₁ := by rw [hD]; ring
      _ ≤ 1 := hρ₁_D
  have hF_one : ∀ y, ‖y‖ ≤ ρ₁ → frobNormSq (Xc y) ≤ 1 := by
    intro y hy
    have h1 := hF_small y hy
    have h2 := mul_nonneg (by linarith : 0 ≤ M.cG + 2 * CJ) (hF_nonneg y)
    linarith
  -- The Jacobian is at least one half there.
  have hdet : ∀ y, ‖y‖ ≤ ρ₁ → 1 / 2 ≤ (dexpBasisMat T (Xc y) 1).det := by
    intro y hy
    have h0 := hF_nonneg y
    have h1 := hF_one y hy
    have h2 := (abs_le.mp (hjac (Xc y) (hXc_mem y) (by simpa using h1))).1
    have h3 : frobNormSq (Xc y) ^ 2 ≤ frobNormSq (Xc y) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hCJ
    have h5 := hF_small y hy
    have h6 := mul_nonneg hcG.le h0
    linarith
  -- The chord distance is at most a multiple of the coordinate norm.
  set L : ℝ := K * (M.dim : ℝ) with hL
  have hL1 : 1 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have hdist : ∀ y, ‖y‖ ≤ ρ₁ → M.chordDist (expMap y) 1 ≤ L * ‖y‖ := by
    intro y hy
    unfold PCMGroupRep.chordDist
    rw [hexp_spec y, map_one]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc frobNormSq (NormedSpace.exp (Xc y) - 1)
        ≤ K * frobNormSq (Xc y) := hchord _ (hXc_skew y) (hF_one y hy)
      _ ≤ K * ((M.dim : ℝ) * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left (hF_le y) (by linarith)
      _ = L * ‖y‖ ^ 2 := by rw [hL]; ring
      _ ≤ L ^ 2 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (L * ‖y‖) ^ 2 := by ring
  refine ⟨c₀ / 2 * (2 * (ρ₁ / L)) ^ M.dim, by positivity, fun r hr hr1 => ?_⟩
  -- The coordinate ball of radius `s` is mapped into the chord ball of radius `r`.
  set s : ℝ := ρ₁ / L * r with hs
  have hs_pos : 0 < s := by positivity
  have hLs : L * s = ρ₁ * r := by rw [hs]; field_simp
  have hs_le : s ≤ ρ₁ := by
    have h1 : ρ₁ / L ≤ ρ₁ := div_le_self hρ₁_pos.le hL1
    have h2 : 0 ≤ ρ₁ / L := by positivity
    calc s ≤ ρ₁ / L * 1 := mul_le_mul_of_nonneg_left hr1 h2
      _ ≤ ρ₁ := by rw [mul_one]; exact h1
  have hsub : ψ ⁻¹' Metric.ball 0 s ∩ W₀ ⊆ {g : M.G | M.chordDist g 1 ≤ r} := by
    rintro g ⟨hg, hgW⟩
    have hgs : ‖ψ g‖ < s := by simpa using hg
    have h := hdist (ψ g) (hgs.le.trans hs_le)
    rw [hleft g hgW] at h
    calc M.chordDist g 1 ≤ L * ‖ψ g‖ := h
      _ ≤ L * s := mul_le_mul_of_nonneg_left hgs.le hL0.le
      _ = ρ₁ * r := hLs
      _ ≤ r := by nlinarith
  have hball_sub : Metric.ball (0 : Fin M.dim → ℝ) s ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (hs_le.trans hρ₁_lt.le)
  have hball_meas : MeasurableSet (Metric.ball (0 : Fin M.dim → ℝ) s) :=
    Metric.isOpen_ball.measurableSet
  have hvol : ENNReal.ofReal (c₀ / 2 * (2 * s) ^ M.dim) ≤
      M.haarProb {g : M.G | M.chordDist g 1 ≤ r} := by
    calc ENNReal.ofReal (c₀ / 2 * (2 * s) ^ M.dim)
        = ENNReal.ofReal (c₀ / 2) * volume (Metric.ball (0 : Fin M.dim → ℝ) s) := by
          rw [Real.volume_pi_ball _ hs_pos, Fintype.card_fin, ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ _y in Metric.ball (0 : Fin M.dim → ℝ) s, ENNReal.ofReal (c₀ / 2) ∂volume := by simp
      _ ≤ ∫⁻ y in Metric.ball (0 : Fin M.dim → ℝ) s,
            ENNReal.ofReal (c₀ * max 0 ((dexpBasisMat T (Xc y) 1).det)) ∂volume := by
          refine setLIntegral_mono' hball_meas fun y hy => ENNReal.ofReal_le_ofReal ?_
          have hys : ‖y‖ < s := by simpa using hy
          have h1 := (hdet y (hys.le.trans hs_le)).trans (le_max_right 0 _)
          have h2 := mul_le_mul_of_nonneg_left h1 hc₀.le
          linarith
      _ = Measure.map ψ (M.haarProb.restrict W₀) (Metric.ball 0 s) := by
          rw [hmap, withDensity_apply _ hball_meas, Measure.restrict_restrict hball_meas,
            Set.inter_eq_left.mpr hball_sub]
      _ = M.haarProb (ψ ⁻¹' Metric.ball 0 s ∩ W₀) := by
          rw [Measure.map_apply hψ_meas hball_meas, Measure.restrict_apply (hψ_meas hball_meas)]
      _ ≤ M.haarProb {g : M.G | M.chordDist g 1 ≤ r} := measure_mono hsub
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hvol
  calc c₀ / 2 * (2 * (ρ₁ / L)) ^ M.dim * r ^ M.dim = c₀ / 2 * (2 * s) ^ M.dim := by
        rw [mul_assoc, ← mul_pow, hs]; ring
    _ ≤ (M.haarProb {g : M.G | M.chordDist g 1 ≤ r}).toReal := hreal

end PCMMassGap
