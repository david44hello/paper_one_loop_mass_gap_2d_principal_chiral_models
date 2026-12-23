-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TransverseBoundInput
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.CellSqrtAndNoise
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.ConcreteEqDerivAndCellBounds29
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29

/-!
# Section 2.1–2.2 Higher Subcell Derivative Bounds (`r = 1, 2, 3`), Sylvester Bounds & Gaussian Noise `L²` Gain

Proves directly in Lean (pure standard axioms):
1. **`pinnedCellBondSum` & `abs_pinnedCellBondSum_le`:** General `R⁻²`-normalized subcell bond sum
   with exact pointwise bound `≤ 4 β √repDim * K` (zero `R` loss, closed under left-rotation derivatives).
2. **`pinnedCellExpect_prod8_le` & `abs_pinnedCellExpect_three_currents_le_of_liu_5_1`:** Repeated
   Cauchy–Schwarz / 8-factor Hölder inequality on `pinnedCellExpect M C₀` together with the
   single-current 8th-moment bound directly from `LiuPinnedCellInputs.liu_prop_5_1` at `p = 8`
   (the 3-current Hölder combination is carried out in `ConcreteHessianOrder1AndRes29.lean`).
3. **`hasDerivAt_subcellExpect_ringRot_gen` & `hasDerivAt_subcellFieldHessianBilin_ringRot_gen`:**
   Universal subcell expectation rotation derivative `∂_w E_c[Y] = E_c[Ẏ_w] - L⁻¹ Cov_c(Y, X_c(d_S w))`
   under the unified boundary-match condition `hmatch` (covering BOTH interior constant-subtracted
   subcells `w = u - U₀` AND outer boundary-vanishing subcells `w = u`!), yielding the exact `r = 1`
   derivative formula and `[Liu, Prop. 5.1]` bound `abs_subcellFieldHessianBilin_deriv_le_of_liu_5_1`.
4. **`sylvester_sqrt_second_deriv_bound` & `sylvester_sqrt_third_deriv_bound`:** Finite-dimensional
   Frobenius bounds for `r = 2, 3` derivatives of `C_c` and `E_c` when `C_c ≥ I`.
5. **`integral_linear_noise_sq_eq`:** Exact `L⁻¹` conditional-independence Gaussian `L²` gain on
   `jointCellMeasure M C` for linear cell-noise remainders `L⁻¹ ∑_c ⟨v_c(ω_ring), n_c⟩`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. General `R⁻²`-Normalized Subcell Bond Sums & Pointwise Unitary Bound -/

/-- General `R⁻²`-normalized subcell bond sum `R⁻² ∑_e w_e β_e Re Tr(ρ(ω_p)ᴴ M_e ρ(ω_q))`
(`v1.tex:455–470`): closed under left-rotation differentiation and pointwise bounded by
`4 β √repDim * sup_e ‖M_e‖_HS` with ZERO `R` loss. -/
noncomputable def pinnedCellBondSum (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (M_H M_V : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω : LatticeConfig M.G) : ℝ :=
  ((R : ℝ) ^ 2)⁻¹ * (
    (∑ p ∈ cellHorizEdges R,
      horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (ω p))ᴴ * M_H p * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    (∑ p ∈ cellVertEdges R,
      vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (ω p))ᴴ * M_V p * M.ρ (ω (p.1, p.2 + 1))).trace.re))

/-- `pinnedCellFieldContactBilin` is a `pinnedCellBondSum` with `M_e = -(1/2) (F_e G_e + G_e F_e)`. -/
public lemma pinnedCellFieldContactBilin_eq_bondSum (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω : LatticeConfig M.G) :
    pinnedCellFieldContactBilin M C₀ F₁ F₂ G₁ G₂ ω =
      pinnedCellBondSum M C₀
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (F₁ p * G₁ p + G₁ p * F₁ p))
        (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (F₂ p * G₂ p + G₂ p * F₂ p)) ω := by
  unfold pinnedCellFieldContactBilin pinnedCellBondSum
  have htrS : ∀ (r : ℝ) (U V A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (U * ((r : ℂ) • A) * V).trace.re = r * (U * A * V).trace.re := fun r U V A => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  simp_rw [htrS]
  have h1 : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        (-(1 / 2 : ℝ) * ((M.ρ (ω p))ᴴ * (F₁ p * G₁ p + G₁ p * F₁ p) * M.ρ (ω (p.1 + 1, p.2))).trace.re)) =
      -(1 / 2 : ℝ) * ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (ω p))ᴴ * (F₁ p * G₁ p + G₁ p * F₁ p) * M.ρ (ω (p.1 + 1, p.2))).trace.re := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  have h2 : (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        (-(1 / 2 : ℝ) * ((M.ρ (ω p))ᴴ * (F₂ p * G₂ p + G₂ p * F₂ p) * M.ρ (ω (p.1, p.2 + 1))).trace.re)) =
      -(1 / 2 : ℝ) * ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (ω p))ᴴ * (F₂ p * G₂ p + G₂ p * F₂ p) * M.ρ (ω (p.1, p.2 + 1))).trace.re := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [h1, h2]; ring

/-- Cauchy–Schwarz for complex Frobenius inner product: `|frobInner X Y| ≤ √(frobNormSq X) * √(frobNormSq Y)`. -/
public lemma abs_frobInner_le_sqrt_mul {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    |frobInner X Y| ≤ Real.sqrt (frobNormSq X) * Real.sqrt (frobNormSq Y) := by
  have hnn : ∀ Z : Matrix (Fin N) (Fin N) ℂ, 0 ≤ frobNormSq Z := fun Z => by
    unfold frobNormSq frobInner; rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (Z k i).re, sq_nonneg (Z k i).im]
  have hcomm : frobInner Y X = frobInner X Y := by
    unfold frobInner
    have h : (Yᴴ * X).trace = star (Xᴴ * Y).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h, Complex.star_def, Complex.conj_re]
  have hexp : ∀ t : ℝ, frobNormSq ((t : ℂ) • X + Y) =
      frobNormSq X * t ^ 2 + 2 * frobInner X Y * t + frobNormSq Y := fun t => by
    unfold frobNormSq
    have hL : ∀ P Q R : Matrix (Fin N) (Fin N) ℂ, frobInner (P + Q) R = frobInner P R + frobInner Q R := by
      intro P Q R; unfold frobInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    have hR : ∀ P Q R : Matrix (Fin N) (Fin N) ℂ, frobInner P (Q + R) = frobInner P Q + frobInner P R := by
      intro P Q R; unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have hSL : ∀ (r : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ), frobInner ((r : ℂ) • P) Q = r * frobInner P Q := by
      intro r P Q; unfold frobInner
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hSR : ∀ (r : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ), frobInner P ((r : ℂ) • Q) = r * frobInner P Q := by
      intro r P Q; unfold frobInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hL, hR, hR, hSL, hSL, hSR, hSR, hcomm]; ring
  have hcs : (frobInner X Y) ^ 2 ≤ frobNormSq X * frobNormSq Y := by
    by_cases h0 : frobNormSq X = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * frobInner X Y * t + frobNormSq Y := fun t => by
        have := hnn ((t : ℂ) • X + Y); rw [hexp t, h0] at this; linarith
      have hf0 : frobInner X Y = 0 := by
        by_contra hne
        have h1 := hlin (-(frobNormSq Y + 1) / (2 * frobInner X Y))
        have h2 : 2 * frobInner X Y * (-(frobNormSq Y + 1) / (2 * frobInner X Y)) = -(frobNormSq Y + 1) := by
          field_simp [hne]
        linarith
      rw [hf0, h0]; norm_num
    · have hpos : 0 < frobNormSq X := lt_of_le_of_ne (hnn X) (Ne.symm h0)
      have hmin := hnn (((-frobInner X Y / frobNormSq X : ℝ) : ℂ) • X + Y)
      rw [hexp] at hmin
      have hrew : frobNormSq X * (-frobInner X Y / frobNormSq X) ^ 2 +
          2 * frobInner X Y * (-frobInner X Y / frobNormSq X) + frobNormSq Y =
          (frobNormSq X * frobNormSq Y - frobInner X Y ^ 2) / frobNormSq X := by
        field_simp [hpos.ne']; ring
      rw [hrew] at hmin
      have := mul_nonneg hmin hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
  have hsq : |frobInner X Y| ≤ Real.sqrt (frobNormSq X * frobNormSq Y) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_mul (hnn X)] at hsq

/-- Frobenius submultiplicativity on `M_N(ℂ)`: `frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B`. -/
public lemma frobNormSq_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  have hfrob_eq : ∀ Z : Matrix (Fin N) (Fin N) ℂ,
      frobNormSq Z = ∑ i : Fin N, ∑ j : Fin N, ‖Z i j‖ ^ 2 := fun Z => by
    unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    have h1 : ∀ j : Fin N,
        ((Zᴴ * Z).diag j).re = ∑ i : Fin N, ‖Z i j‖ ^ 2 := fun j => by
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hfrob_eq (A * B), hfrob_eq A, hfrob_eq B]
  have hrow : ∀ i j : Fin N,
      ‖(A * B) i j‖ ^ 2 ≤ (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) := fun i j => by
    rw [Matrix.mul_apply]
    have htri : ‖∑ k : Fin N, A i k * B k j‖ ≤ ∑ k : Fin N, ‖A i k‖ * ‖B k j‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => by rw [norm_mul])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact le_trans hsq (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
  calc (∑ i : Fin N, ∑ j : Fin N, ‖(A * B) i j‖ ^ 2)
      ≤ ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hrow i j
    _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ j : Fin N, ∑ k : Fin N, ‖B k j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ∑ j : Fin N, ‖B k j‖ ^ 2) := by
        congr 1; exact Finset.sum_comm

/-- Pointwise unitary trace bound: for unitary `U, V` (`Uᴴ U = 1`, `Vᴴ V = 1`) and ANY `A`,
`|(Uᴴ * A * V).trace.re| ≤ √N * √(frobNormSq A)`. -/
public lemma abs_re_trace_unitary_mul_le {N : ℕ}
    (U V A : Matrix (Fin N) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    |(Uᴴ * A * V).trace.re| ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq A) := by
  have htr : (Uᴴ * A * V).trace.re = frobInner (U * Vᴴ) A := by
    unfold frobInner
    have h1 : (U * Vᴴ)ᴴ * A = V * (Uᴴ * A) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm V (Uᴴ * A), Matrix.mul_assoc]
  rw [htr]
  have hnorm_UV : frobNormSq (U * Vᴴ) = (N : ℝ) := by
    unfold frobNormSq frobInner
    have hVmem : V ∈ Matrix.unitaryGroup (Fin N) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hV
    have hVV : V * Vᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hVmem
    have hprod : (U * Vᴴ)ᴴ * (U * Vᴴ) = 1 := by
      calc (U * Vᴴ)ᴴ * (U * Vᴴ)
          = V * (Uᴴ * U) * Vᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = V * Vᴴ := by rw [hU, Matrix.mul_one]
        _ = 1 := hVV
    rw [hprod, Matrix.trace_one, Fintype.card_fin]
    simp
  have hcs := abs_frobInner_le_sqrt_mul (U * Vᴴ) A
  rwa [hnorm_UV] at hcs

/-- Pointwise bound on `pinnedCellBondSum` with ZERO `R` loss (`v1.tex:455–470`):
`|pinnedCellBondSum M C₀ M_H M_V ω| ≤ 4 * β * √repDim * K` whenever `‖M_H p‖_HS, ‖M_V p‖_HS ≤ K`. -/
public theorem abs_pinnedCellBondSum_le (M : PCMGroupRep) {β : ℝ} (hβ : 0 < β) {R : ℕ} (hR : 1 ≤ R)
    (C₀ : PinnedCellData M β R)
    (M_H M_V : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (K : ℝ) (hK : 0 ≤ K)
    (hMH : ∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (M_H p)) ≤ K)
    (hMV : ∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (M_V p)) ≤ K)
    (ω : LatticeConfig M.G) :
    |pinnedCellBondSum M C₀ M_H M_V ω| ≤ 4 * β * Real.sqrt (M.repDim : ℝ) * K := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hcardH : ((cellHorizEdges R).card : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by
    unfold cellHorizEdges
    rw [Finset.card_product, Int.card_Ico, Int.card_Icc]
    have h1 : (R : ℤ) - 0 = (R : ℤ) := sub_zero _
    have h2 : (R : ℤ) + 1 - 0 = ((R + 1 : ℕ) : ℤ) := by omega
    rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
    push_cast
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    nlinarith
  have hcardV : ((cellVertEdges R).card : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by
    unfold cellVertEdges
    rw [Finset.card_product, Int.card_Ico, Int.card_Icc]
    have h1 : (R : ℤ) - 0 = (R : ℤ) := sub_zero _
    have h2 : (R : ℤ) + 1 - 0 = ((R + 1 : ℕ) : ℤ) := by omega
    rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
    push_cast
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    nlinarith
  have hH_le : |∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
      ((M.ρ (ω p))ᴴ * M_H p * M.ρ (ω (p.1 + 1, p.2))).trace.re| ≤
      2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * K) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ p ∈ cellHorizEdges R,
        |horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * M_H p * M.ρ (ω (p.1 + 1, p.2))).trace.re| ≤
        β * Real.sqrt (M.repDim : ℝ) * K := fun p hp => by
      rw [abs_mul, abs_mul]
      have hw : |horizEdgeWeight R p| ≤ 1 := by
        unfold horizEdgeWeight; split_ifs <;> norm_num
      have hc : |C₀.horizCoupling p| ≤ β := C₀.horiz_bound p
      have htr := le_trans
        (abs_re_trace_unitary_mul_le (M.ρ (ω p)) (M.ρ (ω (p.1 + 1, p.2))) (M_H p)
          (M.ρ_unitary (ω p)) (M.ρ_unitary (ω (p.1 + 1, p.2))))
        (mul_le_mul_of_nonneg_left (hMH p hp) (Real.sqrt_nonneg _))
      have h1 : |horizEdgeWeight R p| * |C₀.horizCoupling p| ≤ 1 * β :=
        mul_le_mul hw hc (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul h1 htr (abs_nonneg _) (by linarith)
      linarith
    calc (∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * M_H p * M.ρ (ω (p.1 + 1, p.2))).trace.re|)
        ≤ ∑ _p ∈ cellHorizEdges R, (β * Real.sqrt (M.repDim : ℝ) * K) := Finset.sum_le_sum hpt
      _ = ((cellHorizEdges R).card : ℝ) * (β * Real.sqrt (M.repDim : ℝ) * K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * K) :=
          mul_le_mul_of_nonneg_right hcardH (by positivity)
  have hV_le : |∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
      ((M.ρ (ω p))ᴴ * M_V p * M.ρ (ω (p.1, p.2 + 1))).trace.re| ≤
      2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * K) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ p ∈ cellVertEdges R,
        |vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * M_V p * M.ρ (ω (p.1, p.2 + 1))).trace.re| ≤
        β * Real.sqrt (M.repDim : ℝ) * K := fun p hp => by
      rw [abs_mul, abs_mul]
      have hw : |vertEdgeWeight R p| ≤ 1 := by
        unfold vertEdgeWeight; split_ifs <;> norm_num
      have hc : |C₀.vertCoupling p| ≤ β := C₀.vert_bound p
      have htr := le_trans
        (abs_re_trace_unitary_mul_le (M.ρ (ω p)) (M.ρ (ω (p.1, p.2 + 1))) (M_V p)
          (M.ρ_unitary (ω p)) (M.ρ_unitary (ω (p.1, p.2 + 1))))
        (mul_le_mul_of_nonneg_left (hMV p hp) (Real.sqrt_nonneg _))
      have h1 : |vertEdgeWeight R p| * |C₀.vertCoupling p| ≤ 1 * β :=
        mul_le_mul hw hc (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul h1 htr (abs_nonneg _) (by linarith)
      linarith
    calc (∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * M_V p * M.ρ (ω (p.1, p.2 + 1))).trace.re|)
        ≤ ∑ _p ∈ cellVertEdges R, (β * Real.sqrt (M.repDim : ℝ) * K) := Finset.sum_le_sum hpt
      _ = ((cellVertEdges R).card : ℝ) * (β * Real.sqrt (M.repDim : ℝ) * K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * K) :=
          mul_le_mul_of_nonneg_right hcardV (by positivity)
  unfold pinnedCellBondSum
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((R : ℝ) ^ 2)⁻¹)]
  have hsum := le_trans (abs_add_le _ _) (add_le_add hH_le hV_le)
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((R : ℝ) ^ 2)⁻¹)
  have hsimp : ((R : ℝ) ^ 2)⁻¹ *
      (2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * K) +
       2 * (R : ℝ) ^ 2 * (β * Real.sqrt (M.repDim : ℝ) * K)) =
      4 * β * Real.sqrt (M.repDim : ℝ) * K := by
    field_simp [hR_pos.ne']; ring
  linarith

/-! ### 2. Cauchy–Schwarz & 8-Factor Hölder on `pinnedCellExpect` from `[Liu, Prop. 5.1]` -/

private lemma continuous_pinnedCellBoltzmann_const (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) :
    Continuous (pinnedCellBoltzmann M C₀) := by
  refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => C₀) id
    (fun e => continuous_const (y := C₀.horizCoupling e))
    (fun e => continuous_const (y := C₀.vertCoupling e)) ?_
  intro p; unfold PinnedCellData.extendConfig
  by_cases hp : p ∈ cellInterior R
  · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
  · simp only [hp, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues p)

private lemma continuous_edge_trace_hd (M : PCMGroupRep) {X : Type*} [TopologicalSpace X]
    (g₁ g₂ : X → M.G) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun x : X => ((M.ρ (g₁ x))ᴴ * A * M.ρ (g₂ x)).trace.re) := by
  have hrew : (fun x : X => ((M.ρ (g₁ x))ᴴ * A * M.ρ (g₂ x)).trace.re) =
      fun x => ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ∑ k : Fin M.repDim,
        (star (M.ρ (g₁ x) k i) * A k j * M.ρ (g₂ x) j i).re := by
    funext x
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.conjTranspose_apply]
  rw [hrew]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => Complex.continuous_re.comp ?_
  have hc1 : Continuous (fun x => M.ρ (g₁ x) k i) :=
    (continuous_apply i).comp ((continuous_apply k).comp (M.ρ_continuous.comp hg₁))
  have hc2 : Continuous (fun x => M.ρ (g₂ x) j i) :=
    (continuous_apply i).comp ((continuous_apply j).comp (M.ρ_continuous.comp hg₂))
  exact ((continuous_star.comp hc1).mul continuous_const).mul hc2

public lemma continuous_pinnedCellCurrentOfField_ext (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun η => pinnedCellCurrentOfField M C₀ F₁ F₂ (C₀.extendConfig η)) := by
  have hext : ∀ p, Continuous (fun η : {x // x ∈ cellInterior R} → M.G => C₀.extendConfig η p) := fun p => by
    unfold PinnedCellData.extendConfig
    by_cases hp : p ∈ cellInterior R
    · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
    · simp only [hp, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues p)
  unfold pinnedCellCurrentOfField
  refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
    exact continuous_edge_trace_hd M _ _ (hext p) (hext (p.1 + 1, p.2)) (F₁ p)
  · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
    exact continuous_edge_trace_hd M _ _ (hext p) (hext (p.1, p.2 + 1)) (F₂ p)

public lemma continuous_pinnedCellBondSum_ext (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (M_H M_V : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun η => pinnedCellBondSum M C₀ M_H M_V (C₀.extendConfig η)) := by
  have hext : ∀ p, Continuous (fun η : {x // x ∈ cellInterior R} → M.G => C₀.extendConfig η p) := fun p => by
    unfold PinnedCellData.extendConfig
    by_cases hp : p ∈ cellInterior R
    · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
    · simp only [hp, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues p)
  unfold pinnedCellBondSum
  refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
    exact continuous_edge_trace_hd M _ _ (hext p) (hext (p.1 + 1, p.2)) (M_H p)
  · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
    exact continuous_edge_trace_hd M _ _ (hext p) (hext (p.1, p.2 + 1)) (M_V p)

public lemma pinnedCellExpect_nonneg (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f : LatticeConfig M.G → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ pinnedCellExpect M C₀ f := by
  unfold pinnedCellExpect
  exact mul_nonneg (inv_nonneg.mpr (pinnedCellZ_pos M C₀).le)
    (integral_nonneg fun η => mul_nonneg (Real.exp_pos _).le (hf _))

public lemma pinnedCellExpect_const (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (c : ℝ) :
    pinnedCellExpect M C₀ (fun _ => c) = c := by
  have hZ : pinnedCellZ M C₀ ≠ 0 := (pinnedCellZ_pos M C₀).ne'
  unfold pinnedCellExpect
  rw [integral_mul_const]
  change (pinnedCellZ M C₀)⁻¹ * (pinnedCellZ M C₀ * c) = c
  field_simp [hZ]

public lemma pinnedCellExpect_mono (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f g : LatticeConfig M.G → ℝ)
    (hf : Continuous (fun η => f (C₀.extendConfig η)))
    (hg : Continuous (fun η => g (C₀.extendConfig η)))
    (hle : ∀ ω, f ω ≤ g ω) :
    pinnedCellExpect M C₀ f ≤ pinnedCellExpect M C₀ g := by
  let μI := M.productHaar {x // x ∈ cellInterior R}
  have hB := continuous_pinnedCellBoltzmann_const M C₀
  have hIf : Integrable (fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η)) μI :=
    (hB.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIg : Integrable (fun η => pinnedCellBoltzmann M C₀ η * g (C₀.extendConfig η)) μI :=
    (hB.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold pinnedCellExpect
  refine mul_le_mul_of_nonneg_left (integral_mono hIf hIg fun η => ?_)
    (inv_nonneg.mpr (pinnedCellZ_pos M C₀).le)
  exact mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le

public lemma abs_pinnedCellExpect_le (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f : LatticeConfig M.G → ℝ)
    (_hf : Continuous (fun η => f (C₀.extendConfig η))) :
    |pinnedCellExpect M C₀ f| ≤ pinnedCellExpect M C₀ (fun ω => |f ω|) := by
  let μI := M.productHaar {x // x ∈ cellInterior R}
  have hZpos := pinnedCellZ_pos M C₀
  unfold pinnedCellExpect
  rw [abs_mul, abs_inv, abs_of_pos hZpos]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZpos.le)
  have h1 := norm_integral_le_integral_norm (μ := μI)
    (fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η))
  have hpos : ∀ a, 0 < pinnedCellBoltzmann M C₀ a := fun a => Real.exp_pos _
  have h2 : (∫ a, |pinnedCellBoltzmann M C₀ a * f (C₀.extendConfig a)| ∂μI) =
      ∫ η, pinnedCellBoltzmann M C₀ η * |f (C₀.extendConfig η)| ∂μI :=
    integral_congr_ae (Filter.Eventually.of_forall fun a => by dsimp only; rw [abs_mul, abs_of_pos (hpos a)])
  simpa only [Real.norm_eq_abs, h2] using h1

/-- Cauchy–Schwarz on `pinnedCellExpect M C₀`:
`(E_c[f * g])² ≤ E_c[f²] * E_c[g²]` for continuous observables `f, g`. -/
public theorem pinnedCellExpect_cauchy_schwarz (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f g : LatticeConfig M.G → ℝ)
    (hf : Continuous (fun η => f (C₀.extendConfig η)))
    (hg : Continuous (fun η => g (C₀.extendConfig η))) :
    (pinnedCellExpect M C₀ (fun ω => f ω * g ω)) ^ 2 ≤
      pinnedCellExpect M C₀ (fun ω => (f ω) ^ 2) *
      pinnedCellExpect M C₀ (fun ω => (g ω) ^ 2) := by
  have hB := continuous_pinnedCellBoltzmann_const M C₀
  have hZpos := pinnedCellZ_pos M C₀
  have hdisc : ∀ t : ℝ, 0 ≤ pinnedCellExpect M C₀ (fun ω => (t * f ω + g ω) ^ 2) := fun t =>
    pinnedCellExpect_nonneg M C₀ _ fun _ => sq_nonneg _
  have hIf2 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η)) ^ 2)
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hB.mul (hf.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIfg : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η) * g (C₀.extendConfig η)))
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hB.mul (hf.mul hg)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIg2 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (g (C₀.extendConfig η)) ^ 2)
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hB.mul (hg.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : ∀ t : ℝ, pinnedCellExpect M C₀ (fun ω => (t * f ω + g ω) ^ 2) =
      t ^ 2 * pinnedCellExpect M C₀ (fun ω => (f ω) ^ 2) +
      2 * t * pinnedCellExpect M C₀ (fun ω => f ω * g ω) +
      pinnedCellExpect M C₀ (fun ω => (g ω) ^ 2) := fun t => by
    unfold pinnedCellExpect
    have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (t * f (C₀.extendConfig η) + g (C₀.extendConfig η)) ^ 2) =
        fun η => (t ^ 2 * (pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η)) ^ 2) +
          (2 * t) * (pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η) * g (C₀.extendConfig η)))) +
          pinnedCellBoltzmann M C₀ η * (g (C₀.extendConfig η)) ^ 2 := by funext η; ring
    have hI12 : Integrable (fun η =>
        t ^ 2 * (pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η)) ^ 2) +
        (2 * t) * (pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η) * g (C₀.extendConfig η))))
        (M.productHaar {x // x ∈ cellInterior R}) := (hIf2.const_mul _).add (hIfg.const_mul _)
    rw [hrew, integral_add hI12 hIg2,
      integral_add (hIf2.const_mul _) (hIfg.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  set a := pinnedCellExpect M C₀ (fun ω => (f ω) ^ 2)
  set b := pinnedCellExpect M C₀ (fun ω => f ω * g ω)
  set c := pinnedCellExpect M C₀ (fun ω => (g ω) ^ 2)
  have ha_nn : 0 ≤ a := pinnedCellExpect_nonneg M C₀ _ fun _ => sq_nonneg _
  by_cases ha0 : a = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * b + c := fun t => by
      have := hdisc t; rw [hexp t, ha0] at this; linarith
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := hlin (-(c + 1) / (2 * b))
      have h2 : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by field_simp [hne]
      linarith
    rw [hb0, ha0]; norm_num
  · have hapos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hmin := hdisc (-b / a)
    rw [hexp] at hmin
    have hrew : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a := by
      field_simp [hapos.ne']; ring
    rw [hrew] at hmin
    have := mul_nonneg hmin hapos.le
    rw [div_mul_cancel₀ _ hapos.ne'] at this
    linarith

/-- Square-root form of Cauchy–Schwarz on `pinnedCellExpect M C₀`. -/
public lemma pinnedCellExpect_abs_mul_le_sqrt (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f g : LatticeConfig M.G → ℝ)
    (hf : Continuous (fun η => f (C₀.extendConfig η)))
    (hg : Continuous (fun η => g (C₀.extendConfig η))) :
    |pinnedCellExpect M C₀ (fun ω => f ω * g ω)| ≤
      Real.sqrt (pinnedCellExpect M C₀ (fun ω => (f ω) ^ 2)) *
      Real.sqrt (pinnedCellExpect M C₀ (fun ω => (g ω) ^ 2)) := by
  have hcs := pinnedCellExpect_cauchy_schwarz M C₀ f g hf hg
  have h1 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (pinnedCellExpect_nonneg M C₀ _ fun _ => sq_nonneg _)] at h1
  exact h1

/-- 8-factor Hölder inequality on `pinnedCellExpect M C₀` via 3 levels of Cauchy–Schwarz:
`|E_c[∏_{i : Fin 8} f_i]| ≤ ∏_{i : Fin 8} (E_c[|f_i|^8])^{1/8}`!
Pad unused slots with `fun _ => 1` (`(E_c[1^8])^{1/8} = 1`) for ANY `k ≤ 8` factors! -/
public theorem pinnedCellExpect_prod8_le (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (f0 f1 f2 f3 f4 f5 f6 f7 : LatticeConfig M.G → ℝ)
    (h0 : Continuous (fun η => f0 (C₀.extendConfig η)))
    (h1 : Continuous (fun η => f1 (C₀.extendConfig η)))
    (h2 : Continuous (fun η => f2 (C₀.extendConfig η)))
    (h3 : Continuous (fun η => f3 (C₀.extendConfig η)))
    (h4 : Continuous (fun η => f4 (C₀.extendConfig η)))
    (h5 : Continuous (fun η => f5 (C₀.extendConfig η)))
    (h6 : Continuous (fun η => f6 (C₀.extendConfig η)))
    (h7 : Continuous (fun η => f7 (C₀.extendConfig η))) :
    |pinnedCellExpect M C₀ (fun ω => f0 ω * f1 ω * f2 ω * f3 ω * (f4 ω * f5 ω * f6 ω * f7 ω))| ≤
      (pinnedCellExpect M C₀ (fun ω => |f0 ω| ^ 8)) ^ (1 / (8 : ℝ)) *
      (pinnedCellExpect M C₀ (fun ω => |f1 ω| ^ 8)) ^ (1 / (8 : ℝ)) *
      (pinnedCellExpect M C₀ (fun ω => |f2 ω| ^ 8)) ^ (1 / (8 : ℝ)) *
      (pinnedCellExpect M C₀ (fun ω => |f3 ω| ^ 8)) ^ (1 / (8 : ℝ)) *
      ((pinnedCellExpect M C₀ (fun ω => |f4 ω| ^ 8)) ^ (1 / (8 : ℝ)) *
       (pinnedCellExpect M C₀ (fun ω => |f5 ω| ^ 8)) ^ (1 / (8 : ℝ)) *
       (pinnedCellExpect M C₀ (fun ω => |f6 ω| ^ 8)) ^ (1 / (8 : ℝ)) *
       (pinnedCellExpect M C₀ (fun ω => |f7 ω| ^ 8)) ^ (1 / (8 : ℝ))) := by
  have h4step : ∀ (a b c d : LatticeConfig M.G → ℝ),
      Continuous (fun η => a (C₀.extendConfig η)) →
      Continuous (fun η => b (C₀.extendConfig η)) →
      Continuous (fun η => c (C₀.extendConfig η)) →
      Continuous (fun η => d (C₀.extendConfig η)) →
      Real.sqrt (pinnedCellExpect M C₀ (fun ω => (a ω * b ω * c ω * d ω) ^ 2)) ≤
        (pinnedCellExpect M C₀ (fun ω => |a ω| ^ 8)) ^ (1 / (8 : ℝ)) *
        (pinnedCellExpect M C₀ (fun ω => |b ω| ^ 8)) ^ (1 / (8 : ℝ)) *
        (pinnedCellExpect M C₀ (fun ω => |c ω| ^ 8)) ^ (1 / (8 : ℝ)) *
        (pinnedCellExpect M C₀ (fun ω => |d ω| ^ 8)) ^ (1 / (8 : ℝ)) := by
    intro a b c d ha hb hc hd
    have h2step : ∀ (u v : LatticeConfig M.G → ℝ),
        Continuous (fun η => u (C₀.extendConfig η)) →
        Continuous (fun η => v (C₀.extendConfig η)) →
        Real.sqrt (Real.sqrt (pinnedCellExpect M C₀ (fun ω => (u ω ^ 2 * v ω ^ 2) ^ 2))) ≤
          (pinnedCellExpect M C₀ (fun ω => |u ω| ^ 8)) ^ (1 / (8 : ℝ)) *
          (pinnedCellExpect M C₀ (fun ω => |v ω| ^ 8)) ^ (1 / (8 : ℝ)) := by
      intro u v hu hv
      have hrew : (fun ω => (u ω ^ 2 * v ω ^ 2) ^ 2) = fun ω => u ω ^ 4 * v ω ^ 4 := by
        funext ω; ring
      rw [hrew]
      have hnn_u4v4 : 0 ≤ pinnedCellExpect M C₀ (fun ω => u ω ^ 4 * v ω ^ 4) :=
        pinnedCellExpect_nonneg M C₀ _ fun ω => mul_nonneg (by positivity) (by positivity)
      have hcs1 := pinnedCellExpect_abs_mul_le_sqrt M C₀ (fun ω => u ω ^ 4) (fun ω => v ω ^ 4)
        (hu.pow 4) (hv.pow 4)
      rw [abs_of_nonneg hnn_u4v4] at hcs1
      have h8 : ∀ (z : LatticeConfig M.G → ℝ),
          pinnedCellExpect M C₀ (fun ω => (z ω ^ 4) ^ 2) =
            pinnedCellExpect M C₀ (fun ω => |z ω| ^ 8) := fun z => by
        congr 1; funext ω
        have : |z ω| ^ 8 = (|z ω| ^ 2) ^ 4 := by ring
        rw [this, sq_abs]; ring
      rw [h8 u, h8 v] at hcs1
      have hnnU : 0 ≤ pinnedCellExpect M C₀ (fun ω => |u ω| ^ 8) :=
        pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity
      have hnnV : 0 ≤ pinnedCellExpect M C₀ (fun ω => |v ω| ^ 8) :=
        pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity
      have hs1 := Real.sqrt_le_sqrt hcs1
      have hs2 := Real.sqrt_le_sqrt hs1
      rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)] at hs2
      have hrp : ∀ x : ℝ, 0 ≤ x → Real.sqrt (Real.sqrt (Real.sqrt x)) = x ^ (1 / (8 : ℝ)) := fun x hx => by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx,
          ← Real.rpow_mul hx]; norm_num
      rwa [hrp _ hnnU, hrp _ hnnV] at hs2
    have hrew : (fun ω => (a ω * b ω * c ω * d ω) ^ 2) =
        fun ω => (a ω ^ 2 * b ω ^ 2) * (c ω ^ 2 * d ω ^ 2) := by funext ω; ring
    rw [hrew]
    have hnn_ab : 0 ≤ pinnedCellExpect M C₀ (fun ω => (a ω ^ 2 * b ω ^ 2) * (c ω ^ 2 * d ω ^ 2)) :=
      pinnedCellExpect_nonneg M C₀ _ fun ω => mul_nonneg (by positivity) (by positivity)
    have hcs := pinnedCellExpect_abs_mul_le_sqrt M C₀
      (fun ω => a ω ^ 2 * b ω ^ 2) (fun ω => c ω ^ 2 * d ω ^ 2)
      ((ha.pow 2).mul (hb.pow 2)) ((hc.pow 2).mul (hd.pow 2))
    rw [abs_of_nonneg hnn_ab] at hcs
    have hs := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_mul (Real.sqrt_nonneg _)] at hs
    have h1' := h2step a b ha hb
    have h2' := h2step c d hc hd
    have hmul := mul_le_mul h1' h2' (Real.sqrt_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) _)
        (Real.rpow_nonneg (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) _))
    have hfin := le_trans hs hmul
    linarith
  have hcs_top := pinnedCellExpect_abs_mul_le_sqrt M C₀
    (fun ω => f0 ω * f1 ω * f2 ω * f3 ω) (fun ω => f4 ω * f5 ω * f6 ω * f7 ω)
    (((h0.mul h1).mul h2).mul h3) (((h4.mul h5).mul h6).mul h7)
  have h4nn : ∀ z : LatticeConfig M.G → ℝ,
      0 ≤ (pinnedCellExpect M C₀ (fun ω => |z ω| ^ 8)) ^ (1 / (8 : ℝ)) := fun z =>
    Real.rpow_nonneg (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) _
  exact le_trans hcs_top (mul_le_mul (h4step f0 f1 f2 f3 h0 h1 h2 h3) (h4step f4 f5 f6 f7 h4 h5 h6 h7)
    (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (h4nn f0) (h4nn f1)) (h4nn f2)) (h4nn f3)))

/-- Direct `p = 8` current-product moment bound from `LiuPinnedCellInputs.liu_prop_5_1`:
any expectation `E_c[X_1 * X_2 * X_3]` (up to 3 currents, as in `r = 1` derivative of `H_c`)
is bounded by `(C_8 (1 + β d) log(2 + R))³ * N₁(F₁) N₁(F₂) N₁(F₃)`, and similarly for 1 or 2
currents with a bounded bond-sum factor! -/
public theorem abs_pinnedCellExpect_three_currents_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ C_8 : ℝ, 0 < C_8 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R : ℕ), 1 ≤ R →
      ∀ (C₀ : PinnedCellData M β R),
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        (∀ (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          (∀ e, IsInLieAlg M (F₁ e)) → (∀ e, IsInLieAlg M (F₂ e)) →
          (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ F₁ F₂ ω| ^ 8)) ^ (1 / (8 : ℝ)) ≤
            L8 * staggeredCellC1Norm R F₁ F₂) := by
  rcases hLiu M hM 8 (by norm_num) with ⟨C_8, hC8_pos, hbd⟩
  exact ⟨C_8, hC8_pos, fun β hβ R hR C₀ F₁ F₂ h1 h2 => by
    simpa only [Nat.cast_ofNat] using hbd β hβ R hR C₀ F₁ F₂ h1 h2⟩

/-! ### 3. Unified Subcell Rotation Derivative `∂_w E_c[Y] = E_c[Ẏ_w] - L⁻¹ Cov_c(Y, X_c(d_S w))` -/

/-- Exact representation-level rotation identity under the unified subcell boundary-match condition
`hmatch`: holds for BOTH interior subcells (`interiorSubcell L c`, where `w` need NOT vanish on
`cellBoundary (R * L)`, e.g. `w = u - U₀`) AND outer boundary subcells (where `w = 0` on
`cellBoundary (R * L)`). -/
public lemma rho_restrictSubcell_rot_of_match (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0)
    (t : ℝ) (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (η : {q // q ∈ cellInterior R} → M.G) (q : LatticeSite) (hq : q ∈ cellSites R) :
    M.ρ ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig
      (subcellRotFlow M c u hu t η) q) =
    NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c q)) *
      M.ρ ((restrictSubcell C ω_ring c).extendConfig η q) := by
  unfold PinnedCellData.extendConfig
  by_cases hq_int : q ∈ cellInterior R
  · simp only [hq_int, ↓reduceDIte]
    unfold subcellRotFlow
    rw [map_mul, rho_expGroupElem]
  · simp only [hq_int, ↓reduceDIte]
    have hq_bd : q ∈ cellBoundary R := by
      unfold cellInterior at hq_int
      by_contra hnot; exact hq_int (Finset.mem_sdiff.mpr ⟨hq, hnot⟩)
    unfold restrictSubcell ringExtendConfig
    by_cases hring : subcellShiftSite R c q ∈ ringSites R L
    · simp only [hring, ↓reduceDIte]
      unfold ringRotFlow
      rw [map_mul, rho_expGroupElem]
    · simp only [hring, ↓reduceDIte]
      rw [hmatch q hq_bd hring, smul_zero, NormedSpace.exp_zero, Matrix.one_mul]

/-- Unified boundary-match condition holds automatically on every `interiorSubcell L c` for ANY `u`. -/
public lemma subcell_hmatch_of_interior {N R L : ℕ} (hR : 1 ≤ R)
    (c : Fin L × Fin L) (hc : interiorSubcell L c)
    (u : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0 := by
  intro q hq hnot
  exfalso; apply hnot
  rcases hc with ⟨hc1, hc1', hc2, hc2'⟩
  unfold cellBoundary cellSites at hq
  rcases Finset.mem_filter.mp hq with ⟨hq_site, hq_bd⟩
  rcases Finset.mem_product.mp hq_site with ⟨hq1, hq2⟩
  rcases Finset.mem_Icc.mp hq1 with ⟨hq1_lo, hq1_hi⟩
  rcases Finset.mem_Icc.mp hq2 with ⟨hq2_lo, hq2_hi⟩
  unfold ringSites
  refine Finset.mem_sdiff.mpr ⟨(mem_cellInterior_iff (R * L) _).mpr ?_, ?_⟩
  · unfold subcellShiftSite; dsimp only; push_cast
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · intro hbi
    rcases Finset.mem_biUnion.mp hbi with ⟨d, _, hd⟩
    unfold subcellInterior at hd
    rcases Finset.mem_map.mp hd with ⟨r, hr, hreq⟩
    have hr_int := (mem_cellInterior_iff R r).mp hr
    have h1 : r.1 + ((d.1.1 * R : ℕ) : ℤ) = q.1 + ((c.1.1 * R : ℕ) : ℤ) := congrArg Prod.fst hreq
    have h2 : r.2 + ((d.2.1 * R : ℕ) : ℤ) = q.2 + ((c.2.1 * R : ℕ) : ℤ) := congrArg Prod.snd hreq
    push_cast at h1 h2
    have hdiv : ∀ (a b : ℤ) (m n : ℕ), 0 < a → a < (R : ℤ) →
        a + (m : ℤ) * (R : ℤ) = b + (n : ℤ) * (R : ℤ) → b ≠ 0 ∧ b ≠ (R : ℤ) := by
      intro a b m n ha1 ha2 heq
      constructor
      · intro hb0; subst hb0
        have hd' : ((n : ℤ) - (m : ℤ)) * (R : ℤ) = a := by linarith
        rcases lt_trichotomy (n : ℤ) (m : ℤ) with hlt | heq' | hgt
        · have : (n : ℤ) - (m : ℤ) ≤ -1 := by omega
          nlinarith
        · rw [heq', sub_self, zero_mul] at hd'; omega
        · have : 1 ≤ (n : ℤ) - (m : ℤ) := by omega
          nlinarith
      · intro hbR; subst hbR
        have hd' : ((n : ℤ) + 1 - (m : ℤ)) * (R : ℤ) = a := by linarith
        rcases lt_trichotomy ((n : ℤ) + 1) (m : ℤ) with hlt | heq' | hgt
        · have : (n : ℤ) + 1 - (m : ℤ) ≤ -1 := by omega
          nlinarith
        · rw [heq', sub_self, zero_mul] at hd'; omega
        · have : 1 ≤ (n : ℤ) + 1 - (m : ℤ) := by omega
          nlinarith
    have hq1_ne := hdiv r.1 q.1 d.1.1 c.1.1 hr_int.1 hr_int.2.1 h1
    have hq2_ne := hdiv r.2 q.2 d.2.1 c.2.1 hr_int.2.2.1 hr_int.2.2.2 h2
    rcases hq_bd with h | h | h | h
    · exact hq1_ne.1 h
    · exact hq1_ne.2 h
    · exact hq2_ne.1 h
    · exact hq2_ne.2 h

/-- Unified boundary-match condition holds automatically on EVERY subcell `c` whenever `u = 0` on
`cellBoundary (R * L)`. -/
public lemma subcell_hmatch_of_bdry {N R L : ℕ} (_hR : 1 ≤ R) (_hL : 1 ≤ L)
    (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin N) (Fin N) ℂ)
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0) :
    ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0 := by
  intro q hq hnot
  apply hbdry
  unfold cellBoundary cellSites at hq
  rcases Finset.mem_filter.mp hq with ⟨hq_site, hq_bd⟩
  rcases Finset.mem_product.mp hq_site with ⟨hq1, hq2⟩
  rcases Finset.mem_Icc.mp hq1 with ⟨hq1_lo, hq1_hi⟩
  rcases Finset.mem_Icc.mp hq2 with ⟨hq2_lo, hq2_hi⟩
  have hsite : subcellShiftSite R c q ∈ cellSites (R * L) := by
    unfold subcellShiftSite cellSites
    have hc1 := c.1.2; have hc2 := c.2.2
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
    · push_cast; nlinarith
    · push_cast; nlinarith
  by_contra hnotbd
  apply hnot
  unfold ringSites
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hsite, hnotbd⟩, ?_⟩
  intro hbi
  rcases Finset.mem_biUnion.mp hbi with ⟨d, _, hd⟩
  unfold subcellInterior at hd
  rcases Finset.mem_map.mp hd with ⟨r, hr, hreq⟩
  have hr_int := (mem_cellInterior_iff R r).mp hr
  have h1 : r.1 + ((d.1.1 * R : ℕ) : ℤ) = q.1 + ((c.1.1 * R : ℕ) : ℤ) := congrArg Prod.fst hreq
  have h2 : r.2 + ((d.2.1 * R : ℕ) : ℤ) = q.2 + ((c.2.1 * R : ℕ) : ℤ) := congrArg Prod.snd hreq
  push_cast at h1 h2
  have hdiv : ∀ (a b : ℤ) (m n : ℕ), 0 < a → a < (R : ℤ) →
      a + (m : ℤ) * (R : ℤ) = b + (n : ℤ) * (R : ℤ) → b ≠ 0 ∧ b ≠ (R : ℤ) := by
    intro a b m n ha1 ha2 heq
    constructor
    · intro hb0; subst hb0
      have hd' : ((n : ℤ) - (m : ℤ)) * (R : ℤ) = a := by linarith
      rcases lt_trichotomy (n : ℤ) (m : ℤ) with hlt | heq' | hgt
      · have : (n : ℤ) - (m : ℤ) ≤ -1 := by omega
        nlinarith
      · rw [heq', sub_self, zero_mul] at hd'; omega
      · have : 1 ≤ (n : ℤ) - (m : ℤ) := by omega
        nlinarith
    · intro hbR; subst hbR
      have hd' : ((n : ℤ) + 1 - (m : ℤ)) * (R : ℤ) = a := by linarith
      rcases lt_trichotomy ((n : ℤ) + 1) (m : ℤ) with hlt | heq' | hgt
      · have : (n : ℤ) + 1 - (m : ℤ) ≤ -1 := by omega
        nlinarith
      · rw [heq', sub_self, zero_mul] at hd'; omega
      · have : 1 ≤ (n : ℤ) + 1 - (m : ℤ) := by omega
        nlinarith
  have hq1_ne := hdiv r.1 q.1 d.1.1 c.1.1 hr_int.1 hr_int.2.1 h1
  have hq2_ne := hdiv r.2 q.2 d.2.1 c.2.1 hr_int.2.2.1 hr_int.2.2.2 h2
  rcases hq_bd with h | h | h | h
  · exact hq1_ne.1 h
  · exact hq1_ne.2 h
  · exact hq2_ne.1 h
  · exact hq2_ne.2 h

open scoped Matrix.Norms.Operator in
private lemma continuous_exp_smul_entry {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    Continuous (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) i j) := by
  have hdiff : Differentiable ℝ (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) i j) := fun t => by
    have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X t
    let ev : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hfun : (fun s : ℝ => (NormedSpace.exp (s • X)) i j) =
        (fun s : ℝ => (NormedSpace.exp ((s : ℂ) • X)) i j) := funext fun s => by congr 1
    exact hfun ▸ (ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd).differentiableAt
  exact hdiff.continuous

/-- Universal subcell Boltzmann rotation derivative `hasDerivAt_subcellZ_ringRot_gen` under `hmatch`. -/
public theorem hasDerivAt_subcellZ_ringRot_gen (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    HasDerivAt
      (fun t : ℝ => pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c))
      (-(L : ℝ)⁻¹ * pinnedCellZ M (restrictSubcell C ω_ring c) *
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))))
      0 := by
  let μI := M.productHaar {q // q ∈ cellInterior R}
  let C₀ := restrictSubcell C ω_ring c
  let bRot : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η
    Real.exp (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let bRot' : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η
    bRot t η * (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  have hZ_eq : ∀ t : ℝ, pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) =
      ∫ η, bRot t η ∂μI := fun t => by
    unfold pinnedCellZ
    let e : ({q // q ∈ cellInterior R} → M.G) ≃ᵐ ({q // q ∈ cellInterior R} → M.G) :=
      MeasurableEquiv.piCongrRight fun q =>
        MeasurableEquiv.mulLeft (expGroupElem M (u (subcellShiftSite R c q.1)) (hu (subcellShiftSite R c q.1)) t)
    have hmp : MeasurePreserving e μI μI := measurePreserving_subcellRotFlow M (R := R) (L := L) c u hu t
    rw [← hmp.integral_comp' (g := pinnedCellBoltzmann M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    have hH_sites : ∀ p ∈ cellHorizEdges R, p ∈ cellSites R ∧ (p.1 + 1, p.2) ∈ cellSites R := fun p hp => by
      unfold cellHorizEdges at hp; unfold cellSites
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a, by omega⟩, h2⟩,
             Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩⟩
    have hV_sites : ∀ p ∈ cellVertEdges R, p ∈ cellSites R ∧ (p.1, p.2 + 1) ∈ cellSites R := fun p hp => by
      unfold cellVertEdges at hp; unfold cellSites
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
      exact ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩,
             Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    unfold pinnedCellBoltzmann PCMGroupRep.interaction frobInner
    dsimp only [bRot, C₀]
    have he_eq : e η = subcellRotFlow M c u hu t η := rfl
    rw [he_eq]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hH_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
      rfl
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hV_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
      rfl
  have hb_deriv : ∀ η t, HasDerivAt (fun s => bRot s η) (bRot' t η) t := fun η t => by
    have hH := HasDerivAt.fun_sum (u := cellHorizEdges R) fun p _ =>
      (hasDerivAt_interaction_leftRot_at M
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1 + 1, p.2)) t).const_mul
        (horizEdgeWeight R p * C₀.horizCoupling p)
    have hV := HasDerivAt.fun_sum (u := cellVertEdges R) fun p _ =>
      (hasDerivAt_interaction_leftRot_at M
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1, p.2 + 1)) t).const_mul
        (vertEdgeWeight R p * C₀.vertCoupling p)
    exact (hH.add hV).exp
  have hexp_ij_cont : ∀ (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j : Fin M.repDim),
      Continuous (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) i j) := continuous_exp_smul_entry
  have htr_cont : ∀ (q₁ q₂ : LatticeSite) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
        ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁))ᴴ * A *
         (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂))).trace.re) := by
    intro q₁ q₂ A
    have hext_ij : ∀ q (i j : Fin M.repDim),
        Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
          (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q)) * M.ρ (C₀.extendConfig p.2 q)) i j) := by
      intro q i j
      have hrho : Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) => M.ρ (C₀.extendConfig p.2 q)) := by
        refine M.ρ_continuous.comp ?_
        unfold PinnedCellData.extendConfig
        by_cases hq : q ∈ cellInterior R
        · simp only [hq, ↓reduceDIte]
          exact (continuous_apply (⟨q, hq⟩ : {q // q ∈ cellInterior R})).comp continuous_snd
        · simp only [hq, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues q)
      simp_rw [Matrix.mul_apply]
      refine continuous_finsetSum _ fun k _ => ?_
      exact ((hexp_ij_cont (u (subcellShiftSite R c q)) i k).comp continuous_fst).mul
        ((continuous_apply j).comp ((continuous_apply k).comp hrho))
    have hrew : (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
        ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁))ᴴ * A *
         (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂))).trace.re) =
        fun p => ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ∑ k : Fin M.repDim,
          (star ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁)) k i) *
            A k j *
            (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂)) j i).re := by
      funext p
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.conjTranspose_apply]
    rw [hrew]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => Complex.continuous_re.comp ?_
    exact ((continuous_star.comp (hext_ij q₁ k i)).mul continuous_const).mul (hext_ij q₂ j i)
  have hb_joint : Continuous (Function.uncurry bRot) := by
    refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      simpa only [Matrix.mul_one] using htr_cont p (p.1 + 1, p.2) 1
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      simpa only [Matrix.mul_one] using htr_cont p (p.1, p.2 + 1) 1
  have hb'_joint : Continuous (Function.uncurry bRot') := by
    refine hb_joint.mul (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont p (p.1 + 1, p.2) _
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont p (p.1, p.2 + 1) _
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set ({q // q ∈ cellInterior R} → M.G))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨Mb, hMb⟩ := hcomp.exists_bound_of_continuousOn hb'_joint.continuousOn
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μI)
    (F := bRot) (F' := bRot') (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1)
    (bound := fun _ => max 0 Mb) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun t =>
      (hb_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hb_joint.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hb'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun η t ht => by
      have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        exact ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
      exact le_trans (hMb (t, η) ⟨ht_mem, Set.mem_univ _⟩) (le_max_right _ _))
    (integrable_const _)
    (Filter.Eventually.of_forall fun η t _ => hb_deriv η t)
  have hfun : (fun t => pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)) =
      fun t => ∫ η, bRot t η ∂μI := funext hZ_eq
  rw [hfun]
  have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : R ≠ 0)).ne'
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : L ≠ 0)).ne'
  have hZpos := pinnedCellZ_pos M C₀
  have hval : (∫ η, bRot' 0 η ∂μI) =
      -(L : ℝ)⁻¹ * pinnedCellZ M C₀ * pinnedCellExpect M C₀
        (pinnedCellCurrentOfField M C₀
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))) := by
    have hpt : ∀ η, bRot' 0 η =
        -(L : ℝ)⁻¹ * (pinnedCellBoltzmann M C₀ η *
          pinnedCellCurrentOfField M C₀
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
            (C₀.extendConfig η)) := fun η => by
      dsimp only [bRot', bRot, pinnedCellBoltzmann, PCMGroupRep.interaction, frobInner,
        pinnedCellCurrentOfField, discreteGradField]
      simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      have hshH : ∀ p : LatticeSite,
          subcellShiftSite R c (p.1 + 1, p.2) = ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) :=
        fun p => by unfold subcellShiftSite; ext <;> ring
      have hshV : ∀ p : LatticeSite,
          subcellShiftSite R c (p.1, p.2 + 1) = ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) :=
        fun p => by unfold subcellShiftSite; ext <;> ring
      have htrS : ∀ (r : ℝ) (U V A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          (U * ((r : ℂ) • A) * V).trace.re = r * (U * A * V).trace.re := fun r U V A => by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have hs1 : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (C₀.extendConfig η p))ᴴ *
           ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) -
             u (subcellShiftSite R c p))) *
           M.ρ (C₀.extendConfig η (p.1 + 1, p.2))).trace.re) =
          ((R : ℝ) * (L : ℝ)) * ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (C₀.extendConfig η p))ᴴ *
           (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
           M.ρ (C₀.extendConfig η (p.1 + 1, p.2))).trace.re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [hshH p, htrS ((R * L : ℕ) : ℝ)]; push_cast; ring
      have hs2 : (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (C₀.extendConfig η p))ᴴ *
           ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) -
             u (subcellShiftSite R c p))) *
           M.ρ (C₀.extendConfig η (p.1, p.2 + 1))).trace.re) =
          ((R : ℝ) * (L : ℝ)) * ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (C₀.extendConfig η p))ᴴ *
           (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
           M.ρ (C₀.extendConfig η (p.1, p.2 + 1))).trace.re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [hshV p, htrS ((R * L : ℕ) : ℝ)]; push_cast; ring
      rw [hs1, hs2]; field_simp [hR_ne, hL_ne]
    simp_rw [hpt]
    rw [integral_const_mul]
    unfold pinnedCellExpect
    have hZ_ne : pinnedCellZ M C₀ ≠ 0 := hZpos.ne'
    field_simp [hZ_ne]
    ring
  rw [← hval]
  exact hdiff.2

/-- **Universal subcell expectation rotation derivative (`v1.tex:480`):**
for ANY observable `Y` on subcell `c` whose rotated map `yRot t η` is jointly continuous with
jointly continuous `t`-derivative `yRot' t η` and agrees with `Y` at `t = 0`, under `hmatch`:
`∂_u (E_c[Y]) = E_c[Ẏ_u] - L⁻¹ * Cov_c(Y, X_c(d_S u))`! -/
public theorem hasDerivAt_subcellExpect_ringRot_gen (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (Y Ydot : LatticeConfig M.G → ℝ)
    (yRot yRot' : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ)
    (hy_eq : ∀ t η, Y ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig
      (subcellRotFlow M c u hu t η)) = yRot t η)
    (hy0 : ∀ η, yRot 0 η = Y ((restrictSubcell C ω_ring c).extendConfig η))
    (hy'0 : ∀ η, yRot' 0 η = Ydot ((restrictSubcell C ω_ring c).extendConfig η))
    (hy_deriv : ∀ η t, HasDerivAt (fun s => yRot s η) (yRot' t η) t)
    (hy_cont : Continuous (Function.uncurry yRot))
    (hy'_cont : Continuous (Function.uncurry yRot')) :
    HasDerivAt
      (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) Y)
      (pinnedCellExpect M (restrictSubcell C ω_ring c) Ydot -
        (L : ℝ)⁻¹ * (pinnedCellExpect M (restrictSubcell C ω_ring c) (fun ω =>
            Y ω * pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)) ω) -
          pinnedCellExpect M (restrictSubcell C ω_ring c) Y *
          pinnedCellExpect M (restrictSubcell C ω_ring c)
            (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
              (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
              (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)))))
      0 := by
  let μI := M.productHaar {q // q ∈ cellInterior R}
  let C₀ := restrictSubcell C ω_ring c
  let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
  let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
  let bRot : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η
    Real.exp (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let bRot' : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η
    bRot t η * (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let Num : ℝ → ℝ := fun t =>
    ∫ η, pinnedCellBoltzmann M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) η *
      Y ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig η) ∂μI
  have hNum_eq : ∀ t, Num t = ∫ η, bRot t η * yRot t η ∂μI := fun t => by
    dsimp only [Num]
    let e : ({q // q ∈ cellInterior R} → M.G) ≃ᵐ ({q // q ∈ cellInterior R} → M.G) :=
      MeasurableEquiv.piCongrRight fun q =>
        MeasurableEquiv.mulLeft (expGroupElem M (u (subcellShiftSite R c q.1)) (hu (subcellShiftSite R c q.1)) t)
    have hmp : MeasurePreserving e μI μI := measurePreserving_subcellRotFlow M (R := R) (L := L) c u hu t
    rw [← hmp.integral_comp' (g := fun η =>
      pinnedCellBoltzmann M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) η *
        Y ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig η))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    have hH_sites : ∀ p ∈ cellHorizEdges R, p ∈ cellSites R ∧ (p.1 + 1, p.2) ∈ cellSites R := fun p hp => by
      unfold cellHorizEdges at hp; unfold cellSites
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a, by omega⟩, h2⟩,
             Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩⟩
    have hV_sites : ∀ p ∈ cellVertEdges R, p ∈ cellSites R ∧ (p.1, p.2 + 1) ∈ cellSites R := fun p hp => by
      unfold cellVertEdges at hp; unfold cellSites
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
      exact ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩,
             Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    dsimp only
    have he_eq : e η = subcellRotFlow M c u hu t η := rfl
    rw [he_eq]
    congr 1
    · unfold pinnedCellBoltzmann PCMGroupRep.interaction frobInner
      dsimp only [bRot, C₀]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hH_sites p hp).1,
            rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
        rfl
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hV_sites p hp).1,
            rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
        rfl
    · exact hy_eq t η
  have hexp_ij_cont : ∀ (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j : Fin M.repDim),
      Continuous (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) i j) := continuous_exp_smul_entry
  have htr_cont : ∀ (q₁ q₂ : LatticeSite) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
        ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁))ᴴ * A *
         (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂))).trace.re) := by
    intro q₁ q₂ A
    have hext_ij : ∀ q (i j : Fin M.repDim),
        Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
          (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q)) * M.ρ (C₀.extendConfig p.2 q)) i j) := by
      intro q i j
      have hrho : Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) => M.ρ (C₀.extendConfig p.2 q)) := by
        refine M.ρ_continuous.comp ?_
        unfold PinnedCellData.extendConfig
        by_cases hq : q ∈ cellInterior R
        · simp only [hq, ↓reduceDIte]
          exact (continuous_apply (⟨q, hq⟩ : {q // q ∈ cellInterior R})).comp continuous_snd
        · simp only [hq, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues q)
      simp_rw [Matrix.mul_apply]
      refine continuous_finsetSum _ fun k _ => ?_
      exact ((hexp_ij_cont (u (subcellShiftSite R c q)) i k).comp continuous_fst).mul
        ((continuous_apply j).comp ((continuous_apply k).comp hrho))
    have hrew : (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
        ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁))ᴴ * A *
         (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂))).trace.re) =
        fun p => ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ∑ k : Fin M.repDim,
          (star ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁)) k i) *
            A k j *
            (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂)) j i).re := by
      funext p
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.conjTranspose_apply]
    rw [hrew]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => Complex.continuous_re.comp ?_
    exact ((continuous_star.comp (hext_ij q₁ k i)).mul continuous_const).mul (hext_ij q₂ j i)
  have hb_joint : Continuous (Function.uncurry bRot) := by
    refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      simpa only [Matrix.mul_one] using htr_cont p (p.1 + 1, p.2) 1
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      simpa only [Matrix.mul_one] using htr_cont p (p.1, p.2 + 1) 1
  have hb'_joint : Continuous (Function.uncurry bRot') := by
    refine hb_joint.mul (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont p (p.1 + 1, p.2) _
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont p (p.1, p.2 + 1) _
  have hb_deriv : ∀ η t, HasDerivAt (fun s => bRot s η) (bRot' t η) t := fun η t => by
    have hH := HasDerivAt.fun_sum (u := cellHorizEdges R) fun p _ =>
      (hasDerivAt_interaction_leftRot_at M
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1 + 1, p.2)) t).const_mul
        (horizEdgeWeight R p * C₀.horizCoupling p)
    have hV := HasDerivAt.fun_sum (u := cellVertEdges R) fun p _ =>
      (hasDerivAt_interaction_leftRot_at M
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1, p.2 + 1)) t).const_mul
        (vertEdgeWeight R p * C₀.vertCoupling p)
    exact (hH.add hV).exp
  have hprod_joint : Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
      bRot p.1 p.2 * yRot p.1 p.2) := hb_joint.mul hy_cont
  have hprod'_joint : Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
      bRot' p.1 p.2 * yRot p.1 p.2 + bRot p.1 p.2 * yRot' p.1 p.2) :=
    (hb'_joint.mul hy_cont).add (hb_joint.mul hy'_cont)
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set ({q // q ∈ cellInterior R} → M.G))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨Mp, hMp⟩ := hcomp.exists_bound_of_continuousOn hprod'_joint.continuousOn
  have hNum_deriv : HasDerivAt Num (∫ η, (bRot' 0 η * yRot 0 η + bRot 0 η * yRot' 0 η) ∂μI) 0 := by
    have hfun : Num = fun t => ∫ η, bRot t η * yRot t η ∂μI := funext hNum_eq
    rw [hfun]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μI)
      (F := fun t η => bRot t η * yRot t η)
      (F' := fun t η => bRot' t η * yRot t η + bRot t η * yRot' t η)
      (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1) (bound := fun _ => max 0 Mp)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Filter.Eventually.of_forall fun t =>
        (hprod_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hprod_joint.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hprod'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η t ht => by
        have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          exact ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
        exact le_trans (hMp (t, η) ⟨ht_mem, Set.mem_univ _⟩) (le_max_right _ _))
      (integrable_const _)
      (Filter.Eventually.of_forall fun η t _ => (hb_deriv η t).mul (hy_deriv η t))).2
  have hZc_pos := pinnedCellZ_pos M C₀
  have hZ_deriv := hasDerivAt_subcellZ_ringRot_gen M hR hL C c u hu hmatch ω_ring
  have hprod := (hZ_deriv.inv (by rw [ringRotFlow_zero]; exact hZc_pos.ne')).mul hNum_deriv
  have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : R ≠ 0)).ne'
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : L ≠ 0)).ne'
  have hb0_eq : ∀ η, bRot 0 η = pinnedCellBoltzmann M C₀ η := fun η => by
    dsimp only [bRot, pinnedCellBoltzmann, PCMGroupRep.interaction, frobInner]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  have hb'0_eq : ∀ η, bRot' 0 η = -(L : ℝ)⁻¹ * (pinnedCellBoltzmann M C₀ η *
      pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η)) := fun η => by
    dsimp only [bRot', bRot, pinnedCellBoltzmann, PCMGroupRep.interaction, frobInner,
      pinnedCellCurrentOfField, dSu₁c, dSu₂c, discreteGradField]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    have hshH : ∀ p : LatticeSite,
        subcellShiftSite R c (p.1 + 1, p.2) = ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) :=
      fun p => by unfold subcellShiftSite; ext <;> ring
    have hshV : ∀ p : LatticeSite,
        subcellShiftSite R c (p.1, p.2 + 1) = ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) :=
      fun p => by unfold subcellShiftSite; ext <;> ring
    have htrS : ∀ (r : ℝ) (U V A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (U * ((r : ℂ) • A) * V).trace.re = r * (U * A * V).trace.re := fun r U V A => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hs1 : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) -
           u (subcellShiftSite R c p))) *
         M.ρ (C₀.extendConfig η (p.1 + 1, p.2))).trace.re) =
        ((R : ℝ) * (L : ℝ)) * ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
         M.ρ (C₀.extendConfig η (p.1 + 1, p.2))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [hshH p, htrS ((R * L : ℕ) : ℝ)]; push_cast; ring
    have hs2 : (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) -
           u (subcellShiftSite R c p))) *
         M.ρ (C₀.extendConfig η (p.1, p.2 + 1))).trace.re) =
        ((R : ℝ) * (L : ℝ)) * ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
         M.ρ (C₀.extendConfig η (p.1, p.2 + 1))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [hshV p, htrS ((R * L : ℕ) : ℝ)]; push_cast; ring
    rw [hs1, hs2]; field_simp [hR_ne, hL_ne]
  have hI1 : Integrable (fun η => bRot' 0 η * yRot 0 η) μI :=
    ((hb'_joint.mul hy_cont).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI2 : Integrable (fun η => bRot 0 η * yRot' 0 η) μI :=
    ((hb_joint.mul hy'_cont).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hNum'_val : (∫ η, (bRot' 0 η * yRot 0 η + bRot 0 η * yRot' 0 η) ∂μI) =
      pinnedCellZ M C₀ * pinnedCellExpect M C₀ Ydot -
      (L : ℝ)⁻¹ * pinnedCellZ M C₀ * pinnedCellExpect M C₀ (fun ω =>
        Y ω * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω) := by
    rw [integral_add hI1 hI2]
    have h1 : (∫ η, bRot' 0 η * yRot 0 η ∂μI) =
        -(L : ℝ)⁻¹ * pinnedCellZ M C₀ * pinnedCellExpect M C₀ (fun ω =>
          Y ω * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω) := by
      have hrew : (fun η => bRot' 0 η * yRot 0 η) =
          fun η => -(L : ℝ)⁻¹ * (pinnedCellBoltzmann M C₀ η *
            (Y (C₀.extendConfig η) * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η))) := by
        funext η; rw [hb'0_eq, hy0]; ring
      rw [hrew, integral_const_mul]
      unfold pinnedCellExpect
      have hZ_ne : pinnedCellZ M C₀ ≠ 0 := hZc_pos.ne'
      field_simp [hZ_ne]
      ring
    have h2 : (∫ η, bRot 0 η * yRot' 0 η ∂μI) = pinnedCellZ M C₀ * pinnedCellExpect M C₀ Ydot := by
      have hrew : (fun η => bRot 0 η * yRot' 0 η) =
          fun η => pinnedCellBoltzmann M C₀ η * Ydot (C₀.extendConfig η) := by
        funext η; rw [hb0_eq, hy'0]
      rw [hrew]; unfold pinnedCellExpect
      have hZ_ne : pinnedCellZ M C₀ ≠ 0 := hZc_pos.ne'
      dsimp only [μI]
      field_simp [hZ_ne]
    rw [h1, h2]; ring
  have hval_eq :
      -(-(L : ℝ)⁻¹ * pinnedCellZ M C₀ * pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)) /
          pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu 0 ω_ring) c) ^ 2 * Num 0 +
      (pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu 0 ω_ring) c))⁻¹ *
        ∫ η, (bRot' 0 η * yRot 0 η + bRot 0 η * yRot' 0 η) ∂μI =
      pinnedCellExpect M C₀ Ydot -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => Y ω * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω) -
          pinnedCellExpect M C₀ Y * pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)) := by
    rw [ringRotFlow_zero, hNum'_val]
    have hZ_ne : pinnedCellZ M C₀ ≠ 0 := hZc_pos.ne'
    have hNum0 : Num 0 = pinnedCellZ M C₀ * pinnedCellExpect M C₀ Y := by
      dsimp only [Num, pinnedCellExpect, C₀, μI]
      rw [ringRotFlow_zero]
      have hZ_ne' : pinnedCellZ M (restrictSubcell C ω_ring c) ≠ 0 := hZ_ne
      field_simp [hZ_ne']
    rw [hNum0]
    have hC0 : pinnedCellZ M (restrictSubcell C ω_ring c) = pinnedCellZ M C₀ := rfl
    rw [hC0]
    field_simp [hZ_ne]
    ring
  simp only [Pi.inv_apply] at hprod
  rw [hval_eq] at hprod
  exact hprod

/-! ### 4. Higher Sylvester Derivative Bounds (`r = 3`, complementing `ScreeningAnalysisV8`) -/

/-- Triangle inequality for real Frobenius norm `√(realFrobNormSq (A + B)) ≤ √(realFrobNormSq A) + √(realFrobNormSq B)`. -/
public lemma sqrt_realFrobNormSq_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt (realFrobNormSq (A + B)) ≤
      Real.sqrt (realFrobNormSq A) + Real.sqrt (realFrobNormSq B) := by
  have hcs : realFrobInner A B ≤ Real.sqrt (realFrobNormSq A) * Real.sqrt (realFrobNormSq B) := by
    have hnn : ∀ t : ℝ, 0 ≤ realFrobNormSq (t • A + B) := fun t => realFrobNormSq_nonneg _
    have hexp : ∀ t : ℝ, realFrobNormSq (t • A + B) =
        realFrobNormSq A * t ^ 2 + 2 * realFrobInner A B * t + realFrobNormSq B := fun t => by
      unfold realFrobNormSq realFrobInner
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : ∀ i j : Fin n, (t * A i j + B i j) * (t * A i j + B i j) =
          t ^ 2 * (A i j * A i j) + 2 * t * (A i j * B i j) + B i j * B i j := fun i j => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hsq : (realFrobInner A B) ^ 2 ≤ realFrobNormSq A * realFrobNormSq B := by
      by_cases ha0 : realFrobNormSq A = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * realFrobInner A B * t + realFrobNormSq B := fun t => by
          have := hnn t; rw [hexp t, ha0] at this; linarith
        have hb0 : realFrobInner A B = 0 := by
          by_contra hne
          have h1 := hlin (-(realFrobNormSq B + 1) / (2 * realFrobInner A B))
          have h2 : 2 * realFrobInner A B * (-(realFrobNormSq B + 1) / (2 * realFrobInner A B)) =
              -(realFrobNormSq B + 1) := by field_simp [hne]
          linarith
        rw [hb0, ha0]; norm_num
      · have hapos : 0 < realFrobNormSq A := lt_of_le_of_ne (realFrobNormSq_nonneg A) (Ne.symm ha0)
        have hmin := hnn (-realFrobInner A B / realFrobNormSq A)
        rw [hexp] at hmin
        have hrew : realFrobNormSq A * (-realFrobInner A B / realFrobNormSq A) ^ 2 +
            2 * realFrobInner A B * (-realFrobInner A B / realFrobNormSq A) + realFrobNormSq B =
            (realFrobNormSq A * realFrobNormSq B - realFrobInner A B ^ 2) / realFrobNormSq A := by
          field_simp [hapos.ne']; ring
        rw [hrew] at hmin
        have := mul_nonneg hmin hapos.le
        rw [div_mul_cancel₀ _ hapos.ne'] at this
        linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (realFrobNormSq_nonneg A)] at h1
    exact le_trans (le_abs_self _) h1
  have hadd : realFrobNormSq (A + B) = realFrobNormSq A + 2 * realFrobInner A B + realFrobNormSq B := by
    unfold realFrobNormSq realFrobInner
    simp only [Matrix.add_apply]
    have h1 : ∀ i j : Fin n, (A i j + B i j) * (A i j + B i j) =
        A i j * A i j + 2 * (A i j * B i j) + B i j * B i j := fun i j => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle : realFrobNormSq (A + B) ≤
      (Real.sqrt (realFrobNormSq A) + Real.sqrt (realFrobNormSq B)) ^ 2 := by
    rw [hadd, add_sq, Real.sq_sqrt (realFrobNormSq_nonneg A), Real.sq_sqrt (realFrobNormSq_nonneg B)]
    linarith
  have hs := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (by positivity)] at hs

public lemma sqrt_realFrobNormSq_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt (realFrobNormSq (A - B)) ≤
      Real.sqrt (realFrobNormSq A) + Real.sqrt (realFrobNormSq B) := by
  have hneg : realFrobNormSq (-B) = realFrobNormSq B := by
    unfold realFrobNormSq realFrobInner
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.neg_apply]; ring
  rw [sub_eq_add_neg]
  simpa only [hneg] using sqrt_realFrobNormSq_add_le A (-B)

/-- Third-order Sylvester derivative bound (`r = 3`, `v1.tex:472–477`):
for `C ≥ I` solving `C * E₃ + E₃ * C = R₃ - (d₃d₂C * E₁ + E₁ * d₃d₂C) - (d₂C * d₃E₁ + d₃E₁ * d₂C) - (d₃C * d₂E₁ + d₂E₁ * d₃C)`:
`2 ‖E₃‖_HS ≤ ‖R₃‖_HS + 2 ‖d₃d₂C‖_HS ‖E₁‖_HS + 2 ‖d₂C‖_HS ‖d₃E₁‖_HS + 2 ‖d₃C‖_HS ‖d₂E₁‖_HS`! -/
public theorem sylvester_sqrt_third_deriv_bound {n : ℕ}
    (C E₁ d₂E₁ d₃E₁ E₃ d₂C d₃C d₃d₂C R₃ : Matrix (Fin n) (Fin n) ℝ)
    (hCsym : C.IsHermitian)
    (hCge : ∀ v : Fin n → ℝ, (∑ i : Fin n, v i ^ 2) ≤ ∑ i : Fin n, v i * (C.mulVec v i))
    (hsylv : C * E₃ + E₃ * C =
      R₃ - (d₃d₂C * E₁ + E₁ * d₃d₂C) - (d₂C * d₃E₁ + d₃E₁ * d₂C) - (d₃C * d₂E₁ + d₂E₁ * d₃C)) :
    2 * Real.sqrt (realFrobNormSq E₃) ≤
      Real.sqrt (realFrobNormSq R₃) +
      2 * Real.sqrt (realFrobNormSq d₃d₂C) * Real.sqrt (realFrobNormSq E₁) +
      2 * Real.sqrt (realFrobNormSq d₂C) * Real.sqrt (realFrobNormSq d₃E₁) +
      2 * Real.sqrt (realFrobNormSq d₃C) * Real.sqrt (realFrobNormSq d₂E₁) := by
  have hb := sylvester_sqrt_deriv_bound C E₃ _ hCsym hCge hsylv
  have hsqrt : 2 * Real.sqrt (realFrobNormSq E₃) ≤ Real.sqrt (realFrobNormSq
      (R₃ - (d₃d₂C * E₁ + E₁ * d₃d₂C) - (d₂C * d₃E₁ + d₃E₁ * d₂C) - (d₃C * d₂E₁ + d₂E₁ * d₃C))) := by
    have h1 := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h1
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at h1
  have hpair : ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
      Real.sqrt (realFrobNormSq (A * B + B * A)) ≤
        2 * Real.sqrt (realFrobNormSq A) * Real.sqrt (realFrobNormSq B) := fun A B => by
    have h1 := sqrt_realFrobNormSq_add_le (A * B) (B * A)
    have hm1 : Real.sqrt (realFrobNormSq (A * B)) ≤
        Real.sqrt (realFrobNormSq A) * Real.sqrt (realFrobNormSq B) := by
      rw [← Real.sqrt_mul (realFrobNormSq_nonneg _)]
      exact Real.sqrt_le_sqrt (realFrobNormSq_mul_le A B)
    have hm2 : Real.sqrt (realFrobNormSq (B * A)) ≤
        Real.sqrt (realFrobNormSq A) * Real.sqrt (realFrobNormSq B) := by
      rw [mul_comm, ← Real.sqrt_mul (realFrobNormSq_nonneg _)]
      exact Real.sqrt_le_sqrt (realFrobNormSq_mul_le B A)
    linarith
  have t1 := sqrt_realFrobNormSq_sub_le
    (R₃ - (d₃d₂C * E₁ + E₁ * d₃d₂C) - (d₂C * d₃E₁ + d₃E₁ * d₂C)) (d₃C * d₂E₁ + d₂E₁ * d₃C)
  have t2 := sqrt_realFrobNormSq_sub_le
    (R₃ - (d₃d₂C * E₁ + E₁ * d₃d₂C)) (d₂C * d₃E₁ + d₃E₁ * d₂C)
  have t3 := sqrt_realFrobNormSq_sub_le R₃ (d₃d₂C * E₁ + E₁ * d₃d₂C)
  linarith [hpair d₃d₂C E₁, hpair d₂C d₃E₁, hpair d₃C d₂E₁]

/-! ### 5. Exact Conditional-Independence Gaussian `L²` Gain on `jointCellMeasure M C` (`v1.tex:506`) -/

/-- Exact `L⁻¹` square-root-of-number-of-cells gain for linear cell-noise sums on `jointCellMeasure M C`:
`∫ p, (L⁻¹ ∑_c ⟨v_c(p.1), n_c⟩)² ∂(jointCellMeasure M C) = L⁻² ∑_c ringExpect M C (fun ω => ‖v_c(ω)‖²)`! -/
public theorem integral_linear_noise_sq_eq (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (v : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ)
    (hv_meas : ∀ c i, AEStronglyMeasurable (fun ω => v ω c i)
      (M.productHaar {x // x ∈ ringSites R L}))
    (hv_bdd : ∃ K : ℝ, ∀ ω c i, ‖v ω c i‖ ≤ K) :
    (∫ p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ),
      ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (v p.1 c) (fun i => p.2 (c, finProdFinEquiv.symm i))) ^ 2
      ∂(jointCellMeasure M C)) =
    ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      ringExpect M C (fun ω_ring => dotProduct (v ω_ring c) (v ω_ring c)) := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hac : ringProbMeasure M C ≪ M.productHaar {x // x ∈ ringSites R L} :=
    withDensity_absolutelyContinuous _ _
  let coeff : ({x // x ∈ ringSites R L} → M.G) → CellNoiseIdx M L → ℝ :=
    fun ω idx => v ω idx.1 (finProdFinEquiv idx.2)
  have hsum_eq : ∀ p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ),
      (∑ c : Fin L × Fin L, dotProduct (v p.1 c) (fun i => p.2 (c, finProdFinEquiv.symm i))) =
      ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx := fun p => by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [dotProduct, coeff]
    exact (Equiv.sum_comp finProdFinEquiv.symm (fun j : Fin 2 × Fin M.dim =>
      v p.1 c (finProdFinEquiv j) * p.2 (c, j))).symm.trans (by
      refine Finset.sum_congr rfl fun i _ => ?_; simp only [Equiv.apply_symm_apply])
  simp_rw [hsum_eq]
  obtain ⟨K, hK⟩ := hv_bdd
  have hcoeff_ring : ∀ idx, AEStronglyMeasurable (fun ω => coeff ω idx) (ringProbMeasure M C) :=
    fun idx => (hv_meas idx.1 (finProdFinEquiv idx.2)).mono_ac hac
  have hInt : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
      ((L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) ^ 2)
      ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) := by
    have hexp : (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
          ((L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) ^ 2) =
        fun p => ((L : ℝ) ^ 2)⁻¹ * ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
          (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j) := by
      funext p
      rw [mul_pow, inv_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    refine (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => ?_).const_mul _
    have hc : Integrable (fun ω => coeff ω i * coeff ω j) (ringProbMeasure M C) :=
      Integrable.of_bound ((hcoeff_ring i).mul (hcoeff_ring j)) (max 0 K * max 0 K)
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul]
          exact mul_le_mul (le_trans (hK ω _ _) (le_max_right _ _))
            (le_trans (hK ω _ _) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
    exact hc.mul_prod (cellGaussian_integrable_coord_mul M L i j)
  unfold jointCellMeasure
  rw [integral_prod _ hInt]
  have hinner : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
      (∫ n : CellNoiseIdx M L → ℝ,
        ((L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff ω_ring idx * n idx) ^ 2
        ∂(cellGaussianMeasure M L)) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct (v ω_ring c) (v ω_ring c) := fun ω_ring => by
    have hexp : (fun n : CellNoiseIdx M L → ℝ =>
          ((L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff ω_ring idx * n idx) ^ 2) =
        fun n => ((L : ℝ) ^ 2)⁻¹ * (∑ idx : CellNoiseIdx M L, coeff ω_ring idx * n idx) ^ 2 := by
      funext n; rw [mul_pow, inv_pow]
    rw [hexp, integral_const_mul, integral_cellGaussian_linear_sq M L (coeff ω_ring)]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv.symm]
    simp only [dotProduct, coeff, Equiv.apply_symm_apply, sq]
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun c _ => integral_ringProbMeasure_eq_ringExpect M C _
  · intro c _
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    exact Integrable.of_bound ((hv_meas c i).mono_ac hac |>.mul ((hv_meas c i).mono_ac hac))
      (max 0 K * max 0 K)
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (le_trans (hK ω c i) (le_max_right _ _))
          (le_trans (hK ω c i) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))

end PCMMassGap
