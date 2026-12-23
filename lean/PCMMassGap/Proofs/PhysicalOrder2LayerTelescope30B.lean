-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.DihedralPacketAndSchurCov30B
public import PCMMassGap.Proofs.SubstRawTraceAndBulkOrder2_30B
public import PCMMassGap.Proofs.WickContractionWinding30B
public import PCMMassGap.Proofs.PhysicalMatrixSquareSource30B
public import PCMMassGap.Proofs.PhysicalOrder2GaussianExpect30B
public import PCMMassGap.Proofs.FixedTagPartitionIdentity30B
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Multi-Layer Physical Order-2 Telescope, Schur Layer Conditioning, `D₄` Symmetry & Zero-Winding Torus Evaluators

Pure-Lean proofs (standard axioms `propext`, `Classical.choice`, `Quot.sound`) connecting the
actual multi-layer Gaussian perturbation expectation `E_{Q_m}[J₂ - (1/2) V₄]` of
`FixedTagPartitionIdentity30B.doubled_pinnedTorus_A_val_eq_multilayer_gauss` directly to
layer-by-layer Schur conditioning, dihedral symmetry, and exact zero-winding torus evaluation of
canonical bulk order-2 and degree-4 coefficient lists:

1. **Exact Pointwise Multi-Layer Telescope (`multilayer_neg_J2_half_V4_telescope_eq`):**
   - Polarizes `torusK_zero_quad` to matrix fields (`torusK_zero_bilin_mat`), converts microscopic
     bond quartics (`micro_bond_quartic_eq_E4_last`) and projected observation quartics
     (`obs_chord_quartic_eq_O4`) via `chord_quartic_eq_matrix_square_cubic`, proves
     `torus_AP_eq_Qstar`, and telescopes `physical_quartic_schur_square_identity` across all
     `s` coarse-graining layers `r : Fin s` into an exact pointwise identity for
     `-(J₂(z) - (1/2) V₄(z))`.
2. **General Gaussian Linear Change-of-Variables & Block-Split Conditioning
   (`centeredGaussProb_linearEquiv_integral`, `centeredGaussProb_linearSplit_integral`,
    `multilayer_step_delta_expect_eq`):**
   - Uses `Measure.addHaar_preimage_linearEquiv` to prove exact invariance of `centeredGaussProb`
     under congruent linear equivalences and exact Fubini conditioning across block-diagonal splits.
   - Applies this to `multiLayerSchurEquiv` + `multiLayerSchur_matrix_congruence` together with
     `physical_schur_gaussian_expect_formula`, `obs_B_gaussian_expect_row`, and
     `physical_schur_combined_scalar` to decompose `∫ z, stepSchurDelta ∂(centeredGaussProb Q)`
     into exact degree-0 `stepSchurConst`, degree-2 `stepSchurFreshQuad`, and degree-4
     `stepSchurFreshQuart` expectations.
   - Proves exact `D₄` invariance of layer expectations under `centeredGaussProb Q`
     (`multilayer_gauss_d4_invariance`), uniform-in-`s` top-layer boundary control
     (`multilayer_top_boundary_bound`), and geometric per-layer 2nd/4th moment bounds
     (`multilayer_layer_cov_bound`, `multilayer_layer_fourth_moment_bound`).
3. **Exact Zero-Winding Torus Evaluators (`evalTorusQuadRaw`, `evalTorusQuadComp`,
   `evalTorusQuart`):**
   - Proves `evalTorusQuadComp_c_kin_eq` (`evalTorusQuadComp n c_kin v = (Dir - ⟨v, K_h v⟩) / 2`),
     `evalTorusQuadComp_eq_raw_expect` (matching square-averaged and raw expectations with the exact
     `-(fullQuadRawAffineCoeff c / 2) * E[Dir]` shift), `evalTorusQuadComp_add_c_kin_expect_eq`
     (exact kinetic-compensation cancellation of `E[Dir]` when adding `α • c_kin`),
     `evalTorusQuadComp_subst_eq` (exact zero-winding `torusP` substitution into `fullQuadSubstOp`),
     and `evalTorusQuart_subst_eq` (exact zero-winding `torusP` substitution into `fullHigherSubstOp`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 0. Elementary Frobenius Inner-Product & Linearity Helpers -/

private lemma frobInner_add_left_plt {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_add_right_plt {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_sub_left_plt {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_sub_right_plt {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_smul_right_plt {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((c : ℂ) • B) = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_smul_left_plt {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((c : ℂ) • A) B = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_sum_left_plt {ι : Type*} {N : ℕ} (S : Finset ι)
    (F : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ S, F i) B = ∑ i ∈ S, frobInner (F i) B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [frobInner]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left_plt, ih]

private lemma frobInner_sum_right_plt {ι : Type*} {N : ℕ} (S : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (F : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ S, F i) = ∑ i ∈ S, frobInner A (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [frobInner]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right_plt, ih]

private lemma frobInner_comm_plt {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h : ((Aᴴ * B).trace) = star ((Bᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma frobNormSq_span_parseval_plt {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (u : Fin M.dim → ℝ) :
    frobNormSq (∑ a : Fin M.dim, (u a : ℂ) • T a) = ∑ a : Fin M.dim, (u a) ^ 2 := by
  unfold frobNormSq
  rw [frobInner_sum_left_plt]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_smul_left_plt, frobInner_sum_right_plt, Finset.sum_eq_single a]
  · rw [frobInner_smul_right_plt, horth a a, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; ring
  · intro b _ hba
    rw [frobInner_smul_right_plt, horth a b, ite_eq_right_iff.mpr (fun h => absurd h.symm hba)]; ring
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma span_skew_plt {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (u : Fin M.dim → ℝ) :
    (∑ a : Fin M.dim, (u a : ℂ) • T a)ᴴ = -(∑ a : Fin M.dim, (u a : ℂ) • T a) := by
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew a, smul_neg]

private lemma integrable_add_fun_plt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private lemma integral_add_fun_plt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  MeasureTheory.integral_add hf hg

private lemma integrable_sub_fun_plt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

private lemma integral_sub_fun_plt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x - g x) ∂μ = (∫ x, f x ∂μ) - ∫ x, g x ∂μ :=
  MeasureTheory.integral_sub hf hg

/-! ### 1. Exact Pointwise Multi-Layer Telescope (`-(J₂ - (1/2) V₄)`) -/

/-- Exact finite-torus `(K_h + Q^* Q) P_h = Q^*` identity from `torus_KP_eq_Qstar_Knext` and
`torus_I_sub_QP_eq_Knext`. -/
public theorem torus_AP_eq_Qstar {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (i : TorusSite (m * L)) (y : TorusSite m) :
    (∑ j : TorusSite (m * L),
      (torusK fam h (m * L) i j +
        ∑ w : TorusSite m, torusQ smoothL5Profile1D L m w i * torusQ smoothL5Profile1D L m w j) *
      torusP fam h m j y) =
    torusQ smoothL5Profile1D L m y i := by
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [torus_KP_eq_Qstar_Knext hL fam h m i y]
  have h2 : (∑ j : TorusSite (m * L),
      (∑ w : TorusSite m, torusQ smoothL5Profile1D L m w i * torusQ smoothL5Profile1D L m w j) *
        torusP fam h m j y) =
      ∑ w : TorusSite m, torusQ smoothL5Profile1D L m w i *
        (∑ j : TorusSite (m * L), torusQ smoothL5Profile1D L m w j * torusP fam h m j y) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h2, ← Finset.sum_add_distrib]
  have hterm : ∀ w : TorusSite m,
      torusQ smoothL5Profile1D L m w i * torusK fam (h + 1) m w y +
        torusQ smoothL5Profile1D L m w i *
          (∑ j : TorusSite (m * L), torusQ smoothL5Profile1D L m w j * torusP fam h m j y) =
      if w = y then torusQ smoothL5Profile1D L m y i else 0 := by
    intro w
    have hk := torus_I_sub_QP_eq_Knext hL fam h m w y
    have hsum1 : torusK fam (h + 1) m w y +
        (∑ j : TorusSite (m * L), torusQ smoothL5Profile1D L m w j * torusP fam h m j y) =
        if w = y then 1 else 0 := by linarith
    rw [← mul_add, hsum1]
    by_cases hwy : w = y
    · subst hwy; simp
    · simp [hwy]
  simp_rw [hterm]
  simp

/-- Scalar bilinear polarization of `torusK_zero_quad` on `TorusSite n`. -/
private lemma torusK_zero_bilin_scalar {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (n : ℕ) [NeZero n]
    (u v : TorusSite n → ℝ) :
    (∑ x : TorusSite n, ∑ y : TorusSite n, u x * torusK fam 0 n x y * v y) =
      ∑ x : TorusSite n,
        ((u (x + stepX n) - u x) * (v (x + stepX n) - v x) +
         (u (x + stepY n) - u x) * (v (x + stepY n) - v x)) := by
  have h1 := torusK_zero_quad fam n (fun x => u x + v x)
  have h2 := torusK_zero_quad fam n u
  have h3 := torusK_zero_quad fam n v
  have hsym : (∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam 0 n x y * u y) =
      ∑ x : TorusSite n, ∑ y : TorusSite n, u x * torusK fam 0 n x y * v y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [torusK_symm hL fam 0 n y x]; ring
  have hexpL : (∑ x : TorusSite n, ∑ y : TorusSite n, (u x + v x) * torusK fam 0 n x y * (u y + v y)) =
      (∑ x, ∑ y, u x * torusK fam 0 n x y * u y) + (∑ x, ∑ y, v x * torusK fam 0 n x y * v y) +
      2 * (∑ x, ∑ y, u x * torusK fam 0 n x y * v y) := by
    have hpt : ∀ x y : TorusSite n,
        (u x + v x) * torusK fam 0 n x y * (u y + v y) =
        u x * torusK fam 0 n x y * u y + v x * torusK fam 0 n x y * v y +
        (u x * torusK fam 0 n x y * v y + v x * torusK fam 0 n x y * u y) := fun x y => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
    linarith [hsym]
  have hexpR : torusDirichletEnergy n (fun x => u x + v x) =
      torusDirichletEnergy n u + torusDirichletEnergy n v +
      2 * ∑ x : TorusSite n,
        ((u (x + stepX n) - u x) * (v (x + stepX n) - v x) +
         (u (x + stepY n) - u x) * (v (x + stepY n) - v x)) := by
    unfold torusDirichletEnergy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  linarith

/-- Matrix-valued bilinear polarization of `torusK_zero_quad` on `TorusSite n`. -/
public theorem torusK_zero_bilin_mat {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (n : ℕ) [NeZero n] {N : ℕ}
    (F G : TorusSite n → Matrix (Fin N) (Fin N) ℂ) :
    (∑ x : TorusSite n, ∑ y : TorusSite n, torusK fam 0 n x y * frobInner (F x) (G y)) =
      ∑ x : TorusSite n,
        (frobInner (F (x + stepX n) - F x) (G (x + stepX n) - G x) +
         frobInner (F (x + stepY n) - F x) (G (x + stepY n) - G x)) := by
  have hfi : ∀ (A B : Matrix (Fin N) (Fin N) ℂ),
      frobInner A B = ∑ i : Fin N, ∑ j : Fin N,
        ((A j i).re * (B j i).re + (A j i).im * (B j i).im) := fun A B => by
    unfold frobInner Matrix.trace Matrix.diag
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hfi]
  have hL_swap : (∑ x : TorusSite n, ∑ y : TorusSite n, torusK fam 0 n x y *
        ∑ i : Fin N, ∑ j : Fin N, ((F x j i).re * (G y j i).re + (F x j i).im * (G y j i).im)) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((∑ x : TorusSite n, ∑ y : TorusSite n, (F x j i).re * torusK fam 0 n x y * (G y j i).re) +
         (∑ x : TorusSite n, ∑ y : TorusSite n, (F x j i).im * torusK fam 0 n x y * (G y j i).im)) := by
    calc _ = ∑ x : TorusSite n, ∑ y : TorusSite n, ∑ i : Fin N, ∑ j : Fin N,
            ((F x j i).re * torusK fam 0 n x y * (G y j i).re +
             (F x j i).im * torusK fam 0 n x y * (G y j i).im) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ x : TorusSite n, ∑ i : Fin N, ∑ y : TorusSite n, ∑ j : Fin N,
            ((F x j i).re * torusK fam 0 n x y * (G y j i).re +
             (F x j i).im * torusK fam 0 n x y * (G y j i).im) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ x : TorusSite n, ∑ y : TorusSite n, ∑ j : Fin N,
            ((F x j i).re * torusK fam 0 n x y * (G y j i).re +
             (F x j i).im * torusK fam 0 n x y * (G y j i).im) := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ x : TorusSite n, ∑ j : Fin N, ∑ y : TorusSite n,
            ((F x j i).re * torusK fam 0 n x y * (G y j i).re +
             (F x j i).im * torusK fam 0 n x y * (G y j i).im) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ x : TorusSite n, ∑ y : TorusSite n,
            ((F x j i).re * torusK fam 0 n x y * (G y j i).re +
             (F x j i).im * torusK fam 0 n x y * (G y j i).im) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.sum_add_distrib]
  have hR_swap : (∑ x : TorusSite n,
        ((∑ i : Fin N, ∑ j : Fin N,
            (((F (x + stepX n) - F x) j i).re * ((G (x + stepX n) - G x) j i).re +
             ((F (x + stepX n) - F x) j i).im * ((G (x + stepX n) - G x) j i).im)) +
         (∑ i : Fin N, ∑ j : Fin N,
            (((F (x + stepY n) - F x) j i).re * ((G (x + stepY n) - G x) j i).re +
             ((F (x + stepY n) - F x) j i).im * ((G (x + stepY n) - G x) j i).im)))) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((∑ x : TorusSite n,
            (((F (x + stepX n) j i).re - (F x j i).re) * ((G (x + stepX n) j i).re - (G x j i).re) +
             ((F (x + stepY n) j i).re - (F x j i).re) * ((G (x + stepY n) j i).re - (G x j i).re))) +
         (∑ x : TorusSite n,
            (((F (x + stepX n) j i).im - (F x j i).im) * ((G (x + stepX n) j i).im - (G x j i).im) +
             ((F (x + stepY n) j i).im - (F x j i).im) * ((G (x + stepY n) j i).im - (G x j i).im)))) := by
    have hpt : ∀ x : TorusSite n,
        ((∑ i : Fin N, ∑ j : Fin N,
            (((F (x + stepX n) - F x) j i).re * ((G (x + stepX n) - G x) j i).re +
             ((F (x + stepX n) - F x) j i).im * ((G (x + stepX n) - G x) j i).im)) +
         (∑ i : Fin N, ∑ j : Fin N,
            (((F (x + stepY n) - F x) j i).re * ((G (x + stepY n) - G x) j i).re +
             ((F (x + stepY n) - F x) j i).im * ((G (x + stepY n) - G x) j i).im))) =
        ∑ i : Fin N, ∑ j : Fin N,
          ((((F (x + stepX n) j i).re - (F x j i).re) * ((G (x + stepX n) j i).re - (G x j i).re) +
            ((F (x + stepY n) j i).re - (F x j i).re) * ((G (x + stepY n) j i).re - (G x j i).re)) +
           (((F (x + stepX n) j i).im - (F x j i).im) * ((G (x + stepX n) j i).im - (G x j i).im) +
            ((F (x + stepY n) j i).im - (F x j i).im) * ((G (x + stepY n) j i).im - (G x j i).im))) := by
      intro x
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
  rw [hL_swap, hR_swap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [torusK_zero_bilin_scalar hL fam n (fun x => (F x j i).re) (fun x => (G x j i).re),
    torusK_zero_bilin_scalar hL fam n (fun x => (F x j i).im) (fun x => (G x j i).im)]

/-- Effective quartic kinetic+cubic functional `E₄(r; F)` at layer `r : Fin (s + 1)` with
periodized precision `torusK fam (s - r) (torusDim m L r)`. -/
public noncomputable def layerQuarticE4 {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ)
    {N : ℕ} (r : Fin (s + 1))
    (F : TorusSite (torusDim m L r.val) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let K := torusK fam (s - r.val) (torusDim m L r.val)
  (∑ i : TorusSite (torusDim m L r.val),
    frobInner (F i ^ 2) (∑ j : TorusSite (torusDim m L r.val), (K i j : ℂ) • F j ^ 2)) / 8 +
  (∑ i : TorusSite (torusDim m L r.val),
    frobInner (∑ j : TorusSite (torusDim m L r.val), (K i j : ℂ) • F j) (F i ^ 3)) / 6

/-- Exact identification of the microscopic bond quartic term in `-(1/2) V₄` with
`layerQuarticE4 fam m s (Fin.last s) (X (Fin.last s))`. -/
public theorem micro_bond_quartic_eq_E4_last {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ) {N : ℕ}
    (X : TorusSite (torusDim m L (Fin.last s).val) → Matrix (Fin N) (Fin N) ℂ)
    (hX_skew : ∀ x, (X x)ᴴ = -X x) :
    layerQuarticE4 fam m s (Fin.last s) X =
      -(1 / 24 : ℝ) * ∑ x : TorusSite (torusDim m L (Fin.last s).val),
        ((frobNormSq (matAd (X x) (X (x + stepX _))) +
          (((X (x + stepX _) - X x) ^ 4).trace).re) +
         (frobNormSq (matAd (X x) (X (x + stepY _))) +
          (((X (x + stepY _) - X x) ^ 4).trace).re)) := by
  let n := torusDim m L (Fin.last s).val
  have hsub : s - (Fin.last s).val = 0 := Nat.sub_self s
  unfold layerQuarticE4
  simp only [hsub]
  have h1 : (∑ i : TorusSite n,
      frobInner (X i ^ 2) (∑ j : TorusSite n, (torusK fam 0 n i j : ℂ) • X j ^ 2)) =
      ∑ i : TorusSite n, ∑ j : TorusSite n, torusK fam 0 n i j * frobInner (X i ^ 2) (X j ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobInner_sum_right_plt]
    refine Finset.sum_congr rfl fun j _ => frobInner_smul_right_plt _ _ _
  have h2 : (∑ i : TorusSite n,
      frobInner (∑ j : TorusSite n, (torusK fam 0 n i j : ℂ) • X j) (X i ^ 3)) =
      ∑ i : TorusSite n, ∑ j : TorusSite n, torusK fam 0 n i j * frobInner (X i) (X j ^ 3) := by
    have ha : (∑ i : TorusSite n,
        frobInner (∑ j : TorusSite n, (torusK fam 0 n i j : ℂ) • X j) (X i ^ 3)) =
        ∑ i : TorusSite n, ∑ j : TorusSite n, torusK fam 0 n i j * frobInner (X j) (X i ^ 3) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frobInner_sum_left_plt]
      refine Finset.sum_congr rfl fun j _ => frobInner_smul_left_plt _ _ _
    rw [ha, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [torusK_symm hL fam 0 n j i]
  rw [h1, h2, torusK_zero_bilin_mat hL fam n (fun x => X x ^ 2) (fun x => X x ^ 2),
    torusK_zero_bilin_mat hL fam n X (fun x => X x ^ 3)]
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcx := chord_quartic_eq_matrix_square_cubic (X (x + stepX n)) (X x) (hX_skew _) (hX_skew _)
  have hcy := chord_quartic_eq_matrix_square_cubic (X (x + stepY n)) (X x) (hX_skew _) (hX_skew _)
  have had_sym : ∀ A B : Matrix (Fin N) (Fin N) ℂ, frobNormSq (matAd A B) = frobNormSq (matAd B A) := by
    intro A B
    have hneg : matAd A B = -matAd B A := by unfold matAd; abel
    rw [hneg]; unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [had_sym (X (x + stepX n)) (X x)] at hcx
  rw [had_sym (X (x + stepY n)) (X x)] at hcy
  change (frobNormSq (X (x + stepX n) ^ 2 - X x ^ 2) + frobNormSq (X (x + stepY n) ^ 2 - X x ^ 2)) / 8 +
      (frobInner (X (x + stepX n) - X x) (X (x + stepX n) ^ 3 - X x ^ 3) +
       frobInner (X (x + stepY n) - X x) (X (x + stepY n) ^ 3 - X x ^ 3)) / 6 = _
  linarith [hcx, hcy]

/-- Exact identification of the single-layer projected observation quartic sum with the
matrix-square + cubic + `-⟨R, P₃⟩` form of `physical_quartic_schur_square_identity`. -/
public theorem obs_chord_quartic_eq_O4 (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] {N : ℕ}
    (V : TorusSite m → Matrix (Fin N) (Fin N) ℂ)
    (X : TorusSite (m * L) → Matrix (Fin N) (Fin N) ℂ)
    (hV_skew : ∀ Y, (V Y)ᴴ = -V Y)
    (hX_skew : ∀ x, (X x)ᴴ = -X x) :
    let Q := torusQ smoothL5Profile1D L m
    let matQ : (TorusSite (m * L) → Matrix (Fin N) (Fin N) ℂ) →
        (TorusSite m → Matrix (Fin N) (Fin N) ℂ) :=
      fun F Y => ∑ i : TorusSite (m * L), (Q Y i : ℂ) • F i
    let μ := matQ X
    let R : TorusSite m → Matrix (Fin N) (Fin N) ℂ := fun Y => V Y - μ Y
    let P3 : TorusSite m → Matrix (Fin N) (Fin N) ℂ := fun Y =>
      ((1 / 6 : ℝ) : ℂ) • matQ (fun i => X i ^ 3) Y -
      ((1 / 2 : ℝ) : ℂ) • (matQ (fun i => X i ^ 2) Y * μ Y) +
      ((1 / 3 : ℝ) : ℂ) • μ Y ^ 3
    (1 / 2 : ℝ) * ∑ Y : TorusSite m,
      obsChordQuarticPoly spec.b_wt (V Y)
        (fun p => X (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                     ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))) =
    (∑ Y : TorusSite m, frobNormSq (V Y ^ 2 - μ Y ^ 2)) / 8 +
    (∑ Y : TorusSite m, frobInner (R Y) (V Y ^ 3 - μ Y ^ 3)) / 6 -
    ∑ Y : TorusSite m, frobInner (R Y) (P3 Y) := by
  intro Q matQ μ R P3
  have hmatQ_eq : ∀ (F : TorusSite (m * L) → Matrix (Fin N) (Fin N) ℂ) (Y : TorusSite m),
      matQ F Y = ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
        F (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
           ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) := by
    intro F Y
    ext a b
    simp only [matQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hre := torusQ_apply_eq hL m Y (fun i => (F i a b).re)
    have him := torusQ_apply_eq hL m Y (fun i => (F i a b).im)
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]
      refine Finset.sum_congr rfl fun p _ => by rw [hbwt p]
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [him]
      refine Finset.sum_congr rfl fun p _ => by rw [hbwt p]
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hμ_eq : (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
      X (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
         ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))) = μ Y := (hmatQ_eq X Y).symm
  have hμ_skew : (μ Y)ᴴ = -μ Y := by
    rw [← hμ_eq, Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX_skew _, smul_neg]
  have hP3_eq : blockProjCubicRaw spec.b_wt
      (fun p => X (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                   ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))) = P3 Y := by
    unfold blockProjCubicRaw
    dsimp only [P3]
    rw [hμ_eq, ← hmatQ_eq (fun i => X i ^ 2) Y, ← hmatQ_eq (fun i => X i ^ 3) Y, Matrix.smul_mul]
  have hch := chord_quartic_eq_matrix_square_cubic (V Y) (μ Y) (hV_skew Y) hμ_skew
  unfold obsChordQuarticPoly
  dsimp only [R]
  rw [hμ_eq, hP3_eq]
  linarith [hch]

/-- Exact single-layer Schur quartic + Haar increment `Δ_r(V, X)` at layer `r : Fin s`
(chronological step `h = s - 1 - r`, coarse torus `n_c = torusDim m L r`, fine torus `n_f = n_c * L`). -/
public noncomputable def stepSchurDelta (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ)
    (r : Fin s)
    (V : TorusSite (torusDim m L r.castSucc.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (X : TorusSite (torusDim m L r.succ.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  let m_c := torusDim m L r.castSucc.val
  let h := s - 1 - r.val
  let K := torusK fam h (m_c * L)
  let Q := torusQ smoothL5Profile1D L m_c
  let P := torusP fam h m_c
  let A : TorusSite (m_c * L) → TorusSite (m_c * L) → ℝ :=
    fun i j => K i j + ∑ w : TorusSite m_c, Q w i * Q w j
  let matQ : (TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    fun F y => ∑ i : TorusSite (m_c * L), (Q y i : ℂ) • F i
  let matP : (TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    fun G i => ∑ y : TorusSite m_c, (P i y : ℂ) • G y
  let matA : (TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    fun F i => ∑ j : TorusSite (m_c * L), (A i j : ℂ) • F j
  let Z : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i => X i - matP V i
  let μ := matQ X
  let R : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun y => V y - μ y
  let D : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i => X i ^ 2 - matP (fun y => V y ^ 2) i
  let S : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => matQ (fun i => X i ^ 2) y - μ y ^ 2
  ((∑ i : TorusSite (m_c * L), frobInner (D i) (matA D i)) +
    2 * (∑ y : TorusSite m_c, frobInner (R y ^ 2) (S y)) -
    (∑ y : TorusSite m_c, frobNormSq (S y))) / 8 +
  (∑ i : TorusSite (m_c * L), frobInner (matA Z i) (X i ^ 3 - matP (fun y => V y ^ 3) i)) / 6 +
  (M.cG / 24) * ∑ i : TorusSite (m_c * L), frobNormSq (X i)

/-- **Exact Pointwise Multi-Layer Telescope Identity (`v1.tex §4`):**
for EVERY `m ≥ 1`, `s : ℕ`, skew-Hermitian orthonormal frame `T`, and EVERY `z : Fin D → ℝ`:
`-(J₂(z) - (1/2) V₄(z)) = (E₄(0, X₀) + (c_G/24) ∑_y ‖X₀(y)‖²) + ∑_{r : Fin s} stepSchurDelta(X_r, X_{r+1})`
identically! -/
public theorem multilayer_neg_J2_half_V4_telescope_eq
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (z : Fin D → ℝ) :
    let X : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x : ℂ) • T a
    let J2 : ℝ := -(M.cG / 24) * ∑ i : Fin D, z i ^ 2
    let V4 : ℝ := multiLayerQuarticPoly M spec m s X;
    -(J2 - (1 / 2 : ℝ) * V4) =
      (layerQuarticE4 fam m s 0 (X 0) +
        (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X 0 y)) +
      ∑ r : Fin s, stepSchurDelta M fam m s r (X r.castSucc) (X r.succ) := by
  intro X J2 V4
  have hX_skew : ∀ (r : Fin (s + 1)) (x : TorusSite (torusDim m L r.val)), (X r x)ᴴ = -X r x :=
    fun r x => span_skew_plt T hskew _
  -- Step 1: `-J2 = (M.cG / 24) * ((∑ y, ‖X 0 y‖²) + ∑ r : Fin s, ∑ x, ‖X r.succ x‖²)`
  have hJ2_eq : -J2 =
      (M.cG / 24) * (∑ y : TorusSite m, frobNormSq (X 0 y)) +
      ∑ r : Fin s, (M.cG / 24) * ∑ x : TorusSite (torusDim m L r.succ.val), frobNormSq (X r.succ x) := by
    have hsum_z : ∑ i : Fin D, z i ^ 2 =
        ∑ r : Fin (s + 1), ∑ x : TorusSite (torusDim m L r.val), frobNormSq (X r x) := by
      have hparse : ∀ (r : Fin (s + 1)) (x : TorusSite (torusDim m L r.val)),
          frobNormSq (X r x) = ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r x) ^ 2 :=
        fun r x => frobNormSq_span_parseval_plt T horth _
      simp_rw [hparse]
      rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type_right]
      have hswap : (∑ r : Fin (s + 1), ∑ x : TorusSite (torusDim m L r.val), ∑ a : Fin M.dim,
            (extendPinnedScalar (fun p => z (eIdx (p, a))) r x) ^ 2) =
          ∑ a : Fin M.dim, ∑ p : MultiLayerSite m L s,
            (extendPinnedScalar (fun q => z (eIdx (q, a))) p.1 p.2) ^ 2 := by
        calc _ = ∑ r : Fin (s + 1), ∑ a : Fin M.dim, ∑ x : TorusSite (torusDim m L r.val),
                (extendPinnedScalar (fun p => z (eIdx (p, a))) r x) ^ 2 :=
              Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = ∑ a : Fin M.dim, ∑ r : Fin (s + 1), ∑ x : TorusSite (torusDim m L r.val),
                (extendPinnedScalar (fun p => z (eIdx (p, a))) r x) ^ 2 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ =>
                (Fintype.sum_sigma (fun p : MultiLayerSite m L s =>
                  (extendPinnedScalar (fun q => z (eIdx (q, a))) p.1 p.2) ^ 2)).symm
      rw [hswap]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h0 : extendPinnedScalar (fun q => z (eIdx (q, a))) 0 (0 : TorusSite m) = 0 := by
        unfold extendPinnedScalar
        split_ifs with h
        · rfl
        · exact absurd ⟨rfl, rfl⟩ h
      symm
      rw [← Finset.add_sum_erase Finset.univ
        (fun p : MultiLayerSite m L s => (extendPinnedScalar (fun q => z (eIdx (q, a))) p.1 p.2) ^ 2)
        (Finset.mem_univ (⟨0, (0 : TorusSite m)⟩ : MultiLayerSite m L s))]
      have hzero : (extendPinnedScalar (fun q => z (eIdx (q, a))) 0 (0 : TorusSite m)) ^ 2 = 0 := by
        rw [h0]; ring
      rw [hzero, zero_add]
      symm
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · rintro ⟨⟨r, x⟩, hp⟩ _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h
        apply hp
        have h1 : r = 0 := congrArg Sigma.fst h
        subst h1
        have h2 : x = (0 : TorusSite m) := eq_of_heq (Sigma.mk.inj h).2
        exact ⟨rfl, h2⟩
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · rintro ⟨r, x⟩ hp
        have hne := (Finset.mem_erase.mp hp).1
        refine ⟨⟨⟨r, x⟩, fun ⟨h1, h2⟩ => hne ?_⟩, Finset.mem_univ _, rfl⟩
        dsimp only at h1 h2
        subst h1
        exact Sigma.ext rfl (heq_of_eq h2)
      · intro p _
        unfold extendPinnedScalar
        have hnot : ¬ (p.1.1 = 0 ∧ p.1.2 = 0) := p.2
        simp [hnot]
    dsimp only [J2]
    rw [neg_mul, neg_neg, hsum_z, Fin.sum_univ_succ, mul_add]
    congr 1
    exact Finset.mul_sum _ _ _
  -- Step 2: `(1 / 2) * V4 = E4 (Fin.last s) + ∑ r : Fin s, O4 r`
  have hV4_eq : (1 / 2 : ℝ) * V4 =
      layerQuarticE4 fam m s (Fin.last s) (X (Fin.last s)) +
      ∑ r : Fin s,
        let m_c := torusDim m L r.castSucc.val
        let Q := torusQ smoothL5Profile1D L m_c
        let matQ : (TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
            (TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
          fun F Y => ∑ i : TorusSite (m_c * L), (Q Y i : ℂ) • F i
        let μ := matQ (X r.succ)
        let R := fun Y => X r.castSucc Y - μ Y
        let P3 := fun Y =>
          ((1 / 6 : ℝ) : ℂ) • matQ (fun i => X r.succ i ^ 3) Y -
          ((1 / 2 : ℝ) : ℂ) • (matQ (fun i => X r.succ i ^ 2) Y * μ Y) +
          ((1 / 3 : ℝ) : ℂ) • μ Y ^ 3
        ((∑ Y : TorusSite m_c, frobNormSq (X r.castSucc Y ^ 2 - μ Y ^ 2)) / 8 +
         (∑ Y : TorusSite m_c, frobInner (R Y) (X r.castSucc Y ^ 3 - μ Y ^ 3)) / 6 -
         ∑ Y : TorusSite m_c, frobInner (R Y) (P3 Y)) := by
    dsimp only [V4]; unfold multiLayerQuarticPoly
    rw [mul_add, ← mul_assoc, show (1 / 2 : ℝ) * -(1 / 12 : ℝ) = -(1 / 24 : ℝ) by norm_num,
      ← micro_bond_quartic_eq_E4_last hL fam m s (X (Fin.last s)) (hX_skew (Fin.last s)),
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ =>
      obs_chord_quartic_eq_O4 M hL spec hbwt (torusDim m L r.castSucc.val)
        (X r.castSucc) (X r.succ) (hX_skew r.castSucc) (hX_skew r.succ)
  -- Step 3: Telescope `E4 (Fin.last s) - E4 0 = ∑ r : Fin s, (E4 r.succ - E4 r.castSucc)`
  have htel : layerQuarticE4 fam m s (Fin.last s) (X (Fin.last s)) -
      layerQuarticE4 fam m s 0 (X 0) =
      ∑ r : Fin s, (layerQuarticE4 fam m s r.succ (X r.succ) -
        layerQuarticE4 fam m s r.castSucc (X r.castSucc)) := by
    let g : ℕ → ℝ := fun k =>
      if hk : k < s + 1 then layerQuarticE4 fam m s ⟨k, hk⟩ (X ⟨k, hk⟩) else 0
    have h1 := Finset.sum_range_sub g s
    rw [← Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) s] at h1
    have hLHS : g s - g 0 = layerQuarticE4 fam m s (Fin.last s) (X (Fin.last s)) -
        layerQuarticE4 fam m s 0 (X 0) := by
      dsimp only [g]
      have hs : s < s + 1 := Nat.lt_succ_self s
      have h0 : 0 < s + 1 := Nat.zero_lt_succ s
      simp only [hs, h0, ↓reduceDIte]; rfl
    rw [← hLHS, ← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [g]
    have h1r : r.val + 1 < s + 1 := Nat.succ_lt_succ r.isLt
    have h2r : r.val < s + 1 := Nat.lt_succ_of_lt r.isLt
    simp only [h1r, h2r, ↓reduceDIte]; rfl
  -- Step 4: Match each layer `r : Fin s` via `physical_quartic_schur_square_identity`!
  have hstep : ∀ r : Fin s,
      (layerQuarticE4 fam m s r.succ (X r.succ) - layerQuarticE4 fam m s r.castSucc (X r.castSucc)) +
      (let m_c := torusDim m L r.castSucc.val
       let Q := torusQ smoothL5Profile1D L m_c
       let matQ : (TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
           (TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
         fun F Y => ∑ i : TorusSite (m_c * L), (Q Y i : ℂ) • F i
       let μ := matQ (X r.succ)
       let R := fun Y => X r.castSucc Y - μ Y
       let P3 := fun Y =>
         ((1 / 6 : ℝ) : ℂ) • matQ (fun i => X r.succ i ^ 3) Y -
         ((1 / 2 : ℝ) : ℂ) • (matQ (fun i => X r.succ i ^ 2) Y * μ Y) +
         ((1 / 3 : ℝ) : ℂ) • μ Y ^ 3
       ((∑ Y : TorusSite m_c, frobNormSq (X r.castSucc Y ^ 2 - μ Y ^ 2)) / 8 +
        (∑ Y : TorusSite m_c, frobInner (R Y) (X r.castSucc Y ^ 3 - μ Y ^ 3)) / 6 -
        ∑ Y : TorusSite m_c, frobInner (R Y) (P3 Y))) +
      (M.cG / 24) * ∑ x : TorusSite (torusDim m L r.succ.val), frobNormSq (X r.succ x) =
      stepSchurDelta M fam m s r (X r.castSucc) (X r.succ) := by
    intro r
    let m_c := torusDim m L r.castSucc.val
    let h := s - 1 - r.val
    have hr_succ : s - r.succ.val = h := by
      change s - (r.val + 1) = s - 1 - r.val; omega
    have hr_cast : s - r.castSucc.val = h + 1 := by
      change s - r.val = s - 1 - r.val + 1; omega
    have hid := physical_quartic_schur_square_identity
      (torusK fam h (m_c * L)) (torusQ smoothL5Profile1D L m_c) (torusP fam h m_c)
      (torusK_symm hL fam h (m_c * L)) (torus_AP_eq_Qstar hL fam h m_c)
      (X r.succ) (X r.castSucc) (hX_skew r.succ) (hX_skew r.castSucc)
    have hK'_eq : (fun y w : TorusSite m_c =>
        (if y = w then (1 : ℝ) else 0) -
          ∑ i : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c y i * torusP fam h m_c i w) =
        torusK fam (h + 1) m_c := by
      funext y w; exact torus_I_sub_QP_eq_Knext hL fam h m_c y w
    have hE_succ : layerQuarticE4 fam m s r.succ (X r.succ) =
        (∑ i : TorusSite (m_c * L),
          frobInner (X r.succ i ^ 2) (∑ j : TorusSite (m_c * L),
            (torusK fam h (m_c * L) i j : ℂ) • X r.succ j ^ 2)) / 8 +
        (∑ i : TorusSite (m_c * L),
          frobInner (∑ j : TorusSite (m_c * L),
            (torusK fam h (m_c * L) i j : ℂ) • X r.succ j) (X r.succ i ^ 3)) / 6 := by
      unfold layerQuarticE4; simp only [hr_succ]; rfl
    have hE_cast : layerQuarticE4 fam m s r.castSucc (X r.castSucc) =
        (∑ y : TorusSite m_c,
          frobInner (X r.castSucc y ^ 2) (∑ w : TorusSite m_c,
            (torusK fam (h + 1) m_c y w : ℂ) • X r.castSucc w ^ 2)) / 8 +
        (∑ y : TorusSite m_c,
          frobInner (∑ w : TorusSite m_c,
            (torusK fam (h + 1) m_c y w : ℂ) • X r.castSucc w) (X r.castSucc y ^ 3)) / 6 := by
      unfold layerQuarticE4; simp only [hr_cast]; rfl
    dsimp only [] at hid
    simp_rw [torus_I_sub_QP_eq_Knext hL fam h m_c] at hid
    rw [hE_succ, hE_cast]
    unfold stepSchurDelta
    dsimp only [m_c, h] at hid ⊢
    congr 1
    rw [sub_add_eq_add_sub]
    exact hid
  have hsum_step : ∑ r : Fin s, stepSchurDelta M fam m s r (X r.castSucc) (X r.succ) =
      (∑ r : Fin s, (layerQuarticE4 fam m s r.succ (X r.succ) -
        layerQuarticE4 fam m s r.castSucc (X r.castSucc))) +
      (∑ r : Fin s,
        let m_c := torusDim m L r.castSucc.val
        let Q := torusQ smoothL5Profile1D L m_c
        let matQ : (TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
            (TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
          fun F Y => ∑ i : TorusSite (m_c * L), (Q Y i : ℂ) • F i
        let μ := matQ (X r.succ)
        let R := fun Y => X r.castSucc Y - μ Y
        let P3 := fun Y =>
          ((1 / 6 : ℝ) : ℂ) • matQ (fun i => X r.succ i ^ 3) Y -
          ((1 / 2 : ℝ) : ℂ) • (matQ (fun i => X r.succ i ^ 2) Y * μ Y) +
          ((1 / 3 : ℝ) : ℂ) • μ Y ^ 3
        ((∑ Y : TorusSite m_c, frobNormSq (X r.castSucc Y ^ 2 - μ Y ^ 2)) / 8 +
         (∑ Y : TorusSite m_c, frobInner (R Y) (X r.castSucc Y ^ 3 - μ Y ^ 3)) / 6 -
         ∑ Y : TorusSite m_c, frobInner (R Y) (P3 Y))) +
      ∑ r : Fin s, (M.cG / 24) * ∑ x : TorusSite (torusDim m L r.succ.val), frobNormSq (X r.succ x) := by
    simp_rw [← hstep, Finset.sum_add_distrib]
  have hneg : -(J2 - (1 / 2 : ℝ) * V4) = -J2 + (1 / 2 : ℝ) * V4 := by ring
  linarith [hneg, hJ2_eq, hV4_eq, htel, hsum_step]

/-! ### 2. General Gaussian Change-of-Variables, Block-Split Conditioning & `D₄` Symmetry -/

private lemma multiLayerFullMatrix_dotProduct_eq_plt {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (z : Fin D → ℝ) :
    dotProduct z ((multiLayerFullMatrix spec m s eIdx) *ᵥ z) =
      ∑ a : Fin M.dim,
        dotProduct (fun p => z (eIdx (p, a)))
          ((multiLayerScalarMatrix spec m s) *ᵥ (fun p => z (eIdx (p, a)))) := by
  unfold dotProduct Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp eIdx]
  have hpt : ∀ x : MultiLayerUnpinnedSite m L s × Fin M.dim,
      (∑ j : Fin D, multiLayerFullMatrix spec m s eIdx (eIdx x) j * z j) =
        ∑ y : MultiLayerUnpinnedSite m L s × Fin M.dim,
          (if x.2 = y.2 then multiLayerScalarMatrix spec m s x.1 y.1 else 0) * z (eIdx y) := by
    intro x; rw [← Equiv.sum_comp eIdx]
    refine Finset.sum_congr rfl fun y _ => ?_
    change tensorIdMat (multiLayerScalarMatrix spec m s) M.dim (eIdx.symm (eIdx x)) (eIdx.symm (eIdx y)) * z (eIdx y) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  have hrew : (∑ x : MultiLayerUnpinnedSite m L s × Fin M.dim,
        z (eIdx x) * ∑ j : Fin D, multiLayerFullMatrix spec m s eIdx (eIdx x) j * z j) =
      ∑ x : MultiLayerUnpinnedSite m L s × Fin M.dim,
        z (eIdx x) * ∑ y : MultiLayerUnpinnedSite m L s × Fin M.dim,
          (if x.2 = y.2 then multiLayerScalarMatrix spec m s x.1 y.1 else 0) * z (eIdx y) :=
    Finset.sum_congr rfl fun x _ => congrArg (z (eIdx x) * ·) (hpt x)
  rw [hrew, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun q _ => by simp
  · intro b _ hba
    refine Finset.sum_eq_zero fun q _ => ?_
    have hne : a ≠ b := hba.symm
    simp only [hne, ↓reduceIte, zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma continuous_gaussDensity_plt {D : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ) :
    Continuous (gaussDensity Q) := by
  unfold gaussDensity dotProduct Matrix.mulVec
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j))))

/-- Exact change-of-variables formula for `centeredGaussProb` under any `ℝ`-linear equivalence
`E : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ)` intertwining the quadratic forms `Q` and `B`. -/
public theorem centeredGaussProb_linearEquiv_integral {D : ℕ}
    (Q B : Matrix (Fin D) (Fin D) ℝ)
    (hQ : Q.IsHermitian) (cQ : ℝ) (hcQ : 0 < cQ)
    (hQ_lo : ∀ z : Fin D → ℝ, cQ * (∑ i, z i ^ 2) ≤ dotProduct z (Q *ᵥ z))
    (hB : B.IsHermitian) (cB : ℝ) (hcB : 0 < cB)
    (hB_lo : ∀ w : Fin D → ℝ, cB * (∑ i, w i ^ 2) ≤ dotProduct w (B *ᵥ w))
    (E : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ))
    (hquad : ∀ z : Fin D → ℝ, dotProduct z (Q *ᵥ z) = dotProduct (E z) (B *ᵥ (E z)))
    (F : (Fin D → ℝ) → ℝ) (hFm : AEStronglyMeasurable F volume) :
    ∫ z : Fin D → ℝ, F (E z) ∂(centeredGaussProb Q) =
      ∫ w : Fin D → ℝ, F w ∂(centeredGaussProb B) := by
  have hZQ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ cQ hcQ hQ_lo).2.1
  have hZB_pos : 0 < gaussZ B := (gaussZ_exact_formula B hB cB hcB hB_lo).2.1
  have hmeasQ : Measurable (fun z : Fin D → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_gaussDensity_plt Q).div_const _).measurable
  have hmeasB : Measurable (fun w : Fin D → ℝ => ENNReal.ofReal (gaussDensity B w / gaussZ B)) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_gaussDensity_plt B).div_const _).measurable
  rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeasQ
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeasB
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hgdQ_nn : ∀ z : Fin D → ℝ, 0 ≤ gaussDensity Q z / gaussZ Q := fun z =>
    div_nonneg (Real.exp_pos _).le hZQ_pos.le
  have hgdB_nn : ∀ w : Fin D → ℝ, 0 ≤ gaussDensity B w / gaussZ B := fun w =>
    div_nonneg (Real.exp_pos _).le hZB_pos.le
  simp_rw [ENNReal.toReal_ofReal (hgdQ_nn _),
    ENNReal.toReal_ofReal (hgdB_nn _), smul_eq_mul,
    show ∀ (a b c : ℝ), a / b * c = (c * a) / b from fun a b c => by ring, integral_div]
  let eL : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
    E.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet_ne : LinearMap.det E.symm.toLinearMap ≠ 0 := by
    intro h0
    have h1 : LinearMap.det (E.toLinearMap.comp E.symm.toLinearMap) = 1 := by
      have : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, mul_zero] at h1
    exact zero_ne_one h1
  let c_jac : ℝ := |LinearMap.det E.symm.toLinearMap|
  have hcjac_pos : 0 < c_jac := abs_pos.mpr hdet_ne
  have hmap : Measure.map eL (volume : Measure (Fin D → ℝ)) =
      ENNReal.ofReal c_jac • (volume : Measure (Fin D → ℝ)) := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply eL.measurable hs, Measure.smul_apply, smul_eq_mul]
    exact Measure.addHaar_preimage_linearEquiv volume E s
  have hgd : ∀ z : Fin D → ℝ, gaussDensity Q z = gaussDensity B (E z) := fun z => by
    unfold gaussDensity; rw [hquad z]
  have hcov : ∀ G : (Fin D → ℝ) → ℝ, AEStronglyMeasurable G volume →
      ∫ z : Fin D → ℝ, G (E z) = c_jac * ∫ w : Fin D → ℝ, G w := by
    intro G hGm
    have hGm' : AEStronglyMeasurable G (Measure.map eL volume) := by
      rw [hmap]; exact hGm.smul_measure _
    have h1 := MeasureTheory.integral_map eL.measurable.aemeasurable hGm'
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hcjac_pos.le, smul_eq_mul] at h1
    exact h1.symm
  have hnum := hcov (fun w => F w * gaussDensity B w)
    (hFm.mul (continuous_gaussDensity_plt B).aestronglyMeasurable)
  have hden := hcov (gaussDensity B) (continuous_gaussDensity_plt B).aestronglyMeasurable
  have hZQ_eq : gaussZ Q = c_jac * gaussZ B := by
    unfold gaussZ; simp_rw [hgd]; exact hden
  simp_rw [hgd]
  rw [hnum, hZQ_eq, mul_div_mul_left _ _ hcjac_pos.ne']

/-- Exact block-diagonal Gaussian conditioning formula under an `ℝ`-linear equivalence
`E : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D₁ → ℝ) × (Fin D₂ → ℝ)` splitting `Q` into `B₁ ⊕ B₂`. -/
public theorem centeredGaussProb_linearSplit_integral {D D₁ D₂ : ℕ} (hD : D₁ + D₂ = D)
    (Q : Matrix (Fin D) (Fin D) ℝ)
    (hQ : Q.IsHermitian) (cQ : ℝ) (hcQ : 0 < cQ)
    (hQ_lo : ∀ z : Fin D → ℝ, cQ * (∑ i, z i ^ 2) ≤ dotProduct z (Q *ᵥ z))
    (B₁ : Matrix (Fin D₁) (Fin D₁) ℝ)
    (hB₁ : B₁.IsHermitian) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hB₁_lo : ∀ u : Fin D₁ → ℝ, c₁ * (∑ i, u i ^ 2) ≤ dotProduct u (B₁ *ᵥ u))
    (B₂ : Matrix (Fin D₂) (Fin D₂) ℝ)
    (hB₂ : B₂.IsHermitian) (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hB₂_lo : ∀ v : Fin D₂ → ℝ, c₂ * (∑ i, v i ^ 2) ≤ dotProduct v (B₂ *ᵥ v))
    (E : (Fin D → ℝ) ≃ₗ[ℝ] ((Fin D₁ → ℝ) × (Fin D₂ → ℝ)))
    (hquad : ∀ z : Fin D → ℝ,
      dotProduct z (Q *ᵥ z) =
        dotProduct (E z).1 (B₁ *ᵥ (E z).1) + dotProduct (E z).2 (B₂ *ᵥ (E z).2))
    (F : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ)
    (hF_int : Integrable (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      F p.1 p.2 * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2)) (volume.prod volume)) :
    ∫ z : Fin D → ℝ, F (E z).1 (E z).2 ∂(centeredGaussProb Q) =
      ∫ u : Fin D₁ → ℝ, (∫ v : Fin D₂ → ℝ, F u v ∂(centeredGaussProb B₂)) ∂(centeredGaussProb B₁) := by
  have hZQ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ cQ hcQ hQ_lo).2.1
  have hZ1_pos : 0 < gaussZ B₁ := (gaussZ_exact_formula B₁ hB₁ c₁ hc₁ hB₁_lo).2.1
  have hZ2_pos : 0 < gaussZ B₂ := (gaussZ_exact_formula B₂ hB₂ c₂ hc₂ hB₂_lo).2.1
  -- Build measure-preserving `eSumM : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) ≃ᵐ (Fin D → ℝ)`
  let eFinSum : Fin D₁ ⊕ Fin D₂ ≃ Fin D := finSumFinEquiv.trans (finCongr hD)
  let eSum : ((Fin D₁ → ℝ) × (Fin D₂ → ℝ)) ≃ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun p i => match eFinSum.symm i with | Sum.inl j => p.1 j | Sum.inr k => p.2 k
      invFun := fun y => (fun j => y (eFinSum (Sum.inl j)), fun k => y (eFinSum (Sum.inr k)))
      map_add' := fun p₁ p₂ => by funext i; cases h : eFinSum.symm i <;> simp [h]
      map_smul' := fun c p => by funext i; cases h : eFinSum.symm i <;> simp [h]
      left_inv := fun ⟨u, v⟩ => by ext j <;> simp [Equiv.symm_apply_apply]
      right_inv := fun y => by
        funext i
        cases h : eFinSum.symm i with
        | inl j =>
          have hi : eFinSum (Sum.inl j) = i := by rw [← h, Equiv.apply_symm_apply]
          dsimp only; rw [h]; exact congrArg y hi
        | inr k =>
          have hi : eFinSum (Sum.inr k) = i := by rw [← h, Equiv.apply_symm_apply]
          dsimp only; rw [h]; exact congrArg y hi }
  let eSumM : ((Fin D₁ → ℝ) × (Fin D₂ → ℝ)) ≃ᵐ (Fin D → ℝ) :=
    eSum.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp_sum : MeasurePreserving eSumM
      ((volume : Measure (Fin D₁ → ℝ)).prod (volume : Measure (Fin D₂ → ℝ)))
      (volume : Measure (Fin D → ℝ)) := by
    refine ⟨eSumM.measurable, ?_⟩
    change Measure.map eSumM (volume.prod volume) = Measure.pi fun _ : Fin D => (volume : Measure ℝ)
    refine (Measure.pi_eq (μ := fun _ : Fin D => (volume : Measure ℝ)) fun s' hs' => ?_).symm
    rw [Measure.map_apply eSumM.measurable (MeasurableSet.univ_pi hs')]
    have hpre : eSumM ⁻¹' Set.univ.pi s' =
        (Set.univ.pi (fun j : Fin D₁ => s' (eFinSum (Sum.inl j)))) ×ˢ
        (Set.univ.pi (fun k : Fin D₂ => s' (eFinSum (Sum.inr k)))) := by
      ext ⟨u, v⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h; constructor
        · intro j
          have hj := h (eFinSum (Sum.inl j))
          have hs : eFinSum.symm (eFinSum (Sum.inl j)) = Sum.inl j := Equiv.symm_apply_apply _ _
          change (match eFinSum.symm (eFinSum (Sum.inl j)) with | Sum.inl a => u a | Sum.inr b => v b) ∈ _ at hj
          rwa [hs] at hj
        · intro k
          have hk := h (eFinSum (Sum.inr k))
          have hs : eFinSum.symm (eFinSum (Sum.inr k)) = Sum.inr k := Equiv.symm_apply_apply _ _
          change (match eFinSum.symm (eFinSum (Sum.inr k)) with | Sum.inl a => u a | Sum.inr b => v b) ∈ _ at hk
          rwa [hs] at hk
      · rintro ⟨h1, h2⟩ i
        change (match eFinSum.symm i with | Sum.inl a => u a | Sum.inr b => v b) ∈ s' i
        cases h : eFinSum.symm i with
        | inl j =>
          have hi : eFinSum (Sum.inl j) = i := by rw [← h, Equiv.apply_symm_apply]
          rw [← hi]; exact h1 j
        | inr k =>
          have hi : eFinSum (Sum.inr k) = i := by rw [← h, Equiv.apply_symm_apply]
          rw [← hi]; exact h2 k
    rw [hpre, Measure.prod_prod]
    change (Measure.pi fun _ : Fin D₁ => (volume : Measure ℝ)) _ *
      (Measure.pi fun _ : Fin D₂ => (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi, Measure.pi_pi]
    change (∏ j : Fin D₁, (fun i : Fin D₁ ⊕ Fin D₂ => volume (s' (eFinSum i))) (Sum.inl j)) *
        (∏ k : Fin D₂, (fun i : Fin D₁ ⊕ Fin D₂ => volume (s' (eFinSum i))) (Sum.inr k)) = _
    rw [← Fintype.prod_sum_type (fun i : Fin D₁ ⊕ Fin D₂ => volume (s' (eFinSum i)))]
    exact Equiv.prod_comp eFinSum (fun i => volume (s' i))
  let L_eq : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ) := E.trans eSum
  let eL : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
    L_eq.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet_ne : LinearMap.det L_eq.symm.toLinearMap ≠ 0 := by
    intro h0
    have h1 : LinearMap.det (L_eq.toLinearMap.comp L_eq.symm.toLinearMap) = 1 := by
      have : L_eq.toLinearMap.comp L_eq.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, mul_zero] at h1
    exact zero_ne_one h1
  let c_jac : ℝ := |LinearMap.det L_eq.symm.toLinearMap|
  have hcjac_pos : 0 < c_jac := abs_pos.mpr hdet_ne
  have hmap_L : Measure.map eL (volume : Measure (Fin D → ℝ)) =
      ENNReal.ofReal c_jac • (volume : Measure (Fin D → ℝ)) := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply eL.measurable hs, Measure.smul_apply, smul_eq_mul]
    exact Measure.addHaar_preimage_linearEquiv volume L_eq s
  have hjac : ∀ H : ((Fin D₁ → ℝ) × (Fin D₂ → ℝ)) → ℝ,
      AEStronglyMeasurable H (volume.prod volume) →
      ∫ z : Fin D → ℝ, H (E z) = c_jac * ∫ p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ), H p ∂(volume.prod volume) := by
    intro H hHm
    let G : (Fin D → ℝ) → ℝ := fun y => H (eSumM.symm y)
    have hGm : AEStronglyMeasurable G volume := hHm.comp_measurePreserving hmp_sum.symm
    have hGm' : AEStronglyMeasurable G (Measure.map eL volume) := by
      rw [hmap_L]; exact hGm.smul_measure _
    have h1 := MeasureTheory.integral_map eL.measurable.aemeasurable hGm'
    rw [hmap_L, integral_smul_measure, ENNReal.toReal_ofReal hcjac_pos.le, smul_eq_mul] at h1
    have h2 : ∫ y : Fin D → ℝ, G y = ∫ p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ), H p ∂(volume.prod volume) := by
      rw [← hmp_sum.integral_comp' (g := G)]
      congr 1; funext p; simp [G]
    have h3 : (fun z : Fin D → ℝ => G (eL z)) = fun z => H (E z) := by
      funext z; simp [G, eL, eSumM, L_eq]
    rw [← h3, ← h1, h2]
  have hgd : ∀ z : Fin D → ℝ, gaussDensity Q z = gaussDensity B₁ (E z).1 * gaussDensity B₂ (E z).2 := by
    intro z; unfold gaussDensity; rw [hquad z, mul_add, Real.exp_add]
  have hgd_int_of : ∀ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ), 0 < c →
      (∀ v : Fin N → ℝ, c * (∑ i, v i ^ 2) ≤ dotProduct v (M *ᵥ v)) →
      Integrable (gaussDensity M) volume := by
    intro N M c hc hlo
    have hprod_exp : ∀ {K : ℕ}, Integrable (fun v : Fin K → ℝ => ∏ i : Fin K, Real.exp (-(c / 2) * v i ^ 2)) volume := by
      intro K
      induction K with
      | zero =>
        simp only [Finset.univ_eq_empty, Finset.prod_empty]
        have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
          change IsFiniteMeasure (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ))
          infer_instance
        exact integrable_const 1
      | succ K ih =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℝ) 0
        have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin K → ℝ))) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => (volume : Measure ℝ)) 0
        have h1 : Integrable (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2)) volume :=
          integrable_exp_neg_mul_sq (half_pos hc)
        refine (hmp.integrable_comp_of_integrable (h1.mul_prod ih)).congr (Filter.Eventually.of_forall fun v => ?_)
        simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply]
        rw [Fin.prod_univ_succ]; rfl
    refine hprod_exp.mono' (continuous_gaussDensity_plt M).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have hgd_nn : 0 ≤ gaussDensity M v := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hgd_nn, ← Real.exp_sum, ← Finset.mul_sum]
    unfold gaussDensity
    exact Real.exp_le_exp.mpr (by have := hlo v; linarith)
  have hgd1_int : Integrable (gaussDensity B₁) volume := hgd_int_of B₁ c₁ hc₁ hB₁_lo
  have hgd2_int : Integrable (gaussDensity B₂) volume := hgd_int_of B₂ c₂ hc₂ hB₂_lo
  have hZQ_eq : gaussZ Q = c_jac * (gaussZ B₁ * gaussZ B₂) := by
    unfold gaussZ
    simp_rw [hgd]
    rw [hjac (fun p => gaussDensity B₁ p.1 * gaussDensity B₂ p.2)
      ((continuous_gaussDensity_plt B₁).comp continuous_fst |>.mul
        ((continuous_gaussDensity_plt B₂).comp continuous_snd)).aestronglyMeasurable]
    rw [MeasureTheory.integral_prod _ (hgd1_int.mul_prod hgd2_int)]
    simp_rw [integral_const_mul, integral_mul_const]
  have hmeasQ : Measurable (fun z : Fin D → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_gaussDensity_plt Q).div_const _).measurable
  have hmeas1 : Measurable (fun u : Fin D₁ → ℝ => ENNReal.ofReal (gaussDensity B₁ u / gaussZ B₁)) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_gaussDensity_plt B₁).div_const _).measurable
  have hmeas2 : Measurable (fun v : Fin D₂ → ℝ => ENNReal.ofReal (gaussDensity B₂ v / gaussZ B₂)) :=
    ENNReal.continuous_ofReal.measurable.comp ((continuous_gaussDensity_plt B₂).div_const _).measurable
  have hgdQ_nn : ∀ z : Fin D → ℝ, 0 ≤ gaussDensity Q z / gaussZ Q := fun z =>
    div_nonneg (Real.exp_pos _).le hZQ_pos.le
  have hgd1_nn : ∀ u : Fin D₁ → ℝ, 0 ≤ gaussDensity B₁ u / gaussZ B₁ := fun u =>
    div_nonneg (Real.exp_pos _).le hZ1_pos.le
  have hgd2_nn : ∀ v : Fin D₂ → ℝ, 0 ≤ gaussDensity B₂ v / gaussZ B₂ := fun v =>
    div_nonneg (Real.exp_pos _).le hZ2_pos.le
  rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeasQ
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hgdQ_nn _), smul_eq_mul,
    show ∀ (a b c : ℝ), a / b * c = (c * a) / b from fun a b c => by ring, integral_div]
  simp_rw [hgd]
  rw [hjac (fun p => F p.1 p.2 * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2)) hF_int.aestronglyMeasurable,
    hZQ_eq, mul_div_mul_left _ _ hcjac_pos.ne', MeasureTheory.integral_prod _ hF_int]
  -- Simplify RHS into the exact same iterated Lebesgue integral divided by `gaussZ B₁ * gaussZ B₂`!
  symm
  rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeas1
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hgd1_nn _), smul_eq_mul]
  have hinner : ∀ u : Fin D₁ → ℝ,
      gaussDensity B₁ u / gaussZ B₁ * (∫ v : Fin D₂ → ℝ, F u v ∂(centeredGaussProb B₂)) =
      (∫ v : Fin D₂ → ℝ, F u v * (gaussDensity B₁ u * gaussDensity B₂ v)) / (gaussZ B₁ * gaussZ B₂) := by
    intro u
    rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeas2
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hgd2_nn _), smul_eq_mul,
      show ∀ v, gaussDensity B₂ v / gaussZ B₂ * F u v = (F u v * gaussDensity B₂ v) / gaussZ B₂ from
        fun v => by ring, integral_div]
    rw [show gaussDensity B₁ u / gaussZ B₁ * ((∫ v, F u v * gaussDensity B₂ v) / gaussZ B₂) =
        (gaussDensity B₁ u * ∫ v, F u v * gaussDensity B₂ v) / (gaussZ B₁ * gaussZ B₂) by ring]
    rw [← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
  simp_rw [hinner, integral_div]

/-! #### Exact Conditional Schur Expectation of `stepSchurDelta` -/

/-- Exact degree-0 scalar constant `Const_r^(m)` produced by integrating out `Z_r` from
`stepSchurDelta` (after `physical_schur_combined_scalar` cancels both `Qᵀ Q` double sums). -/
public noncomputable def stepSchurConst (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ)
    (r : Fin s) : ℝ :=
  let m_c := torusDim m L r.castSucc.val
  let h := s - 1 - r.val
  let K := torusK fam h (m_c * L)
  let C := torusC fam h m_c
  let Q := torusQ smoothL5Profile1D L m_c
  let P := torusP fam h m_c
  let J := lieCasimirSqNorm T
  let W := lieAnticommSqSum T
  let u : TorusSite m_c → ℝ := fun y => ∑ i : TorusSite (m_c * L), Q y i * P i y
  let t : TorusSite m_c → ℝ := fun y => ∑ i : TorusSite (m_c * L), Q y i * C i i
  let v : TorusSite m_c → ℝ := fun y => ∑ i : TorusSite (m_c * L), Q y i * (P i y) ^ 2
  (J / 8) * ∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L), K i j * C i i * C j j +
  (W / 16) * ∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L), K i j * (C i j) ^ 2 -
  (W / 8) * ∑ i : TorusSite (m_c * L), C i i +
  ∑ y : TorusSite m_c, ((J / 8) * (4 * u y * t y - 3 * (u y) ^ 2) +
                        (W / 16) * (4 * v y - 3 * (u y) ^ 2))

/-- Exact degree-2 fresh quadratic functional `FreshQuad_r^(m)(V)` in the coarse field `V = X_r`
produced by integrating out `Z_r` from `stepSchurDelta`. -/
public noncomputable def stepSchurFreshQuad (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ)
    (r : Fin s)
    (V : TorusSite (torusDim m L r.castSucc.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  let m_c := torusDim m L r.castSucc.val
  let h := s - 1 - r.val
  let K := torusK fam h (m_c * L)
  let C := torusC fam h m_c
  let Q := torusQ smoothL5Profile1D L m_c
  let P := torusP fam h m_c
  let A : TorusSite (m_c * L) → TorusSite (m_c * L) → ℝ :=
    fun i j => K i j + ∑ w : TorusSite m_c, Q w i * Q w j
  let Y : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i => ∑ y : TorusSite m_c, (P i y : ℂ) • V y
  let D0 : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i => (Y i) ^ 2 - ∑ y : TorusSite m_c, (P i y : ℂ) • (V y) ^ 2
  let H : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i => (C i i : ℂ) • lieCasimirMat T
  let u : TorusSite m_c → ℝ := fun y => ∑ i : TorusSite (m_c * L), Q y i * P i y
  let t : TorusSite m_c → ℝ := fun y => ∑ i : TorusSite (m_c * L), Q y i * C i i
  let r_vec : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => V y - ∑ i : TorusSite (m_c * L), (Q y i : ℂ) • Y i
  let y_rel : TorusSite m_c → TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y i => Y i - ∑ j : TorusSite (m_c * L), (Q y j : ℂ) • Y j
  let S0 : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => ∑ i : TorusSite (m_c * L), (Q y i : ℂ) • (y_rel y i) ^ 2
  (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L), A i j * frobInner (D0 i) (H j)) / 4 -
  (1 / 16 : ℝ) * ∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L),
    A i j * C i j * lieAnticommBilin T (Y i - Y j) (Y i - Y j) +
  (1 / 8 : ℝ) * ∑ y : TorusSite m_c,
    (2 * (t y - u y) * frobInner ((r_vec y) ^ 2) (lieCasimirMat T) +
     2 * (2 * u y - t y) * frobInner (S0 y) (lieCasimirMat T) -
     2 * ∑ i : TorusSite (m_c * L), Q y i * P i y * lieAnticommBilin T (r_vec y) (y_rel y i) -
     ∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L),
       Q y i * Q y j * C i j * lieAnticommBilin T (y_rel y i) (y_rel y j))

/-- Exact degree-4 fresh quartic functional `FreshQuart_r^(m)(V)` in the coarse field `V = X_r`
produced by integrating out `Z_r` from `stepSchurDelta`. -/
public noncomputable def stepSchurFreshQuart (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ)
    (r : Fin s)
    (V : TorusSite (torusDim m L r.castSucc.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  let m_c := torusDim m L r.castSucc.val
  let h := s - 1 - r.val
  let K := torusK fam h (m_c * L)
  let Q := torusQ smoothL5Profile1D L m_c
  let P := torusP fam h m_c
  let A : TorusSite (m_c * L) → TorusSite (m_c * L) → ℝ :=
    fun i j => K i j + ∑ w : TorusSite m_c, Q w i * Q w j
  let Y : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i => ∑ y : TorusSite m_c, (P i y : ℂ) • V y
  let D0 : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i => (Y i) ^ 2 - ∑ y : TorusSite m_c, (P i y : ℂ) • (V y) ^ 2
  let r_vec : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => V y - ∑ i : TorusSite (m_c * L), (Q y i : ℂ) • Y i
  let y_rel : TorusSite m_c → TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y i => Y i - ∑ j : TorusSite (m_c * L), (Q y j : ℂ) • Y j
  let S0 : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => ∑ i : TorusSite (m_c * L), (Q y i : ℂ) • (y_rel y i) ^ 2
  (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L), A i j * frobInner (D0 i) (D0 j)) / 8 +
  (1 / 8 : ℝ) * ∑ y : TorusSite m_c, (2 * frobInner ((r_vec y) ^ 2) (S0 y) - frobNormSq (S0 y))

/-- Helper: Schur-coordinate index predicate separating layer `r`'s residual block from all other
Schur coordinates. -/
private def isSchurLayer {m L s : ℕ} [NeZero m] [NeZero L] (r : Fin s) :
    MultiLayerSchurIdx m L s → Prop
  | Sum.inl _ => False
  | Sum.inr ⟨r', _⟩ => r' = r

private instance isSchurLayer_dec {m L s : ℕ} [NeZero m] [NeZero L] (r : Fin s) :
    DecidablePred (isSchurLayer (m := m) (L := L) (s := s) r) := fun idx =>
  match idx with
  | Sum.inl _ => isFalse id
  | Sum.inr ⟨r', _⟩ => inferInstanceAs (Decidable (r' = r))

/-- Helper: `multiLayerSchurRecon` at layer `k ≤ r` depends ONLY on Schur coordinates with
`¬ isSchurLayer r`. -/
private lemma multiLayerSchurRecon_indep_of_layer {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ)
    (r : Fin s) (w₁ w₂ : MultiLayerSchurIdx m L s → ℝ)
    (hrest : ∀ idx, ¬ isSchurLayer r idx → w₁ idx = w₂ idx) :
    ∀ (k : ℕ) (hk : k ≤ r.val) (x : TorusSite (torusDim m L k)),
      multiLayerSchurRecon fam m s w₁ k (by omega) x =
      multiLayerSchurRecon fam m s w₂ k (by omega) x := by
  intro k
  induction k with
  | zero =>
    intro hk x
    unfold multiLayerSchurRecon
    split_ifs with hx
    · rfl
    · exact hrest (Sum.inl ⟨x, hx⟩) (by simp [isSchurLayer])
  | succ k ih =>
    intro hk x
    unfold multiLayerSchurRecon
    dsimp only
    have hnot : ¬ isSchurLayer r (Sum.inr ⟨⟨k, by omega⟩, x⟩) := by
      simp only [isSchurLayer]; intro heq
      have hv : k = r.val := congrArg Fin.val heq
      omega
    rw [hrest _ hnot]
    congr 1
    refine Finset.sum_congr rfl fun Y _ => by rw [ih (by omega) Y]

/-- Helper: polynomial growth implies `Integrable` against product Gaussian densities on
`(Fin D₁ → ℝ) × (Fin D₂ → ℝ)`. -/
private lemma poly_mul_prod_gaussDensity_integrable {D₁ D₂ : ℕ}
    (B₁ : Matrix (Fin D₁) (Fin D₁) ℝ) (_hB₁ : B₁.IsHermitian) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hB₁_lo : ∀ u, c₁ * (∑ i, u i ^ 2) ≤ dotProduct u (B₁ *ᵥ u))
    (B₂ : Matrix (Fin D₂) (Fin D₂) ℝ) (_hB₂ : B₂.IsHermitian) (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hB₂_lo : ∀ v, c₂ * (∑ i, v i ^ 2) ≤ dotProduct v (B₂ *ᵥ v))
    (F : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ)
    (hF_cont : Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) => F p.1 p.2))
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ)
    (hF_bd : ∀ u v, |F u v| ≤ C * (1 + (∑ i, u i ^ 2) + (∑ j, v j ^ 2)) ^ k) :
    Integrable (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      F p.1 p.2 * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2)) (volume.prod volume) := by
  have h1D : ∀ (a : ℝ), 0 < a → ∀ n : ℕ,
      Integrable (fun x : ℝ => (1 + x ^ 2) ^ n * Real.exp (-a * x ^ 2)) volume := by
    intro a ha n
    have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ n * Real.exp (-a * x ^ 2)) :=
      ((continuous_const.add (continuous_id.pow 2)).pow n).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
    have hdom : ∀ x : ℝ, ‖(1 + x ^ 2) ^ n * Real.exp (-a * x ^ 2)‖ ≤
        ((Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp (a / 2)) * Real.exp (-(a / 2) * x ^ 2) := by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) n) (Real.exp_pos _).le)]
      have ht : 0 ≤ (a / 2) * (1 + x ^ 2) := by positivity
      have hexp := Real.pow_div_factorial_le_exp ((a / 2) * (1 + x ^ 2)) ht n
      have hpow : (1 + x ^ 2) ^ n ≤ (Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp ((a / 2) * (1 + x ^ 2)) := by
        have hfact : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
        have ha2 : (0 : ℝ) < a / 2 := by linarith
        have h1 : ((a / 2) * (1 + x ^ 2)) ^ n ≤ (Nat.factorial n : ℝ) * Real.exp ((a / 2) * (1 + x ^ 2)) :=
          ((div_le_iff₀ hfact).mp hexp).trans_eq (mul_comm _ _)
        rw [mul_pow] at h1
        have hinv : (2 / a) ^ n * (a / 2) ^ n = 1 := by
          rw [← mul_pow]; have : (2 / a) * (a / 2) = 1 := by field_simp [ha.ne']
          rw [this, one_pow]
        calc (1 + x ^ 2) ^ n = (2 / a) ^ n * ((a / 2) ^ n * (1 + x ^ 2) ^ n) := by
              rw [← mul_assoc, hinv, one_mul]
          _ ≤ (2 / a) ^ n * ((Nat.factorial n : ℝ) * Real.exp ((a / 2) * (1 + x ^ 2))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp ((a / 2) * (1 + x ^ 2)) := by ring
      calc (1 + x ^ 2) ^ n * Real.exp (-a * x ^ 2)
          ≤ ((Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp ((a / 2) * (1 + x ^ 2))) * Real.exp (-a * x ^ 2) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = ((Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp (a / 2)) * Real.exp (-(a / 2) * x ^ 2) := by
            have he : Real.exp ((a / 2) * (1 + x ^ 2)) * Real.exp (-a * x ^ 2) =
                Real.exp (a / 2) * Real.exp (-(a / 2) * x ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc ((Nat.factorial n : ℝ) * (2 / a) ^ n * Real.exp ((a / 2) * (1 + x ^ 2))) * Real.exp (-a * x ^ 2)
                = ((Nat.factorial n : ℝ) * (2 / a) ^ n) *
                    (Real.exp ((a / 2) * (1 + x ^ 2)) * Real.exp (-a * x ^ 2)) := by ring
              _ = ((Nat.factorial n : ℝ) * (2 / a) ^ n) *
                    (Real.exp (a / 2) * Real.exp (-(a / 2) * x ^ 2)) := by rw [he]
              _ = _ := by ring
    exact ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul _).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  have hfin : ∀ {N : ℕ} (a : ℝ), 0 < a → ∀ n : ℕ,
      Integrable (fun x : Fin N → ℝ => ∏ i : Fin N, ((1 + x i ^ 2) ^ n * Real.exp (-a * x i ^ 2))) volume := by
    intro N a ha n
    induction N with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
        change IsFiniteMeasure (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ))
        infer_instance
      exact integrable_const 1
    | succ N ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
      have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin N → ℝ))) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => (volume : Measure ℝ)) 0
      have hprod := (h1D a ha n).mul_prod ih
      have hcomp := hmp.integrable_comp_of_integrable hprod
      refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply]
      rw [Fin.prod_univ_succ]; rfl
  let a₁ : ℝ := c₁ / 2
  let a₂ : ℝ := c₂ / 2
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hprod_int := ((hfin (N := D₁) a₁ ha₁ k).mul_prod (hfin (N := D₂) a₂ ha₂ k)).const_mul C
  have hsum_le_prod : ∀ {N : ℕ} (x : Fin N → ℝ),
      1 + ∑ i : Fin N, x i ^ 2 ≤ ∏ i : Fin N, (1 + x i ^ 2) := by
    intro N x
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      have hnn : 0 ≤ ∑ i : Fin N, x i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := ih (fun i => x i.succ)
      nlinarith [sq_nonneg (x 0)]
  refine hprod_int.mono'
    ((hF_cont.mul (((continuous_gaussDensity_plt B₁).comp continuous_fst).mul
      ((continuous_gaussDensity_plt B₂).comp continuous_snd))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  have hgd_prod_nn : 0 ≤ gaussDensity B₁ p.1 * gaussDensity B₂ p.2 :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgd_prod_nn]
  have hgd1 : gaussDensity B₁ p.1 ≤ ∏ i : Fin D₁, Real.exp (-a₁ * p.1 i ^ 2) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    unfold gaussDensity
    exact Real.exp_le_exp.mpr (by have := hB₁_lo p.1; dsimp only [a₁]; linarith)
  have hgd2 : gaussDensity B₂ p.2 ≤ ∏ j : Fin D₂, Real.exp (-a₂ * p.2 j ^ 2) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    unfold gaussDensity
    exact Real.exp_le_exp.mpr (by have := hB₂_lo p.2; dsimp only [a₂]; linarith)
  have hpoly : 1 + (∑ i, p.1 i ^ 2) + (∑ j, p.2 j ^ 2) ≤
      (∏ i : Fin D₁, (1 + p.1 i ^ 2)) * (∏ j : Fin D₂, (1 + p.2 j ^ 2)) := by
    have h1 := hsum_le_prod p.1
    have h2 := hsum_le_prod p.2
    have hn1 : 0 ≤ ∑ i : Fin D₁, p.1 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn2 : 0 ≤ ∑ j : Fin D₂, p.2 j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hpow := pow_le_pow_left₀ (by positivity) hpoly k
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow] at hpow
  have hmul1 : (∏ i : Fin D₁, (1 + p.1 i ^ 2) ^ k) * (∏ i : Fin D₁, Real.exp (-a₁ * p.1 i ^ 2)) =
      ∏ i : Fin D₁, ((1 + p.1 i ^ 2) ^ k * Real.exp (-a₁ * p.1 i ^ 2)) :=
    (Finset.prod_mul_distrib).symm
  have hmul2 : (∏ j : Fin D₂, (1 + p.2 j ^ 2) ^ k) * (∏ j : Fin D₂, Real.exp (-a₂ * p.2 j ^ 2)) =
      ∏ j : Fin D₂, ((1 + p.2 j ^ 2) ^ k * Real.exp (-a₂ * p.2 j ^ 2)) :=
    (Finset.prod_mul_distrib).symm
  calc |F p.1 p.2| * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2)
      ≤ (C * (1 + (∑ i, p.1 i ^ 2) + (∑ j, p.2 j ^ 2)) ^ k) *
          ((∏ i : Fin D₁, Real.exp (-a₁ * p.1 i ^ 2)) * (∏ j : Fin D₂, Real.exp (-a₂ * p.2 j ^ 2))) :=
        mul_le_mul (hF_bd p.1 p.2)
          (mul_le_mul hgd1 hgd2 (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
    _ ≤ (C * ((∏ i : Fin D₁, (1 + p.1 i ^ 2) ^ k) * (∏ j : Fin D₂, (1 + p.2 j ^ 2) ^ k))) *
          ((∏ i : Fin D₁, Real.exp (-a₁ * p.1 i ^ 2)) * (∏ j : Fin D₂, Real.exp (-a₂ * p.2 j ^ 2))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
          (mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    _ = C * (((∏ i : Fin D₁, (1 + p.1 i ^ 2) ^ k) * (∏ i : Fin D₁, Real.exp (-a₁ * p.1 i ^ 2))) *
          ((∏ j : Fin D₂, (1 + p.2 j ^ 2) ^ k) * (∏ j : Fin D₂, Real.exp (-a₂ * p.2 j ^ 2)))) := by ring
    _ = C * ((∏ i : Fin D₁, ((1 + p.1 i ^ 2) ^ k * Real.exp (-a₁ * p.1 i ^ 2))) *
          (∏ j : Fin D₂, ((1 + p.2 j ^ 2) ^ k * Real.exp (-a₂ * p.2 j ^ 2)))) := by rw [hmul1, hmul2]

private lemma continuous_add_fun_plt {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Add β] [ContinuousAdd β] {f g : α → β} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) := hf.add hg

private lemma continuous_mul_fun_plt {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Mul β] [ContinuousMul β] {f g : α → β} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) := hf.mul hg

private lemma continuous_const_smul_fun_plt {α R β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [SMul R β] [ContinuousConstSMul R β] (c : R) {f : α → β} (hf : Continuous f) :
    Continuous (fun x => c • f x) := hf.const_smul c

private lemma continuous_sub_fun_plt {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Sub β] [ContinuousSub β] {f g : α → β} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x - g x) := hf.sub hg

private lemma continuous_div_const_fun_plt {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous (fun x => f x / c) := hf.div_const c

private lemma continuous_pow_fun_plt {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Monoid β] [ContinuousMul β] {f : α → β} (hf : Continuous f) (n : ℕ) :
    Continuous (fun x => f x ^ n) := hf.pow n

private lemma continuous_frobInner_fun_plt {α : Type*} [TopologicalSpace α] {N : ℕ}
    {f g : α → Matrix (Fin N) (Fin N) ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => frobInner (f x) (g x)) := by
  have hrew : (fun x => frobInner (f x) (g x)) =
      fun x => (∑ i : Fin N, ∑ j : Fin N, star (f x j i) * g x j i).re := by
    funext x; unfold frobInner Matrix.trace Matrix.diag; congr 1
  rw [hrew]
  exact Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ =>
      continuous_mul_fun_plt
        (continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hf)))
        ((continuous_apply i).comp ((continuous_apply j).comp hg)))

/-- Helper: any sum of continuous homogeneous degree-0/2/4 functions on `(Fin D₁ → ℝ) × (Fin D₂ → ℝ)`
has quadratic-squared polynomial growth. -/
private lemma hom024_prod_bound_plt {D₁ D₂ : ℕ}
    (G0 G2 G4 : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) → ℝ)
    (h0 : Continuous G0) (h2 : Continuous G2) (h4 : Continuous G4)
    (hh0 : ∀ t : ℝ, ∀ p, G0 (t • p) = G0 p)
    (hh2 : ∀ t : ℝ, ∀ p, G2 (t • p) = t ^ 2 * G2 p)
    (hh4 : ∀ t : ℝ, ∀ p, G4 (t • p) = t ^ 4 * G4 p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, |G0 (u, v) + G2 (u, v) + G4 (u, v)| ≤
      C * (1 + (∑ i, u i ^ 2) + (∑ j, v j ^ 2)) ^ 2 := by
  let S_ball : Set ((Fin D₁ → ℝ) × (Fin D₂ → ℝ)) :=
    { p | (∑ i, p.1 i ^ 2) + (∑ j, p.2 j ^ 2) ≤ 1 }
  have hcomp : IsCompact S_ball := by
    have hsub : S_ball ⊆ Metric.closedBall (0 : (Fin D₁ → ℝ) × (Fin D₂ → ℝ)) 1 := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have h1 : p.1 i ^ 2 ≤ 1 := by
          have := Finset.single_le_sum (f := fun i' : Fin D₁ => p.1 i' ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (p.2 j)
          linarith [show (∑ i, p.1 i ^ 2) + (∑ j, p.2 j ^ 2) ≤ 1 from hp]
        rw [Real.norm_eq_abs]; nlinarith [sq_abs (p.1 i), abs_nonneg (p.1 i)]
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        have h1 : p.2 j ^ 2 ≤ 1 := by
          have := Finset.single_le_sum (f := fun j' : Fin D₂ => p.2 j' ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (p.1 i)
          linarith [show (∑ i, p.1 i ^ 2) + (∑ j, p.2 j ^ 2) ≤ 1 from hp]
        rw [Real.norm_eq_abs]; nlinarith [sq_abs (p.2 j), abs_nonneg (p.2 j)]
    have hcl : IsClosed S_ball :=
      isClosed_le ((continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2).add
        (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_snd).pow 2)) continuous_const
    exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
  have hbd_on : ∀ G : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) → ℝ, Continuous G →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ S_ball, |G p| ≤ M := by
    intro G hG
    rcases hcomp.bddAbove_image (continuous_abs.comp hG).continuousOn with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun p hp => (hM ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M0, hM0_nn, hM0⟩ := hbd_on G0 h0
  obtain ⟨M2, hM2_nn, hM2⟩ := hbd_on G2 h2
  obtain ⟨M4, hM4_nn, hM4⟩ := hbd_on G4 h4
  refine ⟨M0 + M2 + M4, by positivity, fun u v => ?_⟩
  let Rsq : ℝ := (∑ i, u i ^ 2) + (∑ j, v j ^ 2)
  have hRsq_nn : 0 ≤ Rsq := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hR0 : Rsq = 0
  · have hp_mem : (u, v) ∈ S_ball := by change Rsq ≤ 1; linarith
    have h1 : |G0 (u, v) + G2 (u, v) + G4 (u, v)| ≤ M0 + M2 + M4 :=
      ((abs_add_le (G0 (u, v) + G2 (u, v)) (G4 (u, v))).trans
        (add_le_add (abs_add_le (G0 (u, v)) (G2 (u, v))) le_rfl)).trans
        (add_le_add (add_le_add (hM0 _ hp_mem) (hM2 _ hp_mem)) (hM4 _ hp_mem))
    have h2 : (1 + (∑ i, u i ^ 2) + (∑ j, v j ^ 2)) ^ 2 = 1 := by
      have h0 : (∑ i, u i ^ 2) + (∑ j, v j ^ 2) = 0 := hR0
      rw [add_assoc, h0, add_zero, one_pow]
    rw [h2, mul_one]; exact h1
  · have hR_pos : 0 < Rsq := lt_of_le_of_ne hRsq_nn (Ne.symm hR0)
    let t : ℝ := Real.sqrt Rsq
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hR_pos
    have ht_sq : t ^ 2 = Rsq := Real.sq_sqrt hRsq_nn
    let p0 : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) := t⁻¹ • (u, v)
    have hp0_mem : p0 ∈ S_ball := by
      change (∑ i, (t⁻¹ * u i) ^ 2) + (∑ j, (t⁻¹ * v j) ^ 2) ≤ 1
      simp_rw [mul_pow, ← Finset.mul_sum, ← mul_add]
      have : (t⁻¹) ^ 2 * Rsq = 1 := by rw [inv_pow, ht_sq, inv_mul_cancel₀ hR_pos.ne']
      change (t⁻¹) ^ 2 * Rsq ≤ 1; linarith
    have hp_eq : (u, v) = t • p0 := by
      dsimp only [p0]; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    have h0' : |G0 (u, v)| ≤ M0 := by rw [hp_eq, hh0 t p0]; exact hM0 p0 hp0_mem
    have h2' : |G2 (u, v)| ≤ M2 * Rsq := by
      rw [hp_eq, hh2 t p0, abs_mul, abs_of_nonneg (sq_nonneg t), ht_sq]
      exact mul_le_mul_of_nonneg_left (hM2 p0 hp0_mem) hRsq_nn |>.trans_eq (mul_comm _ _)
    have h4' : |G4 (u, v)| ≤ M4 * Rsq ^ 2 := by
      rw [hp_eq, hh4 t p0, abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le 4),
        show t ^ 4 = (t ^ 2) ^ 2 by ring, ht_sq]
      exact mul_le_mul_of_nonneg_left (hM4 p0 hp0_mem) (sq_nonneg Rsq) |>.trans_eq (mul_comm _ _)
    have h1R : 1 ≤ (1 + Rsq) ^ 2 := by nlinarith
    have h2R : Rsq ≤ (1 + Rsq) ^ 2 := by nlinarith
    have h4R : Rsq ^ 2 ≤ (1 + Rsq) ^ 2 := by nlinarith
    have htri : |G0 (u, v) + G2 (u, v) + G4 (u, v)| ≤ |G0 (u, v)| + |G2 (u, v)| + |G4 (u, v)| :=
      (abs_add_le (G0 (u, v) + G2 (u, v)) (G4 (u, v))).trans
        (add_le_add (abs_add_le (G0 (u, v)) (G2 (u, v))) le_rfl)
    have hsum : M0 + M2 * Rsq + M4 * Rsq ^ 2 ≤ (M0 + M2 + M4) * (1 + Rsq) ^ 2 := by
      have a0 := mul_le_mul_of_nonneg_left h1R hM0_nn
      have a2 := mul_le_mul_of_nonneg_left h2R hM2_nn
      have a4 := mul_le_mul_of_nonneg_left h4R hM4_nn
      linarith
    have hrew : 1 + (∑ i, u i ^ 2) + (∑ j, v j ^ 2) = 1 + Rsq := by dsimp only [Rsq]; ring
    rw [hrew]; linarith

/-- Helper: exact inner Gaussian expectation of `stepSchurDelta` over the independent layer-`r`
residual `Z_r` for any fixed coarse Lie-algebra field `V`. -/
private lemma stepSchurDelta_inner_expect_plt
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    (m : ℕ) [NeZero m] (s : ℕ) (r : Fin s) {D₂ : ℕ}
    (e2 : TorusSite (torusDim m L r.castSucc.val * L) × Fin M.dim ≃ Fin D₂)
    (V : TorusSite (torusDim m L r.castSucc.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hV_mem : ∀ y, V y ∈ Submodule.span ℝ (Set.range T)) :
    let m_c := torusDim m L r.castSucc.val
    let h := s - 1 - r.val
    let ι_f := TorusSite (m_c * L)
    let ι_c := TorusSite m_c
    let A_mat : Matrix ι_f ι_f ℝ := fun i j =>
      torusK fam h (m_c * L) i j +
        ∑ w : ι_c, torusQ smoothL5Profile1D L m_c w i * torusQ smoothL5Profile1D L m_c w j
    let C_mat : Matrix ι_f ι_f ℝ := fun i j => torusC fam h m_c i j
    A_mat.IsHermitian →
    (∀ v : ι_f → ℝ, (1 / (1215000 * (L : ℝ) ^ 2)) * (∑ i, v i ^ 2) ≤ dotProduct v (A_mat *ᵥ v)) →
    A_mat * C_mat = 1 →
    Integrable (fun v : Fin D₂ → ℝ =>
      stepSchurDelta M fam m s r V (fun i =>
        (∑ y : ι_c, (torusP fam h m_c i y : ℂ) • V y) + gaussLieField T e2 v i))
      (centeredGaussProb (colorDiagMat e2 A_mat)) →
    ∫ v : Fin D₂ → ℝ,
      stepSchurDelta M fam m s r V (fun i =>
        (∑ y : ι_c, (torusP fam h m_c i y : ℂ) • V y) + gaussLieField T e2 v i)
      ∂(centeredGaussProb (colorDiagMat e2 A_mat)) =
      stepSchurConst M T fam m s r +
      stepSchurFreshQuad M T fam m s r V +
      stepSchurFreshQuart M fam m s r V := by
  intro m_c h ι_f ι_c A_mat C_mat hA_herm hA_lo hAC hFd_int
  let B₂ : Matrix (Fin D₂) (Fin D₂) ℝ := colorDiagMat e2 A_mat
  let Z_of : (Fin D₂ → ℝ) → ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := gaussLieField T e2
  let matP : (ι_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    fun G i => ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • G y
  let Y := matP V
  have hc2_pos : (0 : ℝ) < 1 / (1215000 * (L : ℝ) ^ 2) := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
    positivity
  have hY_mem : ∀ i : ι_f, Y i ∈ Submodule.span ℝ (Set.range T) := fun i => by
    dsimp only [Y, matP]
    refine Submodule.sum_mem _ fun y _ => ?_
    have hsm : (torusP fam h m_c i y : ℂ) • V y = (torusP fam h m_c i y) • V y := by
      ext p q; simp [Matrix.smul_apply, Complex.real_smul]
    rw [hsm]; exact Submodule.smul_mem _ _ (hV_mem y)
  -- Apply `physical_schur_gaussian_expect_formula`!
  have hschur := physical_schur_gaussian_expect_formula M T hskew horth hclosed hsimple hcas
    e2 A_mat C_mat hA_herm _ hc2_pos hA_lo hAC Y
    (matP (fun y => V y ^ 2)) (matP (fun y => V y ^ 3)) hY_mem
  -- Apply `obs_B_gaussian_expect_row` for every coarse site `y : ι_c`!
  let Q_op := torusQ smoothL5Profile1D L m_c
  let r_vec : ι_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => V y - ∑ i : ι_f, (Q_op y i : ℂ) • Y i
  let y_rel : ι_c → ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y i => Y i - ∑ j : ι_f, (Q_op y j : ℂ) • Y j
  have hobs_row : ∀ y : ι_c,
      let R_y : (Fin D₂ → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun v => r_vec y - ∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i
      let S_y : (Fin D₂ → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun v => (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) +
          (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i)) +
          ((∑ i : ι_f, (Q_op y i : ℂ) • (Z_of v i) ^ 2) -
            (∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2)
      Integrable (fun v => 2 * frobInner ((R_y v) ^ 2) (S_y v) - frobNormSq (S_y v))
        (centeredGaussProb B₂) ∧
      ∫ v, (2 * frobInner ((R_y v) ^ 2) (S_y v) - frobNormSq (S_y v)) ∂(centeredGaussProb B₂) =
        (2 * frobInner ((r_vec y) ^ 2) (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) -
          frobNormSq (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2)) +
        (2 * ((∑ i : ι_f, Q_op y i * C_mat i i) - (∑ i : ι_f, Q_op y i * torusP fam h m_c i y)) *
            frobInner ((r_vec y) ^ 2) (lieCasimirMat T) +
         2 * (2 * (∑ i : ι_f, Q_op y i * torusP fam h m_c i y) - (∑ i : ι_f, Q_op y i * C_mat i i)) *
            frobInner (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) (lieCasimirMat T) -
         2 * ∑ i : ι_f, Q_op y i * torusP fam h m_c i y * lieAnticommBilin T (r_vec y) (y_rel y i) -
         ∑ i : ι_f, ∑ j : ι_f, Q_op y i * Q_op y j * C_mat i j * lieAnticommBilin T (y_rel y i) (y_rel y j)) +
        (lieCasimirSqNorm T *
            (4 * (∑ i : ι_f, Q_op y i * torusP fam h m_c i y) * (∑ i : ι_f, Q_op y i * C_mat i i) -
             3 * (∑ i : ι_f, Q_op y i * torusP fam h m_c i y) ^ 2 -
             (∑ i : ι_f, Q_op y i * C_mat i i) ^ 2) +
         (lieAnticommSqSum T / 2) *
            (4 * (∑ i : ι_f, Q_op y i * (torusP fam h m_c i y) ^ 2) -
             3 * (∑ i : ι_f, Q_op y i * torusP fam h m_c i y) ^ 2 -
             ∑ i : ι_f, ∑ j : ι_f, Q_op y i * Q_op y j * (C_mat i j) ^ 2)) := by
    intro y
    have hrow := obs_B_gaussian_expect_row M T hskew horth hcas e2 A_mat C_mat hA_herm
      _ hc2_pos hA_lo hAC (Q_op y) (r_vec y) (y_rel y)
    have hp_eq : (fun i : ι_f => ∑ j : ι_f, C_mat i j * Q_op y j) = fun i => torusP fam h m_c i y :=
      funext fun i => (torus_P_eq_C_Qstar hL fam h m_c i y).symm
    rw [hp_eq] at hrow
    dsimp only [] at hrow
    exact hrow
  -- Verify algebraic identity matching `stepSchurDelta M fam m s r V (fun i => Y i + Z_of v i)` to `(schur integrand) + (1/8) ∑_y (obs_B row y)`!
  have hQ_sum1 : ∀ y : ι_c, ∑ i : ι_f, Q_op y i = 1 := fun y => by
    have h1 := torusQ_apply_eq hL m_c y (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    rw [h1]; exact smoothL5BumpWeight_sum L hL
  have hpt_split : ∀ v : Fin D₂ → ℝ,
      stepSchurDelta M fam m s r V (fun i => Y i + Z_of v i) =
        ((∑ i : ι_f, ∑ j : ι_f, A_mat i j *
            frobInner ((Y i + Z_of v i) ^ 2 - matP (fun y => V y ^ 2) i)
                      ((Y j + Z_of v j) ^ 2 - matP (fun y => V y ^ 2) j)) / 8 +
         (∑ i : ι_f, frobInner (∑ j : ι_f, (A_mat i j : ℂ) • Z_of v j)
            ((Y i + Z_of v i) ^ 3 - matP (fun y => V y ^ 3) i)) / 6 +
         (M.cG / 24) * ∑ i : ι_f, frobNormSq (Y i + Z_of v i)) +
        (1 / 8 : ℝ) * ∑ y : ι_c,
          (2 * frobInner ((r_vec y - ∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2)
              ((∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) +
               (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i)) +
               ((∑ i : ι_f, (Q_op y i : ℂ) • (Z_of v i) ^ 2) -
                (∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2)) -
           frobNormSq ((∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) +
               (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i)) +
               ((∑ i : ι_f, (Q_op y i : ℂ) • (Z_of v i) ^ 2) -
                (∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2))) := by
    intro v
    unfold stepSchurDelta
    have hZ_cancel : ∀ i : ι_f, (Y i + Z_of v i) - matP V i = Z_of v i := fun i => by
      dsimp only [Y]; abel
    have hAD : (∑ i : ι_f, frobInner ((Y i + Z_of v i) ^ 2 - matP (fun y => V y ^ 2) i)
        (∑ j : ι_f, (A_mat i j : ℂ) • ((Y j + Z_of v j) ^ 2 - matP (fun y => V y ^ 2) j))) =
        ∑ i : ι_f, ∑ j : ι_f, A_mat i j *
          frobInner ((Y i + Z_of v i) ^ 2 - matP (fun y => V y ^ 2) i)
                    ((Y j + Z_of v j) ^ 2 - matP (fun y => V y ^ 2) j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frobInner_sum_right_plt]
      refine Finset.sum_congr rfl fun j _ => frobInner_smul_right_plt _ _ _
    have hR_eq : ∀ y : ι_c,
        V y - (∑ i : ι_f, (Q_op y i : ℂ) • (Y i + Z_of v i)) =
        r_vec y - ∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i := by
      intro y; dsimp only [r_vec]
      simp_rw [smul_add, Finset.sum_add_distrib]; abel
    have hS_eq : ∀ y : ι_c,
        (∑ i : ι_f, (Q_op y i : ℂ) • (Y i + Z_of v i) ^ 2) -
          (∑ i : ι_f, (Q_op y i : ℂ) • (Y i + Z_of v i)) ^ 2 =
        (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) +
        (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i)) +
        ((∑ i : ι_f, (Q_op y i : ℂ) • (Z_of v i) ^ 2) -
          (∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2) := by
      intro y
      let μY : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ j : ι_f, (Q_op y j : ℂ) • Y j
      let η : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i
      have hsumQ1 : (∑ i : ι_f, (Q_op y i : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hQ_sum1 y, Complex.ofReal_one]
      have hsum_yrel : (∑ i : ι_f, (Q_op y i : ℂ) • y_rel y i) = 0 := by
        dsimp only [y_rel]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsumQ1, one_smul]
        exact sub_self _
      have hY_eq : ∀ i : ι_f, Y i = y_rel y i + μY := fun i => by dsimp only [y_rel, μY]; abel
      have hμ_tot : (∑ i : ι_f, (Q_op y i : ℂ) • (Y i + Z_of v i)) = μY + η := by
        simp_rw [smul_add, Finset.sum_add_distrib]; rfl
      have h1 : (∑ i : ι_f, (Q_op y i : ℂ) • (Y i + Z_of v i) ^ 2) =
          (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) +
          (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i)) +
          (∑ i : ι_f, (Q_op y i : ℂ) • (Z_of v i) ^ 2) +
          μY ^ 2 + μY * η + η * μY := by
        have hexp : ∀ i : ι_f, (Q_op y i : ℂ) • (Y i + Z_of v i) ^ 2 =
            (Q_op y i : ℂ) • (y_rel y i) ^ 2 +
            (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i) +
            (Q_op y i : ℂ) • (Z_of v i) ^ 2 +
            (Q_op y i : ℂ) • (μY ^ 2) +
            ((Q_op y i : ℂ) • y_rel y i) * μY + μY * ((Q_op y i : ℂ) • y_rel y i) +
            μY * ((Q_op y i : ℂ) • Z_of v i) + ((Q_op y i : ℂ) • Z_of v i) * μY := by
          intro i
          rw [hY_eq i]
          simp only [sq, Matrix.add_mul, Matrix.mul_add, smul_add, Matrix.smul_mul, Matrix.mul_smul]
          abel
        simp_rw [hexp, Finset.sum_add_distrib]
        rw [← Finset.sum_smul, hsumQ1, one_smul, ← Matrix.sum_mul, ← Matrix.mul_sum,
          hsum_yrel, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero,
          ← Matrix.mul_sum, ← Matrix.sum_mul]
      rw [h1, hμ_tot]
      simp only [sq, Matrix.add_mul, Matrix.mul_add]; abel
    dsimp only []
    dsimp only [m_c, h, ι_f, ι_c, Q_op, A_mat, Y, matP, Z_of] at hZ_cancel hAD hR_eq hS_eq ⊢
    simp_rw [hZ_cancel, hR_eq, hS_eq]
    rw [hAD, Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  -- Combine `hschur` + `(1/8) ∑_y (hobs_row y)` + `physical_schur_combined_scalar`!
  have hobs_int : Integrable (fun v : Fin D₂ → ℝ =>
      (1 / 8 : ℝ) * ∑ y : ι_c,
        (2 * frobInner ((r_vec y - ∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2)
            ((∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) +
             (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i)) +
             ((∑ i : ι_f, (Q_op y i : ℂ) • (Z_of v i) ^ 2) -
              (∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2)) -
         frobNormSq ((∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) +
             (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i)) +
             ((∑ i : ι_f, (Q_op y i : ℂ) • (Z_of v i) ^ 2) -
              (∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2)))) (centeredGaussProb B₂) :=
    (integrable_finsetSum Finset.univ fun y _ => (hobs_row y).1).const_mul (1 / 8 : ℝ)
  have hschur_int : Integrable (fun v : Fin D₂ → ℝ =>
      (∑ i : ι_f, ∑ j : ι_f, A_mat i j *
          frobInner ((Y i + Z_of v i) ^ 2 - matP (fun y => V y ^ 2) i)
                    ((Y j + Z_of v j) ^ 2 - matP (fun y => V y ^ 2) j)) / 8 +
       (∑ i : ι_f, frobInner (∑ j : ι_f, (A_mat i j : ℂ) • Z_of v j)
          ((Y i + Z_of v i) ^ 3 - matP (fun y => V y ^ 3) i)) / 6 +
       (M.cG / 24) * ∑ i : ι_f, frobNormSq (Y i + Z_of v i)) (centeredGaussProb B₂) := by
    have hrew : (fun v : Fin D₂ → ℝ =>
        (∑ i : ι_f, ∑ j : ι_f, A_mat i j *
            frobInner ((Y i + Z_of v i) ^ 2 - matP (fun y => V y ^ 2) i)
                      ((Y j + Z_of v j) ^ 2 - matP (fun y => V y ^ 2) j)) / 8 +
         (∑ i : ι_f, frobInner (∑ j : ι_f, (A_mat i j : ℂ) • Z_of v j)
            ((Y i + Z_of v i) ^ 3 - matP (fun y => V y ^ 3) i)) / 6 +
         (M.cG / 24) * ∑ i : ι_f, frobNormSq (Y i + Z_of v i)) =
        fun v => stepSchurDelta M fam m s r V (fun i => Y i + Z_of v i) - (1 / 8 : ℝ) * ∑ y : ι_c,
          (2 * frobInner ((r_vec y - ∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2)
              ((∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) +
               (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i)) +
               ((∑ i : ι_f, (Q_op y i : ℂ) • (Z_of v i) ^ 2) -
                (∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2)) -
           frobNormSq ((∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i) ^ 2) +
               (∑ i : ι_f, (Q_op y i : ℂ) • (y_rel y i * Z_of v i + Z_of v i * y_rel y i)) +
               ((∑ i : ι_f, (Q_op y i : ℂ) • (Z_of v i) ^ 2) -
                (∑ i : ι_f, (Q_op y i : ℂ) • Z_of v i) ^ 2))) :=
      funext fun v => by linarith [hpt_split v]
    rw [hrew]
    exact integrable_sub_fun_plt hFd_int hobs_int
  change ∫ v : Fin D₂ → ℝ, stepSchurDelta M fam m s r V (fun i => Y i + Z_of v i) ∂(centeredGaussProb B₂) = _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt_split)]
  rw [integral_add_fun_plt hschur_int hobs_int, integral_const_mul,
    integral_finsetSum Finset.univ fun y _ => (hobs_row y).1]
  rw [hschur]
  simp_rw [(hobs_row _).2]
  have hHH : (∑ i : ι_f, ∑ j : ι_f, A_mat i j *
      frobInner ((C_mat i i : ℂ) • lieCasimirMat T) ((C_mat j j : ℂ) • lieCasimirMat T)) / 8 =
      (lieCasimirSqNorm T / 8) * ∑ i : ι_f, ∑ j : ι_f, A_mat i j * C_mat i i * C_mat j j := by
    have hpt : ∀ i j : ι_f, A_mat i j *
        frobInner ((C_mat i i : ℂ) • lieCasimirMat T) ((C_mat j j : ℂ) • lieCasimirMat T) =
        lieCasimirSqNorm T * (A_mat i j * C_mat i i * C_mat j j) := fun i j => by
      rw [frobInner_smul_left_plt, frobInner_smul_right_plt]
      change A_mat i j * (C_mat i i * (C_mat j j * lieCasimirSqNorm T)) = _
      ring
    simp_rw [hpt, ← Finset.mul_sum]; ring
  rw [hHH]
  have hcomb := physical_schur_combined_scalar (lieCasimirSqNorm T) (lieAnticommSqSum T)
    (torusK fam h (m_c * L)) A_mat C_mat Q_op (fun _ _ => rfl)
  have hp_eq' : (fun (y : ι_c) (i : ι_f) => ∑ j : ι_f, C_mat i j * Q_op y j) =
      fun y i => torusP fam h m_c i y :=
    funext fun y => funext fun i => (torus_P_eq_C_Qstar hL fam h m_c i y).symm
  rw [hp_eq'] at hcomb
  dsimp only [] at hcomb
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold stepSchurConst stepSchurFreshQuad stepSchurFreshQuart
  dsimp only [m_c, h, ι_f, ι_c, Q_op, A_mat, C_mat, Y, r_vec, y_rel] at hcomb ⊢
  linarith [hcomb]

/-- Helper: Gaussian product and marginal integrability for `stepSchurDelta`,
`stepSchurFreshQuad`, and `stepSchurFreshQuart` on any continuous `ℝ`-linear coarse field `V_of`. -/
private lemma stepSchurDelta_integrability_plt
    (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (m : ℕ) [NeZero m] (s : ℕ) (r : Fin s) {D₁ D₂ : ℕ}
    (e2 : TorusSite (torusDim m L r.castSucc.val * L) × Fin M.dim ≃ Fin D₂)
    (B₁ : Matrix (Fin D₁) (Fin D₁) ℝ) (hB₁_herm : B₁.IsHermitian) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hB₁_lo : ∀ u, c₁ * (∑ i, u i ^ 2) ≤ dotProduct u (B₁ *ᵥ u))
    (B₂ : Matrix (Fin D₂) (Fin D₂) ℝ) (hB₂_herm : B₂.IsHermitian) (c₂ : ℝ) (hc₂ : 0 < c₂)
    (hB₂_lo : ∀ v, c₂ * (∑ j, v j ^ 2) ≤ dotProduct v (B₂ *ᵥ v))
    (V_of : (Fin D₁ → ℝ) → TorusSite (torusDim m L r.castSucc.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hcont_V : ∀ y, Continuous (fun u : Fin D₁ → ℝ => V_of u y))
    (hV_scale : ∀ (t : ℝ) (u : Fin D₁ → ℝ) (y : TorusSite (torusDim m L r.castSucc.val)),
      V_of (t • u) y = (t : ℂ) • V_of u y) :
    let m_c := torusDim m L r.castSucc.val
    let h := s - 1 - r.val
    let F_delta : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ := fun u v =>
      stepSchurDelta M fam m s r (V_of u) (fun i =>
        (∑ y : TorusSite m_c, (torusP fam h m_c i y : ℂ) • V_of u y) + gaussLieField T e2 v i)
    Integrable (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      F_delta p.1 p.2 * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2)) (volume.prod volume) ∧
    (∀ u : Fin D₁ → ℝ, Integrable (fun v : Fin D₂ → ℝ => F_delta u v) (centeredGaussProb B₂)) ∧
    Integrable (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      stepSchurFreshQuad M T fam m s r (V_of p.1) * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2)) (volume.prod volume) ∧
    Integrable (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      stepSchurFreshQuart M fam m s r (V_of p.1) * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2)) (volume.prod volume) ∧
    Integrable (fun u : Fin D₁ → ℝ => stepSchurFreshQuad M T fam m s r (V_of u)) (centeredGaussProb B₁) ∧
    Integrable (fun u : Fin D₁ → ℝ => stepSchurFreshQuart M fam m s r (V_of u)) (centeredGaussProb B₁) := by
  intro m_c h F_delta
  let ι_f := TorusSite (m_c * L)
  let ι_c := TorusSite m_c
  let Z_of : (Fin D₂ → ℝ) → ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := gaussLieField T e2
  let matP : (ι_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    fun G i => ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • G y
  have hcont_Z : ∀ i : ι_f, Continuous (fun v : Fin D₂ → ℝ => Z_of v i) := fun i => by
    dsimp only [Z_of, gaussLieField]
    exact continuous_finsetSum _ fun a _ =>
      (Complex.continuous_ofReal.comp (continuous_apply (e2 (i, a)))).smul continuous_const
  have hcont_Xuv : ∀ i : ι_f, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      matP (V_of p.1) i + Z_of p.2 i) := fun i => by
    dsimp only [matP]
    exact continuous_add_fun_plt
      (continuous_finsetSum _ fun y _ => continuous_const_smul_fun_plt _ ((hcont_V y).comp continuous_fst))
      ((hcont_Z i).comp continuous_snd)
  have hcont_Fdelta : Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) => F_delta p.1 p.2) := by
    dsimp only [F_delta]; unfold stepSchurDelta
    have hcont_D : ∀ i : ι_f, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        (matP (V_of p.1) i + Z_of p.2 i) ^ 2 -
          ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • (V_of p.1 y) ^ 2) := fun i =>
      continuous_sub_fun_plt (continuous_pow_fun_plt (hcont_Xuv i) 2)
        (continuous_finsetSum _ fun y _ => continuous_const_smul_fun_plt _ (continuous_pow_fun_plt ((hcont_V y).comp continuous_fst) 2))
    have hcont_mu : ∀ y : ι_c, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        ∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) • (matP (V_of p.1) i + Z_of p.2 i)) := fun y =>
      continuous_finsetSum _ fun i _ => continuous_const_smul_fun_plt _ (hcont_Xuv i)
    have hcont_R : ∀ y : ι_c, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        V_of p.1 y - ∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) • (matP (V_of p.1) i + Z_of p.2 i)) :=
      fun y => continuous_sub_fun_plt ((hcont_V y).comp continuous_fst) (hcont_mu y)
    have hcont_S : ∀ y : ι_c, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        (∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) • (matP (V_of p.1) i + Z_of p.2 i) ^ 2) -
          (∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) • (matP (V_of p.1) i + Z_of p.2 i)) ^ 2) :=
      fun y => continuous_sub_fun_plt
        (continuous_finsetSum _ fun i _ => continuous_const_smul_fun_plt _ (continuous_pow_fun_plt (hcont_Xuv i) 2))
        (continuous_pow_fun_plt (hcont_mu y) 2)
    have hcont_t1 : Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        ∑ i : ι_f, frobInner ((matP (V_of p.1) i + Z_of p.2 i) ^ 2 -
            ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • (V_of p.1 y) ^ 2)
          (∑ j : ι_f, ((torusK fam h (m_c * L) i j +
            ∑ w : ι_c, torusQ smoothL5Profile1D L m_c w i * torusQ smoothL5Profile1D L m_c w j : ℝ) : ℂ) •
            ((matP (V_of p.1) j + Z_of p.2 j) ^ 2 -
              ∑ y : ι_c, (torusP fam h m_c j y : ℂ) • (V_of p.1 y) ^ 2))) :=
      continuous_finsetSum Finset.univ fun i _ => continuous_frobInner_fun_plt (hcont_D i)
        (continuous_finsetSum Finset.univ fun j _ => continuous_const_smul_fun_plt _ (hcont_D j))
    have hcont_t2 : Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        2 * ∑ y : ι_c, frobInner ((V_of p.1 y - ∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
            (matP (V_of p.1) i + Z_of p.2 i)) ^ 2)
          ((∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) • (matP (V_of p.1) i + Z_of p.2 i) ^ 2) -
            (∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) • (matP (V_of p.1) i + Z_of p.2 i)) ^ 2)) :=
      continuous_mul_fun_plt continuous_const (continuous_finsetSum Finset.univ fun y _ =>
        continuous_frobInner_fun_plt (continuous_pow_fun_plt (hcont_R y) 2) (hcont_S y))
    have hcont_t3 : Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        ∑ y : ι_c, frobNormSq ((∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
            (matP (V_of p.1) i + Z_of p.2 i) ^ 2) -
          (∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) • (matP (V_of p.1) i + Z_of p.2 i)) ^ 2)) :=
      continuous_finsetSum Finset.univ fun y _ => continuous_frobInner_fun_plt (hcont_S y) (hcont_S y)
    have hcont_t4 : Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        ∑ i : ι_f, frobInner
          (∑ j : ι_f, ((torusK fam h (m_c * L) i j +
            ∑ w : ι_c, torusQ smoothL5Profile1D L m_c w i * torusQ smoothL5Profile1D L m_c w j : ℝ) : ℂ) •
            ((matP (V_of p.1) j + Z_of p.2 j) - ∑ y : ι_c, (torusP fam h m_c j y : ℂ) • V_of p.1 y))
          ((matP (V_of p.1) i + Z_of p.2 i) ^ 3 -
            ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • (V_of p.1 y) ^ 3)) :=
      continuous_finsetSum Finset.univ fun i _ => continuous_frobInner_fun_plt
        (continuous_finsetSum Finset.univ fun j _ => continuous_const_smul_fun_plt _
          (continuous_sub_fun_plt (hcont_Xuv j) (continuous_finsetSum Finset.univ fun y _ =>
            continuous_const_smul_fun_plt _ ((hcont_V y).comp continuous_fst))))
        (continuous_sub_fun_plt (continuous_pow_fun_plt (hcont_Xuv i) 3) (continuous_finsetSum Finset.univ fun y _ =>
          continuous_const_smul_fun_plt _ (continuous_pow_fun_plt ((hcont_V y).comp continuous_fst) 3)))
    have hcont_t5 : Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        (M.cG / 24) * ∑ i : ι_f, frobNormSq (matP (V_of p.1) i + Z_of p.2 i)) :=
      continuous_mul_fun_plt continuous_const (continuous_finsetSum Finset.univ fun i _ =>
        continuous_frobInner_fun_plt (hcont_Xuv i) (hcont_Xuv i))
    exact continuous_add_fun_plt
      (continuous_add_fun_plt
        (continuous_div_const_fun_plt (continuous_sub_fun_plt (continuous_add_fun_plt hcont_t1 hcont_t2) hcont_t3) 8)
        (continuous_div_const_fun_plt hcont_t4 6))
      hcont_t5
  -- Use `hom024_prod_bound_plt` on `F_delta`, `stepSchurFreshQuad (V_of u)`, `stepSchurFreshQuart (V_of u)`!
  -- Apply `hom024_prod_bound_plt` to `F_delta` (degree 4 + degree 2!), `stepSchurFreshQuad (V_of u)` (degree 2!),
  -- and `stepSchurFreshQuart (V_of u)` (degree 4!)
  have hZ_scale : ∀ (t : ℝ) (v : Fin D₂ → ℝ) (i : ι_f),
      Z_of (t • v) i = (t : ℂ) • Z_of v i := fun t v i => by
    dsimp only [Z_of, gaussLieField]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => by
      rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]
  have hXuv_scale : ∀ (t : ℝ) (u : Fin D₁ → ℝ) (v : Fin D₂ → ℝ) (i : ι_f),
      matP (V_of (t • u)) i + Z_of (t • v) i = (t : ℂ) • (matP (V_of u) i + Z_of v i) := by
    intro t u v i
    dsimp only [matP]
    simp_rw [hV_scale t u, smul_comm _ (t : ℂ), ← Finset.smul_sum, hZ_scale t v, ← smul_add]
  -- Decompose `F_delta = F_delta4 + F_delta2` (homogeneous degree 4 and degree 2!)
  let F_delta2 : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) → ℝ := fun p =>
    (M.cG / 24) * ∑ i : ι_f, frobNormSq (matP (V_of p.1) i + Z_of p.2 i)
  let F_delta4 : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) → ℝ := fun p => F_delta p.1 p.2 - F_delta2 p
  have hcont_Fd2 : Continuous F_delta2 :=
    continuous_mul_fun_plt continuous_const (continuous_finsetSum Finset.univ fun i _ =>
      continuous_frobInner_fun_plt (hcont_Xuv i) (hcont_Xuv i))
  have hcont_Fd4 : Continuous F_delta4 := hcont_Fdelta.sub hcont_Fd2
  have hsmul_sq : ∀ (t : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      ((t : ℂ) • A) ^ 2 = ((t ^ 2 : ℝ) : ℂ) • A ^ 2 := fun t A => by
    rw [sq, sq A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_pow, sq]
  have hsmul_cu : ∀ (t : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      ((t : ℂ) • A) ^ 3 = ((t ^ 3 : ℝ) : ℂ) • A ^ 3 := fun t A => by
    rw [pow_succ ((t : ℂ) • A) 2, pow_succ A 2, hsmul_sq, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.ofReal_pow, ← pow_succ, Complex.ofReal_pow]
  have hh2_Fd2 : ∀ t : ℝ, ∀ p, F_delta2 (t • p) = t ^ 2 * F_delta2 p := fun t ⟨u, v⟩ => by
    dsimp only [F_delta2, Prod.smul_mk]
    simp_rw [hXuv_scale t u v]
    have hpt : ∀ i : ι_f, frobNormSq ((t : ℂ) • (matP (V_of u) i + Z_of v i)) =
        t ^ 2 * frobNormSq (matP (V_of u) i + Z_of v i) := fun i => by
      unfold frobNormSq; rw [frobInner_smul_left_plt, frobInner_smul_right_plt]; ring
    simp_rw [hpt, ← Finset.mul_sum]; ring
  have hh4_Fd4 : ∀ t : ℝ, ∀ p, F_delta4 (t • p) = t ^ 4 * F_delta4 p := fun t ⟨u, v⟩ => by
    dsimp only [F_delta4, F_delta, F_delta2, Prod.smul_mk]
    unfold stepSchurDelta
    rw [add_sub_cancel_right, add_sub_cancel_right]
    have hXsc : ∀ i : ι_f,
        (∑ y : ι_c, (torusP fam h m_c i y : ℂ) • V_of (t • u) y) + gaussLieField T e2 (t • v) i =
        (t : ℂ) • ((∑ y : ι_c, (torusP fam h m_c i y : ℂ) • V_of u y) + gaussLieField T e2 v i) :=
      hXuv_scale t u v
    dsimp only [m_c, h, ι_f, ι_c] at hXsc ⊢
    simp_rw [hXsc, hV_scale t u]
    have hD_sc : ∀ i : ι_f,
        ((t : ℂ) • (matP (V_of u) i + Z_of v i)) ^ 2 -
          ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • ((t : ℂ) • V_of u y) ^ 2 =
        ((t ^ 2 : ℝ) : ℂ) • ((matP (V_of u) i + Z_of v i) ^ 2 -
          ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • (V_of u y) ^ 2) := fun i => by
      simp_rw [hsmul_sq, smul_comm _ ((t ^ 2 : ℝ) : ℂ), ← Finset.smul_sum, ← smul_sub]
    have hR_sc : ∀ y : ι_c,
        (t : ℂ) • V_of u y - ∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
          ((t : ℂ) • (matP (V_of u) i + Z_of v i)) =
        (t : ℂ) • (V_of u y - ∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
          (matP (V_of u) i + Z_of v i)) := fun y => by
      simp_rw [smul_comm _ (t : ℂ), ← Finset.smul_sum, ← smul_sub]
    have hS_sc : ∀ y : ι_c,
        (∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
          ((t : ℂ) • (matP (V_of u) i + Z_of v i)) ^ 2) -
          (∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
            ((t : ℂ) • (matP (V_of u) i + Z_of v i))) ^ 2 =
        ((t ^ 2 : ℝ) : ℂ) • ((∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
          (matP (V_of u) i + Z_of v i) ^ 2) -
          (∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
            (matP (V_of u) i + Z_of v i)) ^ 2) := fun y => by
      simp_rw [hsmul_sq, smul_comm _ ((t ^ 2 : ℝ) : ℂ), smul_comm _ (t : ℂ), ← Finset.smul_sum,
        hsmul_sq, ← smul_sub]
    have hZ_sc' : ∀ i : ι_f,
        (t : ℂ) • (matP (V_of u) i + Z_of v i) -
          ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • ((t : ℂ) • V_of u y) =
        (t : ℂ) • ((matP (V_of u) i + Z_of v i) -
          ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • V_of u y) := fun i => by
      simp_rw [smul_comm _ (t : ℂ), ← Finset.smul_sum, ← smul_sub]
    have hC_sc : ∀ i : ι_f,
        ((t : ℂ) • (matP (V_of u) i + Z_of v i)) ^ 3 -
          ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • ((t : ℂ) • V_of u y) ^ 3 =
        ((t ^ 3 : ℝ) : ℂ) • ((matP (V_of u) i + Z_of v i) ^ 3 -
          ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • (V_of u y) ^ 3) := fun i => by
      simp_rw [hsmul_cu, smul_comm _ ((t ^ 3 : ℝ) : ℂ), ← Finset.smul_sum, ← smul_sub]
    dsimp only [m_c, h, ι_f, ι_c, matP, Z_of] at hD_sc hR_sc hS_sc hZ_sc' hC_sc
    simp_rw [hD_sc, hR_sc, hS_sc, hZ_sc', hC_sc, hsmul_sq]
    have ht1 : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (c : ι_f → ℂ)
        (B : ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        frobInner (((t ^ 2 : ℝ) : ℂ) • A) (∑ j : ι_f, c j • (((t ^ 2 : ℝ) : ℂ) • B j)) =
        t ^ 4 * frobInner A (∑ j : ι_f, c j • B j) := fun A c B => by
      simp_rw [smul_comm _ ((t ^ 2 : ℝ) : ℂ), ← Finset.smul_sum,
        frobInner_smul_left_plt, frobInner_smul_right_plt]; ring
    have ht2 : ∀ (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        frobInner (((t ^ 2 : ℝ) : ℂ) • A) (((t ^ 2 : ℝ) : ℂ) • B) =
        t ^ 4 * frobInner A B := fun A B => by
      rw [frobInner_smul_left_plt, frobInner_smul_right_plt]; ring
    have ht3 : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        frobNormSq (((t ^ 2 : ℝ) : ℂ) • A) = t ^ 4 * frobNormSq A := fun A => by
      unfold frobNormSq; rw [frobInner_smul_left_plt, frobInner_smul_right_plt]; ring
    have ht4 : ∀ (c : ι_f → ℂ) (A : ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        frobInner (∑ j : ι_f, c j • ((t : ℂ) • A j)) (((t ^ 3 : ℝ) : ℂ) • B) =
        t ^ 4 * frobInner (∑ j : ι_f, c j • A j) B := fun c A B => by
      simp_rw [smul_comm _ (t : ℂ), ← Finset.smul_sum,
        frobInner_smul_left_plt, frobInner_smul_right_plt]; ring
    dsimp only [m_c, h, ι_f, ι_c] at ht1 ht2 ht3 ht4
    simp_rw [ht1, ht2, ht3, ht4, ← Finset.mul_sum]; ring
  obtain ⟨C_fd, hCfd_nn, hCfd⟩ := hom024_prod_bound_plt (fun _ => 0) F_delta2 F_delta4
    continuous_const hcont_Fd2 hcont_Fd4 (fun _ _ => rfl) hh2_Fd2 hh4_Fd4
  have hFdelta_int : Integrable (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      F_delta p.1 p.2 * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2)) (volume.prod volume) :=
    poly_mul_prod_gaussDensity_integrable B₁ hB₁_herm c₁ hc₁ hB₁_lo B₂ hB₂_herm _ hc₂ hB₂_lo
      F_delta hcont_Fdelta C_fd hCfd_nn 2 (fun u v => by
        have h := hCfd u v
        have hrew : (0 : ℝ) + F_delta2 (u, v) + F_delta4 (u, v) = F_delta u v := by
          dsimp only [F_delta4]; ring
        rwa [hrew] at h)
  have hFdelta_v_int : ∀ u : Fin D₁ → ℝ, Integrable (fun v : Fin D₂ → ℝ => F_delta u v) (centeredGaussProb B₂) := by
    intro u
    have hZ2_pos : 0 < gaussZ B₂ := (gaussZ_exact_formula B₂ hB₂_herm _ hc₂ hB₂_lo).2.1
    have hmeas2 : Measurable (fun v : Fin D₂ → ℝ => ENNReal.ofReal (gaussDensity B₂ v / gaussZ B₂)) :=
      ENNReal.continuous_ofReal.measurable.comp ((continuous_gaussDensity_plt B₂).div_const _).measurable
    rw [centeredGaussProb, integrable_withDensity_iff hmeas2
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    let Cu : ℝ := C_fd * (1 + ∑ i : Fin D₁, u i ^ 2) ^ 2 / gaussZ B₂
    have hCu_nn : 0 ≤ Cu := by
      have : 0 ≤ ∑ i : Fin D₁, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have hprod := poly_mul_prod_gaussDensity_integrable
      (1 : Matrix (Fin 0) (Fin 0) ℝ) (by ext i; exact Fin.elim0 i) 1 zero_lt_one (fun _ => by simp)
      B₂ hB₂_herm _ hc₂ hB₂_lo
      (fun _ v => F_delta u v / gaussZ B₂)
      (((hcont_Fdelta.comp (continuous_const.prodMk continuous_id)).div_const _).comp continuous_snd)
      Cu hCu_nn 2 (fun _ v => by
        rw [abs_div, abs_of_pos hZ2_pos]
        dsimp only [Cu]
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hZ2_pos.le
        have h := hCfd u v
        have hrew : (0 : ℝ) + F_delta2 (u, v) + F_delta4 (u, v) = F_delta u v := by
          dsimp only [F_delta4]; ring
        rw [hrew] at h
        have hu_nn : 0 ≤ ∑ i : Fin D₁, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hv_nn : 0 ≤ ∑ j : Fin D₂, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hle : 1 + (∑ i : Fin D₁, u i ^ 2) + (∑ j : Fin D₂, v j ^ 2) ≤
            (1 + ∑ i : Fin D₁, u i ^ 2) * (1 + ∑ j : Fin D₂, v j ^ 2) := by nlinarith
        have hsq : (1 + (∑ i : Fin D₁, u i ^ 2) + (∑ j : Fin D₂, v j ^ 2)) ^ 2 ≤
            (1 + ∑ i : Fin D₁, u i ^ 2) ^ 2 * (1 + ∑ j : Fin D₂, v j ^ 2) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hle 2
        calc |F_delta u v| ≤ C_fd * (1 + (∑ i, u i ^ 2) + (∑ j, v j ^ 2)) ^ 2 := h
          _ ≤ C_fd * ((1 + ∑ i, u i ^ 2) ^ 2 * (1 + ∑ j, v j ^ 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hCfd_nn
          _ = C_fd * (1 + ∑ i, u i ^ 2) ^ 2 * (1 + (∑ i : Fin 0, (0 : ℝ)) + ∑ j, v j ^ 2) ^ 2 := by
              simp; ring)
    have hint_v := (MeasureTheory.integrable_prod_iff hprod.aestronglyMeasurable).mp hprod
    have hvol_ne_univ : (volume : Measure (Fin 0 → ℝ)) Set.univ ≠ 0 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ ≠ 0
      rw [Measure.pi_univ]; simp
    have hvol_ne : (volume : Measure (Fin 0 → ℝ)) ≠ 0 := fun h => hvol_ne_univ (by simp [h])
    have : Filter.NeBot (ae (volume : Measure (Fin 0 → ℝ))) := ae_neBot.mpr hvol_ne
    rcases hint_v.1.exists with ⟨u0, hu0⟩
    refine hu0.congr (Filter.Eventually.of_forall fun v => ?_)
    have hu0_eq : u0 = Fin.elim0 := funext fun i => Fin.elim0 i
    have heq0 : gaussDensity (1 : Matrix (Fin 0) (Fin 0) ℝ) Fin.elim0 = 1 := by
      unfold gaussDensity; simp
    dsimp only
    rw [hu0_eq, heq0, one_mul, ENNReal.toReal_ofReal (show 0 ≤ gaussDensity B₂ v / gaussZ B₂ from
      div_nonneg (Real.exp_pos _).le hZ2_pos.le)]
    ring
  -- Same integrability for `stepSchurFreshQuad (V_of u)` and `stepSchurFreshQuart (V_of u)`!
  have hcont_Fq : Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      stepSchurFreshQuad M T fam m s r (V_of p.1)) := by
    unfold stepSchurFreshQuad
    have hcont_Y : ∀ i : ι_f, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) => matP (V_of p.1) i) :=
      fun i => continuous_finsetSum _ fun y _ => continuous_const_smul_fun_plt _ ((hcont_V y).comp continuous_fst)
    have hcont_D0 : ∀ i : ι_f, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        (matP (V_of p.1) i) ^ 2 - ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • (V_of p.1 y) ^ 2) :=
      fun i => ((hcont_Y i).pow 2).sub
        (continuous_finsetSum _ fun y _ => continuous_const_smul_fun_plt _ (((hcont_V y).comp continuous_fst).pow 2))
    have hcont_rv : ∀ y : ι_c, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        V_of p.1 y - ∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) • matP (V_of p.1) i) :=
      fun y => ((hcont_V y).comp continuous_fst).sub
        (continuous_finsetSum _ fun i _ => continuous_const_smul_fun_plt _ (hcont_Y i))
    have hcont_yr : ∀ (y : ι_c) (i : ι_f), Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        matP (V_of p.1) i - ∑ j : ι_f, (torusQ smoothL5Profile1D L m_c y j : ℂ) • matP (V_of p.1) j) :=
      fun y i => (hcont_Y i).sub
        (continuous_finsetSum _ fun j _ => continuous_const_smul_fun_plt _ (hcont_Y j))
    have hcont_S0 : ∀ y : ι_c, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        ∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
          (matP (V_of p.1) i - ∑ j : ι_f, (torusQ smoothL5Profile1D L m_c y j : ℂ) • matP (V_of p.1) j) ^ 2) :=
      fun y => continuous_finsetSum _ fun i _ => continuous_const_smul_fun_plt _ ((hcont_yr y i).pow 2)
    have hcont_anti : ∀ (f g : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        Continuous f → Continuous g →
        Continuous (fun p => lieAnticommBilin T (f p) (g p)) := fun f g hf hg => by
      unfold lieAnticommBilin
      exact continuous_finsetSum Finset.univ fun a _ =>
        continuous_frobInner_fun_plt
          (continuous_add_fun_plt (continuous_mul_fun_plt hf continuous_const)
            (continuous_mul_fun_plt continuous_const hf))
          (continuous_add_fun_plt (continuous_mul_fun_plt hg continuous_const)
            (continuous_mul_fun_plt continuous_const hg))
    refine continuous_add_fun_plt
      (continuous_sub_fun_plt
        (continuous_div_const_fun_plt
          (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
            continuous_mul_fun_plt continuous_const (continuous_frobInner_fun_plt (hcont_D0 i) continuous_const)) 4)
        (continuous_mul_fun_plt continuous_const
          (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
            continuous_mul_fun_plt continuous_const
              (hcont_anti _ _ (continuous_sub_fun_plt (hcont_Y i) (hcont_Y j))
                (continuous_sub_fun_plt (hcont_Y i) (hcont_Y j))))))
      (continuous_mul_fun_plt continuous_const (continuous_finsetSum Finset.univ fun y _ =>
        continuous_sub_fun_plt
          (continuous_sub_fun_plt
            (continuous_add_fun_plt
              (continuous_mul_fun_plt continuous_const
                (continuous_frobInner_fun_plt (continuous_pow_fun_plt (hcont_rv y) 2) continuous_const))
              (continuous_mul_fun_plt continuous_const
                (continuous_frobInner_fun_plt (hcont_S0 y) continuous_const)))
            (continuous_mul_fun_plt continuous_const (continuous_finsetSum Finset.univ fun i _ =>
              continuous_mul_fun_plt continuous_const (hcont_anti _ _ (hcont_rv y) (hcont_yr y i)))))
          (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
            continuous_mul_fun_plt continuous_const (hcont_anti _ _ (hcont_yr y i) (hcont_yr y j)))))
  have hcont_F4 : Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      stepSchurFreshQuart M fam m s r (V_of p.1)) := by
    unfold stepSchurFreshQuart
    have hcont_Y : ∀ i : ι_f, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) => matP (V_of p.1) i) :=
      fun i => continuous_finsetSum _ fun y _ => continuous_const_smul_fun_plt _ ((hcont_V y).comp continuous_fst)
    have hcont_D0 : ∀ i : ι_f, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        (matP (V_of p.1) i) ^ 2 - ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • (V_of p.1 y) ^ 2) :=
      fun i => continuous_sub_fun_plt (continuous_pow_fun_plt (hcont_Y i) 2)
        (continuous_finsetSum _ fun y _ => continuous_const_smul_fun_plt _ (continuous_pow_fun_plt ((hcont_V y).comp continuous_fst) 2))
    have hcont_rv : ∀ y : ι_c, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        V_of p.1 y - ∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) • matP (V_of p.1) i) :=
      fun y => continuous_sub_fun_plt ((hcont_V y).comp continuous_fst)
        (continuous_finsetSum _ fun i _ => continuous_const_smul_fun_plt _ (hcont_Y i))
    have hcont_yr : ∀ (y : ι_c) (i : ι_f), Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        matP (V_of p.1) i - ∑ j : ι_f, (torusQ smoothL5Profile1D L m_c y j : ℂ) • matP (V_of p.1) j) :=
      fun y i => continuous_sub_fun_plt (hcont_Y i)
        (continuous_finsetSum _ fun j _ => continuous_const_smul_fun_plt _ (hcont_Y j))
    have hcont_S0 : ∀ y : ι_c, Continuous (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
        ∑ i : ι_f, (torusQ smoothL5Profile1D L m_c y i : ℂ) •
          (matP (V_of p.1) i - ∑ j : ι_f, (torusQ smoothL5Profile1D L m_c y j : ℂ) • matP (V_of p.1) j) ^ 2) :=
      fun y => continuous_finsetSum _ fun i _ => continuous_const_smul_fun_plt _ (continuous_pow_fun_plt (hcont_yr y i) 2)
    refine continuous_add_fun_plt
      (continuous_div_const_fun_plt
        (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun j _ =>
          continuous_mul_fun_plt continuous_const (continuous_frobInner_fun_plt (hcont_D0 i) (hcont_D0 j))) 8)
      (continuous_mul_fun_plt continuous_const (continuous_finsetSum Finset.univ fun y _ =>
        continuous_sub_fun_plt
          (continuous_mul_fun_plt continuous_const
            (continuous_frobInner_fun_plt (continuous_pow_fun_plt (hcont_rv y) 2) (hcont_S0 y)))
          (continuous_frobInner_fun_plt (hcont_S0 y) (hcont_S0 y))))
  have hh2_Fq : ∀ t : ℝ, ∀ p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ),
      stepSchurFreshQuad M T fam m s r (V_of (t • p).1) =
        t ^ 2 * stepSchurFreshQuad M T fam m s r (V_of p.1) := fun t ⟨u, _⟩ => by
    unfold stepSchurFreshQuad
    simp only [Prod.smul_mk]
    simp_rw [hV_scale t u]
    have hY_sc : ∀ i : ι_f, (∑ y : ι_c, (torusP fam h m_c i y : ℂ) • ((t : ℂ) • V_of u y)) =
        (t : ℂ) • (∑ y : ι_c, (torusP fam h m_c i y : ℂ) • V_of u y) := fun i => by
      simp_rw [smul_comm _ (t : ℂ), ← Finset.smul_sum]
    dsimp only [m_c, h, ι_f, ι_c] at hY_sc
    have hanti_sc : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        lieAnticommBilin T ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * lieAnticommBilin T A B := fun A B => by
      unfold lieAnticommBilin
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
        frobInner_smul_left_plt, frobInner_smul_right_plt]; ring
    simp_rw [hY_sc, hsmul_sq, smul_comm _ ((t ^ 2 : ℝ) : ℂ), smul_comm _ (t : ℂ), ← Finset.smul_sum,
      ← smul_sub, hsmul_sq, smul_comm _ ((t ^ 2 : ℝ) : ℂ), ← Finset.smul_sum,
      frobInner_smul_left_plt, hanti_sc]
    have hpull2 : ∀ a b : ℝ, a * (t ^ 2 * b) = t ^ 2 * (a * b) := fun a b => by ring
    simp only [hpull2, ← Finset.mul_sum, ← mul_sub, ← mul_add]
    ring
  have hh4_F4 : ∀ t : ℝ, ∀ p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ),
      stepSchurFreshQuart M fam m s r (V_of (t • p).1) =
        t ^ 4 * stepSchurFreshQuart M fam m s r (V_of p.1) := fun t ⟨u, _⟩ => by
    unfold stepSchurFreshQuart
    simp only [Prod.smul_mk]
    simp_rw [hV_scale t u]
    have hY_sc : ∀ i : ι_f, (∑ y : ι_c, (torusP fam h m_c i y : ℂ) • ((t : ℂ) • V_of u y)) =
        (t : ℂ) • (∑ y : ι_c, (torusP fam h m_c i y : ℂ) • V_of u y) := fun i => by
      simp_rw [smul_comm _ (t : ℂ), ← Finset.smul_sum]
    dsimp only [m_c, h, ι_f, ι_c] at hY_sc
    simp_rw [hY_sc, hsmul_sq, smul_comm _ ((t ^ 2 : ℝ) : ℂ), smul_comm _ (t : ℂ), ← Finset.smul_sum,
      ← smul_sub, hsmul_sq, smul_comm _ ((t ^ 2 : ℝ) : ℂ), ← Finset.smul_sum,
      frobInner_smul_left_plt, frobInner_smul_right_plt]
    have hfn_sc : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        frobNormSq (((t ^ 2 : ℝ) : ℂ) • A) = t ^ 4 * frobNormSq A := fun A => by
      unfold frobNormSq; rw [frobInner_smul_left_plt, frobInner_smul_right_plt]; ring
    simp_rw [hfn_sc]
    have h4 : ∀ (x : ℝ), t ^ 2 * (t ^ 2 * x) = t ^ 4 * x := fun x => by ring
    have hpull4 : ∀ a b : ℝ, a * (t ^ 4 * b) = t ^ 4 * (a * b) := fun a b => by ring
    simp only [h4, hpull4, ← Finset.mul_sum, ← mul_sub]
    ring
  obtain ⟨C_fq, hCfq_nn, hCfq⟩ := hom024_prod_bound_plt (fun _ => 0)
    (fun p => stepSchurFreshQuad M T fam m s r (V_of p.1)) (fun _ => 0)
    continuous_const hcont_Fq continuous_const (fun _ _ => rfl) hh2_Fq (fun _ _ => by ring)
  obtain ⟨C_f4, hCf4_nn, hCf4⟩ := hom024_prod_bound_plt (fun _ => 0) (fun _ => 0)
    (fun p => stepSchurFreshQuart M fam m s r (V_of p.1))
    continuous_const continuous_const hcont_F4 (fun _ _ => rfl) (fun _ _ => by ring) hh4_F4
  have hFq_prod_int : Integrable (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      stepSchurFreshQuad M T fam m s r (V_of p.1) * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2))
      (volume.prod volume) :=
    poly_mul_prod_gaussDensity_integrable B₁ hB₁_herm c₁ hc₁ hB₁_lo B₂ hB₂_herm _ hc₂ hB₂_lo
      (fun u _ => stepSchurFreshQuad M T fam m s r (V_of u)) hcont_Fq C_fq hCfq_nn 2
      (fun u v => by simpa using hCfq u v)
  have hF4_prod_int : Integrable (fun p : (Fin D₁ → ℝ) × (Fin D₂ → ℝ) =>
      stepSchurFreshQuart M fam m s r (V_of p.1) * (gaussDensity B₁ p.1 * gaussDensity B₂ p.2))
      (volume.prod volume) :=
    poly_mul_prod_gaussDensity_integrable B₁ hB₁_herm c₁ hc₁ hB₁_lo B₂ hB₂_herm _ hc₂ hB₂_lo
      (fun u _ => stepSchurFreshQuart M fam m s r (V_of u)) hcont_F4 C_f4 hCf4_nn 2
      (fun u v => by simpa using hCf4 u v)
  -- Also integrability on `centeredGaussProb B₁` for `stepSchurFreshQuad (V_of u)` and `stepSchurFreshQuart (V_of u)`!
  have hFq_B1_int : Integrable (fun u : Fin D₁ → ℝ => stepSchurFreshQuad M T fam m s r (V_of u))
      (centeredGaussProb B₁) := by
    have hZ1_pos : 0 < gaussZ B₁ := (gaussZ_exact_formula B₁ hB₁_herm c₁ hc₁ hB₁_lo).2.1
    have hZ2_pos : 0 < gaussZ B₂ := (gaussZ_exact_formula B₂ hB₂_herm _ hc₂ hB₂_lo).2.1
    have hmeas1 : Measurable (fun u : Fin D₁ → ℝ => ENNReal.ofReal (gaussDensity B₁ u / gaussZ B₁)) :=
      ENNReal.continuous_ofReal.measurable.comp ((continuous_gaussDensity_plt B₁).div_const _).measurable
    rw [centeredGaussProb, integrable_withDensity_iff hmeas1
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hpi := (MeasureTheory.integrable_prod_iff hFq_prod_int.aestronglyMeasurable).mp hFq_prod_int
    have hnorm := hpi.2.div_const (gaussZ B₁ * gaussZ B₂)
    have hmeas_tr : Measurable (fun u : Fin D₁ → ℝ => (ENNReal.ofReal (gaussDensity B₁ u / gaussZ B₁)).toReal) :=
      ENNReal.measurable_toReal.comp (ENNReal.continuous_ofReal.measurable.comp
        ((continuous_gaussDensity_plt B₁).div_const _).measurable)
    have hmeas_fq : Measurable (fun u : Fin D₁ → ℝ => stepSchurFreshQuad M T fam m s r (V_of u)) :=
      (hcont_Fq.comp (continuous_id.prodMk (continuous_const (y := (0 : Fin D₂ → ℝ))))).measurable
    refine hnorm.mono' (hmeas_fq.mul hmeas_tr).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    have hgd_nn : 0 ≤ gaussDensity B₁ u / gaussZ B₁ := div_nonneg (Real.exp_pos _).le hZ1_pos.le
    rw [ENNReal.toReal_ofReal hgd_nn, Real.norm_eq_abs, abs_mul, abs_of_nonneg hgd_nn]
    have hRHS_eq : (∫ v : Fin D₂ → ℝ, ‖stepSchurFreshQuad M T fam m s r (V_of u) *
          (gaussDensity B₁ u * gaussDensity B₂ v)‖) / (gaussZ B₁ * gaussZ B₂) =
        |stepSchurFreshQuad M T fam m s r (V_of u)| * (gaussDensity B₁ u / gaussZ B₁) := by
      have hpt : ∀ v : Fin D₂ → ℝ, ‖stepSchurFreshQuad M T fam m s r (V_of u) *
            (gaussDensity B₁ u * gaussDensity B₂ v)‖ =
          (|stepSchurFreshQuad M T fam m s r (V_of u)| * gaussDensity B₁ u) * gaussDensity B₂ v := fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ gaussDensity B₁ u from (Real.exp_pos _).le),
          abs_of_nonneg (show 0 ≤ gaussDensity B₂ v from (Real.exp_pos _).le)]
        ring
      simp_rw [hpt, integral_const_mul]
      change (|stepSchurFreshQuad M T fam m s r (V_of u)| * gaussDensity B₁ u * gaussZ B₂) /
        (gaussZ B₁ * gaussZ B₂) = _
      field_simp [hZ1_pos.ne', hZ2_pos.ne']
    change _ ≤ (∫ v : Fin D₂ → ℝ, ‖stepSchurFreshQuad M T fam m s r (V_of u) *
        (gaussDensity B₁ u * gaussDensity B₂ v)‖) / (gaussZ B₁ * gaussZ B₂)
    rw [hRHS_eq]
  have hF4_B1_int : Integrable (fun u : Fin D₁ → ℝ => stepSchurFreshQuart M fam m s r (V_of u))
      (centeredGaussProb B₁) := by
    have hZ1_pos : 0 < gaussZ B₁ := (gaussZ_exact_formula B₁ hB₁_herm c₁ hc₁ hB₁_lo).2.1
    have hZ2_pos : 0 < gaussZ B₂ := (gaussZ_exact_formula B₂ hB₂_herm _ hc₂ hB₂_lo).2.1
    have hmeas1 : Measurable (fun u : Fin D₁ → ℝ => ENNReal.ofReal (gaussDensity B₁ u / gaussZ B₁)) :=
      ENNReal.continuous_ofReal.measurable.comp ((continuous_gaussDensity_plt B₁).div_const _).measurable
    rw [centeredGaussProb, integrable_withDensity_iff hmeas1
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hpi := (MeasureTheory.integrable_prod_iff hF4_prod_int.aestronglyMeasurable).mp hF4_prod_int
    have hnorm := hpi.2.div_const (gaussZ B₁ * gaussZ B₂)
    have hmeas_tr : Measurable (fun u : Fin D₁ → ℝ => (ENNReal.ofReal (gaussDensity B₁ u / gaussZ B₁)).toReal) :=
      ENNReal.measurable_toReal.comp (ENNReal.continuous_ofReal.measurable.comp
        ((continuous_gaussDensity_plt B₁).div_const _).measurable)
    have hmeas_f4 : Measurable (fun u : Fin D₁ → ℝ => stepSchurFreshQuart M fam m s r (V_of u)) :=
      (hcont_F4.comp (continuous_id.prodMk (continuous_const (y := (0 : Fin D₂ → ℝ))))).measurable
    refine hnorm.mono' (hmeas_f4.mul hmeas_tr).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    have hgd_nn : 0 ≤ gaussDensity B₁ u / gaussZ B₁ := div_nonneg (Real.exp_pos _).le hZ1_pos.le
    rw [ENNReal.toReal_ofReal hgd_nn, Real.norm_eq_abs, abs_mul, abs_of_nonneg hgd_nn]
    have hRHS_eq : (∫ v : Fin D₂ → ℝ, ‖stepSchurFreshQuart M fam m s r (V_of u) *
          (gaussDensity B₁ u * gaussDensity B₂ v)‖) / (gaussZ B₁ * gaussZ B₂) =
        |stepSchurFreshQuart M fam m s r (V_of u)| * (gaussDensity B₁ u / gaussZ B₁) := by
      have hpt : ∀ v : Fin D₂ → ℝ, ‖stepSchurFreshQuart M fam m s r (V_of u) *
            (gaussDensity B₁ u * gaussDensity B₂ v)‖ =
          (|stepSchurFreshQuart M fam m s r (V_of u)| * gaussDensity B₁ u) * gaussDensity B₂ v := fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ gaussDensity B₁ u from (Real.exp_pos _).le),
          abs_of_nonneg (show 0 ≤ gaussDensity B₂ v from (Real.exp_pos _).le)]
        ring
      simp_rw [hpt, integral_const_mul]
      change (|stepSchurFreshQuart M fam m s r (V_of u)| * gaussDensity B₁ u * gaussZ B₂) /
        (gaussZ B₁ * gaussZ B₂) = _
      field_simp [hZ1_pos.ne', hZ2_pos.ne']
    change _ ≤ (∫ v : Fin D₂ → ℝ, ‖stepSchurFreshQuart M fam m s r (V_of u) *
        (gaussDensity B₁ u * gaussDensity B₂ v)‖) / (gaussZ B₁ * gaussZ B₂)
    rw [hRHS_eq]
  exact ⟨hFdelta_int, hFdelta_v_int, hFq_prod_int, hF4_prod_int, hFq_B1_int, hF4_B1_int⟩

/-- **Exact Layer-`r` Schur Conditional Expectation Identity (`v1.tex §4`):**
for EVERY `r : Fin s`, conditioning on the coarser layers via `multiLayerSchurEquiv` and
integrating out the independent Gaussian residual `Z_r` via `physical_schur_gaussian_expect_formula`,
`obs_B_gaussian_expect_row`, and `physical_schur_combined_scalar` yields the EXACT identity:
`∫ z, stepSchurDelta(X_r, X_{r+1}) ∂(centeredGaussProb Q) = stepSchurConst + ∫ z, stepSchurFreshQuad(X_r) ∂(centeredGaussProb Q) + ∫ z, stepSchurFreshQuart(X_r) ∂(centeredGaussProb Q)`! -/
public theorem multilayer_step_delta_expect_eq
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin s) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let X : (Fin D → ℝ) → ∀ r' : Fin (s + 1), TorusSite (torusDim m L r'.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r' x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r' x : ℂ) • T a
    ∫ z, stepSchurDelta M fam m s r (X z r.castSucc) (X z r.succ) ∂(centeredGaussProb Q) =
      stepSchurConst M T fam m s r +
      (∫ z, stepSchurFreshQuad M T fam m s r (X z r.castSucc) ∂(centeredGaussProb Q)) +
      (∫ z, stepSchurFreshQuart M fam m s r (X z r.castSucc) ∂(centeredGaussProb Q)) := by
  intro Q X
  let m_c := torusDim m L r.castSucc.val
  let h := s - 1 - r.val
  let ι_f := TorusSite (m_c * L)
  let ι_c := TorusSite m_c
  let A_mat : Matrix ι_f ι_f ℝ := fun i j =>
    torusK fam h (m_c * L) i j +
      ∑ w : ι_c, torusQ smoothL5Profile1D L m_c w i * torusQ smoothL5Profile1D L m_c w j
  let C_mat : Matrix ι_f ι_f ℝ := fun i j => torusC fam h m_c i j
  have hA_herm : A_mat.IsHermitian := by
    ext i j; rw [Matrix.conjTranspose_apply, star_trivial]; dsimp only [A_mat]
    rw [torusK_symm hL fam h (m_c * L) j i]
    congr 1; exact Finset.sum_congr rfl fun w _ => mul_comm _ _
  have hA_lo : ∀ v : ι_f → ℝ,
      (1 / (1215000 * (L : ℝ) ^ 2)) * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A_mat *ᵥ v) := by
    intro v
    have hc := torus_cond_prec_posDef hL fam hL_hist h m_c v
    have hLpos : (0 : ℝ) < 1215000 * (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
      positivity
    have hquad : dotProduct v (A_mat *ᵥ v) =
        (∑ x : ι_f, ∑ y : ι_f, v x * torusK fam h (m_c * L) x y * v y) +
        (∑ Y : ι_c, (∑ x : ι_f, torusQ smoothL5Profile1D L m_c Y x * v x) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, A_mat]
      have hexp : ∀ x : ι_f, v x * (∑ y : ι_f, (torusK fam h (m_c * L) x y +
            ∑ Y : ι_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) * v y) =
          (∑ y : ι_f, v x * torusK fam h (m_c * L) x y * v y) +
          ∑ Y : ι_c, (torusQ smoothL5Profile1D L m_c Y x * v x) *
            (∑ y : ι_f, torusQ smoothL5Profile1D L m_c Y y * v y) := by
        intro x
        simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        · rw [Finset.mul_sum]
          have hsw : (∑ y : ι_f, v x * ((∑ Y : ι_c, torusQ smoothL5Profile1D L m_c Y x *
              torusQ smoothL5Profile1D L m_c Y y) * v y)) =
              ∑ y : ι_f, ∑ Y : ι_c, (torusQ smoothL5Profile1D L m_c Y x * v x) *
                (torusQ smoothL5Profile1D L m_c Y y * v y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun Y _ => by ring
          rw [hsw, Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hexp, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => by rw [← Finset.sum_mul, sq]
    rw [hquad, one_div, inv_mul_le_iff₀ hLpos]; exact hc
  have hAC : A_mat * C_mat = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [A_mat, C_mat]
    simp_rw [add_mul, Finset.sum_add_distrib]
    exact torus_KC_plus_QstarQC_eq_I hL fam h m_c x y
  -- Build the Schur block-split equivalence `E_split : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D₁ → ℝ) × (Fin D₂ → ℝ)`
  let RestIdx := { idx : MultiLayerSchurIdx m L s // ¬ isSchurLayer r idx }
  let D₁ : ℕ := Fintype.card (RestIdx × Fin M.dim)
  let D₂ : ℕ := Fintype.card (ι_f × Fin M.dim)
  let e1 : RestIdx × Fin M.dim ≃ Fin D₁ := Fintype.equivFin (RestIdx × Fin M.dim)
  let e2 : ι_f × Fin M.dim ≃ Fin D₂ := Fintype.equivFin (ι_f × Fin M.dim)
  let eLayer : { idx : MultiLayerSchurIdx m L s // isSchurLayer r idx } ≃ ι_f :=
    { toFun := fun ⟨idx, hidx⟩ =>
        match idx, hidx with
        | Sum.inr ⟨r', x⟩, hidx => by
          have hr' : r' = r := hidx
          subst hr'; exact x
      invFun := fun x => ⟨Sum.inr ⟨r, x⟩, rfl⟩
      left_inv := fun ⟨idx, hidx⟩ => by
        cases idx with
        | inl _ => exact False.elim hidx
        | inr rx =>
          rcases rx with ⟨r', x⟩
          have hr' : r' = r := hidx
          subst hr'; rfl
      right_inv := fun x => rfl }
  have hD_sum : D₁ + D₂ = D := by
    have hcard_schur : Fintype.card (MultiLayerSchurIdx m L s) =
        Fintype.card (MultiLayerUnpinnedSite m L s) := by
      have hfin := LinearEquiv.finrank_eq (multiLayerSchurEquiv fam m s)
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfin
      exact hfin.symm
    have hpart := Fintype.card_subtype_compl (isSchurLayer (m := m) (L := L) (s := s) r)
    have hlay : Fintype.card { idx : MultiLayerSchurIdx m L s // isSchurLayer r idx } =
        Fintype.card ι_f := Fintype.card_congr eLayer
    have hD_card : D = Fintype.card (MultiLayerUnpinnedSite m L s) * M.dim := by
      simpa [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr eIdx).symm
    dsimp only [D₁, D₂]
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hle_sub : Fintype.card { idx : MultiLayerSchurIdx m L s // isSchurLayer r idx } ≤
        Fintype.card (MultiLayerSchurIdx m L s) :=
      Fintype.card_subtype_le (isSchurLayer (m := m) (L := L) (s := s) r)
    have hsum_c : Fintype.card RestIdx + Fintype.card ι_f = Fintype.card (MultiLayerUnpinnedSite m L s) := by
      have h1 : Fintype.card RestIdx = Fintype.card (MultiLayerSchurIdx m L s) -
          Fintype.card { idx : MultiLayerSchurIdx m L s // isSchurLayer r idx } := hpart
      omega
    rw [hD_card, ← add_mul, hsum_c]
  let Φs := multiLayerSchurEquiv fam m s
  let E_split : (Fin D → ℝ) ≃ₗ[ℝ] ((Fin D₁ → ℝ) × (Fin D₂ → ℝ)) :=
    { toFun := fun z =>
        (fun i => Φs (fun p => z (eIdx (p, (e1.symm i).2))) (e1.symm i).1.1,
         fun j => Φs (fun p => z (eIdx (p, (e2.symm j).2))) (Sum.inr ⟨r, (e2.symm j).1⟩))
      invFun := fun uv k =>
        let a := (eIdx.symm k).2
        let w : MultiLayerSchurIdx m L s → ℝ := fun idx =>
          if hidx : isSchurLayer r idx then
            uv.2 (e2 (eLayer ⟨idx, hidx⟩, a))
          else
            uv.1 (e1 (⟨idx, hidx⟩, a))
        Φs.symm w (eIdx.symm k).1
      map_add' := fun z₁ z₂ => by
        ext i
        · simp only [Prod.fst_add, Pi.add_apply]
          exact congrFun (Φs.map_add (fun p => z₁ (eIdx (p, (e1.symm i).2)))
            (fun p => z₂ (eIdx (p, (e1.symm i).2)))) (e1.symm i).1.1
        · simp only [Prod.snd_add, Pi.add_apply]
          exact congrFun (Φs.map_add (fun p => z₁ (eIdx (p, (e2.symm i).2)))
            (fun p => z₂ (eIdx (p, (e2.symm i).2)))) (Sum.inr ⟨r, (e2.symm i).1⟩)
      map_smul' := fun c z => by
        ext i
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact congrFun (Φs.map_smul c (fun p => z (eIdx (p, (e1.symm i).2)))) (e1.symm i).1.1
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact congrFun (Φs.map_smul c (fun p => z (eIdx (p, (e2.symm i).2)))) (Sum.inr ⟨r, (e2.symm i).1⟩)
      left_inv := fun z => by
        funext k
        dsimp only
        have hw : (fun idx : MultiLayerSchurIdx m L s =>
            if hidx : isSchurLayer r idx then
              Φs (fun p => z (eIdx (p, (e2.symm (e2 (eLayer ⟨idx, hidx⟩, (eIdx.symm k).2))).2)))
                (Sum.inr ⟨r, (e2.symm (e2 (eLayer ⟨idx, hidx⟩, (eIdx.symm k).2))).1⟩)
            else
              Φs (fun p => z (eIdx (p, (e1.symm (e1 (⟨idx, hidx⟩, (eIdx.symm k).2))).2)))
                (e1.symm (e1 (⟨idx, hidx⟩, (eIdx.symm k).2))).1.1) =
            Φs (fun p => z (eIdx (p, (eIdx.symm k).2))) := by
          funext idx
          split_ifs with hidx
          · simp only [Equiv.symm_apply_apply]
            cases idx with
            | inl _ => exact False.elim hidx
            | inr rx =>
              rcases rx with ⟨r', x⟩
              have hr' : r' = r := hidx
              subst hr'; rfl
          · simp only [Equiv.symm_apply_apply]
        rw [hw, Φs.symm_apply_apply, Equiv.apply_symm_apply]
      right_inv := fun uv => by
        ext i
        · dsimp only
          have harg : (fun p => Φs.symm
              (fun idx => if hidx : isSchurLayer r idx then
                uv.2 (e2 (eLayer ⟨idx, hidx⟩, (eIdx.symm (eIdx (p, (e1.symm i).2))).2))
              else
                uv.1 (e1 (⟨idx, hidx⟩, (eIdx.symm (eIdx (p, (e1.symm i).2))).2)))
              (eIdx.symm (eIdx (p, (e1.symm i).2))).1) =
            Φs.symm (fun idx => if hidx : isSchurLayer r idx then
              uv.2 (e2 (eLayer ⟨idx, hidx⟩, (e1.symm i).2))
            else
              uv.1 (e1 (⟨idx, hidx⟩, (e1.symm i).2))) := by
            funext p; simp only [Equiv.symm_apply_apply]
          rw [harg, Φs.apply_symm_apply]
          have hnot : ¬ isSchurLayer r (e1.symm i).1.1 := (e1.symm i).1.2
          simp [hnot]
        · dsimp only
          have harg : (fun p => Φs.symm
              (fun idx => if hidx : isSchurLayer r idx then
                uv.2 (e2 (eLayer ⟨idx, hidx⟩, (eIdx.symm (eIdx (p, (e2.symm i).2))).2))
              else
                uv.1 (e1 (⟨idx, hidx⟩, (eIdx.symm (eIdx (p, (e2.symm i).2))).2)))
              (eIdx.symm (eIdx (p, (e2.symm i).2))).1) =
            Φs.symm (fun idx => if hidx : isSchurLayer r idx then
              uv.2 (e2 (eLayer ⟨idx, hidx⟩, (e2.symm i).2))
            else
              uv.1 (e1 (⟨idx, hidx⟩, (e2.symm i).2))) := by
            funext p; simp only [Equiv.symm_apply_apply]
          rw [harg, Φs.apply_symm_apply]
          have hyes : isSchurLayer r (Sum.inr ⟨r, (e2.symm i).1⟩) := rfl
          have heL : eLayer ⟨Sum.inr ⟨r, (e2.symm i).1⟩, hyes⟩ = (e2.symm i).1 := rfl
          simp only [hyes, ↓reduceDIte, heL, Prod.mk.eta, Equiv.apply_symm_apply] }
  -- Define `B₁` (rest of Schur block-diagonal precision) and `B₂ = colorDiagMat e2 A_mat`!
  let B₁_sc : Matrix RestIdx RestIdx ℝ := fun i j => multiLayerSchurBlockDiag fam m s i.1 j.1
  let B₁ : Matrix (Fin D₁) (Fin D₁) ℝ := colorDiagMat e1 B₁_sc
  let B₂ : Matrix (Fin D₂) (Fin D₂) ℝ := colorDiagMat e2 A_mat
  have hB₁_sc_herm : B₁_sc.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    dsimp only [B₁_sc]
    cases hi : i.1 with
    | inl Y =>
      cases hj : j.1 with
      | inl Z => exact torusK_symm hL fam s m Z.1 Y.1
      | inr _ => rfl
    | inr rx =>
      rcases rx with ⟨r₁, x⟩
      cases hj : j.1 with
      | inl _ => rfl
      | inr ry =>
        rcases ry with ⟨r₂, y⟩
        dsimp only [multiLayerSchurBlockDiag]
        by_cases hrr : r₁ = r₂
        · subst hrr; simp only [↓reduceDIte]
          rw [torusK_symm hL fam (s - 1 - r₁.val) (torusDim m L r₁.castSucc.val * L) y x]
          congr 1; exact Finset.sum_congr rfl fun Y _ => mul_comm _ _
        · have hrr' : r₂ ≠ r₁ := fun hc => hrr hc.symm
          simp [hrr, hrr']
  have hcd_herm : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
      (e : ι × Fin M.dim ≃ Fin N) (M_sc : Matrix ι ι ℝ),
      M_sc.IsHermitian → (colorDiagMat e M_sc).IsHermitian := by
    intro ι _ _ N e M_sc hM_sc
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, colorDiagMat]
    by_cases h2 : (e.symm i).2 = (e.symm j).2
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h2.symm hn),
        ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      have := congrFun (congrFun hM_sc (e.symm i).1) (e.symm j).1
      simpa [Matrix.conjTranspose_apply] using this
    · rw [ite_eq_right_iff.mpr (fun hn => absurd hn.symm h2),
        ite_eq_right_iff.mpr (fun hn => absurd hn h2)]
  have hB₁_herm : B₁.IsHermitian := by dsimp only [B₁]; exact hcd_herm e1 B₁_sc hB₁_sc_herm
  have hB₂_herm : B₂.IsHermitian := by dsimp only [B₂]; exact hcd_herm e2 A_mat hA_herm
  obtain ⟨cQ, hcQ, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hdot_color : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
      (e : ι × Fin M.dim ≃ Fin N) (M_sc : Matrix ι ι ℝ) (v : Fin N → ℝ),
      dotProduct v (colorDiagMat e M_sc *ᵥ v) =
        ∑ a : Fin M.dim, dotProduct (fun i => v (e (i, a))) (M_sc *ᵥ fun i => v (e (i, a))) := by
    intro ι _ _ N e M_sc v
    simp only [dotProduct, Matrix.mulVec]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1; rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [colorDiagMat]
    · intro b _ hba
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [colorDiagMat, Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  -- Quadratic form split `dotProduct z (Q *ᵥ z) = dotProduct u (B₁ *ᵥ u) + dotProduct v (B₂ *ᵥ v)`
  have hquad_split : ∀ z : Fin D → ℝ,
      dotProduct z (Q *ᵥ z) =
        dotProduct (E_split z).1 (B₁ *ᵥ (E_split z).1) +
        dotProduct (E_split z).2 (B₂ *ᵥ (E_split z).2) := by
    intro z
    have hcong := multiLayerSchur_matrix_congruence M hL fam spec hbwt m s
    rw [multiLayerFullMatrix_dotProduct_eq_plt spec m s eIdx z]
    dsimp only [B₁, B₂]
    rw [hdot_color e1 B₁_sc (E_split z).1, hdot_color e2 A_mat (E_split z).2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    let va : MultiLayerUnpinnedSite m L s → ℝ := fun p => z (eIdx (p, a))
    let wa : MultiLayerSchurIdx m L s → ℝ := Φs va
    have hS : LinearMap.toMatrix' Φs.toLinearMap *ᵥ va = wa :=
      LinearMap.toMatrix'_mulVec Φs.toLinearMap va
    have hLHS : dotProduct va (multiLayerScalarMatrix spec m s *ᵥ va) =
        dotProduct wa (multiLayerSchurBlockDiag fam m s *ᵥ wa) := by
      rw [← hcong, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hS]
    rw [hLHS]
    -- Split `∑ idx, wa idx * (B_diag *ᵥ wa) idx` by `isSchurLayer r`
    have hblock_zero : ∀ idx₁ idx₂ : MultiLayerSchurIdx m L s,
        (isSchurLayer r idx₁ ↔ ¬ isSchurLayer r idx₂) →
        multiLayerSchurBlockDiag fam m s idx₁ idx₂ = 0 := by
      intro idx₁ idx₂ hiff
      cases idx₁ with
      | inl _ =>
        cases idx₂ with
        | inl _ => simp [isSchurLayer] at hiff
        | inr _ => rfl
      | inr rx₁ =>
        rcases rx₁ with ⟨r₁, x₁⟩
        cases idx₂ with
        | inl _ => rfl
        | inr rx₂ =>
          rcases rx₂ with ⟨r₂, x₂⟩
          have hne : r₁ ≠ r₂ := by
            intro heq; subst heq
            simp only [isSchurLayer] at hiff
            tauto
          simp [multiLayerSchurBlockDiag, hne]
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (isSchurLayer r)]
    rw [add_comm]
    congr 1
    · -- `¬ isSchurLayer r` block matches `B₁_sc`!
      rw [Finset.sum_subtype (p := fun idx => ¬ isSchurLayer r idx)
        (Finset.univ.filter (fun idx => ¬ isSchurLayer r idx))
        (fun idx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun idx => wa idx * ∑ j : MultiLayerSchurIdx m L s, multiLayerSchurBlockDiag fam m s idx j * wa j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hwi : (E_split z).1 (e1 (i, a)) = wa i.1 := by
        simp [E_split, wa, va]
      rw [hwi]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (isSchurLayer r)]
      have hcross : (∑ j ∈ Finset.univ.filter (isSchurLayer r),
          multiLayerSchurBlockDiag fam m s i.1 j * wa j) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hblock_zero i.1 j (by simp [i.2, (Finset.mem_filter.mp hj).2]), zero_mul]
      rw [hcross, zero_add]
      rw [Finset.sum_subtype (p := fun idx => ¬ isSchurLayer r idx)
        (Finset.univ.filter (fun idx => ¬ isSchurLayer r idx))
        (fun idx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun j => multiLayerSchurBlockDiag fam m s i.1 j * wa j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hwj : (E_split z).1 (e1 (j, a)) = wa j.1 := by
        simp [E_split, wa, va]
      rw [hwj]
    · -- `isSchurLayer r` block matches `A_mat`!
      rw [Finset.sum_subtype (p := isSchurLayer r)
        (Finset.univ.filter (isSchurLayer r))
        (fun idx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun idx => wa idx * ∑ j : MultiLayerSchurIdx m L s, multiLayerSchurBlockDiag fam m s idx j * wa j),
        ← eLayer.symm.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hwx : (E_split z).2 (e2 (x, a)) = wa (eLayer.symm x).1 := by
        simp [E_split, wa, va, eLayer]
      rw [hwx]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (isSchurLayer r)]
      have hcross : (∑ j ∈ Finset.univ.filter (fun idx => ¬ isSchurLayer r idx),
          multiLayerSchurBlockDiag fam m s (eLayer.symm x).1 j * wa j) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hblock_zero (eLayer.symm x).1 j (by simp [(eLayer.symm x).2, (Finset.mem_filter.mp hj).2]), zero_mul]
      rw [hcross, add_zero]
      rw [Finset.sum_subtype (p := isSchurLayer r)
        (Finset.univ.filter (isSchurLayer r))
        (fun idx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun j => multiLayerSchurBlockDiag fam m s (eLayer.symm x).1 j * wa j),
        ← eLayer.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hwy : (E_split z).2 (e2 (y, a)) = wa (eLayer.symm y).1 := by
        simp [E_split, wa, va, eLayer]
      rw [hwy]
      congr 1
      change multiLayerSchurBlockDiag fam m s (Sum.inr ⟨r, x⟩) (Sum.inr ⟨r, y⟩) = A_mat x y
      dsimp only [multiLayerSchurBlockDiag, A_mat, m_c, h]
      simp only [↓reduceDIte]
      rfl
  -- Coercivity of `B₁` and `B₂` (from `hQ_lo` via `E_split.symm` for `B₁`, and `hA_lo` for `B₂`!)
  have hc2_pos : (0 : ℝ) < 1 / (1215000 * (L : ℝ) ^ 2) := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
    positivity
  have hB₂_lo : ∀ v : Fin D₂ → ℝ, (1 / (1215000 * (L : ℝ) ^ 2)) * (∑ j, v j ^ 2) ≤ dotProduct v (B₂ *ᵥ v) := by
    intro v
    dsimp only [B₂]
    rw [hdot_color e2 A_mat v, ← Equiv.sum_comp e2, Fintype.sum_prod_type_right, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hA_lo (fun i => v (e2 (i, a)))
  -- Derive `B₁` coercivity directly from `hQ_lo` on `z = E_split.symm (u, 0)`!
  obtain ⟨c₁, hc₁, hB₁_lo⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ u : Fin D₁ → ℝ, c₁ * (∑ i, u i ^ 2) ≤ dotProduct u (B₁ *ᵥ u) := by
    let A_mat_E : Fin D₁ → Fin D → ℝ := fun i k => (E_split (Pi.single k 1)).1 i
    let C_E : ℝ := 1 + ∑ i : Fin D₁, ∑ k : Fin D, (A_mat_E i k) ^ 2
    have hCE_pos : 0 < C_E := by
      have : 0 ≤ ∑ i : Fin D₁, ∑ k : Fin D, (A_mat_E i k) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp only [C_E]; linarith
    refine ⟨cQ / C_E, div_pos hcQ hCE_pos, fun u => ?_⟩
    let z := E_split.symm (u, 0)
    have hEz : E_split z = (u, 0) := E_split.apply_symm_apply (u, 0)
    have h1 := hQ_lo z
    rw [hquad_split z, hEz] at h1
    simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero] at h1
    have hlin : ∀ i : Fin D₁, u i = ∑ k : Fin D, A_mat_E i k * z k := by
      intro i
      have hdecomp : z = ∑ k : Fin D, z k • Pi.single k (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have happly := congrFun (congrArg Prod.fst (hEz ▸ congrArg E_split hdecomp)) i
      rw [map_sum] at happly
      simp only [Prod.fst_sum, Finset.sum_apply, map_smul, Prod.smul_fst, Pi.smul_apply,
        smul_eq_mul] at happly
      rw [happly]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hcs : ∑ i : Fin D₁, u i ^ 2 ≤ C_E * ∑ k : Fin D, z k ^ 2 := by
      calc ∑ i : Fin D₁, u i ^ 2
          = ∑ i : Fin D₁, (∑ k : Fin D, A_mat_E i k * z k) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [hlin i]
        _ ≤ ∑ i : Fin D₁, (∑ k : Fin D, (A_mat_E i k) ^ 2) * (∑ k : Fin D, z k ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ i : Fin D₁, ∑ k : Fin D, (A_mat_E i k) ^ 2) * (∑ k : Fin D, z k ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ C_E * ∑ k : Fin D, z k ^ 2 :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_E]; linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : (cQ / C_E) * (∑ i : Fin D₁, u i ^ 2) ≤ cQ * ∑ k : Fin D, z k ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hCE_pos]
      have := mul_le_mul_of_nonneg_left hcs hcQ.le
      linarith
    exact h2.trans h1
  -- Express `X z r.castSucc` as a function of `u = (E_split z).1` ONLY, and `X z r.succ` as `P V(u) + Z(v)`!
  let V_of : (Fin D₁ → ℝ) → ι_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun u y =>
    ∑ a : Fin M.dim,
      (multiLayerSchurRecon fam m s
        (fun idx => if hidx : isSchurLayer r idx then 0 else u (e1 (⟨idx, hidx⟩, a)))
        r.castSucc.val (by omega) y : ℂ) • T a
  let Z_of : (Fin D₂ → ℝ) → ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := gaussLieField T e2
  let matP : (ι_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    fun G i => ∑ y : ι_c, (torusP fam h m_c i y : ℂ) • G y
  have hV_eq : ∀ z : Fin D → ℝ, X z r.castSucc = V_of (E_split z).1 := by
    intro z; funext y
    dsimp only [X, V_of]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    let va : MultiLayerUnpinnedSite m L s → ℝ := fun p => z (eIdx (p, a))
    have hrecon : extendPinnedScalar va r.castSucc y =
        multiLayerSchurRecon fam m s (Φs va) r.castSucc.val (by omega) y := by
      by_cases h0 : r.castSucc = 0 ∧ y = 0
      · rcases h0 with ⟨hr0, hy0⟩
        subst hy0
        unfold extendPinnedScalar; simp only [hr0, and_self, ↓reduceDIte]
        have hrec0 : ∀ (k : ℕ) (hk : k ≤ s), k = 0 → multiLayerSchurRecon fam m s (Φs va) k hk 0 = 0 := by
          rintro _ _ rfl; simp [multiLayerSchurRecon]
        exact (hrec0 r.castSucc.val (by omega) (congrArg Fin.val hr0)).symm
      · have hleft := congrFun (Φs.left_inv va) ⟨⟨r.castSucc, y⟩, h0⟩
        unfold extendPinnedScalar; simp only [h0, ↓reduceDIte]
        exact hleft.symm
    rw [hrecon]
    refine multiLayerSchurRecon_indep_of_layer fam m s r (Φs va) _ (fun idx hnot => ?_)
      r.castSucc.val (Nat.le_refl r.val) y
    simp only [hnot, ↓reduceDIte, E_split, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Equiv.symm_apply_apply]
    rfl
  have hXsucc_eq : ∀ z : Fin D → ℝ, ∀ i : ι_f,
      X z r.succ i = matP (V_of (E_split z).1) i + Z_of (E_split z).2 i := by
    intro z i
    rw [← hV_eq z]
    dsimp only [X, matP, Z_of, gaussLieField]
    have hP_sum : (∑ y : ι_c, (torusP fam h m_c i y : ℂ) •
          ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc y : ℂ) • T a) =
        ∑ a : Fin M.dim, ((∑ y : ι_c, torusP fam h m_c i y *
          extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc y : ℝ) : ℂ) • T a := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_mul]
    rw [hP_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_smul, ← Complex.ofReal_add]
    congr 2
    have hZ_sc : (E_split z).2 (e2 (i, a)) =
        extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ i -
        ∑ y : ι_c, torusP fam h m_c i y *
          extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc y := by
      simp only [E_split, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply]
      rfl
    rw [hZ_sc]; ring
  -- Define `F_delta u v`, `F_quad u`, `F_quart u` and verify exact inner expectation over `v`!
  let F_delta : (Fin D₁ → ℝ) → (Fin D₂ → ℝ) → ℝ := fun u v =>
    stepSchurDelta M fam m s r (V_of u) (fun i => matP (V_of u) i + Z_of v i)
  -- Apply `centeredGaussProb_linearSplit_integral` to `F_delta`, `stepSchurFreshQuad`, `stepSchurFreshQuart`!
  -- First prove polynomial growth on `(u, v)` for `F_delta u v`, `stepSchurFreshQuad (V_of u)`, `stepSchurFreshQuart (V_of u)`!
  have hcont_V : ∀ y : ι_c, Continuous (fun u : Fin D₁ → ℝ => V_of u y) := by
    intro y
    have hrec_cont : ∀ (k : ℕ) (hk : k ≤ r.val) (x : TorusSite (torusDim m L k)) (a : Fin M.dim),
        Continuous (fun u : Fin D₁ → ℝ => multiLayerSchurRecon fam m s
          (fun idx => if hidx : isSchurLayer r idx then 0 else u (e1 (⟨idx, hidx⟩, a))) k (by omega) x) := by
      intro k
      induction k with
      | zero =>
        intro hk x a; unfold multiLayerSchurRecon
        by_cases hx : x = 0
        · simp only [hx, ↓reduceDIte]; exact continuous_const
        · have hnot : ¬ isSchurLayer r (Sum.inl ⟨x, hx⟩ : MultiLayerSchurIdx m L s) := by
            simp [isSchurLayer]
          simp only [hx, hnot, ↓reduceDIte]
          exact continuous_apply _
      | succ k ih =>
        intro hk x a; unfold multiLayerSchurRecon
        have hks : k < s := by omega
        have hnot : ¬ isSchurLayer r (Sum.inr ⟨⟨k, hks⟩, x⟩) := by
          simp only [isSchurLayer]; intro heq
          have hkv : k = r.val := congrArg Fin.val heq
          omega
        simp only [hnot, ↓reduceDIte]
        exact continuous_add_fun_plt (continuous_apply _) (continuous_finsetSum _ fun Y _ =>
          continuous_mul_fun_plt continuous_const (ih (Nat.le_of_succ_le hk) Y a))
    exact continuous_finsetSum _ fun a _ =>
      (Complex.continuous_ofReal.comp (hrec_cont r.castSucc.val (Nat.le_refl _) y a)).smul continuous_const
  have hV_scale : ∀ (t : ℝ) (u : Fin D₁ → ℝ) (y : ι_c),
      V_of (t • u) y = (t : ℂ) • V_of u y := by
    intro t u y
    have hrec_smul : ∀ (k : ℕ) (hk : k ≤ r.val) (x : TorusSite (torusDim m L k)) (a : Fin M.dim),
        multiLayerSchurRecon fam m s
          (fun idx => if hidx : isSchurLayer r idx then 0 else (t • u) (e1 (⟨idx, hidx⟩, a))) k (by omega) x =
        t * multiLayerSchurRecon fam m s
          (fun idx => if hidx : isSchurLayer r idx then 0 else u (e1 (⟨idx, hidx⟩, a))) k (by omega) x := by
      intro k
      induction k with
      | zero =>
        intro hk x a; unfold multiLayerSchurRecon
        by_cases hx : x = 0
        · simp only [hx, ↓reduceDIte]; ring
        · have hnot : ¬ isSchurLayer r (Sum.inl ⟨x, hx⟩ : MultiLayerSchurIdx m L s) := by
            simp [isSchurLayer]
          simp only [hx, hnot, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
      | succ k ih =>
        intro hk x a; unfold multiLayerSchurRecon
        have hks : k < s := by omega
        have hnot : ¬ isSchurLayer r (Sum.inr ⟨⟨k, hks⟩, x⟩) := by
          simp only [isSchurLayer]; intro heq
          have hkv : k = r.val := congrArg Fin.val heq
          omega
        simp only [hnot, ↓reduceDIte]
        have h1 : (t • u) (e1 (⟨Sum.inr ⟨⟨k, hks⟩, x⟩, hnot⟩, a)) =
            t * u (e1 (⟨Sum.inr ⟨⟨k, hks⟩, x⟩, hnot⟩, a)) := rfl
        rw [h1, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [ih (Nat.le_of_succ_le hk) Y a]; ring
    dsimp only [V_of]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [hrec_smul r.castSucc.val (Nat.le_refl _) y a, Complex.ofReal_mul, smul_smul]
  obtain ⟨hFdelta_int, hFdelta_v_int, hFq_prod_int, hF4_prod_int, hFq_B1_int, hF4_B1_int⟩ :=
    stepSchurDelta_integrability_plt M fam T m s r e2 B₁ hB₁_herm c₁ hc₁ hB₁_lo
      B₂ hB₂_herm _ hc2_pos hB₂_lo V_of hcont_V hV_scale
  have hinner_eq : ∀ u : Fin D₁ → ℝ,
      ∫ v : Fin D₂ → ℝ, F_delta u v ∂(centeredGaussProb B₂) =
        stepSchurConst M T fam m s r +
        stepSchurFreshQuad M T fam m s r (V_of u) +
        stepSchurFreshQuart M fam m s r (V_of u) := fun u =>
    stepSchurDelta_inner_expect_plt M hL fam T hskew horth hclosed hsimple hcas m s r e2
      (V_of u) (fun y => by
        dsimp only [V_of]
        refine Submodule.sum_mem _ fun a _ => ?_
        have hsm : ((multiLayerSchurRecon fam m s
            (fun idx => if hidx : isSchurLayer r idx then 0 else u (e1 (⟨idx, hidx⟩, a)))
            r.castSucc.val (by omega) y : ℝ) : ℂ) • T a =
            (multiLayerSchurRecon fam m s
              (fun idx => if hidx : isSchurLayer r idx then 0 else u (e1 (⟨idx, hidx⟩, a)))
              r.castSucc.val (by omega) y) • T a := by
          ext p q; simp [Matrix.smul_apply, Complex.real_smul]
        rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
      hA_herm hA_lo hAC (hFdelta_v_int u)
  -- Apply `centeredGaussProb_linearSplit_integral` to all three integrals!
  have hL_split := centeredGaussProb_linearSplit_integral hD_sum Q hQ_herm cQ hcQ hQ_lo
    B₁ hB₁_herm c₁ hc₁ hB₁_lo B₂ hB₂_herm _ hc2_pos hB₂_lo E_split hquad_split F_delta hFdelta_int
  have hQ_split := centeredGaussProb_linearSplit_integral hD_sum Q hQ_herm cQ hcQ hQ_lo
    B₁ hB₁_herm c₁ hc₁ hB₁_lo B₂ hB₂_herm _ hc2_pos hB₂_lo E_split hquad_split
    (fun u _ => stepSchurFreshQuad M T fam m s r (V_of u)) hFq_prod_int
  have h4_split := centeredGaussProb_linearSplit_integral hD_sum Q hQ_herm cQ hcQ hQ_lo
    B₁ hB₁_herm c₁ hc₁ hB₁_lo B₂ hB₂_herm _ hc2_pos hB₂_lo E_split hquad_split
    (fun u _ => stepSchurFreshQuart M fam m s r (V_of u)) hF4_prod_int
  have hprob1 : IsProbabilityMeasure (centeredGaussProb B₁) :=
    centeredGaussProb_isProb B₁ hB₁_herm c₁ hc₁ hB₁_lo
  have hprob2 : IsProbabilityMeasure (centeredGaussProb B₂) :=
    centeredGaussProb_isProb B₂ hB₂_herm _ hc2_pos hB₂_lo
  -- Assemble the final identity!
  have hLHS_rew : (∫ z, stepSchurDelta M fam m s r (X z r.castSucc) (X z r.succ) ∂(centeredGaussProb Q)) =
      ∫ z, F_delta (E_split z).1 (E_split z).2 ∂(centeredGaussProb Q) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [F_delta]
    rw [hV_eq z]
    congr 1; funext i; exact hXsucc_eq z i
  have hQ_rew : (∫ z, stepSchurFreshQuad M T fam m s r (X z r.castSucc) ∂(centeredGaussProb Q)) =
      ∫ u, stepSchurFreshQuad M T fam m s r (V_of u) ∂(centeredGaussProb B₁) := by
    have h1 : (∫ z, stepSchurFreshQuad M T fam m s r (X z r.castSucc) ∂(centeredGaussProb Q)) =
        ∫ z, stepSchurFreshQuad M T fam m s r (V_of (E_split z).1) ∂(centeredGaussProb Q) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hV_eq z])
    rw [h1, hQ_split]
    simp_rw [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have h4_rew : (∫ z, stepSchurFreshQuart M fam m s r (X z r.castSucc) ∂(centeredGaussProb Q)) =
      ∫ u, stepSchurFreshQuart M fam m s r (V_of u) ∂(centeredGaussProb B₁) := by
    have h1 : (∫ z, stepSchurFreshQuart M fam m s r (X z r.castSucc) ∂(centeredGaussProb Q)) =
        ∫ z, stepSchurFreshQuart M fam m s r (V_of (E_split z).1) ∂(centeredGaussProb Q) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hV_eq z])
    rw [h1, h4_split]
    simp_rw [MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hLHS_rew, hL_split, hQ_rew, h4_rew]
  simp_rw [hinner_eq]
  rw [integral_add_fun_plt (integrable_add_fun_plt (integrable_const _) hFq_B1_int) hF4_B1_int,
    integral_add_fun_plt (integrable_const _) hFq_B1_int,
    MeasureTheory.integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

/-! #### Exact Dihedral `D₄` Invariance of Layer Expectations Under `centeredGaussProb Q` -/

private lemma squareSymTorus_inv_left_plt (n : ℕ) (g : Fin 8) (p : TorusSite n) :
    squareSymTorus n (squareSymInv g) (squareSymTorus n g p) = p := by
  fin_cases g <;> rcases p with ⟨p1, p2⟩ <;> simp [squareSymTorus, squareSymInv]

private lemma squareSymTorus_inv_right_plt (n : ℕ) (g : Fin 8) (p : TorusSite n) :
    squareSymTorus n g (squareSymTorus n (squareSymInv g) p) = p := by
  fin_cases g <;> rcases p with ⟨p1, p2⟩ <;> simp [squareSymTorus, squareSymInv]

private def squareSymTorusEquiv_plt (n : ℕ) (g : Fin 8) : TorusSite n ≃ TorusSite n where
  toFun := squareSymTorus n g
  invFun := squareSymTorus n (squareSymInv g)
  left_inv := squareSymTorus_inv_left_plt n g
  right_inv := squareSymTorus_inv_right_plt n g

private lemma squareSymTorus_add_plt (n : ℕ) (g : Fin 8) (p q : TorusSite n) :
    squareSymTorus n g (p + q) = squareSymTorus n g p + squareSymTorus n g q := by
  fin_cases g <;> rcases p with ⟨p1, p2⟩ <;> rcases q with ⟨q1, q2⟩ <;>
    exact Prod.ext (by simp [squareSymTorus]; try ring) (by simp [squareSymTorus]; try ring)

private def squareSymFineShift_plt (m L : ℕ) : Fin 8 → TorusSite (m * L)
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (((L - 1 : ℕ) : ZMod (m * L)), 0)
  | ⟨2, _⟩ => (((L - 1 : ℕ) : ZMod (m * L)), ((L - 1 : ℕ) : ZMod (m * L)))
  | ⟨3, _⟩ => (0, ((L - 1 : ℕ) : ZMod (m * L)))
  | ⟨4, _⟩ => (0, ((L - 1 : ℕ) : ZMod (m * L)))
  | ⟨5, _⟩ => (0, 0)
  | ⟨6, _⟩ => (((L - 1 : ℕ) : ZMod (m * L)), 0)
  | ⟨7, _⟩ => (((L - 1 : ℕ) : ZMod (m * L)), ((L - 1 : ℕ) : ZMod (m * L)))

private def squareSymBlockPerm_plt (L : ℕ) : Fin 8 → (Fin L × Fin L ≃ Fin L × Fin L)
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ =>
      { toFun := fun p => (Fin.rev p.2, p.1)
        invFun := fun p => (p.2, Fin.rev p.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨2, _⟩ =>
      { toFun := fun p => (Fin.rev p.1, Fin.rev p.2)
        invFun := fun p => (Fin.rev p.1, Fin.rev p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨3, _⟩ =>
      { toFun := fun p => (p.2, Fin.rev p.1)
        invFun := fun p => (Fin.rev p.2, p.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨4, _⟩ =>
      { toFun := fun p => (p.1, Fin.rev p.2)
        invFun := fun p => (p.1, Fin.rev p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨5, _⟩ => Equiv.prodComm (Fin L) (Fin L)
  | ⟨6, _⟩ =>
      { toFun := fun p => (Fin.rev p.1, p.2)
        invFun := fun p => (Fin.rev p.1, p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨7, _⟩ =>
      { toFun := fun p => (Fin.rev p.2, Fin.rev p.1)
        invFun := fun p => (Fin.rev p.2, Fin.rev p.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }

private lemma smoothL5BumpWeight_squareSymBlockPerm_plt (L : ℕ) (g : Fin 8) (p : Fin L × Fin L) :
    smoothL5BumpWeight L (squareSymBlockPerm_plt L g p) = smoothL5BumpWeight L p := by
  have hswap : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (q.2, q.1) = smoothL5BumpWeight L q := fun q => by
    unfold smoothL5BumpWeight; ring
  have hrev1 : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (Fin.rev q.1, q.2) = smoothL5BumpWeight L q :=
    fun q => (smoothL5BumpWeight_rev L q).1
  have hrev2 : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (q.1, Fin.rev q.2) = smoothL5BumpWeight L q :=
    fun q => (smoothL5BumpWeight_rev L q).2
  fin_cases g
  · rfl
  · exact (hrev1 (p.2, p.1)).trans (hswap p)
  · exact (hrev1 (p.1, Fin.rev p.2)).trans (hrev2 p)
  · exact (hrev2 (p.2, p.1)).trans (hswap p)
  · exact hrev2 p
  · exact hswap p
  · exact hrev1 p
  · exact (hrev1 (p.2, Fin.rev p.1)).trans ((hrev2 (p.2, p.1)).trans (hswap p))

private lemma zmod_mul_L_lift_add_plt (m L : ℕ) [NeZero m] [NeZero L] (a b : ZMod m) :
    (((a + b).val * L : ℕ) : ZMod (m * L)) =
      ((a.val * L : ℕ) : ZMod (m * L)) + ((b.val * L : ℕ) : ZMod (m * L)) := by
  have h1 : (a.val + b.val) % m = (a + b).val := (ZMod.val_add a b).symm
  have h2 : ∃ q : ℕ, a.val + b.val = (a + b).val + m * q :=
    ⟨(a.val + b.val) / m, by rw [← h1, Nat.mod_add_div]⟩
  rcases h2 with ⟨q, hq⟩
  have hmul : (a.val + b.val) * L = (a + b).val * L + (m * L) * q := by nlinarith
  have hcast := congrArg (fun k : ℕ => (k : ZMod (m * L))) hmul
  rw [Nat.cast_add, Nat.cast_mul (m * L) q, ZMod.natCast_self, zero_mul, add_zero] at hcast
  rw [← hcast]; push_cast; ring

private lemma zmod_mul_L_lift_neg_plt (m L : ℕ) [NeZero m] [NeZero L] (a : ZMod m) :
    (((-a).val * L : ℕ) : ZMod (m * L)) = -((a.val * L : ℕ) : ZMod (m * L)) := by
  have h := zmod_mul_L_lift_add_plt m L a (-a)
  simp only [add_neg_cancel, ZMod.val_zero, zero_mul, Nat.cast_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma zmod_fin_rev_cast_plt (m L : ℕ) [NeZero L] (r : Fin L) :
    (((Fin.rev r).val : ℕ) : ZMod (m * L)) =
      (((L - 1 : ℕ) : ZMod (m * L))) - ((r.val : ℕ) : ZMod (m * L)) := by
  have h : (Fin.rev r).val + r.val = L - 1 := by
    simp only [Fin.val_rev]; have := r.isLt; omega
  have hcast := congrArg (fun k : ℕ => (k : ZMod (m * L))) h
  push_cast at hcast
  exact eq_sub_of_add_eq hcast

private def torusBlockSite_plt (m L : ℕ) (Y : TorusSite m) (p : Fin L × Fin L) : TorusSite (m * L) :=
  (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)), ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))

private lemma torusBlockSite_squareSym_plt {m L : ℕ} [NeZero m] [NeZero L]
    (g : Fin 8) (b : TorusSite m) (Y : TorusSite m) (p : Fin L × Fin L) :
    let bL : TorusSite (m * L) := (((b.1.val * L : ℕ) : ZMod (m * L)), ((b.2.val * L : ℕ) : ZMod (m * L)))
    torusBlockSite_plt m L (squareSymTorus m g Y + b) (squareSymBlockPerm_plt L g p) =
      squareSymTorus (m * L) g (torusBlockSite_plt m L Y p) + bL + squareSymFineShift_plt m L g := by
  intro bL
  fin_cases g <;>
  · rcases Y with ⟨Y1, Y2⟩; rcases b with ⟨b1, b2⟩; rcases p with ⟨p1, p2⟩
    unfold torusBlockSite_plt squareSymTorus squareSymBlockPerm_plt squareSymFineShift_plt
    dsimp only [bL, Equiv.coe_fn_mk, Equiv.refl_apply, Equiv.prodComm_apply,
      Prod.mk_add_mk, Prod.swap_prod_mk]
    ext <;>
    · simp only [Nat.cast_add, zmod_mul_L_lift_add_plt, zmod_mul_L_lift_neg_plt, zmod_fin_rev_cast_plt]
      simp only [Nat.cast_mul]; ring

private lemma torusDirichletEnergy_d4_shift_plt (n : ℕ) [NeZero n]
    (g : Fin 8) (b : TorusSite n) (v : TorusSite n → ℝ) :
    torusDirichletEnergy n (fun Y => v (squareSymTorus n g Y + b)) = torusDirichletEnergy n v := by
  have hstep_sum : ∀ st : TorusSite n,
      (∑ x : TorusSite n, (v (x + (-st)) - v x) ^ 2) = ∑ x : TorusSite n, (v (x + st) - v x) ^ 2 := by
    intro st
    let e : TorusSite n ≃ TorusSite n := Equiv.addRight (-st)
    rw [← e.sum_comp (fun x => (v (x + st) - v x) ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (v (x + -st) - v x) ^ 2 = (v (x + -st + st) - v (x + -st)) ^ 2
    have h1 : x + -st + st = x := by abel
    rw [h1]; ring
  unfold torusDirichletEnergy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hch : ∀ st : TorusSite n,
      (∑ x : TorusSite n, (v (squareSymTorus n g (x + st) + b) - v (squareSymTorus n g x + b)) ^ 2) =
      ∑ x : TorusSite n, (v (x + squareSymTorus n g st) - v x) ^ 2 := by
    intro st
    let e : TorusSite n ≃ TorusSite n := (squareSymTorusEquiv_plt n g).trans (Equiv.addRight b)
    rw [← e.sum_comp (fun x => (v (x + squareSymTorus n g st) - v x) ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [e, Equiv.trans_apply, squareSymTorusEquiv_plt, Equiv.coe_fn_mk, Equiv.coe_addRight]
    rw [squareSymTorus_add_plt]
    have h1 : squareSymTorus n g x + squareSymTorus n g st + b =
        squareSymTorus n g x + b + squareSymTorus n g st := by abel
    rw [h1]
  rw [hch (stepX n), hch (stepY n)]
  fin_cases g
  · have h1 : squareSymTorus n ⟨0, by decide⟩ (stepX n) = stepX n := by simp [squareSymTorus, stepX]
    have h2 : squareSymTorus n ⟨0, by decide⟩ (stepY n) = stepY n := by simp [squareSymTorus, stepY]
    rw [h1, h2]
  · have h1 : squareSymTorus n ⟨1, by decide⟩ (stepX n) = stepY n := by simp [squareSymTorus, stepX, stepY]
    have h2 : squareSymTorus n ⟨1, by decide⟩ (stepY n) = -stepX n := by simp [squareSymTorus, stepX, stepY]
    rw [h1, h2, hstep_sum (stepX n), add_comm]
  · have h1 : squareSymTorus n ⟨2, by decide⟩ (stepX n) = -stepX n := by simp [squareSymTorus, stepX]
    have h2 : squareSymTorus n ⟨2, by decide⟩ (stepY n) = -stepY n := by simp [squareSymTorus, stepY]
    rw [h1, h2, hstep_sum (stepX n), hstep_sum (stepY n)]
  · have h1 : squareSymTorus n ⟨3, by decide⟩ (stepX n) = -stepY n := by simp [squareSymTorus, stepX, stepY]
    have h2 : squareSymTorus n ⟨3, by decide⟩ (stepY n) = stepX n := by simp [squareSymTorus, stepX, stepY]
    rw [h1, h2, hstep_sum (stepY n), add_comm]
  · have h1 : squareSymTorus n ⟨4, by decide⟩ (stepX n) = stepX n := by simp [squareSymTorus, stepX]
    have h2 : squareSymTorus n ⟨4, by decide⟩ (stepY n) = -stepY n := by simp [squareSymTorus, stepY]
    rw [h1, h2, hstep_sum (stepY n)]
  · have h1 : squareSymTorus n ⟨5, by decide⟩ (stepX n) = stepY n := by simp [squareSymTorus, stepX, stepY]
    have h2 : squareSymTorus n ⟨5, by decide⟩ (stepY n) = stepX n := by simp [squareSymTorus, stepX, stepY]
    rw [h1, h2, add_comm]
  · have h1 : squareSymTorus n ⟨6, by decide⟩ (stepX n) = -stepX n := by simp [squareSymTorus, stepX]
    have h2 : squareSymTorus n ⟨6, by decide⟩ (stepY n) = stepY n := by simp [squareSymTorus, stepY]
    rw [h1, h2, hstep_sum (stepX n)]
  · have h1 : squareSymTorus n ⟨7, by decide⟩ (stepX n) = -stepY n := by simp [squareSymTorus, stepX, stepY]
    have h2 : squareSymTorus n ⟨7, by decide⟩ (stepY n) = -stepX n := by simp [squareSymTorus, stepX, stepY]
    rw [h1, h2, hstep_sum (stepX n), hstep_sum (stepY n), add_comm]

private lemma fam_P_exp_tsum_plt {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) ∧
    ∑' y : LatticeSite, |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y) ≤ fam.C0 :=
  ⟨summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x),
   Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x)⟩

private def torusBlockProdEquiv_plt (m L : ℕ) [NeZero m] [NeZero L] :
    TorusSite m × (Fin L × Fin L) ≃ TorusSite (m * L) where
  toFun := fun q =>
    (((q.1.1.val * L + q.2.1.val : ℕ) : ZMod (m * L)),
     ((q.1.2.val * L + q.2.2.val : ℕ) : ZMod (m * L)))
  invFun := fun x =>
    ((((x.1.val / L : ℕ) : ZMod m), ((x.2.val / L : ℕ) : ZMod m)),
     (⟨x.1.val % L, Nat.mod_lt _ (NeZero.pos L)⟩, ⟨x.2.val % L, Nat.mod_lt _ (NeZero.pos L)⟩))
  left_inv := by
    rintro ⟨⟨Y1, Y2⟩, ⟨p1, p2⟩⟩
    have hLpos : 0 < L := NeZero.pos L
    have hlt1 : Y1.val * L + p1.val < m * L := by have := Y1.val_lt; have := p1.isLt; nlinarith
    have hlt2 : Y2.val * L + p2.val < m * L := by have := Y2.val_lt; have := p2.isLt; nlinarith
    have hv1 : ((Y1.val * L + p1.val : ℕ) : ZMod (m * L)).val = Y1.val * L + p1.val := ZMod.val_natCast_of_lt hlt1
    have hv2 : ((Y2.val * L + p2.val : ℕ) : ZMod (m * L)).val = Y2.val * L + p2.val := ZMod.val_natCast_of_lt hlt2
    have hdiv1 : (Y1.val * L + p1.val) / L = Y1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p1.isLt, add_zero]
    have hdiv2 : (Y2.val * L + p2.val) / L = Y2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p2.isLt, add_zero]
    have hmod1 : (Y1.val * L + p1.val) % L = p1.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p1.isLt]
    have hmod2 : (Y2.val * L + p2.val) % L = p2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p2.isLt]
    exact Prod.ext
      (Prod.ext (by dsimp only; rw [hv1, hdiv1, ZMod.natCast_zmod_val])
        (by dsimp only; rw [hv2, hdiv2, ZMod.natCast_zmod_val]))
      (Prod.ext (Fin.ext (by dsimp only; rw [hv1, hmod1]))
        (Fin.ext (by dsimp only; rw [hv2, hmod2])))
  right_inv := by
    rintro ⟨x1, x2⟩
    have hd1 : x1.val / L < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x1.val_lt (mul_comm m L))
    have hd2 : x2.val / L < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x2.val_lt (mul_comm m L))
    have hv1 : ((x1.val / L : ℕ) : ZMod m).val = x1.val / L := ZMod.val_natCast_of_lt hd1
    have hv2 : ((x2.val / L : ℕ) : ZMod m).val = x2.val / L := ZMod.val_natCast_of_lt hd2
    have hrec1 : (x1.val / L) * L + x1.val % L = x1.val := by rw [mul_comm]; exact Nat.div_add_mod x1.val L
    have hrec2 : (x2.val / L) * L + x2.val % L = x2.val := by rw [mul_comm]; exact Nat.div_add_mod x2.val L
    exact Prod.ext
      (by dsimp only; rw [hv1, hrec1, ZMod.natCast_zmod_val])
      (by dsimp only; rw [hv2, hrec2, ZMod.natCast_zmod_val])

/-- Recursive block-aligned `D₄` shift on layer `k` so `torusBlockSite_plt` is preserved at every
coarse-graining step. -/
private def d4LayerShift (m L : ℕ) [NeZero m] [NeZero L] (g : Fin 8) :
    ∀ k : ℕ, TorusSite (torusDim m L k)
  | 0 => 0
  | k + 1 =>
    let b := d4LayerShift m L g k
    let bL : TorusSite (torusDim m L k * L) :=
      (((b.1.val * L : ℕ) : ZMod (torusDim m L k * L)),
       ((b.2.val * L : ℕ) : ZMod (torusDim m L k * L)))
    bL + squareSymFineShift_plt (torusDim m L k) L g

/-- **Exact `D₄` Invariance of Multi-Layer Gaussian Expectations:**
for ANY `g : Fin 8`, ANY layer `r : Fin (s + 1)`, and ANY difference-only functional
`F : (TorusSite (torusDim m L r) → Fin M.dim → ℝ) → ℝ` (invariant under global constant shifts
and torus translations):
`∫ z, F (fun x a => X_{r,a}(z, squareSymTorus _ g x)) ∂(centeredGaussProb Q) = ∫ z, F (fun x a => X_{r,a}(z, x)) ∂(centeredGaussProb Q)`! -/
public theorem multilayer_gauss_d4_invariance
    (M : PCMGroupRep) {L : ℕ} (_hL : 6 ≤ L) [NeZero L]
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (g : Fin 8) (r : Fin (s + 1))
    (F : (TorusSite (torusDim m L r.val) → Fin M.dim → ℝ) → ℝ)
    (hF_meas : AEStronglyMeasurable (fun z : Fin D → ℝ =>
      F (fun x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r x)) volume)
    (hF_shift : ∀ (f : TorusSite (torusDim m L r.val) → Fin M.dim → ℝ)
        (b : TorusSite (torusDim m L r.val)) (c : Fin M.dim → ℝ),
      F (fun x a => f (x + b) a - c a) = F f) :
    let Q := multiLayerFullMatrix spec m s eIdx
    ∫ z : Fin D → ℝ,
        F (fun x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r (squareSymTorus _ g x))
        ∂(centeredGaussProb Q) =
      ∫ z : Fin D → ℝ,
        F (fun x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r x)
        ∂(centeredGaussProb Q) := by
  intro Q
  have hshift0 : d4LayerShift m L g 0 = 0 := rfl
  have hg0 : squareSymTorus m g (0 : TorusSite m) = 0 := by
    fin_cases g <;> simp [squareSymTorus]
  let actEquiv : ∀ r' : Fin (s + 1), TorusSite (torusDim m L r'.val) ≃ TorusSite (torusDim m L r'.val) :=
    fun r' => (squareSymTorusEquiv_plt (torusDim m L r'.val) g).trans (Equiv.addRight (d4LayerShift m L g r'.val))
  have hact0_zero : actEquiv 0 (0 : TorusSite m) = 0 := by
    change squareSymTorus m g (0 : TorusSite m) + (0 : TorusSite m) = 0
    rw [hg0, add_zero]
  let eSite : MultiLayerUnpinnedSite m L s ≃ MultiLayerUnpinnedSite m L s :=
    { toFun := fun ⟨⟨r', x⟩, hne⟩ =>
        ⟨⟨r', actEquiv r' x⟩, fun ⟨hr0, hx0⟩ => by
          dsimp only at hr0 hx0
          subst hr0
          apply hne
          refine ⟨rfl, ?_⟩
          have : actEquiv 0 x = actEquiv 0 0 := hx0.trans hact0_zero.symm
          exact (actEquiv 0).injective this⟩
      invFun := fun ⟨⟨r', x⟩, hne⟩ =>
        ⟨⟨r', (actEquiv r').symm x⟩, fun ⟨hr0, hx0⟩ => by
          dsimp only at hr0 hx0
          subst hr0
          apply hne
          refine ⟨rfl, ?_⟩
          have h1 : x = actEquiv 0 ((actEquiv 0).symm x) := (Equiv.apply_symm_apply (actEquiv 0) x).symm
          rw [hx0] at h1
          exact h1.trans hact0_zero⟩
      left_inv := fun ⟨⟨r', x⟩, _⟩ => Subtype.ext (Sigma.ext rfl (heq_of_eq (Equiv.symm_apply_apply _ _)))
      right_inv := fun ⟨⟨r', x⟩, _⟩ => Subtype.ext (Sigma.ext rfl (heq_of_eq (Equiv.apply_symm_apply _ _))) }
  let E_g : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun z k => z (eIdx (eSite (eIdx.symm k).1, (eIdx.symm k).2))
      invFun := fun w k => w (eIdx (eSite.symm (eIdx.symm k).1, (eIdx.symm k).2))
      map_add' := fun z₁ z₂ => by funext k; rfl
      map_smul' := fun c z => by funext k; rfl
      left_inv := fun z => by funext k; simp
      right_inv := fun w => by funext k; simp }
  have hext_Eg : ∀ (z : Fin D → ℝ) (r' : Fin (s + 1)) (x : TorusSite (torusDim m L r'.val)) (a : Fin M.dim),
      extendPinnedScalar (fun p => E_g z (eIdx (p, a))) r' x =
      extendPinnedScalar (fun p => z (eIdx (p, a))) r' (actEquiv r' x) := by
    intro z r' x a
    unfold extendPinnedScalar
    by_cases h0 : r' = 0 ∧ x = 0
    · rcases h0 with ⟨hr0, hx0⟩
      subst hr0; subst hx0
      split_ifs with ha hb
      · rfl
      · exact absurd ⟨rfl, hact0_zero⟩ hb
      · exact absurd ⟨rfl, rfl⟩ ha
      · exact absurd ⟨rfl, rfl⟩ ha
    · have h0' : ¬ (r' = 0 ∧ actEquiv r' x = 0) := by
        rintro ⟨hr0, hx0⟩
        subst hr0
        exact h0 ⟨rfl, (actEquiv 0).injective (hx0.trans hact0_zero.symm)⟩
      simp only [h0, h0', ↓reduceDIte, E_g, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply]
      rfl
  -- Verify `E_g` preserves `dotProduct z (Q *ᵥ z)`!
  have hquad_Eg : ∀ z : Fin D → ℝ, dotProduct z (Q *ᵥ z) = dotProduct (E_g z) (Q *ᵥ (E_g z)) := by
    intro z
    rw [multiLayerFullMatrix_dotProduct_eq_plt spec m s eIdx z,
      multiLayerFullMatrix_dotProduct_eq_plt spec m s eIdx (E_g z)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [multiLayerScalarMatrix_quad_eq spec m s _, multiLayerScalarMatrix_quad_eq spec m s _]
    unfold multiLayerScalarQuadForm
    have hdir : (∑ x : TorusSite (torusDim m L (Fin.last s).val),
          ((extendPinnedScalar (fun p => E_g z (eIdx (p, a))) (Fin.last s) (x + stepX _) -
            extendPinnedScalar (fun p => E_g z (eIdx (p, a))) (Fin.last s) x) ^ 2 +
           (extendPinnedScalar (fun p => E_g z (eIdx (p, a))) (Fin.last s) (x + stepY _) -
            extendPinnedScalar (fun p => E_g z (eIdx (p, a))) (Fin.last s) x) ^ 2)) =
        ∑ x : TorusSite (torusDim m L (Fin.last s).val),
          ((extendPinnedScalar (fun p => z (eIdx (p, a))) (Fin.last s) (x + stepX _) -
            extendPinnedScalar (fun p => z (eIdx (p, a))) (Fin.last s) x) ^ 2 +
           (extendPinnedScalar (fun p => z (eIdx (p, a))) (Fin.last s) (x + stepY _) -
            extendPinnedScalar (fun p => z (eIdx (p, a))) (Fin.last s) x) ^ 2) := by
      simp_rw [hext_Eg]
      exact torusDirichletEnergy_d4_shift_plt (torusDim m L (Fin.last s).val) g
        (d4LayerShift m L g (Fin.last s).val) (extendPinnedScalar (fun p => z (eIdx (p, a))) (Fin.last s))
    have hobs : ∀ r' : Fin s,
        (∑ Y : TorusSite (torusDim m L r'.castSucc.val),
          (obsScalarResid spec m (extendPinnedScalar (fun p => E_g z (eIdx (p, a)))) r' Y) ^ 2) =
        ∑ Y : TorusSite (torusDim m L r'.castSucc.val),
          (obsScalarResid spec m (extendPinnedScalar (fun p => z (eIdx (p, a)))) r' Y) ^ 2 := by
      intro r'
      symm
      rw [← (actEquiv r'.castSucc).sum_comp]
      symm
      refine Finset.sum_congr rfl fun Y _ => ?_
      congr 1
      unfold obsScalarResid
      rw [hext_Eg z r'.castSucc Y a]
      congr 1
      simp_rw [hext_Eg z r'.succ _ a, hbwt]
      symm
      rw [← (squareSymBlockPerm_plt L g).sum_comp]
      symm
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [smoothL5BumpWeight_squareSymBlockPerm_plt L g p]
      congr 1
      have hblk := torusBlockSite_squareSym_plt (m := torusDim m L r'.castSucc.val) (L := L)
        g (d4LayerShift m L g r'.castSucc.val) Y p
      have hsite : actEquiv r'.succ (obsSubSiteNat m L r'.castSucc.val r'.succ.val Y p) =
          obsSubSiteNat m L r'.castSucc.val r'.succ.val (actEquiv r'.castSucc Y)
            (squareSymBlockPerm_plt L g p) := by
        let k := r'.castSucc.val
        let b_k : TorusSite (torusDim m L k) := d4LayerShift m L g k
        let bL_k : TorusSite (torusDim m L k * L) :=
          (((b_k.1.val * L : ℕ) : ZMod (torusDim m L k * L)),
           ((b_k.2.val * L : ℕ) : ZMod (torusDim m L k * L)))
        change squareSymTorus (torusDim m L k * L) g
            (torusBlockSite_plt (torusDim m L k) L Y p) +
            (bL_k + squareSymFineShift_plt (torusDim m L k) L g) =
          torusBlockSite_plt (torusDim m L k) L
            (squareSymTorus (torusDim m L k) g Y + b_k)
            (squareSymBlockPerm_plt L g p)
        rw [← add_assoc]
        exact hblk.symm
      rw [hsite]
    rw [hdir]; congr 1
    exact Finset.sum_congr rfl fun r' _ => (hobs r').symm
  obtain ⟨cQ, hcQ, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hcov := centeredGaussProb_linearEquiv_integral Q Q hQ_herm cQ hcQ hQ_lo hQ_herm cQ hcQ hQ_lo
    E_g hquad_Eg (fun z => F (fun x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r x)) hF_meas
  rw [← hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hpt : (fun (x : TorusSite (torusDim m L r.val)) (a : Fin M.dim) =>
        extendPinnedScalar (fun p => E_g z (eIdx (p, a))) r x) =
      fun x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r
        (squareSymTorus (torusDim m L r.val) g x + d4LayerShift m L g r.val) - 0 := by
    funext x a; rw [hext_Eg z r x a, sub_zero]; rfl
  rw [hpt]
  have hsh := hF_shift
    (fun x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r (squareSymTorus (torusDim m L r.val) g x))
    (squareSymTorus (torusDim m L r.val) (squareSymInv g) (d4LayerShift m L g r.val)) (fun _ => 0)
  have hrew : (fun (x : TorusSite (torusDim m L r.val)) (a : Fin M.dim) =>
        extendPinnedScalar (fun p => z (eIdx (p, a))) r
          (squareSymTorus (torusDim m L r.val) g
            (x + squareSymTorus (torusDim m L r.val) (squareSymInv g) (d4LayerShift m L g r.val))) - 0) =
      fun x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r
        (squareSymTorus (torusDim m L r.val) g x + d4LayerShift m L g r.val) - 0 := by
    funext x a
    rw [squareSymTorus_add_plt, squareSymTorus_inv_right_plt]
  rw [← hrew, hsh]

/-! #### Per-Layer 2nd/4th Moment Bounds & Uniform-in-`s` Top-Layer Boundary Bound -/

/-- **Geometric Per-Layer Covariance Bound (`|E[X_{r,a}(x) X_{r,b}(y)]| ≤ C_base * C_P^{2 r}`):**
by induction on `r : Fin (s + 1)` using `multiLayerGauss_top_cov_le`,
`multiLayerGauss_schur_block_cov`, `torusP_row_abs_sum_le`, and `fam_C_uniform_H_bounds`! -/
public theorem multilayer_layer_cov_bound
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let C_P : ℝ := max 2 fam.C0
    let H_C : ℝ := covEnvConst fam
    let C_base : ℝ := 5400 * (m : ℝ) ^ 4 + H_C
    ∀ (r : Fin (s + 1)) (x y : TorusSite (torusDim m L r.val)) (a b : Fin M.dim),
      |∫ z : Fin D → ℝ,
        extendPinnedScalar (fun p => z (eIdx (p, a))) r x *
        extendPinnedScalar (fun p => z (eIdx (p, b))) r y ∂(centeredGaussProb Q)| ≤
      C_base * (C_P ^ 2) ^ r.val := by
  intro Q C_P H_C C_base
  have hCP_ge2 : 2 ≤ C_P := le_max_left 2 fam.C0
  have hCP_geC0 : fam.C0 ≤ C_P := le_max_right 2 fam.C0
  have hCP2_ge2 : 2 ≤ C_P ^ 2 := by nlinarith
  have hHC_nn : 0 ≤ H_C := covEnvConst_nonneg fam
  obtain ⟨cQ, hcQ, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hQ_det : 0 < Q.det := (gaussZ_exact_formula Q hQ_herm cQ hcQ hQ_lo).1
  have hQ_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det.ne')
  have hm2 := (centeredGaussProb_wick_moments Q Q⁻¹ hQ_herm cQ hcQ hQ_lo hQ_inv).2.1
  have hint_prod : ∀ (r₁ r₂ : Fin (s + 1)) (x₁ : TorusSite (torusDim m L r₁.val))
      (x₂ : TorusSite (torusDim m L r₂.val)) (a b : Fin M.dim),
      Integrable (fun z : Fin D → ℝ =>
        extendPinnedScalar (fun p => z (eIdx (p, a))) r₁ x₁ *
        extendPinnedScalar (fun p => z (eIdx (p, b))) r₂ x₂) (centeredGaussProb Q) := by
    intro r₁ r₂ x₁ x₂ a b
    unfold extendPinnedScalar
    split_ifs <;> simp [(hm2 _ _).1]
  have hschur := multiLayerGauss_schur_block_cov M hL fam spec hbwt m s eIdx
  let Φs := multiLayerSchurEquiv fam m s
  let schurVal : (Fin D → ℝ) → MultiLayerSchurIdx m L s → Fin M.dim → ℝ :=
    fun z idx a => Φs (fun p => z (eIdx (p, a))) idx
  have hschur_int : ∀ (idx : MultiLayerSchurIdx m L s) (r' : Fin (s + 1))
      (x' : TorusSite (torusDim m L r'.val)) (a b : Fin M.dim),
      Integrable (fun z : Fin D → ℝ =>
        extendPinnedScalar (fun p => z (eIdx (p, a))) r' x' * schurVal z idx b)
        (centeredGaussProb Q) := by
    intro idx r' x' a b
    cases idx with
    | inl Y => exact hint_prod r' 0 x' Y.1 a b
    | inr rx =>
      rcases rx with ⟨r₀, x₀⟩
      have hrew : (fun z : Fin D → ℝ =>
          extendPinnedScalar (fun p => z (eIdx (p, a))) r' x' * schurVal z (Sum.inr ⟨r₀, x₀⟩) b) =
          fun z =>
            extendPinnedScalar (fun p => z (eIdx (p, a))) r' x' *
              extendPinnedScalar (fun p => z (eIdx (p, b))) r₀.succ x₀ -
            ∑ Y : TorusSite (torusDim m L r₀.castSucc.val),
              torusP fam (s - 1 - r₀.val) (torusDim m L r₀.castSucc.val) x₀ Y *
              (extendPinnedScalar (fun p => z (eIdx (p, a))) r' x' *
                extendPinnedScalar (fun p => z (eIdx (p, b))) r₀.castSucc Y) := by
        funext z
        change _ * (extendPinnedScalar _ r₀.succ x₀ - ∑ Y, _ * extendPinnedScalar _ r₀.castSucc Y) = _
        rw [mul_sub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun Y _ => by ring
      rw [hrew]
      exact integrable_sub_fun_plt (hint_prod r' r₀.succ x' x₀ a b)
        (integrable_finsetSum Finset.univ fun Y _ => (hint_prod r' r₀.castSucc x' Y a b).const_mul _)
  -- Helper: `E[X_{k,a}(x) * Z_{r₀,b}(y)] = 0` whenever `k ≤ r₀`!
  have hschur_eq_sub : ∀ (z : Fin D → ℝ) (rk : Fin s) (x : TorusSite (torusDim m L rk.succ.val)) (a : Fin M.dim),
      schurVal z (Sum.inr ⟨rk, x⟩) a =
        extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ x -
        ∑ Y : TorusSite (torusDim m L rk.castSucc.val),
          torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
            extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y := fun _ _ _ _ => rfl
  have hcross_zero : ∀ (k : ℕ) (hk : k ≤ s) (r₀ : Fin s), k ≤ r₀.val →
      ∀ (x : TorusSite (torusDim m L k)) (y : TorusSite (torusDim m L r₀.succ.val)) (a b : Fin M.dim),
        ∫ z : Fin D → ℝ,
          extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨k, Nat.lt_succ_of_le hk⟩ x *
          schurVal z (Sum.inr ⟨r₀, y⟩) b ∂(centeredGaussProb Q) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk r₀ _ x y a b
      by_cases hx : x = 0
      · subst hx
        have hpt_fn : (fun z : Fin D → ℝ =>
            extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨0, Nat.lt_succ_of_le hk⟩ (0 : TorusSite (torusDim m L 0)) *
            schurVal z (Sum.inr ⟨r₀, y⟩) b) = fun _ => 0 :=
          funext fun z => by
            have h0 : extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨0, Nat.lt_succ_of_le hk⟩
                (0 : TorusSite (torusDim m L 0)) = 0 := by
              change extendPinnedScalar (fun p => z (eIdx (p, a))) 0 (0 : TorusSite m) = 0
              unfold extendPinnedScalar
              split_ifs with h
              · rfl
              · exact absurd ⟨rfl, rfl⟩ h
            rw [h0, zero_mul]
        rw [hpt_fn, integral_zero]
      · exact hschur.2 ⟨x, hx⟩ r₀ y a b
    | succ k ih =>
      intro hk r₀ hkr x y a b
      let rk : Fin s := ⟨k, by omega⟩
      have hdecomp : ∀ z : Fin D → ℝ,
          extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ x *
            schurVal z (Sum.inr ⟨r₀, y⟩) b =
          schurVal z (Sum.inr ⟨rk, x⟩) a * schurVal z (Sum.inr ⟨r₀, y⟩) b +
          ∑ Y : TorusSite (torusDim m L rk.castSucc.val),
            torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
            (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
              schurVal z (Sum.inr ⟨r₀, y⟩) b) := by
        intro z
        have h1 : extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ x =
            schurVal z (Sum.inr ⟨rk, x⟩) a +
            ∑ Y : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
                extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y := by
          rw [hschur_eq_sub z rk x a]; ring
        rw [h1, add_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun Y _ => by ring
      have hint_zz : Integrable (fun z : Fin D → ℝ =>
          schurVal z (Sum.inr ⟨rk, x⟩) a * schurVal z (Sum.inr ⟨r₀, y⟩) b) (centeredGaussProb Q) := by
        have hrew : (fun z : Fin D → ℝ =>
            schurVal z (Sum.inr ⟨rk, x⟩) a * schurVal z (Sum.inr ⟨r₀, y⟩) b) =
            fun z =>
              extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ x *
                schurVal z (Sum.inr ⟨r₀, y⟩) b -
              ∑ Y : TorusSite (torusDim m L rk.castSucc.val),
                torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
                  (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
                    schurVal z (Sum.inr ⟨r₀, y⟩) b) := by
          funext z
          rw [hschur_eq_sub z rk x a, sub_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun Y _ => by ring
        rw [hrew]
        exact integrable_sub_fun_plt (hschur_int _ rk.succ x a b)
          (integrable_finsetSum Finset.univ fun Y _ => (hschur_int _ rk.castSucc Y a b).const_mul _)
      have hgoal_eq : (fun z : Fin D → ℝ =>
          extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨k + 1, Nat.lt_succ_of_le hk⟩ x *
            schurVal z (Sum.inr ⟨r₀, y⟩) b) =
          fun z => extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ x *
            schurVal z (Sum.inr ⟨r₀, y⟩) b := rfl
      rw [hgoal_eq]
      simp_rw [hdecomp]
      rw [integral_add_fun_plt hint_zz
        (integrable_finsetSum Finset.univ fun Y _ => (hschur_int _ rk.castSucc Y a b).const_mul _)]
      have hzz0 : ∫ z : Fin D → ℝ, schurVal z (Sum.inr ⟨rk, x⟩) a * schurVal z (Sum.inr ⟨r₀, y⟩) b
          ∂(centeredGaussProb Q) = 0 := by
        rw [hschur.1 rk r₀ x y a b]
        have hne : rk ≠ r₀ := fun heq => absurd (congrArg Fin.val heq) (by dsimp only [rk]; omega)
        simp [hne]
      rw [hzz0, zero_add,
        integral_finsetSum Finset.univ fun Y _ => (hschur_int _ rk.castSucc Y a b).const_mul _]
      exact Finset.sum_eq_zero fun Y _ => by
        rw [integral_const_mul]
        have hih := ih (by omega) r₀ (by omega) Y y a b
        have heq_ih : (∫ z : Fin D → ℝ, extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
            schurVal z (Sum.inr ⟨r₀, y⟩) b ∂(centeredGaussProb Q)) = 0 := hih
        rw [heq_ih, mul_zero]
  -- Stronger inductive invariant: `|E[X_{k,a}(x) X_{k,b}(y)]| ≤ C_base * (C_P^2)^k - H_C`!
  have hind : ∀ (k : ℕ) (hk : k ≤ s) (x y : TorusSite (torusDim m L k)) (a b : Fin M.dim),
      |∫ z : Fin D → ℝ,
        extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨k, Nat.lt_succ_of_le hk⟩ x *
        extendPinnedScalar (fun p => z (eIdx (p, b))) ⟨k, Nat.lt_succ_of_le hk⟩ y
        ∂(centeredGaussProb Q)| ≤ C_base * (C_P ^ 2) ^ k - H_C := by
    intro k
    induction k with
    | zero =>
      intro hk x y a b
      rw [pow_zero, mul_one]
      have hsub : C_base - H_C = 5400 * (m : ℝ) ^ 4 := by dsimp only [C_base]; ring
      rw [hsub]
      by_cases hx : x = 0
      · subst hx
        have hpt : (fun z : Fin D → ℝ =>
            extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨0, Nat.lt_succ_of_le hk⟩ (0 : TorusSite (torusDim m L 0)) *
            extendPinnedScalar (fun p => z (eIdx (p, b))) ⟨0, Nat.lt_succ_of_le hk⟩ y) = fun _ => 0 :=
          funext fun z => by
            have h0 : extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨0, Nat.lt_succ_of_le hk⟩
                (0 : TorusSite (torusDim m L 0)) = 0 := by
              change extendPinnedScalar (fun p => z (eIdx (p, a))) 0 (0 : TorusSite m) = 0
              unfold extendPinnedScalar; split_ifs with h
              · rfl
              · exact absurd ⟨rfl, rfl⟩ h
            rw [h0, zero_mul]
        rw [hpt, integral_zero, abs_zero]; positivity
      · by_cases hy : y = 0
        · subst hy
          have hpt : (fun z : Fin D → ℝ =>
              extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨0, Nat.lt_succ_of_le hk⟩ x *
              extendPinnedScalar (fun p => z (eIdx (p, b))) ⟨0, Nat.lt_succ_of_le hk⟩ (0 : TorusSite (torusDim m L 0))) = fun _ => 0 :=
            funext fun z => by
              have h0 : extendPinnedScalar (fun p => z (eIdx (p, b))) ⟨0, Nat.lt_succ_of_le hk⟩
                  (0 : TorusSite (torusDim m L 0)) = 0 := by
                change extendPinnedScalar (fun p => z (eIdx (p, b))) 0 (0 : TorusSite m) = 0
                unfold extendPinnedScalar; split_ifs with h
                · rfl
                · exact absurd ⟨rfl, rfl⟩ h
              rw [h0, mul_zero]
          rw [hpt, integral_zero, abs_zero]; positivity
        · have hrew : ∀ z : Fin D → ℝ,
              extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨0, Nat.lt_succ_of_le hk⟩ x *
              extendPinnedScalar (fun p => z (eIdx (p, b))) ⟨0, Nat.lt_succ_of_le hk⟩ y =
              z (eIdx (⟨⟨0, x⟩, fun hc => hx hc.2⟩, a)) * z (eIdx (⟨⟨0, y⟩, fun hc => hy hc.2⟩, b)) := by
            intro z
            have hsingle : ∀ (r0 : Fin (s + 1)) (x0 : TorusSite (torusDim m L r0.val))
                (hx0 : ¬ (r0 = 0 ∧ x0 = 0)) (c : Fin M.dim),
                extendPinnedScalar (fun p => z (eIdx (p, c))) r0 x0 = z (eIdx (⟨⟨r0, x0⟩, hx0⟩, c)) :=
              fun r0 x0 hx0 c => by unfold extendPinnedScalar; simp only [hx0, ↓reduceDIte]
            exact congrArg₂ (· * ·) (hsingle 0 x (fun h => hx h.2) a) (hsingle 0 y (fun h => hy h.2) b)
          simp_rw [hrew]
          exact multiLayerGauss_top_cov_le M hL fam hL_hist spec hbwt m s eIdx ⟨x, hx⟩ ⟨y, hy⟩ a b
    | succ k ih =>
      intro hk x y a b
      let rk : Fin s := ⟨k, by omega⟩
      have hdecomp : ∀ z : Fin D → ℝ,
          extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ x *
          extendPinnedScalar (fun p => z (eIdx (p, b))) rk.succ y =
          (∑ Y : TorusSite (torusDim m L rk.castSucc.val), ∑ W : TorusSite (torusDim m L rk.castSucc.val),
            (torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
             torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W) *
            (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
              extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W)) +
          (∑ Y : TorusSite (torusDim m L rk.castSucc.val),
            torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
            (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
              schurVal z (Sum.inr ⟨rk, y⟩) b)) +
          (∑ W : TorusSite (torusDim m L rk.castSucc.val),
            torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W *
            (extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W *
              schurVal z (Sum.inr ⟨rk, x⟩) a)) +
          schurVal z (Sum.inr ⟨rk, x⟩) a * schurVal z (Sum.inr ⟨rk, y⟩) b := by
        intro z
        have h1 : extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ x =
            (∑ Y : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
              extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y) +
            schurVal z (Sum.inr ⟨rk, x⟩) a := by
          rw [hschur_eq_sub z rk x a]; ring
        have h2 : extendPinnedScalar (fun p => z (eIdx (p, b))) rk.succ y =
            (∑ W : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W *
              extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W) +
            schurVal z (Sum.inr ⟨rk, y⟩) b := by
          rw [hschur_eq_sub z rk y b]; ring
        rw [h1, h2]
        have hprod1 : (∑ Y : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
              extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y) *
            (∑ W : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W *
              extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W) =
            ∑ Y : TorusSite (torusDim m L rk.castSucc.val), ∑ W : TorusSite (torusDim m L rk.castSucc.val),
              (torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
               torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W) *
              (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
                extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ => by ring
        have hc1 : (∑ Y : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
              extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y) *
            schurVal z (Sum.inr ⟨rk, y⟩) b =
            ∑ Y : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
              (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
                schurVal z (Sum.inr ⟨rk, y⟩) b) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Y _ => by ring
        have hc2 : schurVal z (Sum.inr ⟨rk, x⟩) a *
            (∑ W : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W *
              extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W) =
            ∑ W : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W *
              (extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W *
                schurVal z (Sum.inr ⟨rk, x⟩) a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ => by ring
        linarith [hprod1, hc1, hc2,
          show ∀ (p1 p2 q1 q2 : ℝ), (p1 + q1) * (p2 + q2) = p1 * p2 + p1 * q2 + q1 * p2 + q1 * q2 from
            fun _ _ _ _ => by ring]
      have hi1 : Integrable (fun z : Fin D → ℝ =>
          ∑ Y : TorusSite (torusDim m L rk.castSucc.val), ∑ W : TorusSite (torusDim m L rk.castSucc.val),
            (torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
             torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W) *
            (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
              extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W)) (centeredGaussProb Q) :=
        integrable_finsetSum Finset.univ fun Y _ =>
          integrable_finsetSum Finset.univ fun W _ =>
            (hint_prod rk.castSucc rk.castSucc Y W a b).const_mul _
      have hi2 : Integrable (fun z : Fin D → ℝ =>
          ∑ Y : TorusSite (torusDim m L rk.castSucc.val),
            torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
            (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
              schurVal z (Sum.inr ⟨rk, y⟩) b)) (centeredGaussProb Q) :=
        integrable_finsetSum Finset.univ fun Y _ => (hschur_int _ rk.castSucc Y a b).const_mul _
      have hi3 : Integrable (fun z : Fin D → ℝ =>
          ∑ W : TorusSite (torusDim m L rk.castSucc.val),
            torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W *
            (extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W *
              schurVal z (Sum.inr ⟨rk, x⟩) a)) (centeredGaussProb Q) :=
        integrable_finsetSum Finset.univ fun W _ => (hschur_int _ rk.castSucc W b a).const_mul _
      have hi4 : Integrable (fun z : Fin D → ℝ =>
          schurVal z (Sum.inr ⟨rk, x⟩) a * schurVal z (Sum.inr ⟨rk, y⟩) b) (centeredGaussProb Q) := by
        have hrew : (fun z : Fin D → ℝ => schurVal z (Sum.inr ⟨rk, x⟩) a * schurVal z (Sum.inr ⟨rk, y⟩) b) =
            fun z =>
              extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ x * schurVal z (Sum.inr ⟨rk, y⟩) b -
              ∑ Y : TorusSite (torusDim m L rk.castSucc.val),
                torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
                (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y * schurVal z (Sum.inr ⟨rk, y⟩) b) := by
          funext z
          rw [hschur_eq_sub z rk x a, sub_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun Y _ => by ring
        rw [hrew]; exact integrable_sub_fun_plt (hschur_int _ rk.succ x a b) hi2
      have hgoal_rew : (fun z : Fin D → ℝ =>
          extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨k + 1, Nat.lt_succ_of_le hk⟩ x *
          extendPinnedScalar (fun p => z (eIdx (p, b))) ⟨k + 1, Nat.lt_succ_of_le hk⟩ y) =
          fun z => extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ x *
            extendPinnedScalar (fun p => z (eIdx (p, b))) rk.succ y := rfl
      rw [hgoal_rew]
      simp_rw [hdecomp]
      rw [integral_add_fun_plt (integrable_add_fun_plt (integrable_add_fun_plt hi1 hi2) hi3) hi4,
        integral_add_fun_plt (integrable_add_fun_plt hi1 hi2) hi3,
        integral_add_fun_plt hi1 hi2]
      have hz2 : ∫ z, ∑ Y : TorusSite (torusDim m L rk.castSucc.val),
          torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) x Y *
          (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
            schurVal z (Sum.inr ⟨rk, y⟩) b) ∂(centeredGaussProb Q) = 0 := by
        rw [integral_finsetSum Finset.univ fun Y _ => (hschur_int _ rk.castSucc Y a b).const_mul _]
        exact Finset.sum_eq_zero fun Y _ => by
          rw [integral_const_mul]
          have h0 := hcross_zero k (by omega) rk le_rfl Y y a b
          have heq0 : (∫ z : Fin D → ℝ, extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
              schurVal z (Sum.inr ⟨rk, y⟩) b ∂(centeredGaussProb Q)) = 0 := h0
          rw [heq0, mul_zero]
      have hz3 : ∫ z, ∑ W : TorusSite (torusDim m L rk.castSucc.val),
          torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) y W *
          (extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W *
            schurVal z (Sum.inr ⟨rk, x⟩) a) ∂(centeredGaussProb Q) = 0 := by
        rw [integral_finsetSum Finset.univ fun W _ => (hschur_int _ rk.castSucc W b a).const_mul _]
        exact Finset.sum_eq_zero fun W _ => by
          rw [integral_const_mul]
          have h0 := hcross_zero k (by omega) rk le_rfl W x b a
          have heq0 : (∫ z : Fin D → ℝ, extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W *
              schurVal z (Sum.inr ⟨rk, x⟩) a ∂(centeredGaussProb Q)) = 0 := h0
          rw [heq0, mul_zero]
      rw [hz2, hz3, add_zero, add_zero]
      let m_c := torusDim m L rk.castSucc.val
      let h_k := s - 1 - rk.val
      have hI1 : |∫ z, ∑ Y : TorusSite m_c, ∑ W : TorusSite m_c,
            (torusP fam h_k m_c x Y * torusP fam h_k m_c y W) *
            (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
              extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W) ∂(centeredGaussProb Q)| ≤
          C_P ^ 2 * (C_base * (C_P ^ 2) ^ k - H_C) := by
        rw [integral_finsetSum Finset.univ fun Y _ =>
          integrable_finsetSum Finset.univ fun W _ =>
            (hint_prod rk.castSucc rk.castSucc Y W a b).const_mul _]
        have hinner_s : ∀ Y : TorusSite m_c,
            (∫ z, ∑ W : TorusSite m_c, (torusP fam h_k m_c x Y * torusP fam h_k m_c y W) *
              (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
                extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W) ∂(centeredGaussProb Q)) =
            ∑ W : TorusSite m_c, (torusP fam h_k m_c x Y * torusP fam h_k m_c y W) *
              ∫ z, extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
                extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W ∂(centeredGaussProb Q) := by
          intro Y
          rw [integral_finsetSum Finset.univ fun W _ =>
            (hint_prod rk.castSucc rk.castSucc Y W a b).const_mul _]
          refine Finset.sum_congr rfl fun W _ => integral_const_mul _ _
        have hsum_rew : (∑ Y : TorusSite (torusDim m L rk.castSucc.val),
              ∫ z, ∑ W : TorusSite m_c, (torusP fam h_k m_c x Y * torusP fam h_k m_c y W) *
                (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
                  extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W) ∂(centeredGaussProb Q)) =
            ∑ Y : TorusSite m_c, ∑ W : TorusSite m_c, (torusP fam h_k m_c x Y * torusP fam h_k m_c y W) *
              ∫ z, extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc Y *
                extendPinnedScalar (fun p => z (eIdx (p, b))) rk.castSucc W ∂(centeredGaussProb Q) :=
          Finset.sum_congr rfl fun Y _ => hinner_s Y
        rw [hsum_rew]
        have hP_row_x : ∑ Y : TorusSite m_c, |torusP fam h_k m_c x Y| ≤ C_P :=
          (torusP_row_abs_sum_le fam h_k m_c x).trans hCP_geC0
        have hP_row_y : ∑ W : TorusSite m_c, |torusP fam h_k m_c y W| ≤ C_P :=
          (torusP_row_abs_sum_le fam h_k m_c y).trans hCP_geC0
        have hB_nn : 0 ≤ C_base * (C_P ^ 2) ^ k - H_C := by
          have h1 : 1 ≤ (C_P ^ 2) ^ k := one_le_pow₀ (by linarith)
          have h2 : H_C ≤ C_base := by dsimp only [C_base]; linarith [show (0 : ℝ) ≤ 5400 * (m : ℝ) ^ 4 by positivity]
          nlinarith
        calc |∑ Y : TorusSite m_c, ∑ W : TorusSite m_c, _|
            ≤ ∑ Y : TorusSite m_c, ∑ W : TorusSite m_c,
                (|torusP fam h_k m_c x Y| * |torusP fam h_k m_c y W|) *
                (C_base * (C_P ^ 2) ^ k - H_C) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Y _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun W _ => ?_))
              rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_left (ih (by omega) Y W a b) (by positivity)
          _ = (∑ Y : TorusSite m_c, |torusP fam h_k m_c x Y|) *
              (∑ W : TorusSite m_c, |torusP fam h_k m_c y W|) *
              (C_base * (C_P ^ 2) ^ k - H_C) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
          _ ≤ (C_P * C_P) * (C_base * (C_P ^ 2) ^ k - H_C) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hP_row_x hP_row_y (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith))
                hB_nn
          _ = C_P ^ 2 * (C_base * (C_P ^ 2) ^ k - H_C) := by ring
      have hI4 : |∫ z, schurVal z (Sum.inr ⟨rk, x⟩) a * schurVal z (Sum.inr ⟨rk, y⟩) b ∂(centeredGaussProb Q)| ≤ H_C := by
        rw [hschur.1 rk rk x y a b]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte, ↓reduceDIte]
          exact (fam_C_uniform_H_bounds fam h_k m_c (half_pos fam.hm_C) le_rfl).2.1 x y
        · simp [hab, hHC_nn]
      calc |(_ : ℝ) + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ C_P ^ 2 * (C_base * (C_P ^ 2) ^ k - H_C) + H_C := add_le_add hI1 hI4
        _ = C_base * (C_P ^ 2) ^ (k + 1) - (C_P ^ 2 - 1) * H_C := by rw [pow_succ']; ring
        _ ≤ C_base * (C_P ^ 2) ^ (k + 1) - H_C := by nlinarith [hCP2_ge2, hHC_nn]
  intro r x y a b
  exact (hind r.val (Nat.lt_succ_iff.mp r.isLt) x y a b).trans (by linarith)

/-- **Geometric Per-Layer 4th-Moment Bound (`|E[X_{r,a₁}(x₁) X_{r,a₂}(x₂) X_{r,a₃}(x₃) X_{r,a₄}(x₄)]| ≤ 3 * C_base² * C_P^{4 r}`):**
immediate from `multilayer_layer_cov_bound` and `centeredGaussProb_wick_moments`! -/
public theorem multilayer_layer_fourth_moment_bound
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let C_P : ℝ := max 2 fam.C0
    let C_base : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam
    ∀ (r : Fin (s + 1)) (x₁ x₂ x₃ x₄ : TorusSite (torusDim m L r.val))
      (a₁ a₂ a₃ a₄ : Fin M.dim),
      Integrable (fun z : Fin D → ℝ =>
        extendPinnedScalar (fun p => z (eIdx (p, a₁))) r x₁ *
        extendPinnedScalar (fun p => z (eIdx (p, a₂))) r x₂ *
        extendPinnedScalar (fun p => z (eIdx (p, a₃))) r x₃ *
        extendPinnedScalar (fun p => z (eIdx (p, a₄))) r x₄) (centeredGaussProb Q) ∧
      |∫ z : Fin D → ℝ,
        extendPinnedScalar (fun p => z (eIdx (p, a₁))) r x₁ *
        extendPinnedScalar (fun p => z (eIdx (p, a₂))) r x₂ *
        extendPinnedScalar (fun p => z (eIdx (p, a₃))) r x₃ *
        extendPinnedScalar (fun p => z (eIdx (p, a₄))) r x₄ ∂(centeredGaussProb Q)| ≤
      3 * (C_base * (C_P ^ 2) ^ r.val) ^ 2 := by
  intro Q C_P C_base
  obtain ⟨cQ, hcQ, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hQ_det : 0 < Q.det := (gaussZ_exact_formula Q hQ_herm cQ hcQ hQ_lo).1
  have hQ_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det.ne')
  have hwick := centeredGaussProb_wick_moments Q Q⁻¹ hQ_herm cQ hcQ hQ_lo hQ_inv
  have hcov := multilayer_layer_cov_bound M hL fam hL_hist spec hbwt m s eIdx
  intro r x₁ x₂ x₃ x₄ a₁ a₂ a₃ a₄
  by_cases h1 : r = 0 ∧ x₁ = 0
  · have h0 : ∀ z : Fin D → ℝ, extendPinnedScalar (fun p => z (eIdx (p, a₁))) r x₁ = 0 := fun _ => by
      unfold extendPinnedScalar; simp [h1]
    simp_rw [h0, zero_mul, integral_zero, abs_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  · by_cases h2 : r = 0 ∧ x₂ = 0
    · have h0 : ∀ z : Fin D → ℝ, extendPinnedScalar (fun p => z (eIdx (p, a₂))) r x₂ = 0 := fun _ => by
        unfold extendPinnedScalar; simp [h2]
      simp_rw [h0, mul_zero, zero_mul, integral_zero, abs_zero]
      exact ⟨integrable_zero _ _ _, by positivity⟩
    · by_cases h3 : r = 0 ∧ x₃ = 0
      · have h0 : ∀ z : Fin D → ℝ, extendPinnedScalar (fun p => z (eIdx (p, a₃))) r x₃ = 0 := fun _ => by
          unfold extendPinnedScalar; simp [h3]
        simp_rw [h0, mul_zero, zero_mul, integral_zero, abs_zero]
        exact ⟨integrable_zero _ _ _, by positivity⟩
      · by_cases h4 : r = 0 ∧ x₄ = 0
        · have h0 : ∀ z : Fin D → ℝ, extendPinnedScalar (fun p => z (eIdx (p, a₄))) r x₄ = 0 := fun _ => by
            unfold extendPinnedScalar; simp [h4]
          simp_rw [h0, mul_zero, integral_zero, abs_zero]
          exact ⟨integrable_zero _ _ _, by positivity⟩
        · let i₁ := eIdx (⟨⟨r, x₁⟩, h1⟩, a₁)
          let i₂ := eIdx (⟨⟨r, x₂⟩, h2⟩, a₂)
          let i₃ := eIdx (⟨⟨r, x₃⟩, h3⟩, a₃)
          let i₄ := eIdx (⟨⟨r, x₄⟩, h4⟩, a₄)
          have hrew : (fun z : Fin D → ℝ =>
              extendPinnedScalar (fun p => z (eIdx (p, a₁))) r x₁ *
              extendPinnedScalar (fun p => z (eIdx (p, a₂))) r x₂ *
              extendPinnedScalar (fun p => z (eIdx (p, a₃))) r x₃ *
              extendPinnedScalar (fun p => z (eIdx (p, a₄))) r x₄) =
              fun z => z i₁ * z i₂ * z i₃ * z i₄ := by
            funext z; unfold extendPinnedScalar; simp [h1, h2, h3, h4, i₁, i₂, i₃, i₄]
          rw [hrew]
          have hw4 := hwick.2.2 i₁ i₂ i₃ i₄
          refine ⟨hw4.1, ?_⟩
          rw [hw4.2]
          have hQinv_bd : ∀ (xa xb : TorusSite (torusDim m L r.val)) (ha : ¬ (r = 0 ∧ xa = 0))
              (hb : ¬ (r = 0 ∧ xb = 0)) (aa ab : Fin M.dim),
              |Q⁻¹ (eIdx (⟨⟨r, xa⟩, ha⟩, aa)) (eIdx (⟨⟨r, xb⟩, hb⟩, ab))| ≤ C_base * (C_P ^ 2) ^ r.val := by
            intro xa xb ha hb aa ab
            rw [← (hwick.2.1 _ _).2]
            have heq : (fun z : Fin D → ℝ =>
                z (eIdx (⟨⟨r, xa⟩, ha⟩, aa)) * z (eIdx (⟨⟨r, xb⟩, hb⟩, ab))) =
                fun z => extendPinnedScalar (fun p => z (eIdx (p, aa))) r xa *
                  extendPinnedScalar (fun p => z (eIdx (p, ab))) r xb := by
              funext z; unfold extendPinnedScalar; simp [ha, hb]
            rw [heq]; exact hcov r xa xb aa ab
          have b12 := hQinv_bd x₁ x₂ h1 h2 a₁ a₂
          have b34 := hQinv_bd x₃ x₄ h3 h4 a₃ a₄
          have b13 := hQinv_bd x₁ x₃ h1 h3 a₁ a₃
          have b24 := hQinv_bd x₂ x₄ h2 h4 a₂ a₄
          have b14 := hQinv_bd x₁ x₄ h1 h4 a₁ a₄
          have b23 := hQinv_bd x₂ x₃ h2 h3 a₂ a₃
          have hB_nn : 0 ≤ C_base * (C_P ^ 2) ^ r.val := by
            have := covEnvConst_nonneg fam
            have : 0 ≤ C_P := by linarith [le_max_left (2 : ℝ) fam.C0]
            positivity
          calc |Q⁻¹ i₁ i₂ * Q⁻¹ i₃ i₄ + Q⁻¹ i₁ i₃ * Q⁻¹ i₂ i₄ + Q⁻¹ i₁ i₄ * Q⁻¹ i₂ i₃|
              ≤ |Q⁻¹ i₁ i₂ * Q⁻¹ i₃ i₄| + |Q⁻¹ i₁ i₃ * Q⁻¹ i₂ i₄| + |Q⁻¹ i₁ i₄ * Q⁻¹ i₂ i₃| :=
                (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ (C_base * (C_P ^ 2) ^ r.val) ^ 2 + (C_base * (C_P ^ 2) ^ r.val) ^ 2 +
                (C_base * (C_P ^ 2) ^ r.val) ^ 2 := by
                rw [abs_mul, abs_mul, abs_mul, sq]
                exact add_le_add (add_le_add (mul_le_mul b12 b34 (abs_nonneg _) hB_nn)
                  (mul_le_mul b13 b24 (abs_nonneg _) hB_nn))
                  (mul_le_mul b14 b23 (abs_nonneg _) hB_nn)
            _ = 3 * (C_base * (C_P ^ 2) ^ r.val) ^ 2 := by ring

/-- **Uniform-in-`s` Top-Layer Boundary Expectation Bound:**
at fixed `(M, L, m)`, the expectation of `layerQuarticE4 fam m s 0 (X 0) + (M.cG / 24) * ∑ y, ‖X 0 y‖²`
is bounded by an explicit constant `C_top(M, L, m)` completely INDEPENDENT of depth `s`! -/
public theorem multilayer_top_boundary_bound
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (m : ℕ) [NeZero m] :
    ∃ C_top : ℝ, 0 ≤ C_top ∧ ∀ (s : ℕ) {D : ℕ}
      (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D),
      let Q := multiLayerFullMatrix spec m s eIdx
      let X0 : (Fin D → ℝ) → TorusSite m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun z y => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx (p, a))) 0 y : ℂ) • T a
      |∫ z, (layerQuarticE4 fam m s 0 (X0 z) +
        (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X0 z y)) ∂(centeredGaussProb Q)| ≤ C_top := by
  let K_bd : ℝ := famKExpConst fam
  have hK_entry : ∀ (s : ℕ) (i j : TorusSite m), |torusK fam s m i j| ≤ K_bd := fun s i j => by
    unfold torusK
    have hts := fam_K_exp_tsum fam s (liftSite i)
    have hK_abs : Summable (fun z : LatticeSite => |fam.K s (liftSite i) z|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z =>
        le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold latDist; positivity)))) hts.1
    have hsub : Summable (fun k : LatticeSite =>
        |fam.K s (liftSite i) (latAdd (liftSite j) (latScale (m : ℤ) k))|) :=
      ((torusLatticeEquiv m).summable_iff.mpr hK_abs).prod_factor j
    have h1 : |∑' k : LatticeSite, fam.K s (liftSite i) (latAdd (liftSite j) (latScale (m : ℤ) k))| ≤
        ∑' k : LatticeSite, |fam.K s (liftSite i) (latAdd (liftSite j) (latScale (m : ℤ) k))| := by
      have hn : Summable (fun k : LatticeSite =>
          ‖fam.K s (liftSite i) (latAdd (liftSite j) (latScale (m : ℤ) k))‖) :=
        hsub.congr fun k => (Real.norm_eq_abs _).symm
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    have h2 : (∑' k : LatticeSite, |fam.K s (liftSite i) (latAdd (liftSite j) (latScale (m : ℤ) k))|) ≤
        ∑' z : LatticeSite, |fam.K s (liftSite i) z| := by
      rw [← (torusLatticeEquiv m).tsum_eq (fun z => |fam.K s (liftSite i) z|)]
      have hcomp : Summable (fun c : TorusSite m × LatticeSite =>
          |fam.K s (liftSite i) (torusLatticeEquiv m c)|) :=
        (torusLatticeEquiv m).summable_iff.mpr hK_abs
      rw [hcomp.tsum_prod' (fun y => hcomp.prod_factor y)]
      rw [tsum_fintype (β := TorusSite m)]
      exact Finset.single_le_sum (f := fun y : TorusSite m =>
        ∑' k : LatticeSite, |fam.K s (liftSite i) (latAdd (liftSite y) (latScale (m : ℤ) k))|)
        (fun _ _ => tsum_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : (∑' z : LatticeSite, |fam.K s (liftSite i) z|) ≤ K_bd :=
      (hK_abs.tsum_le_tsum (fun z =>
        le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold latDist; positivity)))) hts.1).trans hts.2
    exact h1.trans (h2.trans h3)
  let T4_bd : ℝ := ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
    (|frobInner (T a₁ * T a₂) (T a₃ * T a₄)| + |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|)
  let C_base : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam
  let C_top : ℝ := ((m : ℝ) ^ 4 * K_bd * T4_bd * (3 * C_base ^ 2)) +
    (|M.cG| / 24) * (m : ℝ) ^ 2 * (M.dim : ℝ) * C_base
  have hKbd_nn : 0 ≤ K_bd :=
    (abs_nonneg (torusK fam 0 m 0 0)).trans (hK_entry 0 0 0)
  have hT4_nn : 0 ≤ T4_bd :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hCb_nn : 0 ≤ C_base := add_nonneg (by positivity) (covEnvConst_nonneg fam)
  refine ⟨C_top, by positivity, fun s D eIdx => ?_⟩
  intro Q X0
  have hcov := multilayer_layer_cov_bound M hL fam hL_hist spec hbwt m s eIdx
  have h4 := multilayer_layer_fourth_moment_bound M hL fam hL_hist spec hbwt m s eIdx
  -- Expand `layerQuarticE4` into `ht1 / 8 + ht2 / 6` and `(M.cG / 24) ∑ y ‖X0 y‖²`!
  let f : (Fin D → ℝ) → TorusSite m → Fin M.dim → ℝ :=
    fun z i a => extendPinnedScalar (fun p => z (eIdx (p, a))) 0 i
  have hE4_split : ∀ z : Fin D → ℝ,
      layerQuarticE4 fam m s 0 (X0 z) +
        (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X0 z y) =
      (∑ i : TorusSite m, ∑ j : TorusSite m,
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
          (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄)) +
      (∑ i : TorusSite m, ∑ j : TorusSite m,
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
          (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄)) +
      (∑ y : TorusSite m, ∑ a : Fin M.dim, (M.cG / 24) * (f z y a * f z y a)) := by
    intro z
    have hsub0 : s - (0 : Fin (s + 1)).val = s := Nat.sub_zero s
    unfold layerQuarticE4
    simp only [hsub0]
    have hX2 : ∀ i : TorusSite m, (X0 z i) ^ 2 =
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ((f z i a₁ * f z i a₂ : ℝ) : ℂ) • (T a₁ * T a₂) := fun i => by
      dsimp only [X0, f]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    have hX3 : ∀ i : TorusSite m, (X0 z i) ^ 3 =
        ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          ((f z i a₂ * f z i a₃ * f z i a₄ : ℝ) : ℂ) • (T a₂ * T a₃ * T a₄) := fun i => by
      rw [pow_succ, hX2 i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₃ _ => ?_
      dsimp only [X0, f]; rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun a₄ _ => by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_mul]
        congr 1; push_cast; ring
    have ht1 : (∑ i : TorusSite m, frobInner (X0 z i ^ 2)
          (∑ j : TorusSite m, (torusK fam s m i j : ℂ) • X0 z j ^ 2)) / 8 =
        ∑ i : TorusSite m, ∑ j : TorusSite m,
          ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
              (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄) := by
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frobInner_sum_right_plt, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_smul_right_plt, hX2 i, hX2 j, frobInner_sum_left_plt, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [frobInner_sum_left_plt, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [frobInner_smul_left_plt, frobInner_sum_right_plt, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₃ _ => ?_
      rw [frobInner_sum_right_plt, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₄ _ => ?_
      rw [frobInner_smul_right_plt]; ring
    have ht2 : (∑ j : TorusSite m, frobInner
          (∑ i : TorusSite m, (torusK fam s m j i : ℂ) • X0 z i) (X0 z j ^ 3)) / 6 =
        ∑ i : TorusSite m, ∑ j : TorusSite m,
          ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
              (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄) := by
      have ha : (∑ j : TorusSite m, frobInner
            (∑ i : TorusSite m, (torusK fam s m j i : ℂ) • X0 z i) (X0 z j ^ 3)) =
          ∑ j : TorusSite m, ∑ i : TorusSite m,
            torusK fam s m i j * frobInner (X0 z i) (X0 z j ^ 3) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [frobInner_sum_left_plt]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [frobInner_smul_left_plt, torusK_symm hL fam s m j i]
      rw [ha, Finset.sum_comm]
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [X0, f]
      rw [hX3 j, frobInner_sum_left_plt, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [frobInner_smul_left_plt, frobInner_sum_right_plt, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [frobInner_sum_right_plt, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₃ _ => ?_
      rw [frobInner_sum_right_plt, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₄ _ => ?_
      rw [frobInner_smul_right_plt]; ring
    have ht3 : (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X0 z y) =
        ∑ y : TorusSite m, ∑ a : Fin M.dim, (M.cG / 24) * (f z y a * f z y a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [frobNormSq_span_parseval_plt T horth, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by dsimp only [f]; ring
    change (∑ i : TorusSite m, frobInner (X0 z i ^ 2)
          (∑ j : TorusSite m, (torusK fam s m i j : ℂ) • X0 z j ^ 2)) / 8 +
        (∑ j : TorusSite m, frobInner
          (∑ i : TorusSite m, (torusK fam s m j i : ℂ) • X0 z i) (X0 z j ^ 3)) / 6 +
        (M.cG / 24) * ∑ y : TorusSite m, frobNormSq (X0 z y) = _
    rw [ht1, ht2, ht3]
  obtain ⟨cQ, hcQ, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hQ_det : 0 < Q.det := (gaussZ_exact_formula Q hQ_herm cQ hcQ hQ_lo).1
  have hQ_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det.ne')
  have hm2 := (centeredGaussProb_wick_moments Q Q⁻¹ hQ_herm cQ hcQ hQ_lo hQ_inv).2.1
  have hint2 : ∀ (y : TorusSite m) (a : Fin M.dim),
      Integrable (fun z : Fin D → ℝ => f z y a * f z y a) (centeredGaussProb Q) := fun y a => by
    dsimp only [f]; unfold extendPinnedScalar; split_ifs <;> simp [(hm2 _ _).1]
  have hi1 : Integrable (fun z : Fin D → ℝ =>
      ∑ i : TorusSite m, ∑ j : TorusSite m,
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
          (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun a₁ _ => integrable_finsetSum Finset.univ fun a₂ _ =>
        integrable_finsetSum Finset.univ fun a₃ _ => integrable_finsetSum Finset.univ fun a₄ _ =>
          (h4 0 i i j j a₁ a₂ a₃ a₄).1.const_mul _
  have hi2 : Integrable (fun z : Fin D → ℝ =>
      ∑ i : TorusSite m, ∑ j : TorusSite m,
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
          (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) :=
    integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun a₁ _ => integrable_finsetSum Finset.univ fun a₂ _ =>
        integrable_finsetSum Finset.univ fun a₃ _ => integrable_finsetSum Finset.univ fun a₄ _ =>
          (h4 0 i j j j a₁ a₂ a₃ a₄).1.const_mul _
  have hi3 : Integrable (fun z : Fin D → ℝ =>
      ∑ y : TorusSite m, ∑ a : Fin M.dim, (M.cG / 24) * (f z y a * f z y a)) (centeredGaussProb Q) :=
    integrable_finsetSum Finset.univ fun y _ => integrable_finsetSum Finset.univ fun a _ =>
      (hint2 y a).const_mul _
  simp_rw [hE4_split]
  rw [integral_add_fun_plt (integrable_add_fun_plt hi1 hi2) hi3, integral_add_fun_plt hi1 hi2]
  have hcard_m : (Fintype.card (TorusSite m) : ℝ) = (m : ℝ) ^ 2 := by
    simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
  have hb1 : |∫ z, ∑ i : TorusSite m, ∑ j : TorusSite m,
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
          (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄) ∂(centeredGaussProb Q)| ≤
      (m : ℝ) ^ 4 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
        |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
    have h1_int : ∀ i : TorusSite m, Integrable (fun z : Fin D → ℝ =>
        ∑ j : TorusSite m, ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
          (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun i =>
      integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun a₁ _ =>
        integrable_finsetSum Finset.univ fun a₂ _ => integrable_finsetSum Finset.univ fun a₃ _ =>
          integrable_finsetSum Finset.univ fun a₄ _ => (h4 0 i i j j a₁ a₂ a₃ a₄).1.const_mul _
    rw [integral_finsetSum Finset.univ fun i _ => h1_int i]
    have hstep_int : ∀ i : TorusSite m,
        |∫ z, ∑ j : TorusSite m, ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
          (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄) ∂(centeredGaussProb Q)| ≤
        (m : ℝ) ^ 2 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
      intro i
      have h1_j_int : ∀ j : TorusSite m, Integrable (fun z : Fin D → ℝ =>
          ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
            (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun j =>
        integrable_finsetSum Finset.univ fun a₁ _ => integrable_finsetSum Finset.univ fun a₂ _ =>
          integrable_finsetSum Finset.univ fun a₃ _ => integrable_finsetSum Finset.univ fun a₄ _ =>
            (h4 0 i i j j a₁ a₂ a₃ a₄).1.const_mul _
      rw [integral_finsetSum Finset.univ fun j _ => h1_j_int j]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj_le : ∀ j : TorusSite m,
          |∫ z, ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
            (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄) ∂(centeredGaussProb Q)| ≤
          K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
        intro j
        have h1_a1 : ∀ a₁ : Fin M.dim, Integrable (fun z : Fin D → ℝ =>
            ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
              (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
              (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun a₁ =>
          integrable_finsetSum Finset.univ fun a₂ _ => integrable_finsetSum Finset.univ fun a₃ _ =>
            integrable_finsetSum Finset.univ fun a₄ _ => (h4 0 i i j j a₁ a₂ a₃ a₄).1.const_mul _
        rw [integral_finsetSum Finset.univ fun a₁ _ => h1_a1 a₁]
        calc |∑ a₁ : Fin M.dim, _|
            ≤ ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
                K_bd * |frobInner (T a₁ * T a₂) (T a₃ * T a₄)| * (3 * C_base ^ 2) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₁ _ => ?_)
              have h1_a2 : ∀ a₂ : Fin M.dim, Integrable (fun z : Fin D → ℝ =>
                  ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
                    (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
                    (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun a₂ =>
                integrable_finsetSum Finset.univ fun a₃ _ => integrable_finsetSum Finset.univ fun a₄ _ =>
                  (h4 0 i i j j a₁ a₂ a₃ a₄).1.const_mul _
              rw [integral_finsetSum Finset.univ fun a₂ _ => h1_a2 a₂]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_)
              have h1_a3 : ∀ a₃ : Fin M.dim, Integrable (fun z : Fin D → ℝ =>
                  ∑ a₄ : Fin M.dim,
                    (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
                    (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun a₃ =>
                integrable_finsetSum Finset.univ fun a₄ _ => (h4 0 i i j j a₁ a₂ a₃ a₄).1.const_mul _
              rw [integral_finsetSum Finset.univ fun a₃ _ => h1_a3 a₃]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₃ _ => ?_)
              have h1_a4 : ∀ a₄ : Fin M.dim, Integrable (fun z : Fin D → ℝ =>
                  (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
                  (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun a₄ =>
                (h4 0 i i j j a₁ a₂ a₃ a₄).1.const_mul _
              rw [integral_finsetSum Finset.univ fun a₄ _ => h1_a4 a₄]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₄ _ => ?_)
              rw [integral_const_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
              have hm4 := (h4 0 i i j j a₁ a₂ a₃ a₄).2
              simp only [Fin.val_zero, pow_zero, mul_one] at hm4
              have hk := hK_entry s i j
              have hdiv : |torusK fam s m i j| * |frobInner (T a₁ * T a₂) (T a₃ * T a₄)| / 8 ≤
                  K_bd * |frobInner (T a₁ * T a₂) (T a₃ * T a₄)| := by
                have h1 := mul_le_mul_of_nonneg_right hk (abs_nonneg (frobInner (T a₁ * T a₂) (T a₃ * T a₄)))
                linarith [mul_nonneg hKbd_nn (abs_nonneg (frobInner (T a₁ * T a₂) (T a₃ * T a₄)))]
              exact mul_le_mul hdiv hm4 (abs_nonneg _) (by positivity)
          _ = K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
                |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      calc ∑ j : TorusSite m, _
          ≤ ∑ _j : TorusSite m, (K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
              |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) * (3 * C_base ^ 2)) :=
            Finset.sum_le_sum fun j _ => hj_le j
        _ = (m : ℝ) ^ 2 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
              |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_m]; ring
    calc |∑ i : TorusSite m, _|
        ≤ ∑ i : TorusSite m, _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : TorusSite m, ((m : ℝ) ^ 2 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) * (3 * C_base ^ 2)) :=
          Finset.sum_le_sum fun i _ => hstep_int i
      _ = (m : ℝ) ^ 4 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_m]; ring
  have hb2 : |∫ z, ∑ i : TorusSite m, ∑ j : TorusSite m,
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
          (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄) ∂(centeredGaussProb Q)| ≤
      (m : ℝ) ^ 4 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
        |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
    have h2_int : ∀ i : TorusSite m, Integrable (fun z : Fin D → ℝ =>
        ∑ j : TorusSite m, ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
          (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun i =>
      integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun a₁ _ =>
        integrable_finsetSum Finset.univ fun a₂ _ => integrable_finsetSum Finset.univ fun a₃ _ =>
          integrable_finsetSum Finset.univ fun a₄ _ => (h4 0 i j j j a₁ a₂ a₃ a₄).1.const_mul _
    rw [integral_finsetSum Finset.univ fun i _ => h2_int i]
    have hstep_int : ∀ i : TorusSite m,
        |∫ z, ∑ j : TorusSite m, ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
          (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄) ∂(centeredGaussProb Q)| ≤
        (m : ℝ) ^ 2 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
          |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
      intro i
      have h2_j_int : ∀ j : TorusSite m, Integrable (fun z : Fin D → ℝ =>
          ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
            (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun j =>
        integrable_finsetSum Finset.univ fun a₁ _ => integrable_finsetSum Finset.univ fun a₂ _ =>
          integrable_finsetSum Finset.univ fun a₃ _ => integrable_finsetSum Finset.univ fun a₄ _ =>
            (h4 0 i j j j a₁ a₂ a₃ a₄).1.const_mul _
      rw [integral_finsetSum Finset.univ fun j _ => h2_j_int j]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj_le : ∀ j : TorusSite m,
          |∫ z, ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
            (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄) ∂(centeredGaussProb Q)| ≤
          K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
        intro j
        have h2_a1 : ∀ a₁ : Fin M.dim, Integrable (fun z : Fin D → ℝ =>
            ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
              (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
              (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun a₁ =>
          integrable_finsetSum Finset.univ fun a₂ _ => integrable_finsetSum Finset.univ fun a₃ _ =>
            integrable_finsetSum Finset.univ fun a₄ _ => (h4 0 i j j j a₁ a₂ a₃ a₄).1.const_mul _
        rw [integral_finsetSum Finset.univ fun a₁ _ => h2_a1 a₁]
        calc |∑ a₁ : Fin M.dim, _|
            ≤ ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
                K_bd * |frobInner (T a₁) (T a₂ * T a₃ * T a₄)| * (3 * C_base ^ 2) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₁ _ => ?_)
              have h2_a2 : ∀ a₂ : Fin M.dim, Integrable (fun z : Fin D → ℝ =>
                  ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
                    (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
                    (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun a₂ =>
                integrable_finsetSum Finset.univ fun a₃ _ => integrable_finsetSum Finset.univ fun a₄ _ =>
                  (h4 0 i j j j a₁ a₂ a₃ a₄).1.const_mul _
              rw [integral_finsetSum Finset.univ fun a₂ _ => h2_a2 a₂]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_)
              have h2_a3 : ∀ a₃ : Fin M.dim, Integrable (fun z : Fin D → ℝ =>
                  ∑ a₄ : Fin M.dim,
                    (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
                    (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun a₃ =>
                integrable_finsetSum Finset.univ fun a₄ _ => (h4 0 i j j j a₁ a₂ a₃ a₄).1.const_mul _
              rw [integral_finsetSum Finset.univ fun a₃ _ => h2_a3 a₃]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₃ _ => ?_)
              have h2_a4 : ∀ a₄ : Fin M.dim, Integrable (fun z : Fin D → ℝ =>
                  (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
                  (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄)) (centeredGaussProb Q) := fun a₄ =>
                (h4 0 i j j j a₁ a₂ a₃ a₄).1.const_mul _
              rw [integral_finsetSum Finset.univ fun a₄ _ => h2_a4 a₄]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a₄ _ => ?_)
              rw [integral_const_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
              have hm4 := (h4 0 i j j j a₁ a₂ a₃ a₄).2
              simp only [Fin.val_zero, pow_zero, mul_one] at hm4
              have hk := hK_entry s i j
              have hdiv : |torusK fam s m i j| * |frobInner (T a₁) (T a₂ * T a₃ * T a₄)| / 6 ≤
                  K_bd * |frobInner (T a₁) (T a₂ * T a₃ * T a₄)| := by
                have h1 := mul_le_mul_of_nonneg_right hk (abs_nonneg (frobInner (T a₁) (T a₂ * T a₃ * T a₄)))
                linarith [mul_nonneg hKbd_nn (abs_nonneg (frobInner (T a₁) (T a₂ * T a₃ * T a₄)))]
              exact mul_le_mul hdiv hm4 (abs_nonneg _) (by positivity)
          _ = K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
                |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      calc ∑ j : TorusSite m, _
          ≤ ∑ _j : TorusSite m, (K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
              |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) * (3 * C_base ^ 2)) :=
            Finset.sum_le_sum fun j _ => hj_le j
        _ = (m : ℝ) ^ 2 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
              |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_m]; ring
    calc |∑ i : TorusSite m, _|
        ≤ ∑ i : TorusSite m, _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : TorusSite m, ((m : ℝ) ^ 2 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) * (3 * C_base ^ 2)) :=
          Finset.sum_le_sum fun i _ => hstep_int i
      _ = (m : ℝ) ^ 4 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
            |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) * (3 * C_base ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_m]; ring
  have hb3 : |∫ z, ∑ y : TorusSite m, ∑ a : Fin M.dim, (M.cG / 24) * (f z y a * f z y a)
        ∂(centeredGaussProb Q)| ≤ (|M.cG| / 24) * (m : ℝ) ^ 2 * (M.dim : ℝ) * C_base := by
    rw [integral_finsetSum Finset.univ fun y _ => integrable_finsetSum Finset.univ fun a _ =>
      (hint2 y a).const_mul _]
    calc |∑ y : TorusSite m, _|
        ≤ ∑ y : TorusSite m, ∑ a : Fin M.dim, (|M.cG| / 24) * C_base := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [integral_finsetSum Finset.univ fun a _ => (hint2 y a).const_mul _]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [integral_const_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
          have hc := hcov 0 y y a a
          simp only [Fin.val_zero, pow_zero, mul_one] at hc
          exact mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (|M.cG| / 24) * (m : ℝ) ^ 2 * (M.dim : ℝ) * C_base := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_m]; ring
  have hT4_split : (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
        |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) +
      (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
        |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) = T4_bd := by
    dsimp only [T4_bd]; simp_rw [← Finset.sum_add_distrib]
  have htri : ∀ a b c : ℝ, |(a + b) + c| ≤ |a| + |b| + |c| := fun a b c =>
    (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  have hsum12 : (m : ℝ) ^ 4 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
        |frobInner (T a₁ * T a₂) (T a₃ * T a₄)|) * (3 * C_base ^ 2) +
      (m : ℝ) ^ 4 * K_bd * (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
        |frobInner (T a₁) (T a₂ * T a₃ * T a₄)|) * (3 * C_base ^ 2) =
      (m : ℝ) ^ 4 * K_bd * T4_bd * (3 * C_base ^ 2) := by
    rw [← hT4_split]; ring
  have htr := htri
    (∫ z, ∑ i : TorusSite m, ∑ j : TorusSite m, ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
      (torusK fam s m i j * frobInner (T a₁ * T a₂) (T a₃ * T a₄) / 8) *
        (f z i a₁ * f z i a₂ * f z j a₃ * f z j a₄) ∂(centeredGaussProb Q))
    (∫ z, ∑ i : TorusSite m, ∑ j : TorusSite m, ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
      (torusK fam s m i j * frobInner (T a₁) (T a₂ * T a₃ * T a₄) / 6) *
        (f z i a₁ * f z j a₂ * f z j a₃ * f z j a₄) ∂(centeredGaussProb Q))
    (∫ z, ∑ y : TorusSite m, ∑ a : Fin M.dim, (M.cG / 24) * (f z y a * f z y a) ∂(centeredGaussProb Q))
  dsimp only [C_top]; linarith [htr, hb1, hb2, hb3, hsum12]

/-! ### 3. Exact Zero-Winding Torus Evaluators for `FullQuadCoeffSpace` & `FullPathCoeffSpace 4` -/

/-- Raw anchored torus quadratic evaluator for `c : FullQuadCoeffSpace σ` on a scalar torus field `v`. -/
public noncomputable def evalTorusQuadRaw {σ : ℝ} (n : ℕ) [NeZero n]
    (c : FullQuadCoeffSpace σ) (v : TorusSite n → ℝ) : ℝ :=
  ∑ O : TorusSite n, ∑' rs : LatticeSite × LatticeSite,
    c.coeff rs * ((v (O + projTorus n rs.1) - v O) * (v (O + projTorus n rs.2) - v O))

/-- 8-fold square-averaged compensated torus quadratic evaluator for `c : FullQuadCoeffSpace σ`. -/
public noncomputable def evalTorusQuadComp {σ : ℝ} (n : ℕ) [NeZero n]
    (c : FullQuadCoeffSpace σ) (v : TorusSite n → ℝ) : ℝ :=
  ∑ O : TorusSite n, ∑' rs : LatticeSite × LatticeSite,
    c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2

/-- Anchored torus degree-4 evaluator for a tensor-valued quartic coefficient family
`c4 : (Fin 4 → Fin d) → FullPathCoeffSpace 4 σ` on a multi-component torus field `f : TorusSite n → Fin d → ℝ`. -/
public noncomputable def evalTorusQuart {σ : ℝ} {d : ℕ} (n : ℕ) [NeZero n]
    (c4 : (Fin 4 → Fin d) → FullPathCoeffSpace 4 σ) (f : TorusSite n → Fin d → ℝ) : ℝ :=
  ∑ O : TorusSite n, ∑ a : Fin 4 → Fin d, ∑' r : Fin 4 → LatticeSite,
    (c4 a).coeff r * ∏ k : Fin 4, (f (O + projTorus n (r k)) (a k) - f O (a k))

/-- Helper: `c.coeff` is absolutely summable for any `FullQuadCoeffSpace σ` with `0 ≤ σ`. -/
private lemma fullQuad_abs_summable_plt {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) :
    Summable (fun rs : LatticeSite × LatticeSite => |c.coeff rs|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rs => ?_) c.summable
  have hu : 0 ≤ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) := by
    have h0 : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
      exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2))
        (abs_nonneg rs.2.1)) (abs_nonneg rs.2.2)
    linarith
  have hp1 : 1 ≤ pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) := by
    unfold pathWeight
    have he : 1 ≤ Real.exp (σ * (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))) :=
      Real.one_le_exp (mul_nonneg hσ hu)
    have hsq : 1 ≤ (1 + (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))) ^ 2 := by nlinarith
    nlinarith
  have hp3 : 0 ≤ (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * pathWeight σ 3 :=
    mul_nonneg (by positivity) (by unfold pathWeight; positivity)
  have h1 : 1 ≤ quadPacketWeight σ rs := by unfold quadPacketWeight; linarith
  exact le_mul_of_one_le_right (abs_nonneg _) h1

/-- Helper: `c.coeff` is absolutely summable for any `FullPathCoeffSpace n σ` with `0 ≤ σ`. -/
private lemma fullPath_abs_summable_plt {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (c : FullPathCoeffSpace n σ) :
    Summable (fun r : Fin n → LatticeSite => |c.coeff r|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_) c.summable
  have hu : 0 ≤ pathParam r := by
    unfold pathParam
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => by exact_mod_cast add_nonneg (abs_nonneg (r i).1) (abs_nonneg (r i).2))
  have hp1 : 1 ≤ pathWeight σ (pathParam r) := by
    unfold pathWeight
    have he : 1 ≤ Real.exp (σ * pathParam r) := Real.one_le_exp (mul_nonneg hσ hu)
    have hsq : 1 ≤ (1 + pathParam r) ^ 2 := by nlinarith
    nlinarith
  exact le_mul_of_one_le_right (abs_nonneg _) hp1

/-- Helper: bound `|evalTorusQuadComp n c v| ≤ C * weightedL1Norm c` on any fixed `v`! -/
private lemma evalTorusQuadComp_abs_le_norm {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) [NeZero n]
    (c : FullQuadCoeffSpace σ) (v : TorusSite n → ℝ) :
    ∃ Mv : ℝ, 0 ≤ Mv ∧ |evalTorusQuadComp n c v| ≤ Mv * weightedL1Norm c := by
  let B : ℝ := ∑ o : TorusSite n, |v o|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv_le : ∀ o : TorusSite n, |v o| ≤ B := fun o =>
    Finset.single_le_sum (f := fun x : TorusSite n => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
  have hdiff_le : ∀ o x : TorusSite n, |v x - v o| ≤ 2 * B := fun o x =>
    (abs_sub _ _).trans (by linarith [hv_le x, hv_le o])
  have hpkt_le : ∀ (O : TorusSite n) (rs : LatticeSite × LatticeSite),
      |torusSquareAvgQuadPacket n v O rs.1 rs.2| ≤
        (4 * B ^ 2 * (1 + (pathWeight σ 3)⁻¹)) * quadPacketWeight σ rs := by
    intro O rs
    unfold torusSquareAvgQuadPacket
    have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8,
        (v (O + projTorus n (squareSym g rs.1)) - v O) *
        (v (O + projTorus n (squareSym g rs.2)) - v O)| ≤ 4 * B ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      calc (1 / 8 : ℝ) * |∑ g : Fin 8, _|
          ≤ (1 / 8 : ℝ) * ∑ _g : Fin 8, (2 * B) * (2 * B) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun g _ => by
                rw [abs_mul]; exact mul_le_mul (hdiff_le O _) (hdiff_le O _) (abs_nonneg _) (by positivity)))
              (by positivity)
        _ = 4 * B ^ 2 := by simp [Finset.sum_const, Finset.card_univ]; ring
    have h2 : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
        ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2)| ≤
        (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (4 * B ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hint : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| =
          (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) := by simp
      rw [hint]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcard4 : unitSteps2D.card = 4 := by decide
      calc (1 / 4 : ℝ) * |∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2|
          ≤ (1 / 4 : ℝ) * ∑ _e ∈ unitSteps2D, (2 * B) ^ 2 :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun e _ => by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_le O _) 2)) (by positivity)
        _ = 4 * B ^ 2 := by rw [Finset.sum_const, hcard4, nsmul_eq_mul]; norm_num; ring
    have hu : 0 ≤ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) := by
      have h0 : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
        exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2))
          (abs_nonneg rs.2.1)) (abs_nonneg rs.2.2)
      linarith
    have hp1 : 1 ≤ pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) := by
      unfold pathWeight
      have he : 1 ≤ Real.exp (σ * (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))) :=
        Real.one_le_exp (mul_nonneg hσ hu)
      have hsq : 1 ≤ (1 + (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))) ^ 2 := by nlinarith
      nlinarith
    have hp3_pos : 0 < pathWeight σ 3 := by unfold pathWeight; positivity
    have hw_ge1 : 1 ≤ quadPacketWeight σ rs := by
      unfold quadPacketWeight
      linarith [mul_nonneg (show (0 : ℝ) ≤ (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) by positivity) hp3_pos.le]
    have hw_ge2 : (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) ≤
        (pathWeight σ 3)⁻¹ * quadPacketWeight σ rs := by
      rw [inv_mul_eq_div, le_div_iff₀ hp3_pos]
      unfold quadPacketWeight
      linarith [show 0 ≤ pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) by
        unfold pathWeight; positivity]
    have htri := abs_sub
      ((1 / 8 : ℝ) * ∑ g : Fin 8,
        (v (O + projTorus n (squareSym g rs.1)) - v O) *
        (v (O + projTorus n (squareSym g rs.2)) - v O))
      (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
        ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))
    have htot := htri.trans (add_le_add h1 h2)
    have h4B : 4 * B ^ 2 ≤ 4 * B ^ 2 * quadPacketWeight σ rs :=
      le_mul_of_one_le_right (by positivity) hw_ge1
    have h4B2 : (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (4 * B ^ 2) ≤
        (4 * B ^ 2 * (pathWeight σ 3)⁻¹) * quadPacketWeight σ rs := by
      have := mul_le_mul_of_nonneg_right hw_ge2 (show 0 ≤ 4 * B ^ 2 by positivity)
      linarith
    linarith
  have hp3_pos : 0 < pathWeight σ 3 := by unfold pathWeight; positivity
  refine ⟨(Fintype.card (TorusSite n) : ℝ) * (4 * B ^ 2 * (1 + (pathWeight σ 3)⁻¹)), by positivity, ?_⟩
  unfold evalTorusQuadComp weightedL1Norm
  calc |∑ O : TorusSite n, ∑' rs : LatticeSite × LatticeSite, c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2|
      ≤ ∑ O : TorusSite n, |∑' rs : LatticeSite × LatticeSite, c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _O : TorusSite n, ((4 * B ^ 2 * (1 + (pathWeight σ 3)⁻¹)) * ∑' rs, |c.coeff rs| * quadPacketWeight σ rs) := by
        refine Finset.sum_le_sum fun O _ => ?_
        have hs_abs : Summable (fun rs : LatticeSite × LatticeSite =>
            |c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rs => by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_left (hpkt_le O rs) (abs_nonneg _)).trans_eq (by ring))
            (c.summable.mul_left (4 * B ^ 2 * (1 + (pathWeight σ 3)⁻¹)))
        have hn : Summable (fun rs => ‖c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2‖) :=
          hs_abs.congr fun rs => (Real.norm_eq_abs _).symm
        calc |∑' rs, c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2|
            ≤ ∑' rs, |c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
          _ ≤ ∑' rs, (4 * B ^ 2 * (1 + (pathWeight σ 3)⁻¹)) * (|c.coeff rs| * quadPacketWeight σ rs) :=
              hs_abs.tsum_le_tsum (fun rs => by
                rw [abs_mul]
                exact (mul_le_mul_of_nonneg_left (hpkt_le O rs) (abs_nonneg _)).trans_eq (by ring))
                (c.summable.mul_left _)
          _ = _ := tsum_mul_left
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Exact Torus Compensation Identity for `c_kin` (`evalTorusQuadComp`):**
for ANY `c_kin : FullQuadCoeffSpace (fam.m_op / 2)` realizing the `kineticCompList` limit at `h`,
`evalTorusQuadComp n c_kin v = (torusDirichletEnergy n v - ⟨v, torusK fam h n v⟩) / 2`
(EXACT with ZERO winding error!). -/
public theorem evalTorusQuadComp_c_kin_eq {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (c_kin : FullQuadCoeffSpace (fam.m_op / 2))
    (hc_kin_lim : ∀ R : ℕ,
      weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
        c_kin (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))) ≤
      kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ)))
    (v : TorusSite n → ℝ) :
    evalTorusQuadComp n c_kin v =
      (torusDirichletEnergy n v -
        ∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam h n x y * v y) / 2 := by
  have hσ : 0 ≤ fam.m_op / 2 := (half_pos fam.hm_op).le
  have hcomp_eq : evalTorusQuadComp n c_kin v =
      (torusDirichletEnergy n v -
        ∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam h n x y * v y) / 2 := by
    rw [torus_dir_sub_K_half_eq_square_averaged_packets hL fam h n v]
    -- Show `evalTorusQuadComp n (quadCoeffListToFull (kineticCompList fam h R)) v` is the exact
    -- partial sum over `z ∈ latticeBall R`, and both converge to `evalTorusQuadComp n c_kin v`!
    have hpart : ∀ R : ℕ,
        evalTorusQuadComp n (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R)) v =
        (1 / 4 : ℝ) * ∑ z ∈ latticeBall R, fam.K h (0, 0) z *
          ∑ O : TorusSite n,
            (torusSquareAvgQuadPacket n v O (midR z) (midR z) +
             torusSquareAvgQuadPacket n v O (midS z) (midS z) -
             2 * torusSquareAvgQuadPacket n v O (midR z) (midS z)) := by
      intro R
      unfold evalTorusQuadComp
      have hfin : ∀ O : TorusSite n,
          (∑' rs : LatticeSite × LatticeSite,
            (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R)).coeff rs *
              torusSquareAvgQuadPacket n v O rs.1 rs.2) =
          (1 / 4 : ℝ) * ∑ z ∈ latticeBall R, fam.K h (0, 0) z *
            (torusSquareAvgQuadPacket n v O (midR z) (midR z) +
             torusSquareAvgQuadPacket n v O (midS z) (midS z) -
             2 * torusSquareAvgQuadPacket n v O (midR z) (midS z)) := by
        intro O
        change ∑' rs, (kineticCompList fam h R) rs * torusSquareAvgQuadPacket n v O rs.1 rs.2 = _
        rw [tsum_eq_sum (s := (kineticCompList fam h R).support) (fun rs hrs => by
          rw [Finsupp.notMem_support_iff.mp hrs, zero_mul])]
        -- Expand `kineticCompList fam h R` linearly via `Finsupp.sum_apply`!
        let S : Finset (LatticeSite × LatticeSite) :=
          (kineticCompList fam h R).support ∪
            ((latticeBall R).image (fun z => (midR z, midR z)) ∪
             (latticeBall R).image (fun z => (midS z, midS z)) ∪
             (latticeBall R).image (fun z => (midR z, midS z)))
        have hsub : (kineticCompList fam h R).support ⊆ S := Finset.subset_union_left
        rw [Finset.sum_subset hsub (fun rs _ hrs => by
          rw [Finsupp.notMem_support_iff.mp hrs, zero_mul])]
        unfold kineticCompList
        simp_rw [Finsupp.finsetSum_apply, Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hmem1 : (midR z, midR z) ∈ S := Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)))
        have hmem2 : (midS z, midS z) ∈ S := Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))
        have hmem3 : (midR z, midS z) ∈ S := Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
        have hpt : ∀ rs : LatticeSite × LatticeSite,
            ((fam.K h (0, 0) z / 4) •
              (Finsupp.single (midR z, midR z) (1 : ℝ) +
               Finsupp.single (midS z, midS z) (1 : ℝ) -
               (2 : ℝ) • Finsupp.single (midR z, midS z) (1 : ℝ))) rs *
              torusSquareAvgQuadPacket n v O rs.1 rs.2 =
            (fam.K h (0, 0) z / 4) *
              ((if (midR z, midR z) = rs then torusSquareAvgQuadPacket n v O rs.1 rs.2 else 0) +
               (if (midS z, midS z) = rs then torusSquareAvgQuadPacket n v O rs.1 rs.2 else 0) -
               2 * (if (midR z, midS z) = rs then torusSquareAvgQuadPacket n v O rs.1 rs.2 else 0)) := by
          intro rs
          simp only [Finsupp.coe_smul, Finsupp.coe_sub, Finsupp.coe_add, Pi.smul_apply, Pi.sub_apply,
            Pi.add_apply, smul_eq_mul, Finsupp.single_apply]
          split_ifs <;> ring
        simp only [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq S, hmem1, hmem2, hmem3, ↓reduceIte]
        ring
      simp_rw [hfin, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    -- Show the difference between `evalTorusQuadComp n c_kin v` and the `R`-partial sum goes to `0`
    -- AND the `R`-partial sum converges to the `tsum` over `z : LatticeSite`!
    let f_z : LatticeSite → ℝ := fun z =>
      fam.K h (0, 0) z * ∑ O : TorusSite n,
        (torusSquareAvgQuadPacket n v O (midR z) (midR z) +
         torusSquareAvgQuadPacket n v O (midS z) (midS z) -
         2 * torusSquareAvgQuadPacket n v O (midR z) (midS z))
    have hfz_summ : Summable (fun z : LatticeSite => |f_z z|) := by
      let B : ℝ := ∑ o : TorusSite n, |v o|
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hv_le : ∀ o : TorusSite n, |v o| ≤ B := fun o =>
        Finset.single_le_sum (f := fun x : TorusSite n => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
      have hdiff_le : ∀ o x : TorusSite n, |v x - v o| ≤ 2 * B := fun o x =>
        (abs_sub _ _).trans (by linarith [hv_le x, hv_le o])
      have hpkt_bd : ∀ (O : TorusSite n) (r s : LatticeSite),
          |torusSquareAvgQuadPacket n v O r s| ≤ 4 * B ^ 2 * (1 + (|(r.1 * s.1 + r.2 * s.2 : ℤ)| : ℝ)) := by
        intro O r s
        unfold torusSquareAvgQuadPacket
        have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8,
            (v (O + projTorus n (squareSym g r)) - v O) *
            (v (O + projTorus n (squareSym g s)) - v O)| ≤ 4 * B ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          calc (1 / 8 : ℝ) * |∑ g : Fin 8, _|
              ≤ (1 / 8 : ℝ) * ∑ _g : Fin 8, (2 * B) * (2 * B) :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun g _ => by
                    rw [abs_mul]; exact mul_le_mul (hdiff_le O _) (hdiff_le O _) (abs_nonneg _) (by positivity)))
                  (by positivity)
            _ = 4 * B ^ 2 := by simp [Finset.sum_const, Finset.card_univ]; ring
        have h2 : |((r.1 * s.1 + r.2 * s.2 : ℤ) : ℝ) *
            ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2)| ≤
            (|(r.1 * s.1 + r.2 * s.2 : ℤ)| : ℝ) * (4 * B ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          have hint : |((r.1 * s.1 + r.2 * s.2 : ℤ) : ℝ)| = (|(r.1 * s.1 + r.2 * s.2 : ℤ)| : ℝ) := by simp
          rw [hint]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcard4 : unitSteps2D.card = 4 := by decide
          calc (1 / 4 : ℝ) * |∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2|
              ≤ (1 / 4 : ℝ) * ∑ _e ∈ unitSteps2D, (2 * B) ^ 2 :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun e _ => by
                    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_le O _) 2)) (by positivity)
            _ = 4 * B ^ 2 := by rw [Finset.sum_const, hcard4, nsmul_eq_mul]; norm_num; ring
        have htri := (abs_sub _ _).trans (add_le_add h1 h2)
        linarith
      have hmid_dot : ∀ z : LatticeSite,
          (|((midR z).1 * (midR z).1 + (midR z).2 * (midR z).2 : ℤ)| : ℝ) ≤ (latDist (0, 0) z + 2) ^ 2 ∧
          (|((midS z).1 * (midS z).1 + (midS z).2 * (midS z).2 : ℤ)| : ℝ) ≤ (latDist (0, 0) z + 2) ^ 2 ∧
          (|((midR z).1 * (midS z).1 + (midR z).2 * (midS z).2 : ℤ)| : ℝ) ≤ (latDist (0, 0) z + 2) ^ 2 := by
        intro z
        have hr := midpoint_packet_length_le z
        have hnn1 : 0 ≤ (|((midR z).1 * (midR z).1 + (midR z).2 * (midR z).2 : ℤ)| : ℝ) := by positivity
        have hnn2 : 0 ≤ (|((midS z).1 * (midS z).1 + (midS z).2 * (midS z).2 : ℤ)| : ℝ) := by positivity
        have hnn3 : 0 ≤ (|((midR z).1 * (midS z).1 + (midR z).2 * (midS z).2 : ℤ)| : ℝ) := by positivity
        exact ⟨by linarith [hr.2.2.2.1], by linarith [hr.2.2.2.2.1], by linarith [hr.2.2.2.2.2]⟩
      have hKexp := (fam_K_exp_tsum fam h (0, 0)).1
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
        (hKexp.mul_left ((Fintype.card (TorusSite n) : ℝ) * 16 * B ^ 2 * (1 + (2 / fam.m_op ^ 2 + 8 / fam.m_op + 4))))
      have hd_nn : 0 ≤ latDist (0, 0) z := by unfold latDist; positivity
      have hexp1 : latDist (0, 0) z ≤ (1 / fam.m_op) * Real.exp (fam.m_op * latDist (0, 0) z) := by
        have h1 := Real.add_one_le_exp (fam.m_op * latDist (0, 0) z)
        have h2 : fam.m_op * latDist (0, 0) z ≤ Real.exp (fam.m_op * latDist (0, 0) z) := by linarith
        rw [one_div_mul_eq_div, le_div_iff₀ fam.hm_op]; linarith
      have hexp2 : (latDist (0, 0) z) ^ 2 ≤ (2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist (0, 0) z) := by
        have h1 := Real.sum_le_exp_of_nonneg (mul_nonneg fam.hm_op.le hd_nn) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
        have h2 : (fam.m_op * latDist (0, 0) z) ^ 2 / 2 ≤ Real.exp (fam.m_op * latDist (0, 0) z) := by
          norm_num at h1; linarith [mul_nonneg fam.hm_op.le hd_nn]
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos fam.hm_op)]; nlinarith
      have h1exp : 1 ≤ Real.exp (fam.m_op * latDist (0, 0) z) :=
        Real.one_le_exp (mul_nonneg fam.hm_op.le hd_nn)
      have hpoly_exp : 1 + (latDist (0, 0) z + 2) ^ 2 ≤
          (1 + (2 / fam.m_op ^ 2 + 8 / fam.m_op + 4)) * Real.exp (fam.m_op * latDist (0, 0) z) := by
        have hsq : (latDist (0, 0) z + 2) ^ 2 = (latDist (0, 0) z) ^ 2 + 4 * latDist (0, 0) z + 4 := by ring
        rw [hsq]
        have h4 : 4 * latDist (0, 0) z ≤ (4 / fam.m_op) * Real.exp (fam.m_op * latDist (0, 0) z) :=
          (mul_le_mul_of_nonneg_left hexp1 (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
        have h8 : (4 / fam.m_op) * Real.exp (fam.m_op * latDist (0, 0) z) ≤
            (8 / fam.m_op) * Real.exp (fam.m_op * latDist (0, 0) z) := by
          have hnn : 0 ≤ (4 / fam.m_op) * Real.exp (fam.m_op * latDist (0, 0) z) := by
            have := fam.hm_op; positivity
          have h2eq : (8 / fam.m_op) * Real.exp (fam.m_op * latDist (0, 0) z) =
              2 * ((4 / fam.m_op) * Real.exp (fam.m_op * latDist (0, 0) z)) := by ring
          linarith
        linarith [hexp2, h1exp, h4, h8]
      dsimp only [f_z]
      rw [abs_mul]
      have hsum_O : |∑ O : TorusSite n,
            (torusSquareAvgQuadPacket n v O (midR z) (midR z) +
             torusSquareAvgQuadPacket n v O (midS z) (midS z) -
             2 * torusSquareAvgQuadPacket n v O (midR z) (midS z))| ≤
          (Fintype.card (TorusSite n) : ℝ) * (16 * B ^ 2 * (1 + (latDist (0, 0) z + 2) ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ O : TorusSite n, _
            ≤ ∑ _O : TorusSite n, (16 * B ^ 2 * (1 + (latDist (0, 0) z + 2) ^ 2)) := by
              refine Finset.sum_le_sum fun O _ => ?_
              have h1 := (hpkt_bd O (midR z) (midR z)).trans
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hmid_dot z).1) (by positivity))
              have h2 := (hpkt_bd O (midS z) (midS z)).trans
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hmid_dot z).2.1) (by positivity))
              have h3 := (hpkt_bd O (midR z) (midS z)).trans
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hmid_dot z).2.2) (by positivity))
              have htri : |(torusSquareAvgQuadPacket n v O (midR z) (midR z) +
                  torusSquareAvgQuadPacket n v O (midS z) (midS z)) -
                  2 * torusSquareAvgQuadPacket n v O (midR z) (midS z)| ≤
                |torusSquareAvgQuadPacket n v O (midR z) (midR z)| +
                |torusSquareAvgQuadPacket n v O (midS z) (midS z)| +
                2 * |torusSquareAvgQuadPacket n v O (midR z) (midS z)| := by
                have ha := abs_sub (torusSquareAvgQuadPacket n v O (midR z) (midR z) +
                  torusSquareAvgQuadPacket n v O (midS z) (midS z))
                  (2 * torusSquareAvgQuadPacket n v O (midR z) (midS z))
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
                linarith [abs_add_le (torusSquareAvgQuadPacket n v O (midR z) (midR z))
                  (torusSquareAvgQuadPacket n v O (midS z) (midS z))]
              linarith
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc |fam.K h (0, 0) z| * |∑ O, _|
          ≤ |fam.K h (0, 0) z| * ((Fintype.card (TorusSite n) : ℝ) * (16 * B ^ 2 * (1 + (latDist (0, 0) z + 2) ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_O (abs_nonneg _)
        _ ≤ |fam.K h (0, 0) z| * ((Fintype.card (TorusSite n) : ℝ) * (16 * B ^ 2 *
              ((1 + (2 / fam.m_op ^ 2 + 8 / fam.m_op + 4)) * Real.exp (fam.m_op * latDist (0, 0) z)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly_exp (by positivity)) (by positivity)) (abs_nonneg _)
        _ = _ := by ring
    -- Prove equality by showing `|LHS - RHS| ≤ ε` for every `ε > 0` using `R` large!
    apply le_antisymm <;> refine le_of_forall_pos_le_add fun ε hε => ?_ <;>
    · have hfz_s : Summable f_z := Summable.of_abs hfz_summ
      have hhas : Filter.Tendsto (fun s : Finset LatticeSite => ∑ z ∈ s, f_z z)
          Filter.atTop (nhds (∑' z, f_z z)) := hfz_s.hasSum
      rw [Metric.tendsto_atTop] at hhas
      obtain ⟨S0, hS0⟩ := hhas (ε * 2) (by positivity)
      let R0 : ℕ := S0.sup (fun z : LatticeSite => z.1.natAbs + z.2.natAbs)
      obtain ⟨Mv, hMv_nn, hMv_bd⟩ := evalTorusQuadComp_abs_le_norm hσ n c_kin v
      -- Wait: `evalTorusQuadComp` is linear in `c`, so `|evalTorusQuadComp c_kin - evalTorusQuadComp list_R| ≤ Mv' * ‖c_kin - list_R‖`!
      have hlin_sub : ∀ (c₁ c₂ : FullQuadCoeffSpace (fam.m_op / 2)),
          evalTorusQuadComp n (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le) c₁ c₂) v =
          evalTorusQuadComp n c₁ v - evalTorusQuadComp n c₂ v := by
        intro c₁ c₂
        unfold evalTorusQuadComp
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun O _ => ?_
        have hs : ∀ c : FullQuadCoeffSpace (fam.m_op / 2),
            Summable (fun rs : LatticeSite × LatticeSite => c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2) := by
          intro c
          -- Bounded by `C * |c.coeff rs| * quadPacketWeight`
          obtain ⟨Mc, _, _⟩ := evalTorusQuadComp_abs_le_norm hσ n c v
          let B : ℝ := ∑ o : TorusSite n, |v o|
          have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hv_le : ∀ o : TorusSite n, |v o| ≤ B := fun o =>
            Finset.single_le_sum (f := fun x : TorusSite n => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
          have hdiff_le : ∀ o x : TorusSite n, |v x - v o| ≤ 2 * B := fun o x =>
            (abs_sub _ _).trans (by linarith [hv_le x, hv_le o])
          refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rs => ?_)
            (c.summable.mul_left (4 * B ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹))))
          rw [abs_mul]
          have hp3 : 0 < pathWeight (fam.m_op / 2) 3 := by unfold pathWeight; positivity
          have hw1 : 1 ≤ quadPacketWeight (fam.m_op / 2) rs := by
            unfold quadPacketWeight pathWeight
            have hu : 0 ≤ 1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
              have h0 : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
                exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2))
                  (abs_nonneg rs.2.1)) (abs_nonneg rs.2.2)
              linarith
            have he := Real.one_le_exp (mul_nonneg hσ hu)
            have hsq : 1 ≤ (1 + (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))) ^ 2 := by nlinarith
            have h3 : 0 ≤ (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (Real.exp (fam.m_op / 2 * 3) * (1 + 3) ^ 2) := by
              positivity
            nlinarith
          have hw2 : (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) ≤
              (pathWeight (fam.m_op / 2) 3)⁻¹ * quadPacketWeight (fam.m_op / 2) rs := by
            rw [inv_mul_eq_div, le_div_iff₀ hp3]; unfold quadPacketWeight
            linarith [show 0 ≤ pathWeight (fam.m_op / 2) (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) by
              unfold pathWeight; positivity]
          have hpkt : |torusSquareAvgQuadPacket n v O rs.1 rs.2| ≤
              4 * B ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹) * quadPacketWeight (fam.m_op / 2) rs := by
            unfold torusSquareAvgQuadPacket
            have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8,
                (v (O + projTorus n (squareSym g rs.1)) - v O) *
                (v (O + projTorus n (squareSym g rs.2)) - v O)| ≤ 4 * B ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
              calc (1 / 8 : ℝ) * |∑ g : Fin 8, _|
                  ≤ (1 / 8 : ℝ) * ∑ _g : Fin 8, (2 * B) * (2 * B) :=
                    mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun g _ => by
                        rw [abs_mul]; exact mul_le_mul (hdiff_le O _) (hdiff_le O _) (abs_nonneg _) (by positivity)))
                      (by positivity)
                _ = 4 * B ^ 2 := by simp [Finset.sum_const, Finset.card_univ]; ring
            have h2 : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
                ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2)| ≤
                (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (4 * B ^ 2) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              have hint : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| =
                  (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) := by simp
              rw [hint]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hcard4 : unitSteps2D.card = 4 := by decide
              calc (1 / 4 : ℝ) * |∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2|
                  ≤ (1 / 4 : ℝ) * ∑ _e ∈ unitSteps2D, (2 * B) ^ 2 :=
                    mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun e _ => by
                        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_le O _) 2)) (by positivity)
                _ = 4 * B ^ 2 := by rw [Finset.sum_const, hcard4, nsmul_eq_mul]; norm_num; ring
            have htri := (abs_sub _ _).trans (add_le_add h1 h2)
            have ha := le_mul_of_one_le_right (show 0 ≤ 4 * B ^ 2 by positivity) hw1
            have hb := mul_le_mul_of_nonneg_right hw2 (show 0 ≤ 4 * B ^ 2 by positivity)
            linarith
          exact (mul_le_mul_of_nonneg_left hpkt (abs_nonneg _)).trans_eq (by ring)
        have hpt : (fun rs : LatticeSite × LatticeSite =>
            (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le) c₁ c₂).coeff rs *
              torusSquareAvgQuadPacket n v O rs.1 rs.2) =
            fun rs => c₁.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2 -
              c₂.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2 := by
          ext rs; simp [weightedL1Sub, weightedL1Add, weightedL1Neg]; ring
        rw [hpt, (hs c₁).tsum_sub (hs c₂)]
      -- Choose `R ≥ R0` large enough that `Mv' * C_lim * exp(-(m_op/4)*R) ≤ ε / 2`!
      let B : ℝ := ∑ o : TorusSite n, |v o|
      let Mv_const : ℝ := (Fintype.card (TorusSite n) : ℝ) * (4 * B ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹))
      have hMv_c_nn : 0 ≤ Mv_const := by
        have : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have : 0 < pathWeight (fam.m_op / 2) 3 := by unfold pathWeight; positivity
        positivity
      let C_tail : ℝ := Mv_const * (kineticCompConst fam.m_op * famKExpConst fam)
      have hCt_nn : 0 ≤ C_tail := by
        have hk : 0 ≤ kineticCompConst fam.m_op * famKExpConst fam := by
          have h0 := hc_kin_lim 0
          have hnn := weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
            (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
              c_kin (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h 0)))
          simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h0
          exact hnn.trans h0
        exact mul_nonneg hMv_c_nn hk
      obtain ⟨R1, hR1⟩ : ∃ R1 : ℕ, C_tail * Real.exp (-(fam.m_op / 4) * (R1 : ℝ)) ≤ ε / 2 := by
        have hpos : 0 < fam.m_op / 4 := by linarith [fam.hm_op]
        obtain ⟨N, hN⟩ := exists_nat_gt ((2 * C_tail / ε) / (fam.m_op / 4))
        refine ⟨N, ?_⟩
        have h1 : (fam.m_op / 4) * (N : ℝ) ≤ Real.exp ((fam.m_op / 4) * (N : ℝ)) := by
          linarith [Real.add_one_le_exp ((fam.m_op / 4) * (N : ℝ))]
        have h2 : 2 * C_tail / ε < (fam.m_op / 4) * (N : ℝ) := by
          have := (div_lt_iff₀ hpos).mp hN; linarith
        have h3 : 2 * C_tail / ε ≤ Real.exp ((fam.m_op / 4) * (N : ℝ)) := le_trans h2.le h1
        have h4 : Real.exp (-(fam.m_op / 4) * (N : ℝ)) = (Real.exp ((fam.m_op / 4) * (N : ℝ)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [h4, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have h5 := (div_le_iff₀ hε).mp h3
        linarith
      let R : ℕ := max R0 R1
      have hS0_sub : S0 ⊆ latticeBall R := fun z hz => by
        rw [mem_latticeBall_iff]
        have h1 : z.1.natAbs + z.2.natAbs ≤ R0 := by
          dsimp only [R0]
          exact Finset.le_sup (f := fun z : LatticeSite => z.1.natAbs + z.2.natAbs) hz
        have h2 : R0 ≤ R := le_max_left R0 R1
        have h3 : |z.1| + |z.2| = ((z.1.natAbs + z.2.natAbs : ℕ) : ℤ) := by
          push_cast; rfl
        rw [h3]; exact_mod_cast (h1.trans h2)
      have hdist_S : |(∑ z ∈ latticeBall R, f_z z) - ∑' z, f_z z| < ε * 2 := by
        simpa [Real.dist_eq] using hS0 (latticeBall R) hS0_sub
      have hdist_4 : |(1 / 4 : ℝ) * ∑ z ∈ latticeBall R, f_z z - (1 / 4 : ℝ) * ∑' z, f_z z| ≤ ε / 2 := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
      -- Bound `|evalTorusQuadComp c_kin - evalTorusQuadComp list_R| ≤ C_tail * exp(-(m_op/4)*R) ≤ ε / 2`!
      have hdiff_R : |evalTorusQuadComp n c_kin v -
            evalTorusQuadComp n (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R)) v| ≤ ε / 2 := by
        rw [← hlin_sub]
        -- Note `evalTorusQuadComp_abs_le_norm` used exact same constant `Mv_const`!
        -- Prove directly with `Mv_const`:
        have hbd_sub : |evalTorusQuadComp n (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
              c_kin (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))) v| ≤
            Mv_const * weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
              c_kin (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))) := by
          let c_d := weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
            c_kin (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))
          have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hv_le : ∀ o : TorusSite n, |v o| ≤ B := fun o =>
            Finset.single_le_sum (f := fun x : TorusSite n => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
          have hdiff_le : ∀ o x : TorusSite n, |v x - v o| ≤ 2 * B := fun o x =>
            (abs_sub _ _).trans (by linarith [hv_le x, hv_le o])
          have hp3 : 0 < pathWeight (fam.m_op / 2) 3 := by unfold pathWeight; positivity
          have hpkt : ∀ (O : TorusSite n) (rs : LatticeSite × LatticeSite),
              |torusSquareAvgQuadPacket n v O rs.1 rs.2| ≤
                4 * B ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹) * quadPacketWeight (fam.m_op / 2) rs := by
            intro O rs
            have hw1 : 1 ≤ quadPacketWeight (fam.m_op / 2) rs := by
              unfold quadPacketWeight pathWeight
              have hu : 0 ≤ 1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
                have h0 : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
                  exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2))
                    (abs_nonneg rs.2.1)) (abs_nonneg rs.2.2)
                linarith
              have he := Real.one_le_exp (mul_nonneg hσ hu)
              have hsq : 1 ≤ (1 + (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))) ^ 2 := by nlinarith
              have h3 : 0 ≤ (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (Real.exp (fam.m_op / 2 * 3) * (1 + 3) ^ 2) := by
                positivity
              nlinarith
            have hw2 : (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) ≤
                (pathWeight (fam.m_op / 2) 3)⁻¹ * quadPacketWeight (fam.m_op / 2) rs := by
              rw [inv_mul_eq_div, le_div_iff₀ hp3]; unfold quadPacketWeight
              linarith [show 0 ≤ pathWeight (fam.m_op / 2) (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) by
                unfold pathWeight; positivity]
            unfold torusSquareAvgQuadPacket
            have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8,
                (v (O + projTorus n (squareSym g rs.1)) - v O) *
                (v (O + projTorus n (squareSym g rs.2)) - v O)| ≤ 4 * B ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
              calc (1 / 8 : ℝ) * |∑ g : Fin 8, _|
                  ≤ (1 / 8 : ℝ) * ∑ _g : Fin 8, (2 * B) * (2 * B) :=
                    mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun g _ => by
                        rw [abs_mul]; exact mul_le_mul (hdiff_le O _) (hdiff_le O _) (abs_nonneg _) (by positivity)))
                      (by positivity)
                _ = 4 * B ^ 2 := by simp [Finset.sum_const, Finset.card_univ]; ring
            have h2 : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
                ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2)| ≤
                (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (4 * B ^ 2) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
              have hint : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| =
                  (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) := by simp
              rw [hint]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hcard4 : unitSteps2D.card = 4 := by decide
              calc (1 / 4 : ℝ) * |∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2|
                  ≤ (1 / 4 : ℝ) * ∑ _e ∈ unitSteps2D, (2 * B) ^ 2 :=
                    mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun e _ => by
                        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_le O _) 2)) (by positivity)
                _ = 4 * B ^ 2 := by rw [Finset.sum_const, hcard4, nsmul_eq_mul]; norm_num; ring
            have htri := (abs_sub _ _).trans (add_le_add h1 h2)
            have ha := le_mul_of_one_le_right (show 0 ≤ 4 * B ^ 2 by positivity) hw1
            have hb := mul_le_mul_of_nonneg_right hw2 (show 0 ≤ 4 * B ^ 2 by positivity)
            linarith
          unfold evalTorusQuadComp weightedL1Norm
          calc |∑ O : TorusSite n, ∑' rs, c_d.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2|
              ≤ ∑ O : TorusSite n, |∑' rs, c_d.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _O : TorusSite n, (4 * B ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹) *
                  ∑' rs, |c_d.coeff rs| * quadPacketWeight (fam.m_op / 2) rs) := by
                refine Finset.sum_le_sum fun O _ => ?_
                have hs_abs : Summable (fun rs => |c_d.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2|) :=
                  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rs => by
                    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hpkt O rs) (abs_nonneg _)).trans_eq (by ring))
                    (c_d.summable.mul_left (4 * B ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹)))
                have hn : Summable (fun rs => ‖c_d.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2‖) :=
                  hs_abs.congr fun rs => (Real.norm_eq_abs _).symm
                calc |∑' rs, c_d.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2|
                    ≤ ∑' rs, |c_d.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2| := by
                      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
                  _ ≤ ∑' rs, 4 * B ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹) *
                        (|c_d.coeff rs| * quadPacketWeight (fam.m_op / 2) rs) :=
                      hs_abs.tsum_le_tsum (fun rs => by
                        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hpkt O rs) (abs_nonneg _)).trans_eq (by ring))
                        (c_d.summable.mul_left _)
                  _ = _ := tsum_mul_left
            _ = Mv_const * ∑' rs, |c_d.coeff rs| * quadPacketWeight (fam.m_op / 2) rs := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [Mv_const]; ring
        have hexp_mono : Real.exp (-(fam.m_op / 4) * (R : ℝ)) ≤ Real.exp (-(fam.m_op / 4) * (R1 : ℝ)) :=
          Real.exp_le_exp.mpr (by
            have hle : (R1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_max_right R0 R1
            nlinarith [fam.hm_op])
        calc _ ≤ Mv_const * (kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))) :=
              hbd_sub.trans (mul_le_mul_of_nonneg_left (hc_kin_lim R) hMv_c_nn)
          _ = C_tail * Real.exp (-(fam.m_op / 4) * (R : ℝ)) := by dsimp only [C_tail]; ring
          _ ≤ C_tail * Real.exp (-(fam.m_op / 4) * (R1 : ℝ)) := mul_le_mul_of_nonneg_left hexp_mono hCt_nn
          _ ≤ ε / 2 := hR1
      rw [hpart R] at hdiff_R
      have htri := abs_sub_le (evalTorusQuadComp n c_kin v)
        ((1 / 4 : ℝ) * ∑ z ∈ latticeBall R, f_z z) ((1 / 4 : ℝ) * ∑' z, f_z z)
      have htot : |evalTorusQuadComp n c_kin v - (1 / 4 : ℝ) * ∑' z, f_z z| ≤ ε := by linarith
      rcases abs_le.mp htot with ⟨hl, hr⟩
      linarith
  exact hcomp_eq

/-- **Exact `D₄` Relation Between `evalTorusQuadComp` and `evalTorusQuadRaw` Under
`centeredGaussProb Q` (Arbitrary `c : FullQuadCoeffSpace σ`):**
under the `D₄`-invariant multi-layer Gaussian measure `centeredGaussProb Q`, the 8-fold square
average drops out identically and the Dirichlet compensator evaluates to
`-(fullQuadRawAffineCoeff c / 2) * E[torusDirichletEnergy n (f z)]`! -/
public theorem evalTorusQuadComp_eq_raw_expect
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin (s + 1)) (a : Fin M.dim)
    {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let f : (Fin D → ℝ) → TorusSite (torusDim m L r.val) → ℝ :=
      fun z x => extendPinnedScalar (fun p => z (eIdx (p, a))) r x
    ∫ z, evalTorusQuadComp (torusDim m L r.val) c (f z) ∂(centeredGaussProb Q) =
      (∫ z, evalTorusQuadRaw (torusDim m L r.val) c (f z) ∂(centeredGaussProb Q)) -
      (fullQuadRawAffineCoeff c / 2) *
        ∫ z, torusDirichletEnergy (torusDim m L r.val) (f z) ∂(centeredGaussProb Q) := by
  intro Q f
  let n := torusDim m L r.val
  have hunit_dir : ∀ v : TorusSite n → ℝ,
      (∑ O : TorusSite n, (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2) =
      (1 / 2 : ℝ) * torusDirichletEnergy n v := by
    intro v
    have hneg_sum : ∀ d : TorusSite n,
        (∑ O : TorusSite n, (v (O + (-d)) - v O) ^ 2) =
        ∑ O : TorusSite n, (v (O + d) - v O) ^ 2 := fun d =>
      Fintype.sum_equiv (Equiv.addRight (-d)) _ _ fun O => by
        dsimp only [Equiv.coe_addRight]
        have h1 : O + -d + d = O := by abel
        rw [h1]; ring
    have hpt_u : ∀ O : TorusSite n,
        (∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2) =
        (v (O + stepX n) - v O) ^ 2 + (v (O + (-stepX n)) - v O) ^ 2 +
        (v (O + stepY n) - v O) ^ 2 + (v (O + (-stepY n)) - v O) ^ 2 := by
      intro O
      have h10 : projTorus n (1, 0) = stepX n := by ext <;> simp [projTorus, stepX]
      have hm10 : projTorus n (-1, 0) = -stepX n := by ext <;> simp [projTorus, stepX]
      have h01 : projTorus n (0, 1) = stepY n := by ext <;> simp [projTorus, stepY]
      have h0m1 : projTorus n (0, -1) = -stepY n := by ext <;> simp [projTorus, stepY]
      have hu : unitSteps2D = ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset LatticeSite) := rfl
      rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, h10, hm10, h01, h0m1]
      ring
    simp_rw [← Finset.mul_sum, hpt_u, Finset.sum_add_distrib]
    rw [hneg_sum (stepX n), hneg_sum (stepY n)]
    unfold torusDirichletEnergy
    rw [Finset.sum_add_distrib]; ring
  have hrew_comp : ∀ z : Fin D → ℝ,
      evalTorusQuadComp n c (f z) =
      (1 / 8 : ℝ) * (∑ g : Fin 8, evalTorusQuadRaw n c (fun x => f z (squareSymTorus n g x))) -
      (fullQuadRawAffineCoeff c / 2) * torusDirichletEnergy n (f z) := by
    intro z
    let v := f z
    let B : ℝ := ∑ o : TorusSite n, |v o|
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hv_le : ∀ o : TorusSite n, |v o| ≤ B := fun o =>
      Finset.single_le_sum (f := fun x : TorusSite n => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
    have hdiff_le : ∀ o x : TorusSite n, |v x - v o| ≤ 2 * B := fun o x =>
      (abs_sub _ _).trans (by linarith [hv_le x, hv_le o])
    have hs_g : ∀ (O : TorusSite n) (g : Fin 8), Summable (fun rs : LatticeSite × LatticeSite =>
        c.coeff rs * ((v (O + projTorus n (squareSym g rs.1)) - v O) *
          (v (O + projTorus n (squareSym g rs.2)) - v O))) := fun O g =>
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rs => by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hdiff_le O _) (hdiff_le O _) (abs_nonneg _) (by positivity))
          (abs_nonneg _)).trans_eq (by ring)) ((fullQuad_abs_summable_plt hσ c).mul_left (4 * B ^ 2)))
    have hs_dir : ∀ O : TorusSite n, Summable (fun rs : LatticeSite × LatticeSite =>
        c.coeff rs * (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
          ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))) := fun O => by
      have heq : (fun rs : LatticeSite × LatticeSite =>
          c.coeff rs * (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
            ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))) =
          fun rs => (c.coeff rs * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)) *
            ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2) := by ext rs; ring
      rw [heq]; exact (Summable.of_abs (fullQuadRawAffineCoeff_abs_summable c)).mul_right _
    have hO_eq : ∀ O : TorusSite n,
        (∑' rs, c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2) =
        ((1 / 8 : ℝ) * ∑ g : Fin 8, ∑' rs, c.coeff rs *
          ((v (O + projTorus n (squareSym g rs.1)) - v O) *
           (v (O + projTorus n (squareSym g rs.2)) - v O))) -
        fullQuadRawAffineCoeff c *
          ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2) := by
      intro O
      unfold torusSquareAvgQuadPacket
      have hsplit : (fun rs : LatticeSite × LatticeSite =>
          c.coeff rs * ((1 / 8 : ℝ) * (∑ g : Fin 8,
              (v (O + projTorus n (squareSym g rs.1)) - v O) *
              (v (O + projTorus n (squareSym g rs.2)) - v O)) -
            ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))) =
          fun rs => (1 / 8 : ℝ) * (∑ g : Fin 8, c.coeff rs *
              ((v (O + projTorus n (squareSym g rs.1)) - v O) *
               (v (O + projTorus n (squareSym g rs.2)) - v O))) -
            c.coeff rs * (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2)) := by
        ext rs; rw [mul_sub, ← mul_assoc, mul_comm (c.coeff rs) (1 / 8 : ℝ), mul_assoc, Finset.mul_sum]
      rw [hsplit, ((summable_sum fun g (_ : g ∈ Finset.univ) => hs_g O g).mul_left _).tsum_sub (hs_dir O)]
      have hdir_val : (∑' rs : LatticeSite × LatticeSite, c.coeff rs *
          (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
            ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))) =
          fullQuadRawAffineCoeff c *
            ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2) := by
        have hfac : (fun rs : LatticeSite × LatticeSite => c.coeff rs *
            (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))) =
            fun rs => (c.coeff rs * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2) := by ext rs; ring
        rw [hfac, tsum_mul_right]; rfl
      rw [hdir_val, tsum_mul_left, Summable.tsum_finsetSum fun g _ => hs_g O g]
    unfold evalTorusQuadComp evalTorusQuadRaw
    change ∑ O : TorusSite n, (∑' rs : LatticeSite × LatticeSite, c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2) = _
    simp_rw [hO_eq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hunit_dir v]
    have h1 : (∑ O : TorusSite n, ∑ g : Fin 8, ∑' rs : LatticeSite × LatticeSite, c.coeff rs *
          ((v (O + projTorus n (squareSym g rs.1)) - v O) *
           (v (O + projTorus n (squareSym g rs.2)) - v O))) =
        ∑ g : Fin 8, ∑ O : TorusSite n, ∑' rs : LatticeSite × LatticeSite, c.coeff rs *
          ((v (squareSymTorus n g (O + projTorus n rs.1)) - v (squareSymTorus n g O)) *
           (v (squareSymTorus n g (O + projTorus n rs.2)) - v (squareSymTorus n g O))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← (squareSymTorusEquiv_plt n g).sum_comp]
      refine Finset.sum_congr rfl fun O _ => ?_
      congr 1; ext rs
      have hproj : ∀ p : LatticeSite,
          squareSymTorus n g (O + projTorus n p) = squareSymTorus n g O + projTorus n (squareSym g p) := by
        intro p
        rw [squareSymTorus_add_plt]
        congr 1
        fin_cases g <;> ext <;> simp [squareSymTorus, squareSym, projTorus]
      change c.coeff rs * ((v (squareSymTorus n g O + projTorus n (squareSym g rs.1)) - v (squareSymTorus n g O)) *
          (v (squareSymTorus n g O + projTorus n (squareSym g rs.2)) - v (squareSymTorus n g O))) = _
      rw [← hproj rs.1, ← hproj rs.2]
    rw [h1]; ring
  -- Continuity & integrability of `evalTorusQuadRaw n c (f z ∘ g)` and `torusDirichletEnergy n (f z)`!
  obtain ⟨cQ, hcQ, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hQ_det : 0 < Q.det := (gaussZ_exact_formula Q hQ_herm cQ hcQ hQ_lo).1
  have hQ_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det.ne')
  have hm2 := (centeredGaussProb_wick_moments Q Q⁻¹ hQ_herm cQ hcQ hQ_lo hQ_inv).2.1
  have hprod_int : ∀ y₁ y₂ : TorusSite n,
      Integrable (fun z : Fin D → ℝ => f z y₁ * f z y₂) (centeredGaussProb Q) := fun y₁ y₂ => by
    dsimp only [f]; unfold extendPinnedScalar; split_ifs <;> simp [(hm2 _ _).1]
  have hint_dir : Integrable (fun z : Fin D → ℝ => torusDirichletEnergy n (f z)) (centeredGaussProb Q) := by
    unfold torusDirichletEnergy
    refine integrable_finsetSum Finset.univ fun O _ => ?_
    have hsq_int : ∀ x₁ x₂ : TorusSite n,
        Integrable (fun z : Fin D → ℝ => (f z x₁ - f z x₂) ^ 2) (centeredGaussProb Q) := fun x₁ x₂ => by
      have hexp : (fun z : Fin D → ℝ => (f z x₁ - f z x₂) ^ 2) =
          fun z => (f z x₁ * f z x₁ - (2 : ℝ) * (f z x₁ * f z x₂)) + f z x₂ * f z x₂ := by funext z; ring
      rw [hexp]
      exact integrable_add_fun_plt (integrable_sub_fun_plt (hprod_int x₁ x₁) ((hprod_int x₁ x₂).const_mul 2))
        (hprod_int x₂ x₂)
    exact integrable_add_fun_plt (hsq_int (O + stepX n) O) (hsq_int (O + stepY n) O)
  have hraw_poly_eq : ∀ (g : Fin 8) (z : Fin D → ℝ),
      evalTorusQuadRaw n c (fun x => f z (squareSymTorus n g x)) =
      ∑ O : TorusSite n, ∑ x₁ : TorusSite n, ∑ x₂ : TorusSite n,
        (∑' rs : LatticeSite × LatticeSite,
          if projTorus n rs.1 = x₁ ∧ projTorus n rs.2 = x₂ then c.coeff rs else 0) *
        ((f z (squareSymTorus n g (O + x₁)) - f z (squareSymTorus n g O)) *
         (f z (squareSymTorus n g (O + x₂)) - f z (squareSymTorus n g O))) := by
    intro g z
    unfold evalTorusQuadRaw
    refine Finset.sum_congr rfl fun O _ => ?_
    have hc_abs := fullQuad_abs_summable_plt hσ c
    have hs_if : ∀ x₁ x₂ : TorusSite n, Summable (fun rs : LatticeSite × LatticeSite =>
        if projTorus n rs.1 = x₁ ∧ projTorus n rs.2 = x₂ then c.coeff rs else 0) := fun x₁ x₂ =>
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rs => by
        split_ifs <;> simp) hc_abs)
    have hrew_sum : ∀ rs : LatticeSite × LatticeSite,
        c.coeff rs * ((f z (squareSymTorus n g (O + projTorus n rs.1)) - f z (squareSymTorus n g O)) *
          (f z (squareSymTorus n g (O + projTorus n rs.2)) - f z (squareSymTorus n g O))) =
        ∑ x₁ : TorusSite n, ∑ x₂ : TorusSite n,
          (if projTorus n rs.1 = x₁ ∧ projTorus n rs.2 = x₂ then c.coeff rs else 0) *
          ((f z (squareSymTorus n g (O + x₁)) - f z (squareSymTorus n g O)) *
           (f z (squareSymTorus n g (O + x₂)) - f z (squareSymTorus n g O))) := by
      intro rs
      rw [Finset.sum_eq_single (projTorus n rs.1), Finset.sum_eq_single (projTorus n rs.2)]
      · simp
      · intro x₂ _ hx₂; simp [Ne.symm hx₂]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro x₁ _ hx₁
        exact Finset.sum_eq_zero fun x₂ _ => by simp [Ne.symm hx₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrew_sum]
    rw [Summable.tsum_finsetSum fun x₁ _ =>
      summable_sum fun x₂ (_ : x₂ ∈ Finset.univ) => (hs_if x₁ x₂).mul_right _]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Summable.tsum_finsetSum fun x₂ _ => (hs_if x₁ x₂).mul_right _]
    refine Finset.sum_congr rfl fun x₂ _ => tsum_mul_right
  have hint_g : ∀ g : Fin 8,
      Integrable (fun z : Fin D → ℝ => evalTorusQuadRaw n c (fun x => f z (squareSymTorus n g x)))
        (centeredGaussProb Q) := by
    intro g
    simp_rw [hraw_poly_eq g]
    refine integrable_finsetSum Finset.univ fun O _ =>
      integrable_finsetSum Finset.univ fun x₁ _ =>
        integrable_finsetSum Finset.univ fun x₂ _ => ?_
    refine Integrable.const_mul ?_ _
    have hexp : (fun z : Fin D → ℝ =>
        (f z (squareSymTorus n g (O + x₁)) - f z (squareSymTorus n g O)) *
        (f z (squareSymTorus n g (O + x₂)) - f z (squareSymTorus n g O))) =
        fun z => (f z (squareSymTorus n g (O + x₁)) * f z (squareSymTorus n g (O + x₂)) -
          f z (squareSymTorus n g (O + x₁)) * f z (squareSymTorus n g O)) -
          (f z (squareSymTorus n g O) * f z (squareSymTorus n g (O + x₂)) -
          f z (squareSymTorus n g O) * f z (squareSymTorus n g O)) := by funext z; ring
    rw [hexp]
    exact integrable_sub_fun_plt (integrable_sub_fun_plt (hprod_int _ _) (hprod_int _ _))
      (integrable_sub_fun_plt (hprod_int _ _) (hprod_int _ _))
  have hmeas_raw : AEStronglyMeasurable (fun z : Fin D → ℝ => evalTorusQuadRaw n c (f z)) volume := by
    have h0 : (fun z : Fin D → ℝ => evalTorusQuadRaw n c (f z)) =
        fun z => evalTorusQuadRaw n c (fun x => f z (squareSymTorus n 0 x)) := by
      funext z; congr 1
    rw [h0]; simp_rw [hraw_poly_eq 0]
    have hf_cont : ∀ y : TorusSite n, Continuous (fun z : Fin D → ℝ => f z y) := fun y => by
      dsimp only [f]; unfold extendPinnedScalar; split_ifs
      · exact continuous_const
      · exact continuous_apply _
    exact (continuous_finsetSum _ fun O _ => continuous_finsetSum _ fun x₁ _ =>
      continuous_finsetSum _ fun x₂ _ => continuous_const.mul
        (((hf_cont _).sub (hf_cont _)).mul ((hf_cont _).sub (hf_cont _)))).aestronglyMeasurable
  change ∫ z, evalTorusQuadComp n c (f z) ∂(centeredGaussProb Q) =
    (∫ z, evalTorusQuadRaw n c (f z) ∂(centeredGaussProb Q)) -
    (fullQuadRawAffineCoeff c / 2) * ∫ z, torusDirichletEnergy n (f z) ∂(centeredGaussProb Q)
  simp_rw [hrew_comp]
  rw [integral_sub_fun_plt
    ((integrable_finsetSum Finset.univ fun g _ => hint_g g).const_mul (1 / 8 : ℝ))
    (hint_dir.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun g _ => hint_g g]
  have hd4 : ∀ g : Fin 8,
      ∫ z, evalTorusQuadRaw n c (fun x => f z (squareSymTorus n g x)) ∂(centeredGaussProb Q) =
      ∫ z, evalTorusQuadRaw n c (f z) ∂(centeredGaussProb Q) := fun g =>
    multilayer_gauss_d4_invariance M hL spec hbwt m s eIdx g r
      (fun u => evalTorusQuadRaw n c (fun x => u x a)) hmeas_raw (fun u b const => by
        unfold evalTorusQuadRaw
        refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun O => ?_
        congr 1; ext rs
        have h1 : O + projTorus n rs.1 + b = (Equiv.addRight b) O + projTorus n rs.1 := by
          change O + projTorus n rs.1 + b = (O + b) + projTorus n rs.1; abel
        have h2 : O + projTorus n rs.2 + b = (Equiv.addRight b) O + projTorus n rs.2 := by
          change O + projTorus n rs.2 + b = (O + b) + projTorus n rs.2; abel
        have h3 : O + b = (Equiv.addRight b) O := rfl
        dsimp only
        rw [h1, h2, h3]; ring)
  simp_rw [hd4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Exact Kinetic-Compensated Expectation Identity (`c + α • c_kin`):**
combining `evalTorusQuadComp_eq_raw_expect` and `evalTorusQuadComp_c_kin_eq` with
`α = fullQuadRawAffineCoeff c` cancels `± (α / 2) * E[torusDirichletEnergy]` identically,
giving `E[evalTorusQuadComp (c + α • c_kin)] = E[evalTorusQuadRaw c] - (α / 2) * E[⟨f, K_h f⟩]`! -/
public theorem evalTorusQuadComp_add_c_kin_expect_eq
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin (s + 1)) (a : Fin M.dim) (h : ℕ)
    (c c_kin : FullQuadCoeffSpace (fam.m_op / 2))
    (hc_kin_lim : ∀ R : ℕ,
      weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
        c_kin (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))) ≤
      kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let n := torusDim m L r.val
    let f : (Fin D → ℝ) → TorusSite n → ℝ :=
      fun z x => extendPinnedScalar (fun p => z (eIdx (p, a))) r x
    let α := fullQuadRawAffineCoeff c
    let c_comp := weightedL1Add (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
      c (weightedL1Smul α c_kin)
    ∫ z, evalTorusQuadComp n c_comp (f z) ∂(centeredGaussProb Q) =
      (∫ z, evalTorusQuadRaw n c (f z) ∂(centeredGaussProb Q)) -
      (α / 2) * ∫ z, (∑ x : TorusSite n, ∑ y : TorusSite n,
        f z x * torusK fam h n x y * f z y) ∂(centeredGaussProb Q) := by
  intro Q n f α c_comp
  have hσ : 0 ≤ fam.m_op / 2 := (half_pos fam.hm_op).le
  have hlin : ∀ v : TorusSite n → ℝ,
      evalTorusQuadComp n c_comp v =
      evalTorusQuadComp n c v + α * evalTorusQuadComp n c_kin v := by
    intro v
    have hs : ∀ c' : FullQuadCoeffSpace (fam.m_op / 2), ∀ O : TorusSite n,
        Summable (fun rs : LatticeSite × LatticeSite =>
          c'.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2) := by
      intro c' O
      let B : ℝ := ∑ o : TorusSite n, |v o|
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hv_le : ∀ o : TorusSite n, |v o| ≤ B := fun o =>
        Finset.single_le_sum (f := fun x : TorusSite n => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
      have hdiff_le : ∀ o x : TorusSite n, |v x - v o| ≤ 2 * B := fun o x =>
        (abs_sub _ _).trans (by linarith [hv_le x, hv_le o])
      have hp3 : 0 < pathWeight (fam.m_op / 2) 3 := by unfold pathWeight; positivity
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rs => ?_)
        (c'.summable.mul_left (4 * B ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹))))
      rw [abs_mul]
      have hw1 : 1 ≤ quadPacketWeight (fam.m_op / 2) rs := by
        unfold quadPacketWeight pathWeight
        have hu : 0 ≤ 1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
          have h0 : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
            exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2))
              (abs_nonneg rs.2.1)) (abs_nonneg rs.2.2)
          linarith
        have he := Real.one_le_exp (mul_nonneg hσ hu)
        have hsq : 1 ≤ (1 + (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))) ^ 2 := by nlinarith
        have h3 : 0 ≤ (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (Real.exp (fam.m_op / 2 * 3) * (1 + 3) ^ 2) := by
          positivity
        nlinarith
      have hw2 : (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) ≤
          (pathWeight (fam.m_op / 2) 3)⁻¹ * quadPacketWeight (fam.m_op / 2) rs := by
        rw [inv_mul_eq_div, le_div_iff₀ hp3]; unfold quadPacketWeight
        linarith [show 0 ≤ pathWeight (fam.m_op / 2) (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) by
          unfold pathWeight; positivity]
      have hpkt : |torusSquareAvgQuadPacket n v O rs.1 rs.2| ≤
          4 * B ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹) * quadPacketWeight (fam.m_op / 2) rs := by
        unfold torusSquareAvgQuadPacket
        have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8,
            (v (O + projTorus n (squareSym g rs.1)) - v O) *
            (v (O + projTorus n (squareSym g rs.2)) - v O)| ≤ 4 * B ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
          calc (1 / 8 : ℝ) * |∑ g : Fin 8, _|
              ≤ (1 / 8 : ℝ) * ∑ _g : Fin 8, (2 * B) * (2 * B) :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun g _ => by
                    rw [abs_mul]; exact mul_le_mul (hdiff_le O _) (hdiff_le O _) (abs_nonneg _) (by positivity)))
                  (by positivity)
            _ = 4 * B ^ 2 := by simp [Finset.sum_const, Finset.card_univ]; ring
        have h2 : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
            ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2)| ≤
            (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (4 * B ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          have hint : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| =
              (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) := by simp
          rw [hint]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcard4 : unitSteps2D.card = 4 := by decide
          calc (1 / 4 : ℝ) * |∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2|
              ≤ (1 / 4 : ℝ) * ∑ _e ∈ unitSteps2D, (2 * B) ^ 2 :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun e _ => by
                    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_le O _) 2)) (by positivity)
            _ = 4 * B ^ 2 := by rw [Finset.sum_const, hcard4, nsmul_eq_mul]; norm_num; ring
        have htri := (abs_sub _ _).trans (add_le_add h1 h2)
        have ha := le_mul_of_one_le_right (show 0 ≤ 4 * B ^ 2 by positivity) hw1
        have hb := mul_le_mul_of_nonneg_right hw2 (show 0 ≤ 4 * B ^ 2 by positivity)
        linarith
      exact (mul_le_mul_of_nonneg_left hpkt (abs_nonneg _)).trans_eq (by ring)
    unfold evalTorusQuadComp
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun O _ => ?_
    have hpt : (fun rs : LatticeSite × LatticeSite => c_comp.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2) =
        fun rs => c.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2 +
          α * (c_kin.coeff rs * torusSquareAvgQuadPacket n v O rs.1 rs.2) := by
      ext rs; dsimp only [c_comp, weightedL1Add, weightedL1Smul]; ring
    rw [hpt, (hs c O).tsum_add ((hs c_kin O).mul_left α), tsum_mul_left]
  obtain ⟨cQ, hcQ, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hQ_det : 0 < Q.det := (gaussZ_exact_formula Q hQ_herm cQ hcQ hQ_lo).1
  have hQ_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det.ne')
  have hm2 := (centeredGaussProb_wick_moments Q Q⁻¹ hQ_herm cQ hcQ hQ_lo hQ_inv).2.1
  have hprod_int : ∀ y₁ y₂ : TorusSite n,
      Integrable (fun z : Fin D → ℝ => f z y₁ * f z y₂) (centeredGaussProb Q) := fun y₁ y₂ => by
    dsimp only [f]; unfold extendPinnedScalar; split_ifs <;> simp [(hm2 _ _).1]
  have hint_dir : Integrable (fun z : Fin D → ℝ => torusDirichletEnergy n (f z)) (centeredGaussProb Q) := by
    unfold torusDirichletEnergy
    refine integrable_finsetSum Finset.univ fun O _ => ?_
    have hsq_int : ∀ x₁ x₂ : TorusSite n,
        Integrable (fun z : Fin D → ℝ => (f z x₁ - f z x₂) ^ 2) (centeredGaussProb Q) := fun x₁ x₂ => by
      have hexp : (fun z : Fin D → ℝ => (f z x₁ - f z x₂) ^ 2) =
          fun z => (f z x₁ * f z x₁ - (2 : ℝ) * (f z x₁ * f z x₂)) + f z x₂ * f z x₂ := by funext z; ring
      rw [hexp]
      exact integrable_add_fun_plt (integrable_sub_fun_plt (hprod_int x₁ x₁) ((hprod_int x₁ x₂).const_mul 2))
        (hprod_int x₂ x₂)
    exact integrable_add_fun_plt (hsq_int (O + stepX n) O) (hsq_int (O + stepY n) O)
  have hint_K : Integrable (fun z : Fin D → ℝ =>
      ∑ x : TorusSite n, ∑ y : TorusSite n, f z x * torusK fam h n x y * f z y) (centeredGaussProb Q) :=
    integrable_finsetSum Finset.univ fun x _ => integrable_finsetSum Finset.univ fun y _ => by
      have heq : (fun z : Fin D → ℝ => f z x * torusK fam h n x y * f z y) =
          fun z => torusK fam h n x y * (f z x * f z y) := by funext z; ring
      rw [heq]; exact (hprod_int x y).const_mul _
  have hint_ckin : Integrable (fun z : Fin D → ℝ => evalTorusQuadComp n c_kin (f z)) (centeredGaussProb Q) := by
    have heq : (fun z : Fin D → ℝ => evalTorusQuadComp n c_kin (f z)) =
        fun z => (1 / 2 : ℝ) * (torusDirichletEnergy n (f z) -
          ∑ x : TorusSite n, ∑ y : TorusSite n, f z x * torusK fam h n x y * f z y) := by
      funext z; rw [evalTorusQuadComp_c_kin_eq hL fam h n c_kin hc_kin_lim (f z)]; ring
    rw [heq]; exact (integrable_sub_fun_plt hint_dir hint_K).const_mul _
  have hint_c : Integrable (fun z : Fin D → ℝ => evalTorusQuadComp n c (f z)) (centeredGaussProb Q) := by
    have hpoly : ∀ z : Fin D → ℝ,
        evalTorusQuadComp n c (f z) =
        ∑ O : TorusSite n,
          (((1 / 8 : ℝ) * ∑ g : Fin 8, ∑ x₁ : TorusSite n, ∑ x₂ : TorusSite n,
            (∑' rs : LatticeSite × LatticeSite,
              if projTorus n (squareSym g rs.1) = x₁ ∧ projTorus n (squareSym g rs.2) = x₂ then c.coeff rs else 0) *
            ((f z (O + x₁) - f z O) * (f z (O + x₂) - f z O))) -
          fullQuadRawAffineCoeff c *
            ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (f z (O + projTorus n e) - f z O) ^ 2)) := by
      intro z
      let v := f z
      let B : ℝ := ∑ o : TorusSite n, |v o|
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hv_le : ∀ o : TorusSite n, |v o| ≤ B := fun o =>
        Finset.single_le_sum (f := fun x : TorusSite n => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
      have hdiff_le : ∀ o x : TorusSite n, |v x - v o| ≤ 2 * B := fun o x =>
        (abs_sub _ _).trans (by linarith [hv_le x, hv_le o])
      have hc_abs := fullQuad_abs_summable_plt hσ c
      unfold evalTorusQuadComp
      refine Finset.sum_congr rfl fun O _ => ?_
      have hs_g : ∀ g : Fin 8, Summable (fun rs : LatticeSite × LatticeSite =>
          c.coeff rs * ((v (O + projTorus n (squareSym g rs.1)) - v O) *
            (v (O + projTorus n (squareSym g rs.2)) - v O))) := fun g =>
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rs => by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul (hdiff_le O _) (hdiff_le O _) (abs_nonneg _) (by positivity))
            (abs_nonneg _)).trans_eq (by ring)) (hc_abs.mul_left (4 * B ^ 2)))
      have hs_dir : Summable (fun rs : LatticeSite × LatticeSite =>
          c.coeff rs * (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
            ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))) := by
        have heq : (fun rs : LatticeSite × LatticeSite =>
            c.coeff rs * (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))) =
            fun rs => (c.coeff rs * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2) := by ext rs; ring
        rw [heq]; exact (Summable.of_abs (fullQuadRawAffineCoeff_abs_summable c)).mul_right _
      unfold torusSquareAvgQuadPacket
      have hsplit : (fun rs : LatticeSite × LatticeSite =>
          c.coeff rs * ((1 / 8 : ℝ) * (∑ g : Fin 8,
              (v (O + projTorus n (squareSym g rs.1)) - v O) *
              (v (O + projTorus n (squareSym g rs.2)) - v O)) -
            ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))) =
          fun rs => (1 / 8 : ℝ) * (∑ g : Fin 8, c.coeff rs *
              ((v (O + projTorus n (squareSym g rs.1)) - v O) *
               (v (O + projTorus n (squareSym g rs.2)) - v O))) -
            c.coeff rs * (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2)) := by
        ext rs; rw [mul_sub, ← mul_assoc, mul_comm (c.coeff rs) (1 / 8 : ℝ), mul_assoc, Finset.mul_sum]
      rw [hsplit, ((summable_sum fun g (_ : g ∈ Finset.univ) => hs_g g).mul_left _).tsum_sub hs_dir,
        tsum_mul_left, Summable.tsum_finsetSum fun g _ => hs_g g]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun g _ => ?_
        have hs_if : ∀ x₁ x₂ : TorusSite n, Summable (fun rs : LatticeSite × LatticeSite =>
            if projTorus n (squareSym g rs.1) = x₁ ∧ projTorus n (squareSym g rs.2) = x₂ then c.coeff rs else 0) :=
          fun x₁ x₂ => Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun rs => by split_ifs <;> simp) hc_abs)
        have hrew : ∀ rs : LatticeSite × LatticeSite,
            c.coeff rs * ((v (O + projTorus n (squareSym g rs.1)) - v O) *
              (v (O + projTorus n (squareSym g rs.2)) - v O)) =
            ∑ x₁ : TorusSite n, ∑ x₂ : TorusSite n,
              (if projTorus n (squareSym g rs.1) = x₁ ∧ projTorus n (squareSym g rs.2) = x₂ then c.coeff rs else 0) *
              ((v (O + x₁) - v O) * (v (O + x₂) - v O)) := by
          intro rs
          rw [Finset.sum_eq_single (projTorus n (squareSym g rs.1)),
            Finset.sum_eq_single (projTorus n (squareSym g rs.2))]
          · simp
          · intro x₂ _ hx₂; simp [Ne.symm hx₂]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro x₁ _ hx₁; exact Finset.sum_eq_zero fun x₂ _ => by simp [Ne.symm hx₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hrew]
        rw [Summable.tsum_finsetSum fun x₁ _ =>
          summable_sum fun x₂ (_ : x₂ ∈ Finset.univ) => (hs_if x₁ x₂).mul_right _]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Summable.tsum_finsetSum fun x₂ _ => (hs_if x₁ x₂).mul_right _]
        refine Finset.sum_congr rfl fun x₂ _ => tsum_mul_right
      · have hfac : (fun rs : LatticeSite × LatticeSite => c.coeff rs *
            (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2))) =
            fun rs => (c.coeff rs * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)) *
              ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (O + projTorus n e) - v O) ^ 2) := by ext rs; ring
        rw [hfac, tsum_mul_right]; rfl
    simp_rw [hpoly]
    refine integrable_finsetSum Finset.univ fun O _ => integrable_sub_fun_plt ?_ ?_
    · refine (integrable_finsetSum Finset.univ fun g _ =>
        integrable_finsetSum Finset.univ fun x₁ _ =>
          integrable_finsetSum Finset.univ fun x₂ _ => (?_ : Integrable _ _).const_mul _).const_mul _
      have hexp : (fun z : Fin D → ℝ => (f z (O + x₁) - f z O) * (f z (O + x₂) - f z O)) =
          fun z => (f z (O + x₁) * f z (O + x₂) - f z (O + x₁) * f z O) -
            (f z O * f z (O + x₂) - f z O * f z O) := by funext z; ring
      rw [hexp]
      exact integrable_sub_fun_plt (integrable_sub_fun_plt (hprod_int _ _) (hprod_int _ _))
        (integrable_sub_fun_plt (hprod_int _ _) (hprod_int _ _))
    · refine ((integrable_finsetSum unitSteps2D fun e _ => ?_).const_mul _).const_mul _
      have hexp : (fun z : Fin D → ℝ => (f z (O + projTorus n e) - f z O) ^ 2) =
          fun z => (f z (O + projTorus n e) * f z (O + projTorus n e) -
            (2 : ℝ) * (f z (O + projTorus n e) * f z O)) + f z O * f z O := by funext z; ring
      rw [hexp]
      exact integrable_add_fun_plt (integrable_sub_fun_plt (hprod_int _ _) ((hprod_int _ _).const_mul 2))
        (hprod_int _ _)
  simp_rw [hlin]
  rw [integral_add_fun_plt hint_c (hint_ckin.const_mul α), integral_const_mul]
  have h1 := evalTorusQuadComp_eq_raw_expect M hL spec hbwt m s eIdx r a hσ c
  have h2 : ∫ z, evalTorusQuadComp n c_kin (f z) ∂(centeredGaussProb Q) =
      ((∫ z, torusDirichletEnergy n (f z) ∂(centeredGaussProb Q)) -
       ∫ z, (∑ x : TorusSite n, ∑ y : TorusSite n, f z x * torusK fam h n x y * f z y)
         ∂(centeredGaussProb Q)) / 2 := by
    have hpt : ∀ z : Fin D → ℝ,
        evalTorusQuadComp n c_kin (f z) =
        (1 / 2 : ℝ) * (torusDirichletEnergy n (f z) -
          ∑ x : TorusSite n, ∑ y : TorusSite n, f z x * torusK fam h n x y * f z y) := fun z => by
      rw [evalTorusQuadComp_c_kin_eq hL fam h n c_kin hc_kin_lim (f z)]; ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_sub_fun_plt hint_dir hint_K]; ring
  dsimp only [Q, n, f, α] at h1 ⊢
  rw [h1, h2]; ring

private lemma projTorus_add_plt (n : ℕ) (a b : LatticeSite) :
    projTorus n (latAdd a b) = projTorus n a + projTorus n b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  unfold projTorus latAdd; ext <;> simp

/-- Helper: finite-torus application `(torusP fam h m) v` equals infinite-lattice `fam.P h`
applied to the periodic lift `fun y => v (projTorus m y)`. -/
private lemma torusP_apply_eq_tsum_lift {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (v : TorusSite m → ℝ) (x : LatticeSite) :
    (∑ Y : TorusSite m, torusP fam h m (projTorus (m * L) x) Y * v Y) =
      ∑' y : LatticeSite, fam.P h x y * v (projTorus m y) := by
  let B : ℝ := ∑ Y : TorusSite m, |v Y|
  have hv_le : ∀ Y : TorusSite m, |v Y| ≤ B := fun Y =>
    Finset.single_le_sum (f := fun Y' : TorusSite m => |v Y'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ Y)
  have hP_abs : Summable (fun y : LatticeSite => |fam.P h x y|) := by
    have hts := fam_P_exp_tsum_plt fam h x
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1
  have hs_all : Summable (fun y : LatticeSite => fam.P h x y * v (projTorus m y)) :=
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le _) (abs_nonneg _)) (hP_abs.mul_right B))
  have hcomp : Summable (fun c : TorusSite m × LatticeSite =>
      fam.P h x (torusLatticeEquiv m c) * v (projTorus m (torusLatticeEquiv m c))) :=
    (torusLatticeEquiv m).summable_iff.mpr hs_all
  rw [← (torusLatticeEquiv m).tsum_eq (fun y => fam.P h x y * v (projTorus m y)),
    hcomp.tsum_prod' (fun Y => hcomp.prod_factor Y), tsum_fintype (β := TorusSite m)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hproj : ∀ k : LatticeSite, projTorus m (torusLatticeEquiv m (Y, k)) = Y := fun k => by
    rcases Y with ⟨Y1, Y2⟩; unfold torusLatticeEquiv projTorus liftSite latAdd latScale
    ext <;> dsimp only <;> simp
  simp_rw [hproj, tsum_mul_right]
  have hY : projTorus m (liftSite Y) = Y := by
    rcases Y with ⟨Y1, Y2⟩; unfold projTorus liftSite; ext <;> simp
  have hP := torusP_projTorus_eq_tsum hL fam h m x (liftSite Y)
  rw [hY] at hP
  rw [hP]; rfl

/-- Helper: fine difference `(P v)(o + r) - (P v)(o)` expands with ZERO winding error in terms of
`substKerDiff (fam.P h) o r (O + u)` and coarse differences `v(O + u) - v(O)`! -/
private lemma torusP_diff_eq_tsum_substKerDiff {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (v : TorusSite m → ℝ) (O o r : LatticeSite) :
    (∑ Y : TorusSite m, torusP fam h m (projTorus (m * L) (latAdd o r)) Y * v Y) -
    (∑ Y : TorusSite m, torusP fam h m (projTorus (m * L) o) Y * v Y) =
      ∑' u : LatticeSite, substKerDiff (fam.P h) o r (latAdd O u) *
        (v (projTorus m O + projTorus m u) - v (projTorus m O)) := by
  rw [torusP_apply_eq_tsum_lift hL fam h m v (latAdd o r),
    torusP_apply_eq_tsum_lift hL fam h m v o]
  let B : ℝ := ∑ Y : TorusSite m, |v Y|
  have hv_le : ∀ Y : TorusSite m, |v Y| ≤ B := fun Y =>
    Finset.single_le_sum (f := fun Y' : TorusSite m => |v Y'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ Y)
  have hP_abs : ∀ x : LatticeSite, Summable (fun y : LatticeSite => |fam.P h x y|) := fun x =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity))))
      (fam_P_exp_tsum_plt fam h x).1
  have hs1 : Summable (fun y : LatticeSite => fam.P h (latAdd o r) y * v (projTorus m y)) :=
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le _) (abs_nonneg _)) ((hP_abs _).mul_right B))
  have hs2 : Summable (fun y : LatticeSite => fam.P h o y * v (projTorus m y)) :=
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le _) (abs_nonneg _)) ((hP_abs _).mul_right B))
  have hconst : (∑' y : LatticeSite, (fam.P h (latAdd o r) y - fam.P h o y) * v (projTorus m O)) = 0 := by
    rw [tsum_mul_right, (Summable.of_abs (hP_abs _)).tsum_sub (Summable.of_abs (hP_abs _)),
      fam.P_constant_one h (latAdd o r), fam.P_constant_one h o, sub_self, zero_mul]
  rw [← hs1.tsum_sub hs2]
  have hdiff_s : Summable (fun y : LatticeSite => (fam.P h (latAdd o r) y - fam.P h o y) * v (projTorus m y)) :=
    (hs1.sub hs2).congr fun y => by ring
  have hconst_s : Summable (fun y : LatticeSite => (fam.P h (latAdd o r) y - fam.P h o y) * v (projTorus m O)) :=
    ((Summable.of_abs (hP_abs _)).sub (Summable.of_abs (hP_abs _))).mul_right _
  have hsub0 : (∑' y : LatticeSite, (fam.P h (latAdd o r) y * v (projTorus m y) - fam.P h o y * v (projTorus m y))) =
      ∑' y : LatticeSite, (fam.P h (latAdd o r) y - fam.P h o y) * (v (projTorus m y) - v (projTorus m O)) := by
    rw [← sub_zero (∑' y, _), ← hconst]
    have hrew : (∑' y, (fam.P h (latAdd o r) y * v (projTorus m y) - fam.P h o y * v (projTorus m y))) =
        ∑' y, (fam.P h (latAdd o r) y - fam.P h o y) * v (projTorus m y) := by congr 1; ext y; ring
    rw [hrew, ← hdiff_s.tsum_sub hconst_s]
    congr 1; ext y; ring
  rw [hsub0]
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun u => latAdd O u
      invFun := fun y => (y.1 - O.1, y.2 - O.2)
      left_inv := fun ⟨a, b⟩ => by simp [latAdd]
      right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
  rw [← eShift.tsum_eq]
  congr 1; ext u
  change (fam.P h (latAdd o r) (latAdd O u) - fam.P h o (latAdd O u)) *
      (v (projTorus m (latAdd O u)) - v (projTorus m O)) = _
  rw [projTorus_add_plt]; rfl

private lemma tsum_prod_mul_eq_plt {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable (fun a => |f a|)) (hg : Summable (fun b => |g b|)) :
    Summable (fun p : α × β => f p.1 * g p.2) ∧
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) := by
  have habs : Summable (fun p : α × β => |f p.1 * g p.2|) :=
    (hf.mul_of_nonneg hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr
      fun p => (abs_mul _ _).symm
  have hs : Summable (fun p : α × β => f p.1 * g p.2) := Summable.of_abs habs
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' (fun a => (Summable.of_abs hg).mul_left (f a))]
  simp_rw [tsum_mul_left]
  exact tsum_mul_right

/-- Helper: absolute double summability bound for `quadSubstKernel (fam.P h) (0, 0) o rs uu`. -/
private lemma quadSubstKernel_abs_tsum_le_plt {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (o : LatticeSite) (rs : LatticeSite × LatticeSite) :
    Summable (fun uu : LatticeSite × LatticeSite => |quadSubstKernel (fam.P h) (0, 0) o rs uu|) ∧
    ∑' uu : LatticeSite × LatticeSite, |quadSubstKernel (fam.P h) (0, 0) o rs uu| ≤
      (4 * fam.C0 ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹)) * quadPacketWeight (fam.m_op / 2) rs := by
  have hσ : 0 ≤ fam.m_op / 2 := (half_pos fam.hm_op).le
  have hP_abs : ∀ x : LatticeSite, Summable (fun y : LatticeSite => |fam.P h x y|) ∧
      ∑' y : LatticeSite, |fam.P h x y| ≤ fam.C0 := fun x => by
    have hts := fam_P_exp_tsum_plt fam h x
    have ha : Summable (fun y : LatticeSite => |fam.P h x y|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
        le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1
    exact ⟨ha, (ha.tsum_le_tsum (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1).trans hts.2⟩
  have hsd_abs : ∀ r : LatticeSite,
      Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r u|) ∧
      ∑' u : LatticeSite, |substKerDiff (fam.P h) o r u| ≤ 2 * fam.C0 := fun r => by
    have h1 := hP_abs (o.1 + r.1, o.2 + r.2); have h2 := hP_abs o
    have hs : Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r u|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => abs_sub _ _) (h1.1.add h2.1)
    refine ⟨hs, (hs.tsum_le_tsum (fun u => abs_sub _ _) (h1.1.add h2.1)).trans ?_⟩
    rw [h1.1.tsum_add h2.1]; linarith [h1.2, h2.2]
  have hpair_abs : ∀ r₁ r₂ : LatticeSite,
      Summable (fun uu : LatticeSite × LatticeSite =>
        |substKerDiff (fam.P h) o r₁ uu.1 * substKerDiff (fam.P h) o r₂ uu.2|) ∧
      ∑' uu : LatticeSite × LatticeSite,
        |substKerDiff (fam.P h) o r₁ uu.1 * substKerDiff (fam.P h) o r₂ uu.2| ≤ 4 * fam.C0 ^ 2 := fun r₁ r₂ => by
    have h1 := hsd_abs r₁; have h2 := hsd_abs r₂
    obtain ⟨hp, hpeq⟩ := tsum_prod_mul_eq_plt
      (h1.1.congr fun u => (abs_abs _).symm) (h2.1.congr fun u => (abs_abs _).symm)
    refine ⟨hp.congr fun uu => (abs_mul _ _).symm, ?_⟩
    simp_rw [abs_mul]; rw [hpeq]
    exact (mul_le_mul h1.2 h2.2 (tsum_nonneg fun _ => abs_nonneg _) (by linarith [fam.hC0])).trans_eq (by ring)
  have hbd_pt : ∀ uu : LatticeSite × LatticeSite,
      |quadSubstKernel (fam.P h) (0, 0) o rs uu| ≤
      (1 / 8 : ℝ) * (∑ g : Fin 8, |substKerDiff (fam.P h) o (squareSym g rs.1) uu.1 *
          substKerDiff (fam.P h) o (squareSym g rs.2) uu.2|) +
      (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (1 / 4 : ℝ) *
        ∑ e ∈ unitSteps2D, |substKerDiff (fam.P h) o e uu.1 * substKerDiff (fam.P h) o e uu.2| := by
    intro uu; unfold quadSubstKernel; simp only [zero_add]
    have htri := abs_sub
      ((1 / 8 : ℝ) * ∑ g : Fin 8, substKerDiff (fam.P h) o (squareSym g rs.1) uu.1 *
        substKerDiff (fam.P h) o (squareSym g rs.2) uu.2)
      (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * (1 / 4 : ℝ) *
        ∑ e ∈ unitSteps2D, substKerDiff (fam.P h) o e uu.1 * substKerDiff (fam.P h) o e uu.2)
    have h1 : |(1 / 8 : ℝ) * ∑ g : Fin 8, substKerDiff (fam.P h) o (squareSym g rs.1) uu.1 *
        substKerDiff (fam.P h) o (squareSym g rs.2) uu.2| ≤
        (1 / 8 : ℝ) * ∑ g : Fin 8, |substKerDiff (fam.P h) o (squareSym g rs.1) uu.1 *
        substKerDiff (fam.P h) o (squareSym g rs.2) uu.2| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have h2 : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * (1 / 4 : ℝ) *
        ∑ e ∈ unitSteps2D, substKerDiff (fam.P h) o e uu.1 * substKerDiff (fam.P h) o e uu.2| ≤
        (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (1 / 4 : ℝ) *
        ∑ e ∈ unitSteps2D, |substKerDiff (fam.P h) o e uu.1 * substKerDiff (fam.P h) o e uu.2| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hint : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| = (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) := by simp
      rw [hint]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    linarith
  have hdom_s : Summable (fun uu : LatticeSite × LatticeSite =>
      (1 / 8 : ℝ) * (∑ g : Fin 8, |substKerDiff (fam.P h) o (squareSym g rs.1) uu.1 *
          substKerDiff (fam.P h) o (squareSym g rs.2) uu.2|) +
      (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (1 / 4 : ℝ) *
        ∑ e ∈ unitSteps2D, |substKerDiff (fam.P h) o e uu.1 * substKerDiff (fam.P h) o e uu.2|) :=
    ((summable_sum fun g (_ : g ∈ Finset.univ) => (hpair_abs _ _).1).mul_left _).add
      ((summable_sum fun e (_ : e ∈ unitSteps2D) => (hpair_abs e e).1).mul_left _)
  have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd_pt hdom_s
  refine ⟨hs, (hs.tsum_le_tsum hbd_pt hdom_s).trans ?_⟩
  rw [((summable_sum fun g (_ : g ∈ Finset.univ) => (hpair_abs _ _).1).mul_left _).tsum_add
    ((summable_sum fun e (_ : e ∈ unitSteps2D) => (hpair_abs e e).1).mul_left _),
    tsum_mul_left, tsum_mul_left,
    Summable.tsum_finsetSum (fun g _ => (hpair_abs _ _).1),
    Summable.tsum_finsetSum (fun e _ => (hpair_abs e e).1)]
  have ht1 : (1 / 8 : ℝ) * ∑ g : Fin 8, ∑' uu : LatticeSite × LatticeSite,
        |substKerDiff (fam.P h) o (squareSym g rs.1) uu.1 *
          substKerDiff (fam.P h) o (squareSym g rs.2) uu.2| ≤ 4 * fam.C0 ^ 2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => (hpair_abs _ _).2) (by positivity)).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ])
  have ht2 : (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (1 / 4 : ℝ) *
      ∑ e ∈ unitSteps2D, ∑' uu : LatticeSite × LatticeSite,
        |substKerDiff (fam.P h) o e uu.1 * substKerDiff (fam.P h) o e uu.2| ≤
      (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (4 * fam.C0 ^ 2) := by
    have hcard4 : unitSteps2D.card = 4 := by decide
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => (hpair_abs e e).2) (by positivity)).trans_eq
      (by rw [Finset.sum_const, hcard4, nsmul_eq_mul]; ring)
  have hp3 : 0 < pathWeight (fam.m_op / 2) 3 := by unfold pathWeight; positivity
  have hw1 : 1 ≤ quadPacketWeight (fam.m_op / 2) rs := by
    unfold quadPacketWeight pathWeight
    have hu : 0 ≤ 1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
      have h0 : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
        exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2))
          (abs_nonneg rs.2.1)) (abs_nonneg rs.2.2)
      linarith
    have he := Real.one_le_exp (mul_nonneg hσ hu)
    have hsq : 1 ≤ (1 + (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ))) ^ 2 := by nlinarith
    have h3 : 0 ≤ (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * (Real.exp (fam.m_op / 2 * 3) * (1 + 3) ^ 2) := by
      positivity
    nlinarith
  have hw2 : (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) ≤
      (pathWeight (fam.m_op / 2) 3)⁻¹ * quadPacketWeight (fam.m_op / 2) rs := by
    rw [inv_mul_eq_div, le_div_iff₀ hp3]; unfold quadPacketWeight
    linarith [show 0 ≤ pathWeight (fam.m_op / 2) (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) by
      unfold pathWeight; positivity]
  have ha := le_mul_of_one_le_right (show 0 ≤ 4 * fam.C0 ^ 2 by positivity) hw1
  have hb := mul_le_mul_of_nonneg_right hw2 (show 0 ≤ 4 * fam.C0 ^ 2 by positivity)
  linarith

/-- **Exact Zero-Winding Torus Substitution Identity for `evalTorusQuadComp` (`n = 2`):**
for EVERY `c : FullQuadCoeffSpace (fam.m_op / 2)` and EVERY coarse scalar field `v : TorusSite m → ℝ`:
substituting `P_torus v` into `evalTorusQuadComp (m * L) c` equals
`evalTorusQuadRaw m (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => c)) v` IDENTICALLY with ZERO winding error! -/
public theorem evalTorusQuadComp_subst_eq {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (c : FullQuadCoeffSpace (fam.m_op / 2))
    (hcoeff_eq : ∀ uu : LatticeSite × LatticeSite,
      (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => c)).coeff uu =
        fullQuadSubstCoeff L (fam.P h) (0, 0) (fun _ => c) uu)
    (v : TorusSite m → ℝ) :
    let Pv : TorusSite (m * L) → ℝ := fun x => ∑ Y : TorusSite m, torusP fam h m x Y * v Y
    evalTorusQuadComp (m * L) c Pv =
      evalTorusQuadRaw m (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => c)) v := by
  intro Pv
  have hσ : 0 ≤ fam.m_op / 2 := (half_pos fam.hm_op).le
  unfold evalTorusQuadComp evalTorusQuadRaw
  rw [← (torusBlockProdEquiv_plt m L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun O _ => ?_
  let eBlk : (Fin L × Fin L) ≃ blockAnchorSites L (0, 0) :=
    { toFun := fun p => ⟨((p.1.val : ℤ), (p.2.val : ℤ)), by
        simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add, mul_one]
        exact ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.isLt⟩,
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.isLt⟩⟩⟩
      invFun := fun o =>
        have ho := mem_blockAnchorSites o.2
        (⟨o.1.1.toNat, by omega⟩, ⟨o.1.2.toNat, by omega⟩)
      left_inv := fun ⟨p1, p2⟩ => by ext <;> simp
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ => by
        have ho := mem_blockAnchorSites hxy
        ext <;> dsimp only <;> omega }
  have hblk_proj : ∀ p : Fin L × Fin L,
      torusBlockProdEquiv_plt m L (O, p) =
        projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) (eBlk p).1) := fun p => by
    ext <;> dsimp only [torusBlockProdEquiv_plt, Equiv.coe_fn_mk, projTorus, latAdd, latScale, liftSite, eBlk] <;>
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] <;> ring
  have hsum_blk : (∑ p : Fin L × Fin L, ∑' rs : LatticeSite × LatticeSite,
        c.coeff rs * torusSquareAvgQuadPacket (m * L) Pv (torusBlockProdEquiv_plt m L (O, p)) rs.1 rs.2) =
      ∑ o ∈ blockAnchorSites L (0, 0), ∑' rs : LatticeSite × LatticeSite,
        c.coeff rs * torusSquareAvgQuadPacket (m * L) Pv
          (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) rs.1 rs.2 := by
    rw [← Finset.sum_coe_sort (blockAnchorSites L (0, 0)), ← eBlk.sum_comp]
    refine Finset.sum_congr rfl fun p _ => by rw [hblk_proj p]
  rw [hsum_blk]
  let B : ℝ := ∑ Y : TorusSite m, |v Y|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv_le : ∀ Y : TorusSite m, |v Y| ≤ B := fun Y =>
    Finset.single_le_sum (f := fun Y' : TorusSite m => |v Y'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ Y)
  have hdiff_v : ∀ Y : TorusSite m, |v (O + Y) - v O| ≤ 2 * B := fun Y =>
    (abs_sub _ _).trans (by linarith [hv_le (O + Y), hv_le O])
  have hP_abs : ∀ x : LatticeSite, Summable (fun y : LatticeSite => |fam.P h x y|) ∧
      ∑' y : LatticeSite, |fam.P h x y| ≤ fam.C0 := fun x => by
    have hts := fam_P_exp_tsum_plt fam h x
    have ha : Summable (fun y : LatticeSite => |fam.P h x y|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
        le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1
    exact ⟨ha, (ha.tsum_le_tsum (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1).trans hts.2⟩
  have hsubst_shift : ∀ (o r u : LatticeSite),
      substKerDiff (fam.P h) (latAdd (latScale (L : ℤ) (liftSite O)) o) r (latAdd (liftSite O) u) =
      substKerDiff (fam.P h) o r u := fun o r u => by
    unfold substKerDiff
    have h1 : ((latAdd (latScale (L : ℤ) (liftSite O)) o).1 + r.1,
        (latAdd (latScale (L : ℤ) (liftSite O)) o).2 + r.2) =
        latAdd (o.1 + r.1, o.2 + r.2) (latScale (L : ℤ) (liftSite O)) := by ext <;> simp [latAdd] <;> ring
    have h2 : latAdd (latScale (L : ℤ) (liftSite O)) o =
        latAdd o (latScale (L : ℤ) (liftSite O)) := by ext <;> simp [latAdd] <;> ring
    have h3 : latAdd (liftSite O) u = latAdd u (liftSite O) := by ext <;> simp [latAdd] <;> ring
    have hti1 := (fam_trans_inv hL fam h).2.2 (liftSite O) (o.1 + r.1, o.2 + r.2) u
    have hti2 := (fam_trans_inv hL fam h).2.2 (liftSite O) o u
    rw [h1, h2, h3, hti1, hti2]
  have hPv_diff : ∀ (o r : LatticeSite),
      Pv (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) r) -
      Pv (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) =
      ∑' u : LatticeSite, substKerDiff (fam.P h) o r u * (v (O + projTorus m u) - v O) := by
    intro o r
    rw [← projTorus_add_plt]
    have h1 := torusP_diff_eq_tsum_substKerDiff hL fam h m v (liftSite O)
      (latAdd (latScale (L : ℤ) (liftSite O)) o) r
    have hO : projTorus m (liftSite O) = O := by
      rcases O with ⟨O1, O2⟩; unfold projTorus liftSite; ext <;> simp
    rw [hO] at h1
    change _ = _
    rw [h1]
    congr 1; ext u; rw [hsubst_shift o r u]
  have hsd_abs : ∀ (o r : LatticeSite),
      Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r u|) ∧
      ∑' u : LatticeSite, |substKerDiff (fam.P h) o r u| ≤ 2 * fam.C0 := fun o r => by
    have h1 := hP_abs (o.1 + r.1, o.2 + r.2)
    have h2 := hP_abs o
    have hs : Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r u|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => abs_sub _ _) (h1.1.add h2.1)
    refine ⟨hs, (hs.tsum_le_tsum (fun u => abs_sub _ _) (h1.1.add h2.1)).trans ?_⟩
    rw [h1.1.tsum_add h2.1]; linarith [h1.2, h2.2]
  have hpair_eq : ∀ (o r s : LatticeSite),
      (Pv (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) r) -
       Pv (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o))) *
      (Pv (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) s) -
       Pv (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o))) =
      ∑' uu : LatticeSite × LatticeSite,
        (substKerDiff (fam.P h) o r uu.1 * substKerDiff (fam.P h) o s uu.2) *
        ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O)) := by
    intro o r s
    rw [hPv_diff o r, hPv_diff o s]
    have hsr : Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r u * (v (O + projTorus m u) - v O)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_v _) (abs_nonneg _))
        ((hsd_abs o r).1.mul_right (2 * B))
    have hss : Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o s u * (v (O + projTorus m u) - v O)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_v _) (abs_nonneg _))
        ((hsd_abs o s).1.mul_right (2 * B))
    obtain ⟨_, hts⟩ := tsum_prod_mul_eq_plt hsr hss
    rw [← hts]; congr 1; ext uu; ring
  have hpkt_eq : ∀ (o : LatticeSite) (rs : LatticeSite × LatticeSite),
      torusSquareAvgQuadPacket (m * L) Pv
        (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) rs.1 rs.2 =
      ∑' uu : LatticeSite × LatticeSite,
        quadSubstKernel (fam.P h) (0, 0) o rs uu *
        ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O)) := by
    intro o rs
    unfold torusSquareAvgQuadPacket quadSubstKernel
    have hstep_sq : ∀ e : LatticeSite,
        (Pv (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) e) -
         Pv (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o))) ^ 2 =
        ∑' uu : LatticeSite × LatticeSite,
          (substKerDiff (fam.P h) o e uu.1 * substKerDiff (fam.P h) o e uu.2) *
          ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O)) := fun e => by
      rw [sq]; exact hpair_eq o e e
    simp_rw [hpair_eq o, hstep_sq]
    have hs_uu : ∀ r₁ r₂ : LatticeSite, Summable (fun uu : LatticeSite × LatticeSite =>
        (substKerDiff (fam.P h) o r₁ uu.1 * substKerDiff (fam.P h) o r₂ uu.2) *
        ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O))) := fun r₁ r₂ =>
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun uu => by
        rw [abs_mul, abs_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hdiff_v _) (hdiff_v _) (abs_nonneg _) (by positivity))
          (by positivity)).trans_eq (by ring))
        (((hsd_abs o r₁).1.mul_of_nonneg (hsd_abs o r₂).1 (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_left (4 * B ^ 2)))
    rw [← Summable.tsum_finsetSum (fun g _ => hs_uu _ _),
      ← Summable.tsum_finsetSum (fun e _ => hs_uu e e),
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    rw [← ((summable_sum fun g (_ : g ∈ Finset.univ) => hs_uu _ _).mul_left _).tsum_sub
      (((summable_sum fun e (_ : e ∈ unitSteps2D) => hs_uu e e).mul_left _).mul_left _)]
    congr 1; ext uu
    simp only [zero_add, Prod.mk.eta]
    set d : ℝ := (v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O)
    rw [sub_mul]
    refine congrArg₂ (fun a b : ℝ => a - b) ?_ ?_
    · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    · rw [← mul_assoc,
        mul_assoc (((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) * (1 / 4 : ℝ)), Finset.sum_mul]
  have hp_abs_o : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : (LatticeSite × LatticeSite) × (LatticeSite × LatticeSite) =>
        |c.coeff p.1 * quadSubstKernel (fam.P h) (0, 0) o p.1 p.2|) := by
    intro o _
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun rs => ?_, ?_⟩
    · simp_rw [abs_mul]; exact (quadSubstKernel_abs_tsum_le_plt fam h o rs).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun rs => ?_)
        (c.summable.mul_left (4 * fam.C0 ^ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹)))
      simp_rw [abs_mul, tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left (quadSubstKernel_abs_tsum_le_plt fam h o rs).2 (abs_nonneg _)).trans_eq (by ring)
  have hswap : ∀ o ∈ blockAnchorSites L (0, 0),
      (∑' rs : LatticeSite × LatticeSite, c.coeff rs *
        ∑' uu : LatticeSite × LatticeSite,
          quadSubstKernel (fam.P h) (0, 0) o rs uu *
            ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O))) =
      ∑' uu : LatticeSite × LatticeSite,
        (∑' rs : LatticeSite × LatticeSite, c.coeff rs * quadSubstKernel (fam.P h) (0, 0) o rs uu) *
        ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O)) := by
    intro o ho
    have hprod_abs : Summable (fun p : (LatticeSite × LatticeSite) × (LatticeSite × LatticeSite) =>
        |c.coeff p.1 * (quadSubstKernel (fam.P h) (0, 0) o p.1 p.2 *
          ((v (O + projTorus m p.2.1) - v O) * (v (O + projTorus m p.2.2) - v O)))|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => by
        rw [abs_mul, abs_mul, ← mul_assoc, ← abs_mul]
        have hm := mul_le_mul (hdiff_v (projTorus m p.2.1)) (hdiff_v (projTorus m p.2.2)) (abs_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_mul]; exact hm.trans_eq (by ring))
        ((hp_abs_o o ho).mul_right (4 * B ^ 2))
    have hprod := Summable.of_abs hprod_abs
    have hL : (∑' rs, c.coeff rs * ∑' uu, quadSubstKernel (fam.P h) (0, 0) o rs uu *
          ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O))) =
        ∑' rs, ∑' uu, c.coeff rs * (quadSubstKernel (fam.P h) (0, 0) o rs uu *
          ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O))) := by
      congr 1; ext rs; exact tsum_mul_left.symm
    rw [hL, (Summable.tsum_comm' hprod (fun rs => hprod.prod_factor rs) (fun uu => hprod.prod_symm.prod_factor uu)).symm]
    congr 1; ext uu
    have hfac : (fun rs : LatticeSite × LatticeSite => c.coeff rs * (quadSubstKernel (fam.P h) (0, 0) o rs uu *
          ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O)))) =
        fun rs => (c.coeff rs * quadSubstKernel (fam.P h) (0, 0) o rs uu) *
          ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O)) := by ext rs; ring
    rw [hfac, tsum_mul_right]
  have hsum_o : (∑ o ∈ blockAnchorSites L (0, 0), ∑' rs, c.coeff rs *
        torusSquareAvgQuadPacket (m * L) Pv
          (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) rs.1 rs.2) =
      ∑ o ∈ blockAnchorSites L (0, 0), ∑' uu : LatticeSite × LatticeSite,
        (∑' rs : LatticeSite × LatticeSite, c.coeff rs * quadSubstKernel (fam.P h) (0, 0) o rs uu) *
        ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O)) := by
    refine Finset.sum_congr rfl fun o ho => ?_
    simp_rw [hpkt_eq o]
    exact hswap o ho
  rw [hsum_o]
  have hs_o_uu : ∀ o ∈ blockAnchorSites L (0, 0), Summable (fun uu : LatticeSite × LatticeSite =>
      (∑' rs : LatticeSite × LatticeSite, c.coeff rs * quadSubstKernel (fam.P h) (0, 0) o rs uu) *
      ((v (O + projTorus m uu.1) - v O) * (v (O + projTorus m uu.2) - v O))) := by
    intro o ho
    have hmarg : Summable (fun uu : LatticeSite × LatticeSite =>
        ∑' rs : LatticeSite × LatticeSite, |c.coeff rs * quadSubstKernel (fam.P h) (0, 0) o rs uu|) :=
      ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp (hp_abs_o o ho).prod_symm).2
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun uu => ?_) (hmarg.mul_right (4 * B ^ 2)))
    rw [abs_mul, abs_mul]
    have h1 : |∑' rs, c.coeff rs * quadSubstKernel (fam.P h) (0, 0) o rs uu| ≤
        ∑' rs, |c.coeff rs * quadSubstKernel (fam.P h) (0, 0) o rs uu| := by
      have hn : Summable (fun rs => ‖c.coeff rs * quadSubstKernel (fam.P h) (0, 0) o rs uu‖) :=
        ((hp_abs_o o ho).prod_symm.prod_factor uu).congr fun rs => (Real.norm_eq_abs _).symm
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    have h2 : |v (O + projTorus m uu.1) - v O| * |v (O + projTorus m uu.2) - v O| ≤ 4 * B ^ 2 := by
      have := mul_le_mul (hdiff_v (projTorus m uu.1)) (hdiff_v (projTorus m uu.2)) (abs_nonneg _) (by positivity)
      linarith
    exact mul_le_mul h1 h2 (by positivity) (tsum_nonneg fun _ => abs_nonneg _)
  rw [← Summable.tsum_finsetSum hs_o_uu]
  congr 1; ext uu
  rw [← Finset.sum_mul, hcoeff_eq uu]; rfl

/-- **Exact Zero-Winding Torus Substitution Identity for `evalTorusQuart` (`n = 4`):**
for EVERY `c4 : (Fin 4 → Fin d) → FullPathCoeffSpace 4 (fam.m_op / 2)` and EVERY coarse
multi-component field `f : TorusSite m → Fin d → ℝ`:
substituting `P_torus f` into `evalTorusQuart (m * L) c4` equals
`evalTorusQuart m (fun a => fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c4 a)) f`
IDENTICALLY with ZERO winding error! -/
public theorem evalTorusQuart_subst_eq {L d : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (c4 : (Fin 4 → Fin d) → FullPathCoeffSpace 4 (fam.m_op / 2))
    (hcoeff_eq : ∀ (a : Fin 4 → Fin d) (u : Fin 4 → LatticeSite),
      (fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c4 a)).coeff u =
        fullHigherSubstCoeff L 4 (fam.P h) (0, 0) (fun _ => c4 a) u)
    (f : TorusSite m → Fin d → ℝ) :
    let Pf : TorusSite (m * L) → Fin d → ℝ :=
      fun x a => ∑ Y : TorusSite m, torusP fam h m x Y * f Y a
    evalTorusQuart (m * L) c4 Pf =
      evalTorusQuart m (fun a => fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c4 a)) f := by
  intro Pf
  have hσ : 0 ≤ fam.m_op / 2 := (half_pos fam.hm_op).le
  unfold evalTorusQuart
  rw [← (torusBlockProdEquiv_plt m L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let eBlk : (Fin L × Fin L) ≃ blockAnchorSites L (0, 0) :=
    { toFun := fun p => ⟨((p.1.val : ℤ), (p.2.val : ℤ)), by
        simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add, mul_one]
        exact ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.isLt⟩,
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.isLt⟩⟩⟩
      invFun := fun o =>
        have ho := mem_blockAnchorSites o.2
        (⟨o.1.1.toNat, by omega⟩, ⟨o.1.2.toNat, by omega⟩)
      left_inv := fun ⟨p1, p2⟩ => by ext <;> simp
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ => by
        have ho := mem_blockAnchorSites hxy; ext <;> dsimp only <;> omega }
  have hblk_proj : ∀ p : Fin L × Fin L,
      torusBlockProdEquiv_plt m L (O, p) =
        projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) (eBlk p).1) := fun p => by
    ext <;> dsimp only [torusBlockProdEquiv_plt, Equiv.coe_fn_mk, projTorus, latAdd, latScale, liftSite, eBlk] <;>
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] <;> ring
  have hsum_blk : (∑ p : Fin L × Fin L, ∑' r : Fin 4 → LatticeSite,
        (c4 a).coeff r * ∏ k : Fin 4, (Pf (torusBlockProdEquiv_plt m L (O, p) + projTorus (m * L) (r k)) (a k) -
          Pf (torusBlockProdEquiv_plt m L (O, p)) (a k))) =
      ∑ o ∈ blockAnchorSites L (0, 0), ∑' r : Fin 4 → LatticeSite,
        (c4 a).coeff r * ∏ k : Fin 4,
          (Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) (r k)) (a k) -
           Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) (a k)) := by
    rw [← Finset.sum_coe_sort (blockAnchorSites L (0, 0)), ← eBlk.sum_comp]
    refine Finset.sum_congr rfl fun p _ => by rw [hblk_proj p]
  rw [hsum_blk]
  let B : ℝ := ∑ Y : TorusSite m, ∑ b : Fin d, |f Y b|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf_le : ∀ (Y : TorusSite m) (b : Fin d), |f Y b| ≤ B := fun Y b =>
    (Finset.single_le_sum (f := fun b' : Fin d => |f Y b'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun Y' : TorusSite m => ∑ b' : Fin d, |f Y' b'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ Y))
  have hdiff_f : ∀ (Y : TorusSite m) (b : Fin d), |f (O + Y) b - f O b| ≤ 2 * B := fun Y b =>
    (abs_sub _ _).trans (by linarith [hf_le (O + Y) b, hf_le O b])
  have hP_abs : ∀ x : LatticeSite, Summable (fun y : LatticeSite => |fam.P h x y|) ∧
      ∑' y : LatticeSite, |fam.P h x y| ≤ fam.C0 := fun x => by
    have hts := fam_P_exp_tsum_plt fam h x
    have ha : Summable (fun y : LatticeSite => |fam.P h x y|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
        le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1
    exact ⟨ha, (ha.tsum_le_tsum (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1).trans hts.2⟩
  have hsd_abs : ∀ (o r : LatticeSite),
      Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r u|) ∧
      ∑' u : LatticeSite, |substKerDiff (fam.P h) o r u| ≤ 2 * fam.C0 := fun o r => by
    have h1 := hP_abs (o.1 + r.1, o.2 + r.2); have h2 := hP_abs o
    have hs : Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r u|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => abs_sub _ _) (h1.1.add h2.1)
    refine ⟨hs, (hs.tsum_le_tsum (fun u => abs_sub _ _) (h1.1.add h2.1)).trans ?_⟩
    rw [h1.1.tsum_add h2.1]; linarith [h1.2, h2.2]
  have hsubst_shift : ∀ (o r u : LatticeSite),
      substKerDiff (fam.P h) (latAdd (latScale (L : ℤ) (liftSite O)) o) r (latAdd (liftSite O) u) =
      substKerDiff (fam.P h) o r u := fun o r u => by
    unfold substKerDiff
    have h1 : ((latAdd (latScale (L : ℤ) (liftSite O)) o).1 + r.1,
        (latAdd (latScale (L : ℤ) (liftSite O)) o).2 + r.2) =
        latAdd (o.1 + r.1, o.2 + r.2) (latScale (L : ℤ) (liftSite O)) := by ext <;> simp [latAdd] <;> ring
    have h2 : latAdd (latScale (L : ℤ) (liftSite O)) o =
        latAdd o (latScale (L : ℤ) (liftSite O)) := by ext <;> simp [latAdd] <;> ring
    have h3 : latAdd (liftSite O) u = latAdd u (liftSite O) := by ext <;> simp [latAdd] <;> ring
    have hti1 := (fam_trans_inv hL fam h).2.2 (liftSite O) (o.1 + r.1, o.2 + r.2) u
    have hti2 := (fam_trans_inv hL fam h).2.2 (liftSite O) o u
    rw [h1, h2, h3, hti1, hti2]
  have hPf_diff : ∀ (o r : LatticeSite) (b : Fin d),
      Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) r) b -
      Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) b =
      ∑' u : LatticeSite, substKerDiff (fam.P h) o r u * (f (O + projTorus m u) b - f O b) := by
    intro o r b
    rw [← projTorus_add_plt]
    have h1 := torusP_diff_eq_tsum_substKerDiff hL fam h m (fun Y => f Y b) (liftSite O)
      (latAdd (latScale (L : ℤ) (liftSite O)) o) r
    have hO : projTorus m (liftSite O) = O := by
      rcases O with ⟨O1, O2⟩; unfold projTorus liftSite; ext <;> simp
    rw [hO] at h1
    change _ = _
    rw [h1]; congr 1; ext u; rw [hsubst_shift o r u]
  let eFin4 : (Fin 4 → LatticeSite) ≃ LatticeSite × LatticeSite × LatticeSite × LatticeSite :=
    { toFun := fun u => (u 0, u 1, u 2, u 3)
      invFun := fun t k => match k with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2
      left_inv := fun u => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have h4prod_abs : ∀ (o : LatticeSite) (r : Fin 4 → LatticeSite),
      Summable (fun u : Fin 4 → LatticeSite => |higherSubstKernel 4 (fam.P h) (0, 0) o r u|) ∧
      ∑' u : Fin 4 → LatticeSite, |higherSubstKernel 4 (fam.P h) (0, 0) o r u| ≤ (2 * fam.C0) ^ 4 := by
    intro o r
    have ha0 := hsd_abs o (r 0); have ha1 := hsd_abs o (r 1)
    have ha2 := hsd_abs o (r 2); have ha3 := hsd_abs o (r 3)
    obtain ⟨hs23, heq23⟩ := tsum_prod_mul_eq_plt
      (ha2.1.congr fun u => (abs_abs _).symm) (ha3.1.congr fun u => (abs_abs _).symm)
    obtain ⟨hs123, heq123⟩ := tsum_prod_mul_eq_plt
      (ha1.1.congr fun u => (abs_abs _).symm)
      (hs23.congr fun t => (abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))).symm)
    obtain ⟨hs0123, heq0123⟩ := tsum_prod_mul_eq_plt
      (ha0.1.congr fun u => (abs_abs _).symm)
      (hs123.congr fun t => (abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))).symm)
    have hrew : ∀ u : Fin 4 → LatticeSite,
        |higherSubstKernel 4 (fam.P h) (0, 0) o r u| =
        |substKerDiff (fam.P h) o (r 0) (u 0)| *
          (|substKerDiff (fam.P h) o (r 1) (u 1)| *
            (|substKerDiff (fam.P h) o (r 2) (u 2)| * |substKerDiff (fam.P h) o (r 3) (u 3)|)) := fun u => by
      unfold higherSubstKernel
      rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
      simp only [zero_add]; ring
    have hs : Summable (fun u : Fin 4 → LatticeSite => |higherSubstKernel 4 (fam.P h) (0, 0) o r u|) := by
      rw [← eFin4.symm.summable_iff]
      refine hs0123.congr fun t => ?_
      have := (hrew (eFin4.symm t)).symm
      simpa [eFin4] using this
    refine ⟨hs, ?_⟩
    rw [← eFin4.symm.tsum_eq]
    have hrew2 : (fun t : LatticeSite × LatticeSite × LatticeSite × LatticeSite =>
        |higherSubstKernel 4 (fam.P h) (0, 0) o r (eFin4.symm t)|) =
        fun t => |substKerDiff (fam.P h) o (r 0) t.1| *
          (|substKerDiff (fam.P h) o (r 1) t.2.1| *
            (|substKerDiff (fam.P h) o (r 2) t.2.2.1| * |substKerDiff (fam.P h) o (r 3) t.2.2.2|)) := by
      ext t; simpa [eFin4] using hrew (eFin4.symm t)
    rw [hrew2, heq0123, heq123, heq23]
    have hC0 : 0 ≤ 2 * fam.C0 := by linarith [fam.hC0]
    have hm23 := mul_le_mul ha2.2 ha3.2 (tsum_nonneg fun _ => abs_nonneg _) hC0
    have hm123 := mul_le_mul ha1.2 hm23 (mul_nonneg (tsum_nonneg fun _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)) hC0
    have hm0123 := mul_le_mul ha0.2 hm123 (mul_nonneg (tsum_nonneg fun _ => abs_nonneg _) (mul_nonneg (tsum_nonneg fun _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _))) hC0
    exact hm0123.trans_eq (by ring)
  have h4prod_eq : ∀ (o : LatticeSite) (r : Fin 4 → LatticeSite),
      (∏ k : Fin 4,
        (Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) (r k)) (a k) -
         Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) (a k))) =
      ∑' u : Fin 4 → LatticeSite,
        higherSubstKernel 4 (fam.P h) (0, 0) o r u *
        ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k)) := by
    intro o r
    rw [Fin.prod_univ_four, hPf_diff o (r 0) (a 0), hPf_diff o (r 1) (a 1),
      hPf_diff o (r 2) (a 2), hPf_diff o (r 3) (a 3)]
    let g : Fin 4 → LatticeSite → ℝ := fun k u =>
      substKerDiff (fam.P h) o (r k) u * (f (O + projTorus m u) (a k) - f O (a k))
    have hg_abs : ∀ k : Fin 4, Summable (fun u : LatticeSite => |g k u|) := fun k =>
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
        dsimp only [g]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_f _ _) (abs_nonneg _))
        ((hsd_abs o (r k)).1.mul_right (2 * B))
    obtain ⟨hs23, heq23⟩ := tsum_prod_mul_eq_plt (hg_abs 2) (hg_abs 3)
    have h23_abs : Summable (fun t : LatticeSite × LatticeSite => |g 2 t.1 * g 3 t.2|) :=
      ((hg_abs 2).mul_of_nonneg (hg_abs 3) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr
        fun t => (abs_mul _ _).symm
    obtain ⟨hs123, heq123⟩ := tsum_prod_mul_eq_plt (hg_abs 1) h23_abs
    have h123_abs : Summable (fun t : LatticeSite × LatticeSite × LatticeSite => |g 1 t.1 * (g 2 t.2.1 * g 3 t.2.2)|) :=
      ((hg_abs 1).mul_of_nonneg h23_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr
        fun t => (abs_mul _ _).symm
    obtain ⟨_, heq0123⟩ := tsum_prod_mul_eq_plt (hg_abs 0) h123_abs
    rw [← eFin4.symm.tsum_eq]
    have hrew : (fun t : LatticeSite × LatticeSite × LatticeSite × LatticeSite =>
        higherSubstKernel 4 (fam.P h) (0, 0) o r (eFin4.symm t) *
        ∏ k : Fin 4, (f (O + projTorus m (eFin4.symm t k)) (a k) - f O (a k))) =
        fun t => g 0 t.1 * (g 1 t.2.1 * (g 2 t.2.2.1 * g 3 t.2.2.2)) := by
      ext t; unfold higherSubstKernel; rw [Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [eFin4, Equiv.coe_fn_symm_mk, zero_add, Prod.mk.eta, g]; ring
    rw [hrew, heq0123, heq123, heq23]
    dsimp only [g]; ring
  have hprod_abs : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : (Fin 4 → LatticeSite) × (Fin 4 → LatticeSite) =>
        |(c4 a).coeff p.1 * higherSubstKernel 4 (fam.P h) (0, 0) o p.1 p.2|) := by
    intro o _
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun r => ?_, ?_⟩
    · simp_rw [abs_mul]; exact (h4prod_abs o r).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun r => ?_)
        ((fullPath_abs_summable_plt hσ (c4 a)).mul_right ((2 * fam.C0) ^ 4))
      simp_rw [abs_mul, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (h4prod_abs o r).2 (abs_nonneg _)
  have hprod_f_abs : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : (Fin 4 → LatticeSite) × (Fin 4 → LatticeSite) =>
        |(c4 a).coeff p.1 * (higherSubstKernel 4 (fam.P h) (0, 0) o p.1 p.2 *
          ∏ k : Fin 4, (f (O + projTorus m (p.2 k)) (a k) - f O (a k)))|) := by
    intro o ho
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_)
      ((hprod_abs o ho).mul_right ((2 * B) ^ 4))
    rw [abs_mul, abs_mul, ← mul_assoc, ← abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
    have h0 := hdiff_f (projTorus m (p.2 0)) (a 0)
    have h1 := hdiff_f (projTorus m (p.2 1)) (a 1)
    have h2 := hdiff_f (projTorus m (p.2 2)) (a 2)
    have h3 := hdiff_f (projTorus m (p.2 3)) (a 3)
    have hm01 := mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
    have hm012 := mul_le_mul hm01 h2 (abs_nonneg _) (by positivity)
    exact (mul_le_mul hm012 h3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hswap : ∀ o ∈ blockAnchorSites L (0, 0),
      (∑' r : Fin 4 → LatticeSite, (c4 a).coeff r *
        ∏ k : Fin 4,
          (Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) (r k)) (a k) -
           Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) (a k))) =
      ∑' u : Fin 4 → LatticeSite,
        (∑' r : Fin 4 → LatticeSite, (c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u) *
        ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k)) := by
    intro o ho
    simp_rw [h4prod_eq o]
    have hp := Summable.of_abs (hprod_f_abs o ho)
    have hL : (∑' r, (c4 a).coeff r * ∑' u, higherSubstKernel 4 (fam.P h) (0, 0) o r u *
          ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k))) =
        ∑' r, ∑' u, (c4 a).coeff r * (higherSubstKernel 4 (fam.P h) (0, 0) o r u *
          ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k))) := by
      congr 1; ext r; exact tsum_mul_left.symm
    have hcomm := Summable.tsum_comm' hp (fun r => hp.prod_factor r) (fun u => hp.prod_symm.prod_factor u)
    rw [hL, hcomm.symm]
    congr 1; ext u
    have hfac : (fun r => (c4 a).coeff r * (higherSubstKernel 4 (fam.P h) (0, 0) o r u *
          ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k)))) =
        fun r => ((c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u) *
          ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k)) := by ext r; ring
    rw [hfac, tsum_mul_right]
  rw [Finset.sum_congr rfl hswap]
  have hs_o_u : ∀ o ∈ blockAnchorSites L (0, 0), Summable (fun u : Fin 4 → LatticeSite =>
      (∑' r : Fin 4 → LatticeSite, (c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u) *
      ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k))) := by
    intro o ho
    have hmarg : Summable (fun u : Fin 4 → LatticeSite =>
        ∑' r : Fin 4 → LatticeSite, |(c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u|) :=
      ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp (hprod_abs o ho).prod_symm).2
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => ?_)
      (hmarg.mul_right ((2 * B) ^ 4)))
    rw [abs_mul]
    have h1 : |∑' r, (c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u| ≤
        ∑' r, |(c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u| := by
      have hn : Summable (fun r => ‖(c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u‖) :=
        ((hprod_abs o ho).prod_symm.prod_factor u).congr fun r => (Real.norm_eq_abs _).symm
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    have h2 : |∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k))| ≤ (2 * B) ^ 4 := by
      rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
      have hm01 := mul_le_mul (hdiff_f (projTorus m (u 0)) (a 0)) (hdiff_f (projTorus m (u 1)) (a 1)) (abs_nonneg _) (by positivity)
      have hm012 := mul_le_mul hm01 (hdiff_f (projTorus m (u 2)) (a 2)) (abs_nonneg _) (by positivity)
      exact (mul_le_mul hm012 (hdiff_f (projTorus m (u 3)) (a 3)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact mul_le_mul h1 h2 (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
  rw [← Summable.tsum_finsetSum hs_o_u]
  congr 1; ext u
  rw [← Finset.sum_mul, hcoeff_eq a u]; rfl

end PCMMassGap
