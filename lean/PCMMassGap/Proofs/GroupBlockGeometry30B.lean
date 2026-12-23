-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.ExpChordAsymptotic
public import PCMMassGap.Proofs.GeneralObsKernel
public import PCMMassGap.Proofs.LieHaarDensity
public import PCMMassGap.Proofs.ModelLieDeductions
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Group-Target Block Geometry, Simple Lie Invariance, Block Poincaré & Smooth `L/5` Bumps

Pure Lean deductions from `IsSimpleNonAbelianModel M` (zero external assumptions):
1. **Simple Lie algebra invariance (`v1.tex:1049, 1187–1205`):**
   - `lie_center_trivial_of_basis`: `Z(𝔤) = {0}` for any orthonormal basis `T` of a simple model `M`.
   - `ad_invariant_linear_form_eq_zero`: every `ad`-invariant real linear form on `𝔤` vanishes identically
     (killing the cubic projection vertex expectation on tangent output coordinates).
   - `ad_invariant_symmetric_bilinear_eq_smul_frobInner`: every `ad`-invariant symmetric real bilinear
     form on simple `𝔤` is a real scalar multiple `c * frobInner` (pure real proof via real spectral
     theorem + eigenspace ideal argument; no complexification needed).
   - `ad_invariant_spatial_quad_isotropic`: every `ad`-invariant, reflection-invariant, and
     quarter-turn-invariant quadratic form on `𝔤 × 𝔤` equals `c * (‖u₀‖² + ‖u₁‖²)` (single scalar
     compensation `S_o`, `v1.tex:1199–1203`).
   - `dexpBasisMat_det_neg`, `frobInner_exp_neg_eq`: exact evenness of
     the Haar coordinate Jacobian `det (dexpBasisMat T (-X) t) = det (dexpBasisMat T X t)` and
     ambient chord parity under `X ↦ -X`.
2. **Projection chord & normal-graph bounds + normal orthogonality + block Poincaré (`v1.tex:930–945, 1022, 1170–1175`):**
   - `blockHVPathSum_double_sum_le`: horizontal-then-vertical path counting on `Fin L × Fin L`
     (`≤ L³` ordered pairs per internal edge).
   - `block_mean_linear_chord_bound`: `|m_Y - ρ(u)|_HS ≤ (C_lin / L) ∑_{e ⊂ Y} r_e` uniformly in `L`,
     holding BOTH for `u = spec.proj m_Y` inside the tube AND for any tagged fallback `u : M.G` outside.
   - `block_mean_quadratic_normal_bound`: `|m_Y - ρ(u)|_HS ≤ C_L * T²` whenever all internal block
     chords satisfy `r_e ≤ T`, proved by comparing `m_Y` against `exp(∑ b_p X_p) * g₀` in the local
     exponential chart from `exists_local_exp_haar_chart`.
   - `tubeProj_normal_orthogonal`: inside the tube, `m_Y - ρ(spec.proj m_Y)` is strictly orthogonal
     to the tangent space `𝔤 · ρ(spec.proj m_Y)` (`frobInner (A - M.ρ g*) (X * M.ρ g*) = 0`).
   - `scalar_block_poincare`, `vec_block_poincare`, `lie_block_poincare`, and
     `exterior_zero_ext_block_poincare`: unnormalized `L²`-weighted block Poincaré inequality
     `‖u‖² ≤ max (4 * C_wt) 2 * L² * (‖du‖² + ‖Qu‖²)` (`SharpO4 §5.2 p. 44`), tensored with `I_d`
     on `Fin d → ℝ` and on `𝔤`, and summed over blocks with zero extension outside an exterior region.
3. **Smooth `C^∞` compactly supported `L/5` bump weights & `GroupObsSpec` (`SharpO4 §4 p. 34`):**
   - `smoothBump1D x := Real.expNegInvGlue (1 - x ^ 2)` (`ContDiff ℝ ⊤`, even, nonnegative,
     supported in `(-1, 1)`, positive on `(-1, 1)`).
   - `smoothL5BumpWeight L` for all `L ≥ 6`: nonnegative, normalized (`∑ = 1`), reflection-symmetric,
     vanishing first moment, supported inside `|i - (L - 1)/2| < L / 5`, strictly positive inside
     `≤ L / 10`, uniform `≤ 225 / L²` bound, instantiating `GeneralObsKernel.generalGroupObsSpecOfWeightsAndRadius`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology Matrix.Norms.Operator

/-! ### 0. Elementary Frobenius & Commutator Algebra Helpers -/

private lemma frobInner_symm_30b {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h : (Aᴴ * B).trace = star ((Bᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma frobInner_add_left_30b {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_add_right_30b {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_sub_left_30b {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_sub_right_30b {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_smul_left_30b {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((r : ℂ) • A) B = r * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_smul_right_30b {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((r : ℂ) • B) = r * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_zero_left_30b {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner 0 B = 0 := by unfold frobInner; simp

private lemma frobInner_zero_right_30b {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A 0 = 0 := by unfold frobInner; simp

private lemma frobInner_sum_left_30b {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact frobInner_zero_left_30b B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left_30b, ih]

private lemma frobInner_sum_right_30b {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact frobInner_zero_right_30b A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right_30b, ih]

private lemma frobNormSq_nonneg_30b {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A k i).re, sq_nonneg (A k i).im]

private lemma frobNormSq_eq_zero_iff_30b {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    unfold frobNormSq frobInner at h
    rw [Matrix.trace, Complex.re_sum] at h
    have hcol : ((Aᴴ * A) j j).re = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun k _ => ?_
        simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg (A k c).re, sq_nonneg (A k c).im])).mp h j (Finset.mem_univ j)
      simpa [Matrix.diag_apply] using this
    rw [Matrix.mul_apply, Complex.re_sum] at hcol
    have hentry : ((Aᴴ j i) * (A i j)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
        simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg (A k j).re, sq_nonneg (A k j).im])).mp hcol i (Finset.mem_univ i)
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at hentry
    have hre : (A i j).re = 0 := by nlinarith [sq_nonneg (A i j).re, sq_nonneg (A i j).im]
    have him : (A i j).im = 0 := by nlinarith [sq_nonneg (A i j).re, sq_nonneg (A i j).im]
    exact Complex.ext (by simpa using hre) (by simpa using him)
  · rintro rfl; unfold frobNormSq frobInner; simp

private lemma frobInner_cauchy_schwarz_30b {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hq : ∀ t : ℝ, 0 ≤ frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
    intro t
    have hnn := frobNormSq_nonneg_30b ((t : ℂ) • A + B)
    have hexp : frobNormSq ((t : ℂ) • A + B) =
        frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
      unfold frobNormSq
      rw [frobInner_add_left_30b, frobInner_add_right_30b, frobInner_add_right_30b,
        frobInner_smul_left_30b, frobInner_smul_right_30b, frobInner_smul_left_30b,
        frobInner_smul_right_30b, frobInner_symm_30b B A]
      ring
    linarith
  have hsq : frobInner A B ^ 2 ≤ frobNormSq A * frobNormSq B := by
    by_cases hA : frobNormSq A = 0
    · have hA0 : A = 0 := (frobNormSq_eq_zero_iff_30b A).mp hA
      subst hA0; rw [frobInner_zero_left_30b, hA]; simp
    · have hA_pos : 0 < frobNormSq A := lt_of_le_of_ne (frobNormSq_nonneg_30b A) (Ne.symm hA)
      have ht := hq (-(frobInner A B / frobNormSq A))
      have halg : frobNormSq A * (-(frobInner A B / frobNormSq A)) ^ 2 +
          2 * frobInner A B * (-(frobInner A B / frobNormSq A)) + frobNormSq B =
          (frobNormSq A * frobNormSq B - frobInner A B ^ 2) / frobNormSq A := by
        field_simp [hA_pos.ne']; ring
      rw [halg, div_nonneg_iff] at ht
      rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have h1 : |frobInner A B| = Real.sqrt (frobInner A B ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1, ← Real.sqrt_mul (frobNormSq_nonneg_30b A)]
  exact Real.sqrt_le_sqrt hsq

private lemma frobNormSq_neg_30b {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (-A) = frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private lemma frobNorm_add_le_30b {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A + B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have hA := frobNormSq_nonneg_30b A
  have hB := frobNormSq_nonneg_30b B
  have hexp : frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
    unfold frobNormSq
    rw [frobInner_add_left_30b, frobInner_add_right_30b, frobInner_add_right_30b,
      frobInner_symm_30b B A]
    ring
  have hcs := frobInner_cauchy_schwarz_30b A B
  have hle : frobNormSq (A + B) ≤ (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 := by
    have hsq : (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 =
        frobNormSq A + 2 * (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) + frobNormSq B := by
      ring_nf; rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith [le_abs_self (frobInner A B)]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma frobNorm_sum_le_30b {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, Real.sqrt (frobNormSq (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by unfold frobNormSq frobInner; simp
    rw [this, Real.sqrt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobNorm_add_le_30b _ _).trans (add_le_add le_rfl ih)

private lemma frobNorm_smul_real_30b {N : ℕ} (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq ((r : ℂ) • A)) = |r| * Real.sqrt (frobNormSq A) := by
  have h : frobNormSq ((r : ℂ) • A) = r ^ 2 * frobNormSq A := by
    unfold frobNormSq
    rw [frobInner_smul_left_30b, frobInner_smul_right_30b]; ring
  rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

private lemma frobNormSq_unitary_eq_30b {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) :
    frobNormSq U = (N : ℝ) := by
  unfold frobNormSq frobInner
  rw [hU, Matrix.trace_one, Fintype.card_fin]
  simp

private lemma frobNormSq_mul_right_unitary_30b {N : ℕ}
    (A U : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) :
    frobNormSq (A * U) = frobNormSq A := by
  have hUmem : U ∈ Matrix.unitaryGroup (Fin N) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hU
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUmem
  unfold frobNormSq frobInner
  calc ((A * U)ᴴ * (A * U)).trace.re
      = (Uᴴ * (Aᴴ * A * U)).trace.re := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = ((Aᴴ * A * U) * Uᴴ).trace.re := by rw [Matrix.trace_mul_comm]
    _ = (Aᴴ * A * (U * Uᴴ)).trace.re := by rw [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace.re := by rw [hUU, Matrix.mul_one]

private lemma matAd_add_right_30b {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ) :
    matAd X (Y + Z) = matAd X Y + matAd X Z := by
  unfold matAd; rw [Matrix.mul_add, Matrix.add_mul]; abel

private lemma matAd_add_left_30b {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ) :
    matAd (X + Y) Z = matAd X Z + matAd Y Z := by
  unfold matAd; rw [Matrix.add_mul, Matrix.mul_add]; abel

private lemma matAd_smul_right_30b {N : ℕ} (r : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matAd X ((r : ℂ) • Y) = (r : ℂ) • matAd X Y := by
  unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma matAd_smul_left_30b {N : ℕ} (r : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matAd ((r : ℂ) • X) Y = (r : ℂ) • matAd X Y := by
  unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private lemma matAd_neg_left_30b {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matAd (-X) Y = -matAd X Y := by
  unfold matAd; rw [Matrix.neg_mul, Matrix.mul_neg]; abel

private lemma matAd_zero_right_30b {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    matAd X 0 = 0 := by unfold matAd; simp

private lemma matAd_closed_span_30b {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : X ∈ Submodule.span ℝ (Set.range T)) (hY : Y ∈ Submodule.span ℝ (Set.range T)) :
    matAd X Y ∈ Submodule.span ℝ (Set.range T) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨a, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨b, rfl⟩; exact hclosed a b
    · rw [matAd_zero_right_30b]; exact Submodule.zero_mem _
    · intro y₁ y₂ _ _ ih1 ih2; rw [matAd_add_right_30b]; exact Submodule.add_mem _ ih1 ih2
    · intro r y _ ih
      change matAd (T a) ((r : ℂ) • y) ∈ _
      rw [matAd_smul_right_30b]; exact Submodule.smul_mem _ r ih
  · unfold matAd; simp
  · intro x₁ x₂ _ _ ih1 ih2; rw [matAd_add_left_30b]; exact Submodule.add_mem _ ih1 ih2
  · intro r x _ ih
    change matAd ((r : ℂ) • x) Y ∈ _
    rw [matAd_smul_left_30b]; exact Submodule.smul_mem _ r ih

private lemma span_skew_30b {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (hskew : ∀ a, (T a)ᴴ = -T a)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    Xᴴ = -X := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨a, rfl⟩; exact hskew a
  · simp
  · intro x y _ _ ihx ihy; rw [Matrix.conjTranspose_add, ihx, ihy, neg_add]
  · intro r x _ ihx
    change ((r : ℂ) • x)ᴴ = -((r : ℂ) • x)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ihx, smul_neg]

private lemma span_expand_orthonormal_30b {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (X : Matrix (Fin N) (Fin N) ℂ) (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    X = ∑ a : Fin d, (frobInner (T a) X : ℂ) • T a := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨a, rfl⟩
    symm
    rw [Finset.sum_eq_single a]
    · rw [horth a a]; simp
    · intro b _ hba; rw [horth b a]; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [frobInner_zero_right_30b]; simp
  · intro x y _ _ ihx ihy
    conv_lhs => rw [ihx, ihy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_add_right_30b, Complex.ofReal_add, add_smul]
  · intro r x _ ihx
    conv_lhs => rw [ihx]
    change (r : ℂ) • ∑ a : Fin d, (frobInner (T a) x : ℂ) • T a =
      ∑ a : Fin d, (frobInner (T a) ((r : ℂ) • x) : ℂ) • T a
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_smul_right_30b, Complex.ofReal_mul, smul_smul]

/-! ### 1. Simple Lie Algebra Invariance (`v1.tex:1049, 1187–1205`) -/

/-- Skew-adjointness of `matAd X` with respect to `frobInner` for every skew-Hermitian `X`. -/
public lemma frobInner_matAd_skew {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) :
    frobInner (matAd X Y) Z = -frobInner Y (matAd X Z) := by
  unfold frobInner matAd
  have h1 : (X * Y - Y * X)ᴴ * Z = (Yᴴ * (-X) - (-X) * Yᴴ) * Z := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX]
  rw [h1]
  have h2 : ((Yᴴ * (-X) - (-X) * Yᴴ) * Z).trace = -(Yᴴ * (X * Z - Z * X)).trace := by
    have hmul : (Yᴴ * (-X) - (-X) * Yᴴ) * Z = -(Yᴴ * (X * Z)) + X * (Yᴴ * Z) := by
      noncomm_ring
    have hmul2 : Yᴴ * (X * Z - Z * X) = Yᴴ * (X * Z) - Yᴴ * Z * X := by
      noncomm_ring
    rw [hmul, hmul2, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sub,
      Matrix.trace_mul_comm X (Yᴴ * Z)]
    ring
  rw [h2, Complex.neg_re]

/-- Triviality of the center `Z(𝔤) = {0}` for any given simple orthonormal basis `T` of `𝔤`. -/
public theorem lie_center_trivial_of_basis (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG) :
    ∀ Z ∈ Submodule.span ℝ (Set.range T),
      (∀ X ∈ Submodule.span ℝ (Set.range T), matAd X Z = 0) → Z = 0 := by
  let gAlg := Submodule.span ℝ (Set.range T)
  let Zcent : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    { carrier := {Z | Z ∈ gAlg ∧ ∀ X ∈ gAlg, matAd X Z = 0}
      add_mem' := by
        rintro Z₁ Z₂ ⟨h1, hc1⟩ ⟨h2, hc2⟩
        refine ⟨gAlg.add_mem h1 h2, fun X hX => ?_⟩
        rw [matAd_add_right_30b, hc1 X hX, hc2 X hX, add_zero]
      zero_mem' := ⟨gAlg.zero_mem, fun X _ => matAd_zero_right_30b X⟩
      smul_mem' := by
        rintro r Z ⟨hZ, hcZ⟩
        refine ⟨gAlg.smul_mem r hZ, fun X hX => ?_⟩
        change matAd X ((r : ℂ) • Z) = 0
        rw [matAd_smul_right_30b, hcZ X hX, smul_zero] }
  have hne : Zcent ≠ gAlg := by
    intro heq
    let b0 : Fin M.dim := ⟨0, M.dim_pos⟩
    have hb0 : T b0 ∈ Zcent := by rw [heq]; exact Submodule.subset_span ⟨b0, rfl⟩
    have h0 : ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b0)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hb0.2 (T a) (Submodule.subset_span ⟨a, rfl⟩)]
      unfold frobNormSq frobInner; simp
    linarith [hcas b0, M.cG_pos]
  have hbot : Zcent = ⊥ := (hsimple Zcent (fun _ h => h.1) (fun X hX Y hY => by
    rw [hY.2 X hX]; exact Zcent.zero_mem)).resolve_right hne
  intro Z hZg hZcomm
  have hmem : Z ∈ Zcent := ⟨hZg, hZcomm⟩
  rw [hbot] at hmem
  exact hmem

/-- Vanishing of every `ad`-invariant real linear form on a simple Lie algebra `𝔤`
(`v1.tex:1187–1190`, killing the linear form left by the cubic projection vertex expectation). -/
public theorem ad_invariant_linear_form_eq_zero (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    (ℓ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ)
    (hinv : ∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ Submodule.span ℝ (Set.range T),
      ℓ (matAd X Y) = 0) :
    ∀ Y ∈ Submodule.span ℝ (Set.range T), ℓ Y = 0 := by
  let gAlg := Submodule.span ℝ (Set.range T)
  let v : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ a : Fin M.dim, (ℓ (T a) : ℂ) • T a
  have hv_mem : v ∈ gAlg :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (ℓ (T a)) (Submodule.subset_span ⟨a, rfl⟩)
  have hriesz : ∀ Y ∈ gAlg, ℓ Y = frobInner v Y := by
    intro Y hY
    conv_lhs => rw [span_expand_orthonormal_30b T horth Y hY]
    rw [map_sum]
    have hterm : ∀ a : Fin M.dim,
        ℓ ((frobInner (T a) Y : ℂ) • T a) = frobInner (T a) Y * ℓ (T a) := by
      intro a
      change ℓ (frobInner (T a) Y • T a) = _
      rw [ℓ.map_smul, smul_eq_mul]
    simp_rw [hterm]
    dsimp only [v]
    rw [frobInner_sum_left_30b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_smul_left_30b, mul_comm]
  have hv_cent : ∀ X ∈ gAlg, matAd X v = 0 := by
    intro X hX
    have hXskew : Xᴴ = -X := span_skew_30b T hskew X hX
    have hmem : matAd X v ∈ gAlg := matAd_closed_span_30b T hclosed X v hX hv_mem
    have hnorm0 : frobNormSq (matAd X v) = 0 := by
      unfold frobNormSq
      rw [frobInner_matAd_skew X v (matAd X v) hXskew, ← hriesz (matAd X (matAd X v))
        (matAd_closed_span_30b T hclosed X _ hX hmem), hinv X hX _ hmem, neg_zero]
    exact (frobNormSq_eq_zero_iff_30b _).mp hnorm0
  have hv0 : v = 0 := lie_center_trivial_of_basis M T hsimple hcas v hv_mem hv_cent
  intro Y hY
  rw [hriesz Y hY, hv0, frobInner_zero_left_30b]

/-- Uniqueness of `ad`-invariant symmetric real bilinear forms on simple `𝔤` (`v1.tex:1197–1200`):
every symmetric `ad`-invariant real bilinear form `B` on `𝔤 = span ℝ (range T)` is a scalar
multiple `c * frobInner` (pure real proof via real spectral theorem + eigenspace ideal). -/
public theorem ad_invariant_symmetric_bilinear_eq_smul_frobInner (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ]
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ)
    (hB_symm : ∀ Y ∈ Submodule.span ℝ (Set.range T), ∀ Z ∈ Submodule.span ℝ (Set.range T),
      B Y Z = B Z Y)
    (hB_ad : ∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ Submodule.span ℝ (Set.range T),
      ∀ Z ∈ Submodule.span ℝ (Set.range T), B (matAd X Y) Z + B Y (matAd X Z) = 0) :
    ∃ c : ℝ, ∀ Y ∈ Submodule.span ℝ (Set.range T), ∀ Z ∈ Submodule.span ℝ (Set.range T),
      B Y Z = c * frobInner Y Z := by
  let gAlg := Submodule.span ℝ (Set.range T)
  let Lmat : Matrix (Fin M.repDim) (Fin M.repDim) ℂ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun Y => ∑ a : Fin M.dim, (B (T a) Y : ℂ) • T a
  have hL_mem : ∀ Y, Lmat Y ∈ gAlg := fun Y =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (B (T a) Y) (Submodule.subset_span ⟨a, rfl⟩)
  have hL_add : ∀ Y Z, Lmat (Y + Z) = Lmat Y + Lmat Z := by
    intro Y Z; dsimp only [Lmat]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add, Complex.ofReal_add, add_smul]
  have hL_smul : ∀ (r : ℝ) Y, Lmat ((r : ℂ) • Y) = (r : ℂ) • Lmat Y := by
    intro r Y; dsimp only [Lmat]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsm : B (T a) ((r : ℂ) • Y) = r * B (T a) Y := by
      change B (T a) (r • Y) = _; rw [(B (T a)).map_smul, smul_eq_mul]
    rw [hsm, Complex.ofReal_mul, smul_smul]
  have hL_zero : Lmat 0 = 0 := by
    dsimp only [Lmat]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_zero, Complex.ofReal_zero, zero_smul]
  have hL_inner : ∀ Y Z, Z ∈ gAlg → frobInner (Lmat Y) Z = B Z Y := by
    intro Y Z hZ
    conv_rhs => rw [span_expand_orthonormal_30b T horth Z hZ]
    rw [map_sum, LinearMap.sum_apply]
    have hterm : ∀ a : Fin M.dim,
        (B ((frobInner (T a) Z : ℂ) • T a)) Y = frobInner (T a) Z * B (T a) Y := by
      intro a
      change (B (frobInner (T a) Z • T a)) Y = _
      rw [B.map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [hterm]
    dsimp only [Lmat]
    rw [frobInner_sum_left_30b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_smul_left_30b, mul_comm]
  have hL_comm : ∀ X ∈ gAlg, ∀ Y ∈ gAlg, Lmat (matAd X Y) = matAd X (Lmat Y) := by
    intro X hX Y hY
    have hXskew : Xᴴ = -X := span_skew_30b T hskew X hX
    have hdiff_mem : Lmat (matAd X Y) - matAd X (Lmat Y) ∈ gAlg :=
      gAlg.sub_mem (hL_mem _) (matAd_closed_span_30b T hclosed X _ hX (hL_mem Y))
    have horth_all : ∀ Z ∈ gAlg, frobInner (Lmat (matAd X Y) - matAd X (Lmat Y)) Z = 0 := by
      intro Z hZ
      rw [frobInner_sub_left_30b, hL_inner _ Z hZ,
        frobInner_matAd_skew X (Lmat Y) Z hXskew, hL_inner Y (matAd X Z)
          (matAd_closed_span_30b T hclosed X Z hX hZ)]
      have h1 := hB_ad X hX Y hY Z hZ
      have h2 := hB_symm Z hZ (matAd X Y) (matAd_closed_span_30b T hclosed X Y hX hY)
      have h3 := hB_symm (matAd X Z) (matAd_closed_span_30b T hclosed X Z hX hZ) Y hY
      linarith
    have h0 : frobNormSq (Lmat (matAd X Y) - matAd X (Lmat Y)) = 0 :=
      horth_all _ hdiff_mem
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff_30b _).mp h0)
  -- Represent `Lmat` as a symmetric linear operator on `E = EuclideanSpace ℝ (Fin M.dim)`
  let E := EuclideanSpace ℝ (Fin M.dim)
  let φ : E → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun v => ∑ b : Fin M.dim, (v.ofLp b : ℂ) • T b
  have hφ_mem : ∀ v : E, φ v ∈ gAlg := fun v =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (v.ofLp b) (Submodule.subset_span ⟨b, rfl⟩)
  have hφ_coord : ∀ (v : E) (a : Fin M.dim), frobInner (T a) (φ v) = v.ofLp a := by
    intro v a
    dsimp only [φ]
    rw [frobInner_sum_right_30b, Finset.sum_eq_single a]
    · rw [frobInner_smul_right_30b, horth a a]; simp
    · intro b _ hba; rw [frobInner_smul_right_30b, horth a b]; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  let L_E : E →ₗ[ℝ] E :=
    { toFun := fun v => WithLp.toLp 2 (fun a => B (T a) (φ v))
      map_add' := by
        intro u v; ext a
        have hadd : φ (u + v) = φ u + φ v := by
          dsimp only [φ]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          change (((u.ofLp b + v.ofLp b : ℝ) : ℂ)) • T b = _
          rw [Complex.ofReal_add, add_smul]
        change B (T a) (φ (u + v)) = B (T a) (φ u) + B (T a) (φ v)
        rw [hadd, map_add]
      map_smul' := by
        intro r v; ext a
        have hsm : φ (r • v) = (r : ℂ) • φ v := by
          dsimp only [φ]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          change (((r * v.ofLp b : ℝ) : ℂ)) • T b = _
          rw [Complex.ofReal_mul, smul_smul]
        change B (T a) (φ (r • v)) = r * B (T a) (φ v)
        rw [hsm]; change B (T a) (r • φ v) = _; rw [(B (T a)).map_smul, smul_eq_mul] }
  have hL_symm : L_E.IsSymmetric := by
    intro u v
    have hL : inner ℝ (L_E u) v = B (φ v) (φ u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, L_E, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      calc ∑ a : Fin M.dim, v.ofLp a * B (T a) (φ u)
          = ∑ a : Fin M.dim, (B ((v.ofLp a : ℂ) • T a)) (φ u) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            change v.ofLp a * B (T a) (φ u) = (B (v.ofLp a • T a)) (φ u)
            rw [B.map_smul, LinearMap.smul_apply, smul_eq_mul]
        _ = (B (∑ a : Fin M.dim, (v.ofLp a : ℂ) • T a)) (φ u) := by
            rw [map_sum B, LinearMap.sum_apply]
    have hR : inner ℝ u (L_E v) = B (φ u) (φ v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, L_E, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      calc ∑ a : Fin M.dim, B (T a) (φ v) * u.ofLp a
          = ∑ a : Fin M.dim, (B ((u.ofLp a : ℂ) • T a)) (φ v) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            change B (T a) (φ v) * u.ofLp a = (B (u.ofLp a • T a)) (φ v)
            rw [B.map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
        _ = (B (∑ a : Fin M.dim, (u.ofLp a : ℂ) • T a)) (φ v) := by
            rw [map_sum B, LinearMap.sum_apply]
    rw [hL, hR, hB_symm (φ v) (hφ_mem v) (φ u) (hφ_mem u)]
  -- Extract a real eigenvalue `lam` and nonzero eigenvector `v₀` of `L_E`
  have hfin : Module.finrank ℝ E = M.dim := finrank_euclideanSpace_fin
  let eigBasis := hL_symm.eigenvectorBasis hfin
  let i0 : Fin M.dim := ⟨0, M.dim_pos⟩
  let v₀ : E := eigBasis i0
  let lam : ℝ := hL_symm.eigenvalues hfin i0
  have hv₀_ne : v₀ ≠ 0 := eigBasis.orthonormal.ne_zero i0
  have hv₀_eig : L_E v₀ = lam • v₀ := hL_symm.apply_eigenvectorBasis hfin i0
  have hφv₀_ne : φ v₀ ≠ 0 := by
    intro hz; apply hv₀_ne; ext a
    have := hφ_coord v₀ a; rw [hz, frobInner_zero_right_30b] at this; exact this.symm
  have hφv₀_eig : Lmat (φ v₀) = (lam : ℂ) • φ v₀ := by
    dsimp only [Lmat, φ]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hca : B (T a) (φ v₀) = lam * v₀.ofLp a := by
      have h1 : (L_E v₀) a = (lam • v₀) a := congrArg (fun x : E => x a) hv₀_eig
      exact h1
    rw [hca, Complex.ofReal_mul, smul_smul]
  -- Eigenspace `Ilam = {Y ∈ gAlg | Lmat Y = lam • Y}` is a nonzero ideal of simple `gAlg`
  let Ilam : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    { carrier := {Y | Y ∈ gAlg ∧ Lmat Y = (lam : ℂ) • Y}
      add_mem' := by
        rintro Y₁ Y₂ ⟨h1, he1⟩ ⟨h2, he2⟩
        exact ⟨gAlg.add_mem h1 h2, by rw [hL_add, he1, he2, smul_add]⟩
      zero_mem' := ⟨gAlg.zero_mem, by rw [hL_zero, smul_zero]⟩
      smul_mem' := by
        rintro r Y ⟨hY, heY⟩
        exact ⟨gAlg.smul_mem r hY, by
          change Lmat ((r : ℂ) • Y) = (lam : ℂ) • ((r : ℂ) • Y)
          rw [hL_smul, heY, smul_comm]⟩ }
  have hIlam_ideal : ∀ X ∈ gAlg, ∀ Y ∈ Ilam, matAd X Y ∈ Ilam := fun X hX Y hY =>
    ⟨matAd_closed_span_30b T hclosed X Y hX hY.1, by
      rw [hL_comm X hX Y hY.1, hY.2, matAd_smul_right_30b]⟩
  have hIlam_ne_bot : Ilam ≠ ⊥ := by
    intro hbot
    have hmem : φ v₀ ∈ Ilam := ⟨hφ_mem v₀, hφv₀_eig⟩
    rw [hbot] at hmem
    exact hφv₀_ne hmem
  have hIlam_top : Ilam = gAlg :=
    (hsimple Ilam (fun _ h => h.1) hIlam_ideal).resolve_left hIlam_ne_bot
  refine ⟨lam, fun Y hY Z hZ => ?_⟩
  have hY_in : Y ∈ Ilam := by rwa [hIlam_top]
  have hY_eig : Lmat Y = (lam : ℂ) • Y := hY_in.2
  rw [hB_symm Y hY Z hZ, ← hL_inner Y Z hZ, hY_eig, frobInner_smul_left_30b]

/-- Vanishing of every skew-symmetric `ad`-invariant real bilinear form on simple `𝔤`
(`v1.tex:1195–1200`): `K [x, y] z` is skew in `(x, y)` and symmetric in `(y, z)`, so the
6-step transposition cycle forces `K [x, y] z = 0`, and `ad_invariant_linear_form_eq_zero`
yields `K w z = 0` on all of `𝔤`. -/
public theorem ad_invariant_skew_bilinear_eq_zero (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    (K : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ]
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ)
    (hK_skew : ∀ Y ∈ Submodule.span ℝ (Set.range T), ∀ Z ∈ Submodule.span ℝ (Set.range T),
      K Z Y = -K Y Z)
    (hK_ad : ∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ Submodule.span ℝ (Set.range T),
      ∀ Z ∈ Submodule.span ℝ (Set.range T), K (matAd X Y) Z + K Y (matAd X Z) = 0) :
    ∀ Y ∈ Submodule.span ℝ (Set.range T), ∀ Z ∈ Submodule.span ℝ (Set.range T), K Y Z = 0 := by
  let gAlg := Submodule.span ℝ (Set.range T)
  have hmatAd_antisymm : ∀ X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      matAd Y X = -matAd X Y := fun X Y => by unfold matAd; abel
  have hT_symm23 : ∀ X ∈ gAlg, ∀ Y ∈ gAlg, ∀ Z ∈ gAlg, K (matAd X Y) Z = K (matAd X Z) Y := by
    intro X hX Y hY Z hZ
    have h1 := hK_ad X hX Y hY Z hZ
    have h2 := hK_skew (matAd X Z) (matAd_closed_span_30b T hclosed X Z hX hZ) Y hY
    linarith
  have hT_skew12 : ∀ X ∈ gAlg, ∀ Y ∈ gAlg, ∀ Z ∈ gAlg, K (matAd Y X) Z = -K (matAd X Y) Z := by
    intro X hX Y hY Z hZ
    rw [hmatAd_antisymm X Y, map_neg, LinearMap.neg_apply]
  have hK_comm_zero : ∀ X ∈ gAlg, ∀ Y ∈ gAlg, ∀ Z ∈ gAlg, K (matAd X Y) Z = 0 := by
    intro X hX Y hY Z hZ
    have h1 : K (matAd X Y) Z = K (matAd X Z) Y := hT_symm23 X hX Y hY Z hZ
    have h2 : K (matAd X Z) Y = -K (matAd Z X) Y := by
      have := hT_skew12 X hX Z hZ Y hY; linarith
    have h3 : K (matAd Z X) Y = K (matAd Z Y) X := hT_symm23 Z hZ X hX Y hY
    have h4 : K (matAd Z Y) X = -K (matAd Y Z) X := by
      have := hT_skew12 Z hZ Y hY X hX; linarith
    have h5 : K (matAd Y Z) X = K (matAd Y X) Z := hT_symm23 Y hY Z hZ X hX
    have h6 : K (matAd Y X) Z = -K (matAd X Y) Z := hT_skew12 X hX Y hY Z hZ
    linarith
  intro Y hY Z hZ
  let ℓZ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun W => K W Z
      map_add' := fun W₁ W₂ => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun r W => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; rfl }
  exact ad_invariant_linear_form_eq_zero M T hskew horth hclosed hsimple hcas ℓZ
    (fun X hX W hW => hK_comm_zero X hX W hW Z hZ) Y hY

/-- Full uniqueness of ALL `ad`-invariant real bilinear forms on simple `𝔤` (`v1.tex:1195–1200`,
WITHOUT assuming symmetry): decomposing `B = B_sym + B_skew`, `ad_invariant_skew_bilinear_eq_zero`
forces `B_skew = 0`, so `B` is automatically symmetric and equals `c * frobInner`. -/
public theorem ad_invariant_bilinear_eq_smul_frobInner (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ]
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ)
    (hB_ad : ∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ Submodule.span ℝ (Set.range T),
      ∀ Z ∈ Submodule.span ℝ (Set.range T), B (matAd X Y) Z + B Y (matAd X Z) = 0) :
    ∃ c : ℝ, ∀ Y ∈ Submodule.span ℝ (Set.range T), ∀ Z ∈ Submodule.span ℝ (Set.range T),
      B Y Z = c * frobInner Y Z := by
  let K : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ]
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun Y Z => B Y Z - B Z Y)
      (fun Y₁ Y₂ Z => by simp only [map_add, LinearMap.add_apply]; ring)
      (fun r Y Z => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun Y Z₁ Z₂ => by simp only [map_add, LinearMap.add_apply]; ring)
      (fun r Y Z => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
  have hK0 := ad_invariant_skew_bilinear_eq_zero M T hskew horth hclosed hsimple hcas K
    (fun Y _ Z _ => by dsimp only [K]; simp only [LinearMap.mk₂_apply]; ring)
    (fun X hX Y hY Z hZ => by
      dsimp only [K]; simp only [LinearMap.mk₂_apply]
      have h1 := hB_ad X hX Y hY Z hZ
      have h2 := hB_ad X hX Z hZ Y hY
      linarith)
  have hB_symm : ∀ Y ∈ Submodule.span ℝ (Set.range T), ∀ Z ∈ Submodule.span ℝ (Set.range T),
      B Y Z = B Z Y := fun Y hY Z hZ => by
    have h0 := hK0 Y hY Z hZ
    dsimp only [K] at h0; simp only [LinearMap.mk₂_apply] at h0
    linarith
  exact ad_invariant_symmetric_bilinear_eq_smul_frobInner M T hskew horth hclosed hsimple B
    hB_symm hB_ad

/-- Spatial + Lie-algebra isotropy of quadratic forms on `𝔤 × 𝔤` (`v1.tex:1199–1203`):
any symmetric bilinear form `Q` on `(Fin 2 → Matrix)` that is `ad`-invariant on `𝔤 × 𝔤`,
invariant under reflection `(u₀, u₁) ↦ (-u₀, u₁)`, and invariant under quarter-turn
`(u₀, u₁) ↦ (-u₁, u₀)` equals `c * (frobNormSq u₀ + frobNormSq u₁)` (single scalar `S_o`). -/
public theorem ad_invariant_spatial_quad_isotropic (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (Q : (Fin 2 → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →ₗ[ℝ]
      (Fin 2 → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →ₗ[ℝ] ℝ)
    (hQ_symm : ∀ u v, (∀ i, u i ∈ Submodule.span ℝ (Set.range T)) →
      (∀ i, v i ∈ Submodule.span ℝ (Set.range T)) → Q u v = Q v u)
    (hQ_ad : ∀ X ∈ Submodule.span ℝ (Set.range T), ∀ u v,
      (∀ i, u i ∈ Submodule.span ℝ (Set.range T)) →
      (∀ i, v i ∈ Submodule.span ℝ (Set.range T)) →
      Q (fun i => matAd X (u i)) v + Q u (fun i => matAd X (v i)) = 0)
    (hQ_refl : ∀ u₀ u₁, u₀ ∈ Submodule.span ℝ (Set.range T) → u₁ ∈ Submodule.span ℝ (Set.range T) →
      Q ![-u₀, u₁] ![-u₀, u₁] = Q ![u₀, u₁] ![u₀, u₁])
    (hQ_rot : ∀ u₀ u₁, u₀ ∈ Submodule.span ℝ (Set.range T) → u₁ ∈ Submodule.span ℝ (Set.range T) →
      Q ![-u₁, u₀] ![-u₁, u₀] = Q ![u₀, u₁] ![u₀, u₁]) :
    ∃ c : ℝ, ∀ u₀ ∈ Submodule.span ℝ (Set.range T), ∀ u₁ ∈ Submodule.span ℝ (Set.range T),
      Q ![u₀, u₁] ![u₀, u₁] = c * (frobNormSq u₀ + frobNormSq u₁) := by
  let gAlg := Submodule.span ℝ (Set.range T)
  let in0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ]
      (Fin 2 → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    { toFun := fun X => ![X, 0]
      map_add' := fun X Y => by ext i; fin_cases i <;> simp
      map_smul' := fun r X => by ext i; fin_cases i <;> simp }
  let in1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ]
      (Fin 2 → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    { toFun := fun X => ![0, X]
      map_add' := fun X Y => by ext i; fin_cases i <;> simp
      map_smul' := fun r X => by ext i; fin_cases i <;> simp }
  let B0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ]
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun Y => (Q (in0 Y)).comp in0
      map_add' := fun Y₁ Y₂ => by
        ext Z; simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun r Y => by
        ext Z; simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul] }
  have hin0_mem : ∀ Y ∈ gAlg, ∀ i : Fin 2, in0 Y i ∈ gAlg := by
    intro Y hY i; fin_cases i
    · exact hY
    · exact gAlg.zero_mem
  have hin1_mem : ∀ Y ∈ gAlg, ∀ i : Fin 2, in1 Y i ∈ gAlg := by
    intro Y hY i; fin_cases i
    · exact gAlg.zero_mem
    · exact hY
  have hB0_symm : ∀ Y ∈ gAlg, ∀ Z ∈ gAlg, B0 Y Z = B0 Z Y :=
    fun Y hY Z hZ => hQ_symm (in0 Y) (in0 Z) (hin0_mem Y hY) (hin0_mem Z hZ)
  have hB0_ad : ∀ X ∈ gAlg, ∀ Y ∈ gAlg, ∀ Z ∈ gAlg, B0 (matAd X Y) Z + B0 Y (matAd X Z) = 0 := by
    intro X hX Y hY Z hZ
    have h1 := hQ_ad X hX (in0 Y) (in0 Z) (hin0_mem Y hY) (hin0_mem Z hZ)
    have h0Y : (fun i => matAd X (in0 Y i)) = in0 (matAd X Y) := by
      ext i; fin_cases i <;> simp [in0, matAd_zero_right_30b]
    have h0Z : (fun i => matAd X (in0 Z i)) = in0 (matAd X Z) := by
      ext i; fin_cases i <;> simp [in0, matAd_zero_right_30b]
    simpa only [B0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, h0Y, h0Z] using h1
  rcases ad_invariant_symmetric_bilinear_eq_smul_frobInner M T hskew horth hclosed hsimple B0
      hB0_symm hB0_ad with ⟨c, hc⟩
  refine ⟨c, fun u₀ hu₀ u₁ hu₁ => ?_⟩
  have hsplit : ![u₀, u₁] = in0 u₀ + in1 u₁ := by ext i; fin_cases i <;> simp [in0, in1]
  have hsplit_neg : ![-u₀, u₁] = -(in0 u₀) + in1 u₁ := by ext i; fin_cases i <;> simp [in0, in1]
  have hcross_symm : Q (in1 u₁) (in0 u₀) = Q (in0 u₀) (in1 u₁) :=
    hQ_symm (in1 u₁) (in0 u₀) (hin1_mem u₁ hu₁) (hin0_mem u₀ hu₀)
  have hexp_pos : Q ![u₀, u₁] ![u₀, u₁] =
      Q (in0 u₀) (in0 u₀) + 2 * Q (in0 u₀) (in1 u₁) + Q (in1 u₁) (in1 u₁) := by
    rw [hsplit, LinearMap.map_add Q, LinearMap.add_apply, map_add, map_add, hcross_symm]
    ring
  have hexp_neg : Q ![-u₀, u₁] ![-u₀, u₁] =
      Q (in0 u₀) (in0 u₀) - 2 * Q (in0 u₀) (in1 u₁) + Q (in1 u₁) (in1 u₁) := by
    rw [hsplit_neg, LinearMap.map_add Q, LinearMap.add_apply, map_add, map_add,
      LinearMap.map_neg Q, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, map_neg, hcross_symm]
    ring
  have hcross0 : Q (in0 u₀) (in1 u₁) = 0 := by
    have := hQ_refl u₀ u₁ hu₀ hu₁; linarith
  have hdiag1 : Q (in1 u₁) (in1 u₁) = Q (in0 u₁) (in0 u₁) := by
    have hrot := hQ_rot u₁ 0 hu₁ gAlg.zero_mem
    have h1 : ![-0, u₁] = in1 u₁ := by ext i; fin_cases i <;> simp [in1]
    have h2 : ![u₁, 0] = in0 u₁ := by ext i; fin_cases i <;> simp [in0]
    have hneg0 : ![- (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), u₁] = in1 u₁ := by
      ext i; fin_cases i <;> simp [in1]
    rw [hneg0, h2] at hrot
    exact hrot
  have h00 : Q (in0 u₀) (in0 u₀) = c * frobNormSq u₀ := hc u₀ hu₀ u₀ hu₀
  have h11 : Q (in0 u₁) (in0 u₁) = c * frobNormSq u₁ := hc u₁ hu₁ u₁ hu₁
  rw [hexp_pos, hcross0, hdiag1, h00, h11]; ring

/-- Evenness of the Haar coordinate Jacobian determinant `det (dexpBasisMat T (-X) t)` (`v1.tex:1049`). -/
public theorem dexpBasisMat_det_neg (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hX : X ∈ Submodule.span ℝ (Set.range T)) (t : ℝ) :
    (dexpBasisMat T (-X) t).det = (dexpBasisMat T X t).det := by
  have hXskew : Xᴴ = -X := span_skew_30b T hskew X hX
  have had_skew : (adBasisMat T X)ᵀ = -adBasisMat T X := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, adBasisMat]
    rw [frobInner_symm_30b, frobInner_matAd_skew X (T a) (T b) hXskew, frobInner_symm_30b]
  have had_neg : adBasisMat T (-X) = -adBasisMat T X := by
    ext a b
    simp only [Matrix.neg_apply, adBasisMat, matAd_neg_left_30b]
    unfold frobInner; rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  have hser : dexpSeries M.dim (-adBasisMat T X) t = dexpSeries M.dim (adBasisMat T X) (-t) := by
    unfold dexpSeries
    congr 1; funext k
    have hneg_pow : (-adBasisMat T X) ^ k = ((-1 : ℝ) ^ k) • (adBasisMat T X) ^ k := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_neg, smul_neg, ← neg_smul,
          neg_eq_neg_one_mul, mul_comm (-1 : ℝ) ((-1 : ℝ) ^ m), ← pow_succ, ← pow_succ]
    rw [hneg_pow, smul_smul, neg_neg]
    congr 1
    have hpow : (-t) ^ k = (-1 : ℝ) ^ k * t ^ k := by rw [← mul_pow]; ring_nf
    have hsq1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc ((-t) ^ k / ((k + 1).factorial : ℝ)) * (-1 : ℝ) ^ k
        = (t ^ k / ((k + 1).factorial : ℝ)) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [hpow]; ring
      _ = t ^ k / ((k + 1).factorial : ℝ) := by rw [hsq1, mul_one]
  unfold dexpBasisMat
  rw [had_neg, hser]
  exact dexpSeries_det_even (adBasisMat T X) had_skew t

private lemma exp_neg_eq_conjTranspose_30b {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) :
    NormedSpace.exp (-X) = (NormedSpace.exp X)ᴴ := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  have h1 : NormedSpace.exp (-X) = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • (-X) ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℂ) (-X)
  have h2 : NormedSpace.exp X = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • X ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℂ) X
  have hct_cont : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hs : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℂ) X).congr fun n => by simp
  have hhs := hs.hasSum
  have hct_sum : HasSum (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • X ^ n)ᴴ) (NormedSpace.exp X)ᴴ := by
    rw [h2]
    let fL : Matrix (Fin N) (Fin N) ℂ →+ Matrix (Fin N) (Fin N) ℂ :=
      { toFun := fun A => Aᴴ
        map_zero' := Matrix.conjTranspose_zero
        map_add' := Matrix.conjTranspose_add }
    exact hhs.map fL hct_cont
  have hterm : ∀ n : ℕ, (((n.factorial : ℂ)⁻¹) • X ^ n)ᴴ = ((n.factorial : ℂ)⁻¹) • (-X) ^ n := by
    intro n
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, hX]
    congr 1
    rw [Complex.star_def, map_inv₀, Complex.conj_natCast]
  simp_rw [hterm] at hct_sum
  rw [h1, hct_sum.tsum_eq]

/-- Ambient inner-product and chord-distance parity under `X ↦ -X` (`v1.tex:1191–1194`). -/
public theorem frobInner_exp_neg_eq {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    frobInner (NormedSpace.exp (-X)) (NormedSpace.exp (-Y)) =
      frobInner (NormedSpace.exp X) (NormedSpace.exp Y) ∧
    frobNormSq (NormedSpace.exp (-X) - NormedSpace.exp (-Y)) =
      frobNormSq (NormedSpace.exp X - NormedSpace.exp Y) := by
  rw [exp_neg_eq_conjTranspose_30b X hX, exp_neg_eq_conjTranspose_30b Y hY]
  have hinner : ∀ A B : Matrix (Fin N) (Fin N) ℂ, frobInner Aᴴ Bᴴ = frobInner A B := by
    intro A B
    unfold frobInner
    rw [Matrix.conjTranspose_conjTranspose]
    have h : (A * Bᴴ).trace = (Bᴴ * A).trace := Matrix.trace_mul_comm A Bᴴ
    rw [h]
    exact frobInner_symm_30b B A
  refine ⟨hinner _ _, ?_⟩
  unfold frobNormSq
  rw [← Matrix.conjTranspose_sub]
  exact hinner _ _

/-! ### 2. Horizontal-then-Vertical Path Counting, Linear & Quadratic Projection Bounds,
Normal Orthogonality, and Block Poincaré (`v1.tex:930–945, 1022, 1170–1175`) -/

/-- Horizontal-then-vertical path sum between `p, q ∈ Fin L × Fin L` for arbitrary edge weights. -/
noncomputable def blockHVPathSum {L : ℕ}
    (hEdge : Fin (L - 1) → Fin L → ℝ) (vEdge : Fin L → Fin (L - 1) → ℝ)
    (p q : Fin L × Fin L) : ℝ :=
  (∑ k : Fin (L - 1), if min p.1.1 q.1.1 ≤ k.1 ∧ k.1 < max p.1.1 q.1.1 then hEdge k p.2 else 0) +
  (∑ k : Fin (L - 1), if min p.2.1 q.2.1 ≤ k.1 ∧ k.1 < max p.2.1 q.2.1 then vEdge q.1 k else 0)

/-- Total internal edge chord sum `∑_{e ⊂ Y} r_e` on an `L × L` block `Fin L × Fin L`. -/
noncomputable def blockEdgeChordSum (M : PCMGroupRep) {L : ℕ}
    (cfg : (Fin L × Fin L) → M.G) : ℝ :=
  (∑ k : Fin (L - 1), ∑ j : Fin L,
      M.chordDist (cfg (⟨k.1, by omega⟩, j)) (cfg (⟨k.1 + 1, by omega⟩, j))) +
  (∑ i : Fin L, ∑ k : Fin (L - 1),
      M.chordDist (cfg (i, ⟨k.1, by omega⟩)) (cfg (i, ⟨k.1 + 1, by omega⟩)))

/-- Total unnormalized internal squared gradient `‖du‖²` on an `L × L` block for a scalar field. -/
noncomputable def blockScalarSqGrad {L : ℕ} (u : (Fin L × Fin L) → ℝ) : ℝ :=
  (∑ k : Fin (L - 1), ∑ j : Fin L,
      (u (⟨k.1 + 1, by omega⟩, j) - u (⟨k.1, by omega⟩, j)) ^ 2) +
  (∑ i : Fin L, ∑ k : Fin (L - 1),
      (u (i, ⟨k.1 + 1, by omega⟩) - u (i, ⟨k.1, by omega⟩)) ^ 2)

/-- Each internal edge of `Fin L × Fin L` lies on at most `L³` horizontal-then-vertical paths
between ordered pairs `(p, q) ∈ (Fin L × Fin L)²` (`v1.tex:936`). -/
public theorem blockHVPathSum_double_sum_le {L : ℕ}
    (hEdge : Fin (L - 1) → Fin L → ℝ) (vEdge : Fin L → Fin (L - 1) → ℝ)
    (hh : ∀ k j, 0 ≤ hEdge k j) (hv : ∀ i k, 0 ≤ vEdge i k) :
    ∑ p : Fin L × Fin L, ∑ q : Fin L × Fin L, blockHVPathSum hEdge vEdge p q ≤
      (L : ℝ) ^ 3 * ((∑ k : Fin (L - 1), ∑ j : Fin L, hEdge k j) +
        (∑ i : Fin L, ∑ k : Fin (L - 1), vEdge i k)) := by
  unfold blockHVPathSum
  simp_rw [Finset.sum_add_distrib]
  rw [mul_add]
  refine add_le_add ?_ ?_
  · -- Horizontal part: fix `k : Fin (L - 1)` and `j₁ : Fin L`; `(i₁, i₂, j₂)` has `≤ L³` choices
    calc ∑ p : Fin L × Fin L, ∑ q : Fin L × Fin L,
            ∑ k : Fin (L - 1), (if min p.1.1 q.1.1 ≤ k.1 ∧ k.1 < max p.1.1 q.1.1 then hEdge k p.2 else 0)
        ≤ ∑ p : Fin L × Fin L, ∑ q : Fin L × Fin L, ∑ k : Fin (L - 1), hEdge k p.2 := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_rfl
          · exact hh k p.2
      _ = (L : ℝ) ^ 3 * ∑ k : Fin (L - 1), ∑ j : Fin L, hEdge k j := by
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_fin]
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          push_cast; ring
  · -- Vertical part: fix `i₂ : Fin L` and `k : Fin (L - 1)`; `(i₁, j₁, j₂)` has `≤ L³` choices
    calc ∑ p : Fin L × Fin L, ∑ q : Fin L × Fin L,
            ∑ k : Fin (L - 1), (if min p.2.1 q.2.1 ≤ k.1 ∧ k.1 < max p.2.1 q.2.1 then vEdge q.1 k else 0)
        ≤ ∑ p : Fin L × Fin L, ∑ q : Fin L × Fin L, ∑ k : Fin (L - 1), vEdge q.1 k := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_rfl
          · exact hv q.1 k
      _ = (L : ℝ) ^ 3 * ∑ i : Fin L, ∑ k : Fin (L - 1), vEdge i k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
            Fintype.sum_prod_type]
          have hinner : ∀ i : Fin L,
              ∑ _j : Fin L, ∑ k : Fin (L - 1), vEdge i k = (L : ℝ) * ∑ k : Fin (L - 1), vEdge i k := by
            intro i; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
          simp_rw [hinner, ← Finset.mul_sum]
          push_cast; ring

/-- 1D telescoping triangle inequality on `Fin L` for any real-valued symmetric subadditive distance. -/
private lemma seg_triangle_1d {L : ℕ} (d : Fin L → Fin L → ℝ)
    (hd_self : ∀ a, d a a = 0) (hd_symm : ∀ a b, d a b = d b a)
    (hd_tri : ∀ a b c, d a c ≤ d a b + d b c) (a b : Fin L) :
    d a b ≤ ∑ k : Fin (L - 1),
      if min a.1 b.1 ≤ k.1 ∧ k.1 < max a.1 b.1 then
        d ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
      else 0 := by
  have hle_case : ∀ (x y : Fin L), x.1 ≤ y.1 →
      d x y ≤ ∑ k : Fin (L - 1),
        if x.1 ≤ k.1 ∧ k.1 < y.1 then d ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ else 0 := by
    intro x y hxy
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hxy
    induction m generalizing y with
    | zero =>
      have hyx : y = x := Fin.ext (by omega)
      subst hyx
      rw [hd_self]
      refine Finset.sum_nonneg fun k _ => ?_
      split_ifs with h
      · omega
      · exact le_rfl
    | succ m ih =>
      have hy_lt : y.1 < L := y.isLt
      let z : Fin L := ⟨x.1 + m, by omega⟩
      have hz_lt : z.1 < L - 1 := by dsimp [z]; omega
      let kz : Fin (L - 1) := ⟨z.1, hz_lt⟩
      have hz_eq : (⟨kz.1, by omega⟩ : Fin L) = z := Fin.ext rfl
      have hy_eq : (⟨kz.1 + 1, by omega⟩ : Fin L) = y := Fin.ext (by dsimp [kz, z]; omega)
      have hrec := ih z (by dsimp [z]; omega) (by dsimp [z])
      have htri := hd_tri x z y
      have hsum_split :
          (∑ k : Fin (L - 1),
            if x.1 ≤ k.1 ∧ k.1 < y.1 then d ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ else 0) =
          (∑ k : Fin (L - 1),
            if x.1 ≤ k.1 ∧ k.1 < z.1 then d ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ else 0) +
          d z y := by
        have hstep : ∀ k : Fin (L - 1),
            (if x.1 ≤ k.1 ∧ k.1 < y.1 then d ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ else 0) =
            (if x.1 ≤ k.1 ∧ k.1 < z.1 then d ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ else 0) +
            (if k = kz then d z y else 0) := by
          intro k
          by_cases hk : k = kz
          · subst hk
            have h1 : x.1 ≤ kz.1 ∧ kz.1 < y.1 := by dsimp [kz, z]; omega
            have h2 : ¬(kz.1 < z.1) := by dsimp [kz, z]; omega
            simp [h1, h2, hz_eq, hy_eq]
          · have hne : k.1 ≠ z.1 := fun h => hk (Fin.ext h)
            have hiff : (x.1 ≤ k.1 ∧ k.1 < y.1) ↔ (x.1 ≤ k.1 ∧ k.1 < z.1) := by
              dsimp [z] at hne ⊢; omega
            by_cases hcond : x.1 ≤ k.1 ∧ k.1 < z.1
            · simp [hiff.mpr hcond, hcond, hk]
            · simp [mt hiff.mp hcond, hcond, hk]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsum_split]; linarith
  rcases le_total a.1 b.1 with hab | hba
  · simpa [min_eq_left hab, max_eq_right hab] using hle_case a b hab
  · rw [hd_symm a b, min_eq_right hba, max_eq_left hba]
    exact hle_case b a hba

private lemma chordDist_symm_30b (M : PCMGroupRep) (u v : M.G) :
    M.chordDist u v = M.chordDist v u := by
  unfold PCMGroupRep.chordDist
  congr 1
  have h : M.ρ u - M.ρ v = -(M.ρ v - M.ρ u) := by abel
  rw [h]; unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private lemma chordDist_tri_30b (M : PCMGroupRep) (u v w : M.G) :
    M.chordDist u w ≤ M.chordDist u v + M.chordDist v w := by
  unfold PCMGroupRep.chordDist
  have h : M.ρ u - M.ρ w = (M.ρ u - M.ρ v) + (M.ρ v - M.ρ w) := by abel
  rw [h]
  exact frobNorm_add_le_30b _ _

private lemma chordDist_self_30b (M : PCMGroupRep) (u : M.G) : M.chordDist u u = 0 := by
  unfold PCMGroupRep.chordDist frobNormSq frobInner; simp

/-- Pairwise chord bound along the horizontal-then-vertical path on `Fin L × Fin L`. -/
public lemma chordDist_le_blockHVPathSum (M : PCMGroupRep) {L : ℕ}
    (cfg : (Fin L × Fin L) → M.G) (p q : Fin L × Fin L) :
    M.chordDist (cfg p) (cfg q) ≤
      blockHVPathSum
        (fun k j => M.chordDist (cfg (⟨k.1, by omega⟩, j)) (cfg (⟨k.1 + 1, by omega⟩, j)))
        (fun i k => M.chordDist (cfg (i, ⟨k.1, by omega⟩)) (cfg (i, ⟨k.1 + 1, by omega⟩)))
        p q := by
  have h1 := chordDist_tri_30b M (cfg p) (cfg (q.1, p.2)) (cfg q)
  have hH := seg_triangle_1d (fun i₁ i₂ => M.chordDist (cfg (i₁, p.2)) (cfg (i₂, p.2)))
    (fun i => chordDist_self_30b M _) (fun i₁ i₂ => chordDist_symm_30b M _ _)
    (fun i₁ i₂ i₃ => chordDist_tri_30b M _ _ _) p.1 q.1
  have hV := seg_triangle_1d (fun j₁ j₂ => M.chordDist (cfg (q.1, j₁)) (cfg (q.1, j₂)))
    (fun j => chordDist_self_30b M _) (fun j₁ j₂ => chordDist_symm_30b M _ _)
    (fun j₁ j₂ j₃ => chordDist_tri_30b M _ _ _) p.2 q.2
  unfold blockHVPathSum
  linarith

/-- Linear block-mean projection chord bound (`v1.tex:930–939`, `eq:block-mean-cost` #1):
for ANY `GroupObsSpec M L` (`L ≥ 1`) and ANY configuration `cfg : Fin L × Fin L → M.G`,
with the `L`-independent constant `C_lin = max 1 (2 √(M.repDim) / spec.δ) * spec.C_wt²`,
BOTH the nearest-point projection `u = spec.proj (blockMatrixMean M spec cfg)` (inside the tube)
AND any tagged choice `u : M.G` (outside the tube) satisfy
`‖m_Y - ρ(u)‖_HS ≤ (C_lin / L) * ∑_{e ⊂ Y} r_e`. -/
public theorem block_mean_linear_chord_bound (M : PCMGroupRep) {L : ℕ} (hL : 1 ≤ L)
    (spec : GroupObsSpec M L) (cfg : (Fin L × Fin L) → M.G) :
    let C_lin : ℝ := max 1 (2 * Real.sqrt (M.repDim : ℝ) / spec.δ) * spec.C_wt ^ 2
    let mY := blockMatrixMean M spec cfg
    (∀ z : Fin L × Fin L,
      Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) ≤
        ∑ p : Fin L × Fin L, spec.b_wt p * M.chordDist (cfg p) (cfg z)) ∧
    (∑ z : Fin L × Fin L, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) ≤
      (spec.C_wt ^ 2 / (L : ℝ)) * blockEdgeChordSum M cfg) ∧
    (inObsTube M spec cfg →
      Real.sqrt (frobNormSq (mY - M.ρ (spec.proj mY))) ≤
        (C_lin / (L : ℝ)) * blockEdgeChordSum M cfg) ∧
    (¬inObsTube M spec cfg → ∀ u : M.G,
      Real.sqrt (frobNormSq (mY - M.ρ u)) ≤
        (C_lin / (L : ℝ)) * blockEdgeChordSum M cfg) := by
  intro C_lin mY
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpt : ∀ z : Fin L × Fin L,
      Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) ≤
        ∑ p : Fin L × Fin L, spec.b_wt p * M.chordDist (cfg p) (cfg z) := by
    intro z
    have hrew : mY - M.ρ (cfg z) =
        ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (M.ρ (cfg p) - M.ρ (cfg z)) := by
      dsimp only [mY, blockMatrixMean]
      have h1 : M.ρ (cfg z) = ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • M.ρ (cfg z) := by
        rw [← Finset.sum_smul]
        have hsumc : (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ)) = 1 := by
          rw [← Complex.ofReal_sum, spec.hb_sum, Complex.ofReal_one]
        rw [hsumc, one_smul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => (smul_sub _ _ _).symm
    rw [hrew]
    calc Real.sqrt (frobNormSq (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (M.ρ (cfg p) - M.ρ (cfg z))))
        ≤ ∑ p : Fin L × Fin L,
            Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • (M.ρ (cfg p) - M.ρ (cfg z)))) :=
          frobNorm_sum_le_30b _ _
      _ = ∑ p : Fin L × Fin L, spec.b_wt p * M.chordDist (cfg p) (cfg z) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [frobNorm_smul_real_30b, abs_of_nonneg (spec.hb_nonneg p)]
          rfl
  have havg : ∑ z : Fin L × Fin L, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) ≤
      (spec.C_wt ^ 2 / (L : ℝ)) * blockEdgeChordSum M cfg := by
    have h1 : ∑ z : Fin L × Fin L, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) ≤
        ∑ p : Fin L × Fin L, ∑ z : Fin L × Fin L,
          spec.b_wt p * spec.b_wt z * M.chordDist (cfg p) (cfg z) := by
      calc ∑ z, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (cfg z)))
          ≤ ∑ z, spec.b_wt z * ∑ p, spec.b_wt p * M.chordDist (cfg p) (cfg z) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (spec.hb_nonneg z)
        _ = ∑ z, ∑ p, spec.b_wt p * spec.b_wt z * M.chordDist (cfg p) (cfg z) :=
            Finset.sum_congr rfl fun z _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ = ∑ p, ∑ z, spec.b_wt p * spec.b_wt z * M.chordDist (cfg p) (cfg z) := Finset.sum_comm
    have h2 : ∑ p : Fin L × Fin L, ∑ z : Fin L × Fin L,
          spec.b_wt p * spec.b_wt z * M.chordDist (cfg p) (cfg z) ≤
        (spec.C_wt / (L : ℝ) ^ 2) ^ 2 *
          ∑ p : Fin L × Fin L, ∑ z : Fin L × Fin L, M.chordDist (cfg p) (cfg z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hcd_nn : 0 ≤ M.chordDist (cfg p) (cfg z) := Real.sqrt_nonneg _
      have hbpz : spec.b_wt p * spec.b_wt z ≤ (spec.C_wt / (L : ℝ) ^ 2) ^ 2 := by
        rw [sq]
        exact mul_le_mul (spec.hb_upper p) (spec.hb_upper z) (spec.hb_nonneg z)
          (div_nonneg spec.hC_wt_pos.le (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right hbpz hcd_nn
    have h3 : ∑ p : Fin L × Fin L, ∑ z : Fin L × Fin L, M.chordDist (cfg p) (cfg z) ≤
        (L : ℝ) ^ 3 * blockEdgeChordSum M cfg := by
      let hE : Fin (L - 1) → Fin L → ℝ :=
        fun k j => M.chordDist (cfg (⟨k.1, by omega⟩, j)) (cfg (⟨k.1 + 1, by omega⟩, j))
      let vE : Fin L → Fin (L - 1) → ℝ :=
        fun i k => M.chordDist (cfg (i, ⟨k.1, by omega⟩)) (cfg (i, ⟨k.1 + 1, by omega⟩))
      have h3a : ∑ p : Fin L × Fin L, ∑ z : Fin L × Fin L, M.chordDist (cfg p) (cfg z) ≤
          ∑ p : Fin L × Fin L, ∑ z : Fin L × Fin L, blockHVPathSum hE vE p z :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun z _ =>
          chordDist_le_blockHVPathSum M cfg p z
      have h3b : ∑ p : Fin L × Fin L, ∑ z : Fin L × Fin L, blockHVPathSum hE vE p z ≤
          (L : ℝ) ^ 3 * ((∑ k : Fin (L - 1), ∑ j : Fin L, hE k j) +
            (∑ i : Fin L, ∑ k : Fin (L - 1), vE i k)) :=
        blockHVPathSum_double_sum_le hE vE (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
      exact h3a.trans h3b
    have hcomb : (spec.C_wt / (L : ℝ) ^ 2) ^ 2 * ((L : ℝ) ^ 3 * blockEdgeChordSum M cfg) =
        (spec.C_wt ^ 2 / (L : ℝ)) * blockEdgeChordSum M cfg := by
      field_simp [hL_pos.ne']
    have hcoef_nn : 0 ≤ (spec.C_wt / (L : ℝ) ^ 2) ^ 2 := sq_nonneg _
    calc ∑ z, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (cfg z)))
        ≤ (spec.C_wt / (L : ℝ) ^ 2) ^ 2 * ∑ p, ∑ z, M.chordDist (cfg p) (cfg z) := h1.trans h2
      _ ≤ (spec.C_wt / (L : ℝ) ^ 2) ^ 2 * ((L : ℝ) ^ 3 * blockEdgeChordSum M cfg) :=
          mul_le_mul_of_nonneg_left h3 hcoef_nn
      _ = (spec.C_wt ^ 2 / (L : ℝ)) * blockEdgeChordSum M cfg := hcomb
  have hsum_nn : 0 ≤ blockEdgeChordSum M cfg :=
    add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  refine ⟨hpt, havg, ?_, ?_⟩
  · -- Case 1: Inside the tube
    intro htube
    have hnear : ∀ z : Fin L × Fin L,
        Real.sqrt (frobNormSq (mY - M.ρ (spec.proj mY))) ≤
          Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) :=
      fun z => Real.sqrt_le_sqrt (spec.proj_nearest mY htube (cfg z))
    have hle_avg : Real.sqrt (frobNormSq (mY - M.ρ (spec.proj mY))) ≤
        ∑ z : Fin L × Fin L, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) := by
      calc Real.sqrt (frobNormSq (mY - M.ρ (spec.proj mY)))
          = (∑ z : Fin L × Fin L, spec.b_wt z) * Real.sqrt (frobNormSq (mY - M.ρ (spec.proj mY))) := by
            rw [spec.hb_sum, one_mul]
        _ = ∑ z : Fin L × Fin L, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (spec.proj mY))) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ z : Fin L × Fin L, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hnear z) (spec.hb_nonneg z)
    have hCge : spec.C_wt ^ 2 ≤ C_lin := by
      dsimp only [C_lin]
      have h1 : (1 : ℝ) ≤ max 1 (2 * Real.sqrt (M.repDim : ℝ) / spec.δ) := le_max_left _ _
      nlinarith [sq_nonneg spec.C_wt]
    calc Real.sqrt (frobNormSq (mY - M.ρ (spec.proj mY)))
        ≤ (spec.C_wt ^ 2 / (L : ℝ)) * blockEdgeChordSum M cfg := hle_avg.trans havg
      _ ≤ (C_lin / (L : ℝ)) * blockEdgeChordSum M cfg :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCge hL_pos.le) hsum_nn
  · -- Case 2: Outside the tube (bounded diameter paid by `dist ≥ δ`)
    intro hnot u
    have hdiam : Real.sqrt (frobNormSq (mY - M.ρ u)) ≤ 2 * Real.sqrt (M.repDim : ℝ) := by
      have hsub : mY - M.ρ u = mY + (-M.ρ u) := by abel
      have htri : Real.sqrt (frobNormSq (mY - M.ρ u)) ≤
          Real.sqrt (frobNormSq mY) + Real.sqrt (frobNormSq (M.ρ u)) := by
        rw [hsub]
        have hneg : frobNormSq (-M.ρ u) = frobNormSq (M.ρ u) := by
          unfold frobNormSq frobInner
          rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        simpa [hneg] using frobNorm_add_le_30b mY (-M.ρ u)
      have hmY_le : Real.sqrt (frobNormSq mY) ≤ Real.sqrt (M.repDim : ℝ) := by
        dsimp only [mY, blockMatrixMean]
        calc Real.sqrt (frobNormSq (∑ p, (spec.b_wt p : ℂ) • M.ρ (cfg p)))
            ≤ ∑ p, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • M.ρ (cfg p))) :=
              frobNorm_sum_le_30b _ _
          _ = ∑ p, spec.b_wt p * Real.sqrt (M.repDim : ℝ) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [frobNorm_smul_real_30b, abs_of_nonneg (spec.hb_nonneg p),
                frobNormSq_unitary_eq_30b (M.ρ (cfg p)) (M.ρ_unitary (cfg p))]
          _ = (∑ p, spec.b_wt p) * Real.sqrt (M.repDim : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = Real.sqrt (M.repDim : ℝ) := by rw [spec.hb_sum, one_mul]
      have hu_eq : Real.sqrt (frobNormSq (M.ρ u)) = Real.sqrt (M.repDim : ℝ) := by
        rw [frobNormSq_unitary_eq_30b (M.ρ u) (M.ρ_unitary u)]
      linarith
    have hδ_le_z : ∀ z : Fin L × Fin L,
        spec.δ ≤ Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) := by
      intro z
      have hge : spec.δ ^ 2 ≤ frobNormSq (mY - M.ρ (cfg z)) := by
        by_contra hlt
        exact hnot ⟨cfg z, lt_of_not_ge hlt⟩
      exact (Real.sqrt_sq spec.hδ_pos.le).symm.trans_le (Real.sqrt_le_sqrt hge)
    have hδ_le_avg : spec.δ ≤ (spec.C_wt ^ 2 / (L : ℝ)) * blockEdgeChordSum M cfg := by
      have h1 : spec.δ ≤ ∑ z, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) := by
        calc spec.δ = (∑ z, spec.b_wt z) * spec.δ := by rw [spec.hb_sum, one_mul]
          _ = ∑ z, spec.b_wt z * spec.δ := Finset.sum_mul _ _ _
          _ ≤ ∑ z, spec.b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (cfg z))) :=
              Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hδ_le_z z) (spec.hb_nonneg z)
      exact h1.trans havg
    have hfac_le : 2 * Real.sqrt (M.repDim : ℝ) / spec.δ * spec.C_wt ^ 2 ≤ C_lin := by
      dsimp only [C_lin]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    calc Real.sqrt (frobNormSq (mY - M.ρ u))
        ≤ 2 * Real.sqrt (M.repDim : ℝ) := hdiam
      _ = (2 * Real.sqrt (M.repDim : ℝ) / spec.δ) * spec.δ := by field_simp [spec.hδ_pos.ne']
      _ ≤ (2 * Real.sqrt (M.repDim : ℝ) / spec.δ) *
            ((spec.C_wt ^ 2 / (L : ℝ)) * blockEdgeChordSum M cfg) :=
          mul_le_mul_of_nonneg_left hδ_le_avg (div_nonneg (by positivity) spec.hδ_pos.le)
      _ = ((2 * Real.sqrt (M.repDim : ℝ) / spec.δ * spec.C_wt ^ 2) / (L : ℝ)) *
            blockEdgeChordSum M cfg := by ring
      _ ≤ (C_lin / (L : ℝ)) * blockEdgeChordSum M cfg :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfac_le hL_pos.le) hsum_nn

/-- Elementary second-order remainder bound for matrix exponential in Frobenius norm on the
unit operator-norm ball `‖X‖ ≤ 1`: `‖exp X - (1 + X)‖_HS ≤ 3 * N * ‖X‖²`. -/
private lemma frobNorm_exp_sub_one_sub_le_unit {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (hX_le : @Norm.norm (Matrix (Fin N) (Fin N) ℂ)
      (Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)).toNorm X ≤ 1) :
    Real.sqrt (frobNormSq (NormedSpace.exp X - (1 + X))) ≤
      3 * (N : ℝ) * (@Norm.norm (Matrix (Fin N) (Fin N) ℂ)
        (Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)).toNorm X) ^ 2 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  have hfrob_le_linfty : ∀ A : Matrix (Fin N) (Fin N) ℂ,
      Real.sqrt (frobNormSq A) ≤ (N : ℝ) * ‖A‖ := by
    intro A
    have hsq : frobNormSq A ≤ ((N : ℝ) * ‖A‖) ^ 2 := by
      have hentry : ∀ i j : Fin N, (A i j).re ^ 2 + (A i j).im ^ 2 ≤ ‖A‖ ^ 2 := by
        intro i j
        have h1 : ‖A i j‖ ≤ ‖A‖ := by
          have ha : ‖A i j‖ ≤ ∑ c : Fin N, ‖A i c‖ :=
            Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
          have hb : ∑ c : Fin N, ‖A i c‖ ≤ ‖A‖ := by
            rw [Matrix.linfty_opNorm_def]
            have hsup : (∑ c : Fin N, ‖A i c‖₊) ≤
                Finset.univ.sup (fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) :=
              Finset.le_sup (f := fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) (Finset.mem_univ i)
            simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
          linarith
        have h2 : ‖A i j‖ ^ 2 = (A i j).re ^ 2 + (A i j).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [← h2]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      unfold frobNormSq frobInner
      rw [Matrix.trace, Complex.re_sum]
      calc ∑ i : Fin N, (Matrix.diag (Aᴴ * A) i).re
          = ∑ i : Fin N, ∑ k : Fin N, ((A k i).re ^ 2 + (A k i).im ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
              Complex.conj_re, Complex.conj_im]
            ring
        _ ≤ ∑ _i : Fin N, ∑ _k : Fin N, ‖A‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hentry k i
        _ = ((N : ℝ) * ‖A‖) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg A)))
  -- Direct tail bound on `exp X - (1 + X) = ∑' k, ((k + 2)!⁻¹) • X^(k + 2)`
  have hop : ‖NormedSpace.exp X - (1 + X)‖ ≤ 3 * ‖X‖ ^ 2 := by
    have hs : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) :=
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) X).congr fun n => by simp
    have hexp_eq : NormedSpace.exp X = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • X ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℂ) X
    have hsplit : NormedSpace.exp X - (1 + X) =
        ∑' k : ℕ, ((((k + 2).factorial : ℂ)⁻¹)) • X ^ (k + 2) := by
      have h2 := hs.sum_add_tsum_nat_add 2
      have hsum2 : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹) • X ^ i = 1 + X := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_one,
          inv_one, one_smul]
      rw [hsum2, ← hexp_eq] at h2
      exact sub_eq_of_eq_add' h2.symm
    have hsum_maj : Summable (fun k : ℕ => ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹)) :=
      (Real.summable_pow_div_factorial 1).congr (fun k => by simp [div_eq_mul_inv]) |>.mul_left _
    have hterm_bd : ∀ k : ℕ,
        ‖((((k + 2).factorial : ℂ)⁻¹)) • X ^ (k + 2)‖ ≤ ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹) := by
      intro k
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have hpow1 : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_le' X (by omega)
      have hpow2 : ‖X‖ ^ (k + 2) ≤ ‖X‖ ^ 2 := by
        rw [pow_add]
        have hk_le : ‖X‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg X) hX_le
        nlinarith [sq_nonneg ‖X‖]
      have hfac_le : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hinv_le : (((k + 2).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
        inv_anti₀ hfac_pos hfac_le
      calc (((k + 2).factorial : ℝ)⁻¹) * ‖X ^ (k + 2)‖
          ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ 2 :=
            mul_le_mul hinv_le (hpow1.trans hpow2) (norm_nonneg _) (inv_nonneg.mpr hfac_pos.le)
        _ = ‖X‖ ^ 2 * (k.factorial : ℝ)⁻¹ := mul_comm _ _
    have htsum_norm : ‖∑' k : ℕ, ((((k + 2).factorial : ℂ)⁻¹)) • X ^ (k + 2)‖ ≤
        ∑' k : ℕ, ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹) := by
      have h1 := norm_tsum_le_tsum_norm (hs.comp_injective (add_left_injective 2) |>.norm)
      exact h1.trans (Summable.tsum_le_tsum hterm_bd
        (hs.comp_injective (add_left_injective 2) |>.norm) hsum_maj)
    have hsum_val : ∑' k : ℕ, ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹) = ‖X‖ ^ 2 * Real.exp 1 := by
      rw [tsum_mul_left]
      congr 1
      have h1 : Real.exp 1 = NormedSpace.exp (1 : ℝ) := congrFun Real.exp_eq_exp_ℝ 1
      rw [NormedSpace.exp_eq_tsum_div] at h1
      simpa [div_eq_mul_inv] using h1.symm
    rw [hsplit]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc ‖∑' k : ℕ, ((((k + 2).factorial : ℂ)⁻¹)) • X ^ (k + 2)‖
        ≤ ‖X‖ ^ 2 * Real.exp 1 := hsum_val ▸ htsum_norm
      _ ≤ ‖X‖ ^ 2 * 3 := mul_le_mul_of_nonneg_left he3 (sq_nonneg _)
      _ = 3 * ‖X‖ ^ 2 := mul_comm _ _
  calc Real.sqrt (frobNormSq (NormedSpace.exp X - (1 + X)))
      ≤ (N : ℝ) * ‖NormedSpace.exp X - (1 + X)‖ := hfrob_le_linfty _
    _ ≤ (N : ℝ) * (3 * ‖X‖ ^ 2) := mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg N)
    _ = 3 * (N : ℝ) * ‖X‖ ^ 2 := by ring

/-! ### 2(b). Quadratic Normal-Graph Bound & Normal Orthogonality -/

/-- Exact quadratic normal-graph bound (`v1.tex:930–945`, `eq:block-mean-cost` #2):
for any eligible simple model `M`, block size `L ≥ 1`, and `spec : GroupObsSpec M L`, there exists
a constant `C_L > 0` (depending only on `M, L, spec`) such that whenever ALL internal block chords
satisfy `r_e ≤ T` (`0 ≤ T`), BOTH the tube projection `u = spec.proj m_Y` (inside the tube) AND
any tagged choice `u : M.G` (outside the tube) satisfy `‖m_Y - ρ(u)‖_HS ≤ C_L * T²`. -/
public theorem block_mean_quadratic_normal_bound (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) {L : ℕ} (hL : 1 ≤ L) (spec : GroupObsSpec M L) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (cfg : (Fin L × Fin L) → M.G) (T : ℝ), 0 ≤ T →
        (∀ (k : Fin (L - 1)) (j : Fin L),
          M.chordDist (cfg (⟨k.1, by omega⟩, j)) (cfg (⟨k.1 + 1, by omega⟩, j)) ≤ T) →
        (∀ (i : Fin L) (k : Fin (L - 1)),
          M.chordDist (cfg (i, ⟨k.1, by omega⟩)) (cfg (i, ⟨k.1 + 1, by omega⟩)) ≤ T) →
        (inObsTube M spec cfg →
          Real.sqrt (frobNormSq (blockMatrixMean M spec cfg - M.ρ (spec.proj (blockMatrixMean M spec cfg)))) ≤
            C_L * T ^ 2) ∧
        (¬inObsTube M spec cfg → ∀ u : M.G,
          Real.sqrt (frobNormSq (blockMatrixMean M spec cfg - M.ρ u)) ≤ C_L * T ^ 2) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin M.repDim) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.repDim) (R := ℂ) (α := ℂ)
  rcases hM.has_orthonormal_lie_basis with ⟨Tb, hskew, horth, hexp, hspan, hclosed, _, _⟩
  rcases exists_local_exp_haar_chart M Tb hskew horth hexp hspan hclosed with
    ⟨r₀, hr₀_pos, W₀, hW₀_open, h1_W₀, ψ, expMap, _, _, _, hψ_contOn, _, hψ_one, _,
      hexpMap_spec, hmaps_ψ, _, hexpMap_ψ, _, _, _⟩
  -- Helper: coordinate matrix `Xcoord y = ∑ a, y_a • Tb a`
  let Xcoord : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun y => ∑ a : Fin M.dim, (y a : ℂ) • Tb a
  let K_T : ℝ := ∑ a : Fin M.dim, ‖Tb a‖
  have hK_T_nn : 0 ≤ K_T := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hX_frob : ∀ y : Fin M.dim → ℝ, frobNormSq (Xcoord y) = ∑ a : Fin M.dim, (y a) ^ 2 := by
    intro y
    unfold frobNormSq Xcoord
    rw [frobInner_sum_left_30b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_sum_right_30b, Finset.sum_eq_single a]
    · rw [frobInner_smul_left_30b, frobInner_smul_right_30b, horth a a]; simp [sq]
    · intro b _ hba; rw [frobInner_smul_left_30b, frobInner_smul_right_30b, horth a b]; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hX_linfty : ∀ y : Fin M.dim → ℝ,
      ‖Xcoord y‖ ≤ K_T * Real.sqrt (frobNormSq (Xcoord y)) := by
    intro y
    rw [hX_frob y]
    calc ‖Xcoord y‖
        ≤ ∑ a : Fin M.dim, ‖(y a : ℂ) • Tb a‖ := norm_sum_le _ _
      _ = ∑ a : Fin M.dim, |y a| * ‖Tb a‖ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ a : Fin M.dim, Real.sqrt (∑ b : Fin M.dim, (y b) ^ 2) * ‖Tb a‖ := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg (y b)) (Finset.mem_univ a))
      _ = K_T * Real.sqrt (∑ a : Fin M.dim, (y a) ^ 2) := by
          rw [← Finset.mul_sum, mul_comm]
  -- Choose `r₁ > 0` small enough so `‖y‖ < r₁` implies:
  -- (i) `‖Xcoord y‖ ≤ 1`, and (ii) `3 * M.repDim * K_T² * ‖Xcoord y‖_HS ≤ 1/2`.
  let M_exp : ℝ := 3 * ((M.repDim : ℝ) + 1) * (K_T + 1) ^ 2
  have hM_exp_pos : 0 < M_exp := by positivity
  let r₁ : ℝ := min r₀ (1 / (2 * M_exp * (Real.sqrt (M.dim : ℝ) + 1)))
  have hr₁_pos : 0 < r₁ := by positivity
  -- Open neighborhood `W₁ := W₀ ∩ ψ ⁻¹' Metric.ball 0 r₁` of `1 : M.G`
  let W₁ : Set M.G := W₀ ∩ ψ ⁻¹' Metric.ball 0 r₁
  have hW₁_open : IsOpen W₁ := by
    rw [isOpen_iff_mem_nhds]
    intro g ⟨hgW, hgB⟩
    have hcont_at : ContinuousAt ψ g := hψ_contOn.continuousAt (hW₀_open.mem_nhds hgW)
    exact Filter.inter_mem (hW₀_open.mem_nhds hgW)
      (hcont_at.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hgB))
  have h1_W₁ : (1 : M.G) ∈ W₁ := ⟨h1_W₀, by simp [hψ_one, hr₁_pos]⟩
  -- Compact-complement minimum gives a chord radius `r_s > 0` with `chordDist h 1 < r_s → h ∈ W₁`
  have hrs_exists : ∃ r_s : ℝ, 0 < r_s ∧ ∀ h : M.G, M.chordDist h 1 < r_s → h ∈ W₁ := by
    have hcont_cd : Continuous (fun h : M.G => M.chordDist h 1) := by
      unfold PCMGroupRep.chordDist frobNormSq frobInner
      have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
        continuous_pi fun i => continuous_pi fun j =>
          continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
      have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
        unfold Matrix.trace Matrix.diag
        exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
        (htr.comp (hct.matrix_mul continuous_id) |>.comp (M.ρ_continuous.sub continuous_const)))
    by_cases hcomp : W₁ᶜ.Nonempty
    · rcases hW₁_open.isClosed_compl.isCompact.exists_isMinOn hcomp hcont_cd.continuousOn with
        ⟨hmin, hhmin_c, hhmin⟩
      have hhmin_ne1 : hmin ≠ 1 := fun h => hhmin_c (h ▸ h1_W₁)
      have hpos : 0 < M.chordDist hmin 1 := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg _) ?_
        intro h0
        have hsq : frobNormSq (M.ρ hmin - M.ρ 1) = 0 := by
          have := Real.sq_sqrt (frobNormSq_nonneg_30b (M.ρ hmin - M.ρ 1))
          unfold PCMGroupRep.chordDist at h0; rw [← h0] at this; linarith
        exact hhmin_ne1 (M.ρ_faithful (sub_eq_zero.mp ((frobNormSq_eq_zero_iff_30b _).mp hsq)))
      refine ⟨M.chordDist hmin 1, hpos, fun h hh => ?_⟩
      by_contra hnot
      have hle : M.chordDist hmin 1 ≤ M.chordDist h 1 := hhmin hnot
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hcomp
      refine ⟨1, zero_lt_one, fun h _ => ?_⟩
      by_contra hnot
      have : h ∈ W₁ᶜ := hnot
      rw [hcomp] at this; exact this
  rcases hrs_exists with ⟨r_s, hr_s_pos, hrs_mem⟩
  -- For any `y ∈ Metric.ball 0 r₁`: `‖Xcoord y‖_HS ≤ √d * ‖y‖`, `‖Xcoord y‖ ≤ 1`,
  -- and `‖exp(Xcoord y) - 1 - Xcoord y‖_HS ≤ (1/2) * ‖Xcoord y‖_HS`!
  have hy_bounds : ∀ y : Fin M.dim → ℝ, ‖y‖ < r₁ →
      Real.sqrt (frobNormSq (Xcoord y)) ≤ Real.sqrt (M.dim : ℝ) * ‖y‖ ∧
      ‖Xcoord y‖ ≤ 1 ∧
      Real.sqrt (frobNormSq (NormedSpace.exp (Xcoord y) - (1 + Xcoord y))) ≤
        (1 / 2 : ℝ) * Real.sqrt (frobNormSq (Xcoord y)) := by
    intro y hy
    have hhs_le : Real.sqrt (frobNormSq (Xcoord y)) ≤ Real.sqrt (M.dim : ℝ) * ‖y‖ := by
      rw [hX_frob y]
      have hsum : ∑ a : Fin M.dim, (y a) ^ 2 ≤ (M.dim : ℝ) * ‖y‖ ^ 2 := by
        calc ∑ a : Fin M.dim, (y a) ^ 2
            ≤ ∑ _a : Fin M.dim, ‖y‖ ^ 2 := by
              refine Finset.sum_le_sum fun a _ => ?_
              have h1 : |y a| ≤ ‖y‖ := norm_le_pi_norm y a
              have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
              rwa [sq_abs] at h2
          _ = (M.dim : ℝ) * ‖y‖ ^ 2 := by simp
      calc Real.sqrt (∑ a : Fin M.dim, (y a) ^ 2)
          ≤ Real.sqrt ((M.dim : ℝ) * ‖y‖ ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (M.dim : ℝ) * ‖y‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg y)]
    have hr1_le : r₁ ≤ 1 / (2 * M_exp * (Real.sqrt (M.dim : ℝ) + 1)) := min_le_right _ _
    have hhs_small : Real.sqrt (frobNormSq (Xcoord y)) ≤ 1 / (2 * M_exp) := by
      have h1 : Real.sqrt (M.dim : ℝ) * ‖y‖ ≤ (Real.sqrt (M.dim : ℝ) + 1) * r₁ := by
        nlinarith [Real.sqrt_nonneg (M.dim : ℝ), norm_nonneg y]
      have h2 : (Real.sqrt (M.dim : ℝ) + 1) * r₁ ≤ 1 / (2 * M_exp) := by
        have hpos : 0 < Real.sqrt (M.dim : ℝ) + 1 := by positivity
        have h3 := mul_le_mul_of_nonneg_left hr1_le hpos.le
        have hsimp : (Real.sqrt (M.dim : ℝ) + 1) * (1 / (2 * M_exp * (Real.sqrt (M.dim : ℝ) + 1))) =
            1 / (2 * M_exp) := by field_simp [hpos.ne', hM_exp_pos.ne']
        linarith
      linarith
    have hK_le : K_T ≤ M_exp := by
      dsimp only [M_exp]
      have hN : (1 : ℝ) ≤ (M.repDim : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M.repDim]
      nlinarith [sq_nonneg (K_T + 1), hK_T_nn]
    have hop_le : ‖Xcoord y‖ ≤ 1 := by
      calc ‖Xcoord y‖ ≤ K_T * Real.sqrt (frobNormSq (Xcoord y)) := hX_linfty y
        _ ≤ M_exp * (1 / (2 * M_exp)) :=
            mul_le_mul hK_le hhs_small (Real.sqrt_nonneg _) hM_exp_pos.le
        _ = 1 / 2 := by field_simp [hM_exp_pos.ne']
        _ ≤ 1 := by norm_num
    have hrem : Real.sqrt (frobNormSq (NormedSpace.exp (Xcoord y) - (1 + Xcoord y))) ≤
        (1 / 2 : ℝ) * Real.sqrt (frobNormSq (Xcoord y)) := by
      have h1 := frobNorm_exp_sub_one_sub_le_unit (Xcoord y) hop_le
      have h2 : ‖Xcoord y‖ ^ 2 ≤ (K_T + 1) ^ 2 * frobNormSq (Xcoord y) := by
        have ha : ‖Xcoord y‖ ≤ (K_T + 1) * Real.sqrt (frobNormSq (Xcoord y)) := by
          have := hX_linfty y; nlinarith [Real.sqrt_nonneg (frobNormSq (Xcoord y))]
        have hb := pow_le_pow_left₀ (norm_nonneg _) ha 2
        rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg_30b _)] at hb
        exact hb
      have h3 : 3 * (M.repDim : ℝ) * ‖Xcoord y‖ ^ 2 ≤
          M_exp * Real.sqrt (frobNormSq (Xcoord y)) * Real.sqrt (frobNormSq (Xcoord y)) := by
        have hsq : Real.sqrt (frobNormSq (Xcoord y)) * Real.sqrt (frobNormSq (Xcoord y)) =
            frobNormSq (Xcoord y) := Real.mul_self_sqrt (frobNormSq_nonneg_30b _)
        rw [mul_assoc M_exp, hsq]
        have hN : (M.repDim : ℝ) ≤ (M.repDim : ℝ) + 1 := by linarith
        dsimp only [M_exp]
        nlinarith [frobNormSq_nonneg_30b (Xcoord y), sq_nonneg (K_T + 1)]
      have h4 : M_exp * Real.sqrt (frobNormSq (Xcoord y)) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hhs_small hM_exp_pos.le
        have hsimp : M_exp * (1 / (2 * M_exp)) = 1 / 2 := by field_simp [hM_exp_pos.ne']
        linarith
      nlinarith [Real.sqrt_nonneg (frobNormSq (Xcoord y))]
    exact ⟨hhs_le, hop_le, hrem⟩
  -- Define uniform `C_L > 0` covering BOTH small-`T` (`2 L T < r_s`) AND large-`T` (`2 L T ≥ r_s`)
  -- and outside-tube (`spec.δ ≤ 2 L T`).
  let C_small : ℝ := 32 * M_exp * (L : ℝ) ^ 2
  let C_large : ℝ := 8 * (Real.sqrt (M.repDim : ℝ) + 1) * (L : ℝ) ^ 2 / (min r_s spec.δ) ^ 2
  let C_L : ℝ := max C_small C_large + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hmin_pos : 0 < min r_s spec.δ := lt_min hr_s_pos spec.hδ_pos
  have hC_L_pos : 0 < C_L := by
    have : 0 ≤ max C_small C_large := le_trans (by positivity) (le_max_left _ _)
    linarith
  refine ⟨C_L, hC_L_pos, fun cfg T hT hH_bd hV_bd => ?_⟩
  let mY := blockMatrixMean M spec cfg
  -- Basepoint `p₀ = (0, 0)` and distance bound `chordDist (cfg p) (cfg p₀) ≤ 2 L T`
  let p₀ : Fin L × Fin L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let g₀ : M.G := cfg p₀
  have hdist_g0 : ∀ p : Fin L × Fin L, M.chordDist (cfg p) g₀ ≤ 2 * (L : ℝ) * T := by
    intro p
    have hpath := chordDist_le_blockHVPathSum M cfg p p₀
    unfold blockHVPathSum at hpath
    have hH_sum :
        (∑ k : Fin (L - 1), if min p.1.1 p₀.1.1 ≤ k.1 ∧ k.1 < max p.1.1 p₀.1.1 then
          M.chordDist (cfg (⟨k.1, by omega⟩, p.2)) (cfg (⟨k.1 + 1, by omega⟩, p.2)) else 0) ≤
        (L : ℝ) * T := by
      calc _ ≤ ∑ _k : Fin (L - 1), T := by
              refine Finset.sum_le_sum fun k _ => ?_
              split_ifs
              · exact hH_bd k p.2
              · exact hT
        _ = ((L - 1 : ℕ) : ℝ) * T := by simp
        _ ≤ (L : ℝ) * T := by
            have hle : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
            exact mul_le_mul_of_nonneg_right hle hT
    have hV_sum :
        (∑ k : Fin (L - 1), if min p.2.1 p₀.2.1 ≤ k.1 ∧ k.1 < max p.2.1 p₀.2.1 then
          M.chordDist (cfg (p₀.1, ⟨k.1, by omega⟩)) (cfg (p₀.1, ⟨k.1 + 1, by omega⟩)) else 0) ≤
        (L : ℝ) * T := by
      calc _ ≤ ∑ _k : Fin (L - 1), T := by
              refine Finset.sum_le_sum fun k _ => ?_
              split_ifs
              · exact hV_bd p₀.1 k
              · exact hT
        _ = ((L - 1 : ℕ) : ℝ) * T := by simp
        _ ≤ (L : ℝ) * T := by
            have hle : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
            exact mul_le_mul_of_nonneg_right hle hT
    linarith
  have hmY_g0 : Real.sqrt (frobNormSq (mY - M.ρ g₀)) ≤ 2 * (L : ℝ) * T := by
    have hpt := (block_mean_linear_chord_bound M hL spec cfg).1 p₀
    calc Real.sqrt (frobNormSq (mY - M.ρ g₀))
        ≤ ∑ p, spec.b_wt p * M.chordDist (cfg p) g₀ := hpt
      _ ≤ ∑ p, spec.b_wt p * (2 * (L : ℝ) * T) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hdist_g0 p) (spec.hb_nonneg p)
      _ = (∑ p, spec.b_wt p) * (2 * (L : ℝ) * T) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (L : ℝ) * T := by rw [spec.hb_sum, one_mul]
  -- Diameter bound `‖mY - ρ(u)‖_HS ≤ 2 √(M.repDim)` for any `u : M.G`
  have hdiam_all : ∀ u : M.G, Real.sqrt (frobNormSq (mY - M.ρ u)) ≤ 2 * Real.sqrt (M.repDim : ℝ) := by
    intro u
    have hsub : mY - M.ρ u = mY + (-M.ρ u) := by abel
    have htri : Real.sqrt (frobNormSq (mY - M.ρ u)) ≤
        Real.sqrt (frobNormSq mY) + Real.sqrt (frobNormSq (M.ρ u)) := by
      rw [hsub]
      have hneg : frobNormSq (-M.ρ u) = frobNormSq (M.ρ u) := by
        unfold frobNormSq frobInner
        rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      simpa [hneg] using frobNorm_add_le_30b mY (-M.ρ u)
    have hmY_le : Real.sqrt (frobNormSq mY) ≤ Real.sqrt (M.repDim : ℝ) := by
      dsimp only [mY, blockMatrixMean]
      calc Real.sqrt (frobNormSq (∑ p, (spec.b_wt p : ℂ) • M.ρ (cfg p)))
          ≤ ∑ p, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • M.ρ (cfg p))) :=
            frobNorm_sum_le_30b _ _
        _ = ∑ p, spec.b_wt p * Real.sqrt (M.repDim : ℝ) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [frobNorm_smul_real_30b, abs_of_nonneg (spec.hb_nonneg p),
              frobNormSq_unitary_eq_30b (M.ρ (cfg p)) (M.ρ_unitary (cfg p))]
        _ = (∑ p, spec.b_wt p) * Real.sqrt (M.repDim : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = Real.sqrt (M.repDim : ℝ) := by rw [spec.hb_sum, one_mul]
    have hu_eq : Real.sqrt (frobNormSq (M.ρ u)) = Real.sqrt (M.repDim : ℝ) := by
      rw [frobNormSq_unitary_eq_30b (M.ρ u) (M.ρ_unitary u)]
    linarith
  -- Helper for large `T`: whenever `min r_s spec.δ ≤ 2 * L * T`, `2 √(M.repDim) ≤ C_L * T²`
  have hlarge_T : min r_s spec.δ ≤ 2 * (L : ℝ) * T → ∀ u : M.G,
      Real.sqrt (frobNormSq (mY - M.ρ u)) ≤ C_L * T ^ 2 := by
    intro hbig u
    have hsq : (min r_s spec.δ) ^ 2 ≤ (2 * (L : ℝ) * T) ^ 2 :=
      pow_le_pow_left₀ hmin_pos.le hbig 2
    have h1 : (1 : ℝ) ≤ 4 * (L : ℝ) ^ 2 * T ^ 2 / (min r_s spec.δ) ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hmin_pos)]
      nlinarith
    have h2 : 2 * Real.sqrt (M.repDim : ℝ) ≤ C_large * T ^ 2 := by
      dsimp only [C_large]
      have hroot : 2 * Real.sqrt (M.repDim : ℝ) ≤ 2 * (Real.sqrt (M.repDim : ℝ) + 1) := by linarith
      calc 2 * Real.sqrt (M.repDim : ℝ)
          ≤ 2 * (Real.sqrt (M.repDim : ℝ) + 1) * 1 := by linarith
        _ ≤ 2 * (Real.sqrt (M.repDim : ℝ) + 1) * (4 * (L : ℝ) ^ 2 * T ^ 2 / (min r_s spec.δ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 8 * (Real.sqrt (M.repDim : ℝ) + 1) * (L : ℝ) ^ 2 / (min r_s spec.δ) ^ 2 * T ^ 2 := by ring
    have hCL_ge : C_large ≤ C_L := le_trans (le_max_right _ _) (by linarith)
    calc Real.sqrt (frobNormSq (mY - M.ρ u))
        ≤ 2 * Real.sqrt (M.repDim : ℝ) := hdiam_all u
      _ ≤ C_large * T ^ 2 := h2
      _ ≤ C_L * T ^ 2 := mul_le_mul_of_nonneg_right hCL_ge (sq_nonneg T)
  refine ⟨?_, ?_⟩
  · -- Case 1: Inside the tube
    intro htube
    by_cases hbig : min r_s spec.δ ≤ 2 * (L : ℝ) * T
    · exact hlarge_T hbig (spec.proj mY)
    · -- Small regime: `2 * L * T < r_s`! Every `h_p := cfg p * g₀⁻¹` lies in `W₁`!
      push Not at hbig
      have hlt_rs : 2 * (L : ℝ) * T < r_s := lt_of_lt_of_le hbig (min_le_left _ _)
      let hp : Fin L × Fin L → M.G := fun p => cfg p * g₀⁻¹
      have hhp_W1 : ∀ p, hp p ∈ W₁ := by
        intro p
        refine hrs_mem (hp p) ?_
        have hcd : M.chordDist (hp p) 1 = M.chordDist (cfg p) g₀ := by
          dsimp only [hp]
          calc M.chordDist (cfg p * g₀⁻¹) 1
              = M.chordDist (cfg p * g₀⁻¹) (g₀ * g₀⁻¹) := by simp
            _ = M.chordDist (cfg p) g₀ := chordDist_mul_right M (cfg p) g₀ g₀⁻¹
        rw [hcd]
        exact lt_of_le_of_lt (hdist_g0 p) hlt_rs
      let yp : Fin L × Fin L → (Fin M.dim → ℝ) := fun p => ψ (hp p)
      have hyp_ball : ∀ p, ‖yp p‖ < r₁ := fun p => by
        have hmem : yp p ∈ Metric.ball 0 r₁ := (hhp_W1 p).2
        simpa [Metric.mem_ball, dist_zero_right] using hmem
      have hrho_hp : ∀ p, M.ρ (hp p) = NormedSpace.exp (Xcoord (yp p)) := by
        intro p
        rw [← hexpMap_spec (yp p), hexpMap_ψ (hp p) (hhp_W1 p).1]
      -- Linear log bound `‖Xcoord (yp p)‖_HS ≤ 2 * M.chordDist (hp p) 1 ≤ 4 L T`!
      have hXp_hs : ∀ p, Real.sqrt (frobNormSq (Xcoord (yp p))) ≤ 4 * (L : ℝ) * T := by
        intro p
        have ⟨_, _, hrem⟩ := hy_bounds (yp p) (hyp_ball p)
        -- `Xcoord (yp p) = (exp (Xcoord (yp p)) - 1) - (exp (Xcoord (yp p)) - (1 + Xcoord (yp p)))`
        have hident : Xcoord (yp p) =
            (NormedSpace.exp (Xcoord (yp p)) - 1) +
            (-(NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p)))) := by abel
        have htri : Real.sqrt (frobNormSq (Xcoord (yp p))) ≤
            Real.sqrt (frobNormSq (NormedSpace.exp (Xcoord (yp p)) - 1)) +
            Real.sqrt (frobNormSq (NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p)))) := by
          conv_lhs => rw [hident]
          have hadd := frobNorm_add_le_30b (NormedSpace.exp (Xcoord (yp p)) - 1)
            (-(NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p))))
          rwa [frobNormSq_neg_30b] at hadd
        have hcd_eq : Real.sqrt (frobNormSq (NormedSpace.exp (Xcoord (yp p)) - 1)) =
            M.chordDist (cfg p) g₀ := by
          rw [← hrho_hp p, ← map_one M.ρ]
          change M.chordDist (hp p) 1 = M.chordDist (cfg p) g₀
          dsimp only [hp]
          calc M.chordDist (cfg p * g₀⁻¹) 1
              = M.chordDist (cfg p * g₀⁻¹) (g₀ * g₀⁻¹) := by simp
            _ = M.chordDist (cfg p) g₀ := chordDist_mul_right M (cfg p) g₀ g₀⁻¹
        have hd := hdist_g0 p
        linarith
      -- Mean tangent coordinate `yBar := ∑ p, b_wt p • yp p` and test group point `g_test = expMap yBar * g₀`
      let yBar : Fin M.dim → ℝ := fun a => ∑ p : Fin L × Fin L, spec.b_wt p * yp p a
      let g_test : M.G := expMap yBar * g₀
      have hyBar_norm : ‖yBar‖ < r₁ := by
        rw [pi_norm_lt_iff hr₁_pos]
        intro a
        calc ‖yBar a‖ = |∑ p, spec.b_wt p * yp p a| := rfl
          _ ≤ ∑ p, |spec.b_wt p * yp p a| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ p, spec.b_wt p * |yp p a| := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [abs_mul, abs_of_nonneg (spec.hb_nonneg p)]
          _ ≤ ∑ p, spec.b_wt p * ‖yp p‖ :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm (yp p) a) (spec.hb_nonneg p)
          _ < ∑ p, spec.b_wt p * r₁ := by
              -- Use Finset.sum_lt_sum_of_nonempty on a point with `b_wt p > 0`
              have hex_pos : ∃ p : Fin L × Fin L, 0 < spec.b_wt p := by
                by_contra hall; push Not at hall
                have hle0 : ∑ p : Fin L × Fin L, spec.b_wt p ≤ 0 :=
                  Finset.sum_nonpos fun p _ => hall p
                linarith [spec.hb_sum]
              rcases hex_pos with ⟨p_pos, hp_pos⟩
              exact Finset.sum_lt_sum
                (fun p _ => mul_le_mul_of_nonneg_left (hyp_ball p).le (spec.hb_nonneg p))
                ⟨p_pos, Finset.mem_univ _, mul_lt_mul_of_pos_left (hyp_ball p_pos) hp_pos⟩
          _ = r₁ := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
      have hXbar_eq : Xcoord yBar = ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • Xcoord (yp p) := by
        dsimp only [Xcoord, yBar]
        simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [smul_smul]
      have hXbar_hs : Real.sqrt (frobNormSq (Xcoord yBar)) ≤ 4 * (L : ℝ) * T := by
        rw [hXbar_eq]
        calc Real.sqrt (frobNormSq (∑ p, (spec.b_wt p : ℂ) • Xcoord (yp p)))
            ≤ ∑ p, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) • Xcoord (yp p))) :=
              frobNorm_sum_le_30b _ _
          _ = ∑ p, spec.b_wt p * Real.sqrt (frobNormSq (Xcoord (yp p))) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [frobNorm_smul_real_30b, abs_of_nonneg (spec.hb_nonneg p)]
          _ ≤ ∑ p, spec.b_wt p * (4 * (L : ℝ) * T) :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hXp_hs p) (spec.hb_nonneg p)
          _ = 4 * (L : ℝ) * T := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
      -- Compare `mY - M.ρ g_test` by rotating right by `g₀⁻¹`!
      have hrot : frobNormSq (mY - M.ρ g_test) =
          frobNormSq ((∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
              (NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p)))) +
            (-(NormedSpace.exp (Xcoord yBar) - (1 + Xcoord yBar)))) := by
        have hmul_g0 : (mY - M.ρ g_test) * M.ρ g₀⁻¹ =
            (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
              (NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p)))) +
            (-(NormedSpace.exp (Xcoord yBar) - (1 + Xcoord yBar))) := by
          have hmY_rot : mY * M.ρ g₀⁻¹ = ∑ p, (spec.b_wt p : ℂ) • NormedSpace.exp (Xcoord (yp p)) := by
            dsimp only [mY, blockMatrixMean]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Matrix.smul_mul, ← map_mul M.ρ, ← hrho_hp p]
          have hgt_rot : M.ρ g_test * M.ρ g₀⁻¹ = NormedSpace.exp (Xcoord yBar) := by
            dsimp only [g_test]
            rw [← map_mul M.ρ, mul_assoc, mul_inv_cancel, mul_one, hexpMap_spec yBar]
          have hsum1 : ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 1 := by
            rw [← Finset.sum_smul]
            have : (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ)) = 1 := by
              rw [← Complex.ofReal_sum, spec.hb_sum, Complex.ofReal_one]
            rw [this, one_smul]
          rw [Matrix.sub_mul, hmY_rot, hgt_rot]
          have hexp_sum : ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
              (NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p))) =
              (∑ p, (spec.b_wt p : ℂ) • NormedSpace.exp (Xcoord (yp p))) - (1 + Xcoord yBar) := by
            simp_rw [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              hsum1, ← hXbar_eq]
          rw [hexp_sum]
          abel
        rw [← frobNormSq_mul_right_unitary_30b (mY - M.ρ g_test) (M.ρ g₀⁻¹) (M.ρ_unitary g₀⁻¹), hmul_g0]
      -- Bound each quadratic remainder `‖exp(X) - (1 + X)‖_HS ≤ M_exp * (4 L T)² = 16 M_exp L² T²`
      have hquad_y : ∀ y : Fin M.dim → ℝ, ‖y‖ < r₁ →
          Real.sqrt (frobNormSq (Xcoord y)) ≤ 4 * (L : ℝ) * T →
          Real.sqrt (frobNormSq (NormedSpace.exp (Xcoord y) - (1 + Xcoord y))) ≤
            16 * M_exp * (L : ℝ) ^ 2 * T ^ 2 := by
        intro y hy hhs
        have ⟨_, hop, _⟩ := hy_bounds y hy
        have h1 := frobNorm_exp_sub_one_sub_le_unit (Xcoord y) hop
        have h2 : ‖Xcoord y‖ ^ 2 ≤ (K_T + 1) ^ 2 * (4 * (L : ℝ) * T) ^ 2 := by
          have ha : ‖Xcoord y‖ ≤ (K_T + 1) * (4 * (L : ℝ) * T) := by
            have := hX_linfty y
            nlinarith [Real.sqrt_nonneg (frobNormSq (Xcoord y)), hK_T_nn]
          have hb := pow_le_pow_left₀ (norm_nonneg _) ha 2
          rwa [mul_pow] at hb
        have hN : (M.repDim : ℝ) ≤ (M.repDim : ℝ) + 1 := by linarith
        dsimp only [M_exp]
        calc Real.sqrt (frobNormSq (NormedSpace.exp (Xcoord y) - (1 + Xcoord y)))
            ≤ 3 * (M.repDim : ℝ) * ‖Xcoord y‖ ^ 2 := h1
          _ ≤ 3 * ((M.repDim : ℝ) + 1) * ((K_T + 1) ^ 2 * (4 * (L : ℝ) * T) ^ 2) :=
              mul_le_mul (by linarith) h2 (sq_nonneg _) (by positivity)
          _ = 16 * (3 * ((M.repDim : ℝ) + 1) * (K_T + 1) ^ 2) * (L : ℝ) ^ 2 * T ^ 2 := by ring
      have hnear := Real.sqrt_le_sqrt (spec.proj_nearest mY htube g_test)
      have htest_bd : Real.sqrt (frobNormSq (mY - M.ρ g_test)) ≤ 32 * M_exp * (L : ℝ) ^ 2 * T ^ 2 := by
        rw [hrot]
        have htri := frobNorm_add_le_30b
          (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
            (NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p))))
          (-(NormedSpace.exp (Xcoord yBar) - (1 + Xcoord yBar)))
        rw [frobNormSq_neg_30b] at htri
        have hsum_bd : Real.sqrt (frobNormSq (∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) •
            (NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p))))) ≤
            16 * M_exp * (L : ℝ) ^ 2 * T ^ 2 := by
          calc _ ≤ ∑ p, Real.sqrt (frobNormSq ((spec.b_wt p : ℂ) •
                (NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p))))) := frobNorm_sum_le_30b _ _
            _ = ∑ p, spec.b_wt p * Real.sqrt (frobNormSq (NormedSpace.exp (Xcoord (yp p)) - (1 + Xcoord (yp p)))) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [frobNorm_smul_real_30b, abs_of_nonneg (spec.hb_nonneg p)]
            _ ≤ ∑ p, spec.b_wt p * (16 * M_exp * (L : ℝ) ^ 2 * T ^ 2) :=
                Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
                  (hquad_y (yp p) (hyp_ball p) (hXp_hs p)) (spec.hb_nonneg p)
            _ = 16 * M_exp * (L : ℝ) ^ 2 * T ^ 2 := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]
        have hbar_bd := hquad_y yBar hyBar_norm hXbar_hs
        linarith
      have hCL_ge : C_small ≤ C_L := le_trans (le_max_left _ _) (by linarith)
      calc Real.sqrt (frobNormSq (mY - M.ρ (spec.proj mY)))
          ≤ Real.sqrt (frobNormSq (mY - M.ρ g_test)) := hnear
        _ ≤ C_small * T ^ 2 := htest_bd
        _ ≤ C_L * T ^ 2 := mul_le_mul_of_nonneg_right hCL_ge (sq_nonneg T)
  · -- Case 2: Outside the tube (`spec.δ ≤ ‖mY - ρ(g₀)‖_HS ≤ 2 L T`)
    intro hnot u
    have hδ_le : spec.δ ≤ 2 * (L : ℝ) * T := by
      have hge : spec.δ ^ 2 ≤ frobNormSq (mY - M.ρ g₀) := by
        by_contra hlt; exact hnot ⟨g₀, lt_of_not_ge hlt⟩
      have h1 : spec.δ ≤ Real.sqrt (frobNormSq (mY - M.ρ g₀)) :=
        (Real.sqrt_sq spec.hδ_pos.le).symm.trans_le (Real.sqrt_le_sqrt hge)
      linarith
    exact hlarge_T ((min_le_right _ _).trans hδ_le) u

/-- Normal orthogonality of the nearest-point projection error inside the tube (`v1.tex:1170–1175`):
for any `A` in `matObsTube M spec.δ` with nearest point `g* = spec.proj A`, and any `X` generating
a 1-parameter subgroup `t ↦ exp(t X)` in `ρ(G)`, `A - M.ρ g*` is strictly orthogonal to `X * M.ρ g*`
(equivalently `A * (M.ρ g*)ᴴ - 1` is orthogonal to `X`). -/
public theorem tubeProj_normal_orthogonal (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA : ∃ g : M.G, frobNormSq (A - M.ρ g) < spec.δ ^ 2)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hexpX : ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) :
    let gstar := spec.proj A
    frobInner (A - M.ρ gstar) (X * M.ρ gstar) = 0 ∧
      frobInner (A * (M.ρ gstar)ᴴ - 1) X = 0 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin M.repDim) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.repDim) (R := ℂ) (α := ℂ)
  intro gstar
  -- Step 1: `frobInner (A - M.ρ gstar) (X * M.ρ gstar) = frobInner (A * (M.ρ gstar)ᴴ - 1) X`
  have heq_inner : frobInner (A - M.ρ gstar) (X * M.ρ gstar) =
      frobInner (A * (M.ρ gstar)ᴴ - 1) X := by
    have hU := M.ρ_unitary gstar
    have hUU : M.ρ gstar * (M.ρ gstar)ᴴ = 1 := by
      have hmem : M.ρ gstar ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
        Matrix.mem_unitaryGroup_iff'.mpr hU
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
    unfold frobInner
    have hmul : (A - M.ρ gstar)ᴴ * (X * M.ρ gstar) =
        ((M.ρ gstar)ᴴ * (A * (M.ρ gstar)ᴴ - 1)ᴴ * X) * M.ρ gstar := by
      have hct : (A * (M.ρ gstar)ᴴ - 1)ᴴ = M.ρ gstar * Aᴴ - 1 := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_one]
      rw [Matrix.conjTranspose_sub, hct, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (M.ρ gstar)ᴴ,
        hU, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc (M.ρ gstar), ← Matrix.mul_assoc (M.ρ gstar),
      hUU, Matrix.one_mul]
  -- Step 2: For small `|t|`, compare `frobNormSq (A - M.ρ gstar) ≤ frobNormSq (A - exp(t X) * M.ρ gstar)`
  let B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := A * (M.ρ gstar)ᴴ - 1
  have hB_min : ∀ t : ℝ, frobNormSq B ≤ frobNormSq (B - (NormedSpace.exp ((t : ℂ) • X) - 1)) := by
    intro t
    rcases hexpX t with ⟨gt, hgt⟩
    have hmin := spec.proj_nearest A hA (gt * gstar)
    have hL : frobNormSq (A - M.ρ gstar) = frobNormSq B := by
      have hmul : (A - M.ρ gstar) * (M.ρ gstar)ᴴ = B := by
        have hmem : M.ρ gstar ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
          Matrix.mem_unitaryGroup_iff'.mpr (M.ρ_unitary gstar)
        have hUU : M.ρ gstar * (M.ρ gstar)ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
        rw [Matrix.sub_mul, hUU]
      have hU_ct : ((M.ρ gstar)ᴴ)ᴴ * (M.ρ gstar)ᴴ = 1 := by
        rw [Matrix.conjTranspose_conjTranspose]
        have hmem : M.ρ gstar ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
          Matrix.mem_unitaryGroup_iff'.mpr (M.ρ_unitary gstar)
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
      rw [← frobNormSq_mul_right_unitary_30b (A - M.ρ gstar) (M.ρ gstar)ᴴ hU_ct, hmul]
    have hR : frobNormSq (A - M.ρ (gt * gstar)) =
        frobNormSq (B - (NormedSpace.exp ((t : ℂ) • X) - 1)) := by
      have hU_ct : ((M.ρ gstar)ᴴ)ᴴ * (M.ρ gstar)ᴴ = 1 := by
        rw [Matrix.conjTranspose_conjTranspose]
        have hmem : M.ρ gstar ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
          Matrix.mem_unitaryGroup_iff'.mpr (M.ρ_unitary gstar)
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
      have hUU : M.ρ gstar * (M.ρ gstar)ᴴ = 1 := by
        have hmem : M.ρ gstar ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
          Matrix.mem_unitaryGroup_iff'.mpr (M.ρ_unitary gstar)
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
      have hmul : (A - M.ρ (gt * gstar)) * (M.ρ gstar)ᴴ =
          B - (NormedSpace.exp ((t : ℂ) • X) - 1) := by
        rw [map_mul M.ρ, hgt, Matrix.sub_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
        dsimp only [B]; abel
      rw [← frobNormSq_mul_right_unitary_30b (A - M.ρ (gt * gstar)) (M.ρ gstar)ᴴ hU_ct, hmul]
    linarith
  -- Step 3: Expand `0 ≤ -2 t frobInner B X + C t²` for small `|t|` and send `t → 0`
  let c : ℝ := frobInner B X
  have hc0 : c = 0 := by
    let C0 : ℝ := 2 * Real.sqrt (frobNormSq B) * (3 * (M.repDim : ℝ) * ‖X‖ ^ 2) +
      2 * (frobNormSq X + (3 * (M.repDim : ℝ) * ‖X‖ ^ 2) ^ 2) + 1
    have hC0_pos : 0 < C0 := by
      have : 0 ≤ 2 * Real.sqrt (frobNormSq B) * (3 * (M.repDim : ℝ) * ‖X‖ ^ 2) := by positivity
      have : 0 ≤ 2 * (frobNormSq X + (3 * (M.repDim : ℝ) * ‖X‖ ^ 2) ^ 2) := by
        have := frobNormSq_nonneg_30b X; positivity
      linarith
    have hquad : ∀ t : ℝ, |t| * ‖X‖ ≤ 1 → |t| ≤ 1 → 0 ≤ -2 * t * c + C0 * t ^ 2 := by
      intro t htX ht1
      let R : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        NormedSpace.exp ((t : ℂ) • X) - (1 + (t : ℂ) • X)
      have hnorm_tX : ‖(t : ℂ) • X‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; exact htX
      have hR_bd : Real.sqrt (frobNormSq R) ≤ 3 * (M.repDim : ℝ) * ‖X‖ ^ 2 * t ^ 2 := by
        have h1 : Real.sqrt (frobNormSq R) ≤ 3 * (M.repDim : ℝ) * ‖(t : ℂ) • X‖ ^ 2 :=
          frobNorm_exp_sub_one_sub_le_unit ((t : ℂ) • X) hnorm_tX
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h1
        linarith
      have hsplit : NormedSpace.exp ((t : ℂ) • X) - 1 = (t : ℂ) • X + R := by dsimp only [R]; abel
      have hmin := hB_min t
      rw [hsplit] at hmin
      have hexp_sub : ∀ U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          frobNormSq (U - V) = frobNormSq U - 2 * frobInner U V + frobNormSq V := by
        intro U V; unfold frobNormSq
        rw [frobInner_sub_left_30b, frobInner_sub_right_30b, frobInner_sub_right_30b,
          frobInner_symm_30b V U]; ring
      have hexp : frobNormSq (B - ((t : ℂ) • X + R)) =
          frobNormSq B - 2 * t * c - 2 * frobInner B R + frobNormSq ((t : ℂ) • X + R) := by
        rw [hexp_sub B ((t : ℂ) • X + R), frobInner_add_right_30b, frobInner_smul_right_30b]
        dsimp only [c]; ring
      have hBR : -2 * frobInner B R ≤ 2 * Real.sqrt (frobNormSq B) * (3 * (M.repDim : ℝ) * ‖X‖ ^ 2) * t ^ 2 := by
        have hcs := frobInner_cauchy_schwarz_30b B R
        have h1 : -frobInner B R ≤ Real.sqrt (frobNormSq B) * Real.sqrt (frobNormSq R) :=
          (neg_le_abs _).trans hcs
        have h2 : Real.sqrt (frobNormSq B) * Real.sqrt (frobNormSq R) ≤
            Real.sqrt (frobNormSq B) * (3 * (M.repDim : ℝ) * ‖X‖ ^ 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left hR_bd (Real.sqrt_nonneg _)
        linarith
      have hsq_tXR : frobNormSq ((t : ℂ) • X + R) ≤
          2 * (frobNormSq X + (3 * (M.repDim : ℝ) * ‖X‖ ^ 2) ^ 2) * t ^ 2 := by
        have htri := frobNorm_add_le_30b ((t : ℂ) • X) R
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
        rw [Real.sq_sqrt (frobNormSq_nonneg_30b _)] at hsq
        have h2ab : (Real.sqrt (frobNormSq ((t : ℂ) • X)) + Real.sqrt (frobNormSq R)) ^ 2 ≤
            2 * frobNormSq ((t : ℂ) • X) + 2 * frobNormSq R := by
          have := sq_nonneg (Real.sqrt (frobNormSq ((t : ℂ) • X)) - Real.sqrt (frobNormSq R))
          have ha := Real.sq_sqrt (frobNormSq_nonneg_30b ((t : ℂ) • X))
          have hb := Real.sq_sqrt (frobNormSq_nonneg_30b R)
          nlinarith
        have htx : frobNormSq ((t : ℂ) • X) = t ^ 2 * frobNormSq X := by
          unfold frobNormSq; rw [frobInner_smul_left_30b, frobInner_smul_right_30b]; ring
        have hRsq : frobNormSq R ≤ (3 * (M.repDim : ℝ) * ‖X‖ ^ 2) ^ 2 * t ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_bd 2
          rw [Real.sq_sqrt (frobNormSq_nonneg_30b R)] at h1
          have ht4 : t ^ 4 ≤ t ^ 2 := by
            have ht2 : t ^ 2 ≤ 1 := by
              have := pow_le_pow_left₀ (abs_nonneg t) ht1 2; rwa [sq_abs, one_pow] at this
            nlinarith [sq_nonneg t]
          calc frobNormSq R ≤ (3 * (M.repDim : ℝ) * ‖X‖ ^ 2 * t ^ 2) ^ 2 := h1
            _ = (3 * (M.repDim : ℝ) * ‖X‖ ^ 2) ^ 2 * t ^ 4 := by ring
            _ ≤ (3 * (M.repDim : ℝ) * ‖X‖ ^ 2) ^ 2 * t ^ 2 :=
                mul_le_mul_of_nonneg_left ht4 (sq_nonneg _)
        nlinarith
      dsimp only [C0]
      nlinarith [sq_nonneg t]
    by_contra hne
    let ε : ℝ := min (min 1 (1 / (‖X‖ + 1))) (|c| / C0)
    have hε_pos : 0 < ε := by
      have hcpos : 0 < |c| := abs_pos.mpr hne
      positivity
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hεX : ε * ‖X‖ ≤ 1 := by
      have h1 : ε ≤ 1 / (‖X‖ + 1) := (min_le_left _ _).trans (min_le_right _ _)
      have hpos : 0 < ‖X‖ + 1 := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg X)
      have h3 : 1 / (‖X‖ + 1) * ‖X‖ ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hpos]; linarith
      linarith
    have hεc : C0 * ε ≤ |c| := by
      have h1 : ε ≤ |c| / C0 := min_le_right _ _
      rwa [le_div_iff₀ hC0_pos, mul_comm] at h1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq := hquad (-ε) (by rw [abs_neg, abs_of_pos hε_pos]; exact hεX)
        (by rw [abs_neg, abs_of_pos hε_pos]; exact hε1)
      rw [abs_of_neg hlt] at hεc
      nlinarith
    · have hq := hquad ε (by rw [abs_of_pos hε_pos]; exact hεX)
        (by rw [abs_of_pos hε_pos]; exact hε1)
      rw [abs_of_pos hgt] at hεc
      nlinarith
  exact ⟨by rw [heq_inner]; exact hc0, hc0⟩

/-! ### 2(c). Block Poincaré Inequality (Scalar, Vector, Lie Algebra, and Exterior Zero-Extension) -/

/-- Cauchy–Schwarz bound for squared differences along the horizontal-then-vertical path on
`Fin L × Fin L` (`≤ 2 L` edges per path). -/
private lemma sq_sub_le_blockHVPathSum {L : ℕ} (u : (Fin L × Fin L) → ℝ) (p q : Fin L × Fin L) :
    (u p - u q) ^ 2 ≤
      2 * (L : ℝ) *
        blockHVPathSum
          (fun k j => (u (⟨k.1 + 1, by omega⟩, j) - u (⟨k.1, by omega⟩, j)) ^ 2)
          (fun i k => (u (i, ⟨k.1 + 1, by omega⟩) - u (i, ⟨k.1, by omega⟩)) ^ 2)
          p q := by
  have hdist := seg_triangle_1d (fun i₁ i₂ => |u (i₁, p.2) - u (i₂, p.2)|)
    (fun i => by simp) (fun i₁ i₂ => abs_sub_comm _ _)
    (fun i₁ i₂ i₃ => abs_sub_le _ _ _) p.1 q.1
  have hdistV := seg_triangle_1d (fun j₁ j₂ => |u (q.1, j₁) - u (q.1, j₂)|)
    (fun j => by simp) (fun j₁ j₂ => abs_sub_comm _ _)
    (fun j₁ j₂ j₃ => abs_sub_le _ _ _) p.2 q.2
  have htri : |u p - u q| ≤ |u p - u (q.1, p.2)| + |u (q.1, p.2) - u q| := abs_sub_le _ _ _
  -- Rewrite edge terms as `|u(k+1) - u(k)|` and apply Cauchy–Schwarz on each Fin (L - 1) sum!
  have hcs_fin : ∀ (f : Fin (L - 1) → ℝ),
      (∑ k : Fin (L - 1), f k) ^ 2 ≤ (L : ℝ) * ∑ k : Fin (L - 1), (f k) ^ 2 := by
    intro f
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (L - 1))) (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    have hle : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
    exact h1.trans (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun k _ => sq_nonneg _))
  let fH : Fin (L - 1) → ℝ := fun k =>
    if min p.1.1 q.1.1 ≤ k.1 ∧ k.1 < max p.1.1 q.1.1 then
      |u (⟨k.1 + 1, by omega⟩, p.2) - u (⟨k.1, by omega⟩, p.2)|
    else 0
  let fV : Fin (L - 1) → ℝ := fun k =>
    if min p.2.1 q.2.1 ≤ k.1 ∧ k.1 < max p.2.1 q.2.1 then
      |u (q.1, ⟨k.1 + 1, by omega⟩) - u (q.1, ⟨k.1, by omega⟩)|
    else 0
  have hH_le : |u p - u (q.1, p.2)| ≤ ∑ k : Fin (L - 1), fH k := by
    refine hdist.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    dsimp only [fH]; split_ifs
    · exact abs_sub_comm _ _
    · rfl
  have hV_le : |u (q.1, p.2) - u q| ≤ ∑ k : Fin (L - 1), fV k := by
    refine hdistV.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    dsimp only [fV]; split_ifs
    · exact abs_sub_comm _ _
    · rfl
  have hsum_nn : 0 ≤ (∑ k, fH k) + (∑ k, fV k) :=
    add_nonneg (Finset.sum_nonneg fun k _ => by dsimp only [fH]; split_ifs <;> positivity)
      (Finset.sum_nonneg fun k _ => by dsimp only [fV]; split_ifs <;> positivity)
  have hsq1 : (u p - u q) ^ 2 ≤ ((∑ k, fH k) + (∑ k, fV k)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hsq2 : ((∑ k, fH k) + (∑ k, fV k)) ^ 2 ≤ 2 * (∑ k, fH k) ^ 2 + 2 * (∑ k, fV k) ^ 2 := by
    nlinarith [sq_nonneg ((∑ k, fH k) - (∑ k, fV k))]
  have hH_sq : ∑ k : Fin (L - 1), (fH k) ^ 2 =
      ∑ k : Fin (L - 1), if min p.1.1 q.1.1 ≤ k.1 ∧ k.1 < max p.1.1 q.1.1 then
        (u (⟨k.1 + 1, by omega⟩, p.2) - u (⟨k.1, by omega⟩, p.2)) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [fH]; split_ifs <;> simp [sq_abs]
  have hV_sq : ∑ k : Fin (L - 1), (fV k) ^ 2 =
      ∑ k : Fin (L - 1), if min p.2.1 q.2.1 ≤ k.1 ∧ k.1 < max p.2.1 q.2.1 then
        (u (q.1, ⟨k.1 + 1, by omega⟩) - u (q.1, ⟨k.1, by omega⟩)) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [fV]; split_ifs <;> simp [sq_abs]
  have hcsH := hcs_fin fH
  have hcsV := hcs_fin fV
  rw [hH_sq] at hcsH
  rw [hV_sq] at hcsV
  unfold blockHVPathSum
  linarith

/-- Scalar unnormalized single-block Poincaré inequality (`SharpO4 §5.2 p. 44`, `v1.tex:1022`):
for any block size `L ≥ 1`, any normalized weights `b_wt` with `0 ≤ b_wt p ≤ C_wt / L²`,
and any scalar field `u : Fin L × Fin L → ℝ`:
`∑ p, (u p)² ≤ max (4 * C_wt) 2 * L² * (blockScalarSqGrad u + (∑ p, b_wt p * u p)²)`. -/
public theorem scalar_block_poincare {L : ℕ} (hL : 1 ≤ L)
    (b_wt : (Fin L × Fin L) → ℝ) (hb_nn : ∀ p, 0 ≤ b_wt p)
    (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2)
    (u : (Fin L × Fin L) → ℝ) :
    ∑ p : Fin L × Fin L, (u p) ^ 2 ≤
      max (4 * C_wt) 2 * (L : ℝ) ^ 2 *
        (blockScalarSqGrad u + (∑ p : Fin L × Fin L, b_wt p * u p) ^ 2) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let Qu : ℝ := ∑ q : Fin L × Fin L, b_wt q * u q
  -- Step 1: `(u p)² ≤ 2 (u p - Qu)² + 2 Qu²`
  have hsplit : ∑ p : Fin L × Fin L, (u p) ^ 2 ≤
      2 * (∑ p : Fin L × Fin L, (u p - Qu) ^ 2) + 2 * (L : ℝ) ^ 2 * Qu ^ 2 := by
    have hpt : ∀ p : Fin L × Fin L, (u p) ^ 2 ≤ 2 * (u p - Qu) ^ 2 + 2 * Qu ^ 2 := by
      intro p; nlinarith [sq_nonneg (u p - 2 * Qu)]
    calc ∑ p, (u p) ^ 2
        ≤ ∑ p, (2 * (u p - Qu) ^ 2 + 2 * Qu ^ 2) := Finset.sum_le_sum fun p _ => hpt p
      _ = 2 * (∑ p, (u p - Qu) ^ 2) + (Fintype.card (Fin L × Fin L) : ℝ) * (2 * Qu ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 * (∑ p, (u p - Qu) ^ 2) + 2 * (L : ℝ) ^ 2 * Qu ^ 2 := by
          simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  -- Step 2: Jensen `(u p - Qu)² ≤ ∑ q, b_wt q * (u p - u q)²`
  have hjensen : ∀ p : Fin L × Fin L,
      (u p - Qu) ^ 2 ≤ ∑ q : Fin L × Fin L, b_wt q * (u p - u q) ^ 2 := by
    intro p
    have hdiff : u p - Qu = ∑ q : Fin L × Fin L, b_wt q * (u p - u q) := by
      dsimp only [Qu]
      have h1 : u p = ∑ q : Fin L × Fin L, b_wt q * u p := by
        rw [← Finset.sum_mul, hb_sum, one_mul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hdiff]
    -- Cauchy–Schwarz on `∑ q, √(b_wt q) * (√(b_wt q) * (u p - u q))`
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L × Fin L))
      (fun q => Real.sqrt (b_wt q)) (fun q => Real.sqrt (b_wt q) * (u p - u q))
    have hL_eq : ∑ q : Fin L × Fin L, Real.sqrt (b_wt q) * (Real.sqrt (b_wt q) * (u p - u q)) =
        ∑ q : Fin L × Fin L, b_wt q * (u p - u q) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hb_nn q)]
    have hR1 : ∑ q : Fin L × Fin L, Real.sqrt (b_wt q) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hb_nn _)]; exact hb_sum
    have hR2 : ∑ q : Fin L × Fin L, (Real.sqrt (b_wt q) * (u p - u q)) ^ 2 =
        ∑ q : Fin L × Fin L, b_wt q * (u p - u q) ^ 2 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_pow, Real.sq_sqrt (hb_nn q)]
    rw [hL_eq, hR1, hR2, one_mul] at hcs
    exact hcs
  -- Step 3: Double sum bound via `sq_sub_le_blockHVPathSum` and `blockHVPathSum_double_sum_le`
  have hdev : ∑ p : Fin L × Fin L, (u p - Qu) ^ 2 ≤ 2 * C_wt * (L : ℝ) ^ 2 * blockScalarSqGrad u := by
    calc ∑ p, (u p - Qu) ^ 2
        ≤ ∑ p, ∑ q, b_wt q * (u p - u q) ^ 2 := Finset.sum_le_sum fun p _ => hjensen p
      _ ≤ ∑ p, ∑ q, (C_wt / (L : ℝ) ^ 2) * (u p - u q) ^ 2 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            mul_le_mul_of_nonneg_right (hb_upper q) (sq_nonneg _)
      _ = (C_wt / (L : ℝ) ^ 2) * ∑ p, ∑ q, (u p - u q) ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (C_wt / (L : ℝ) ^ 2) *
            ∑ p, ∑ q, 2 * (L : ℝ) * blockHVPathSum
              (fun k j => (u (⟨k.1 + 1, by omega⟩, j) - u (⟨k.1, by omega⟩, j)) ^ 2)
              (fun i k => (u (i, ⟨k.1 + 1, by omega⟩) - u (i, ⟨k.1, by omega⟩)) ^ 2) p q := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
            Finset.sum_le_sum fun q _ => sq_sub_le_blockHVPathSum u p q) (by positivity)
      _ = (C_wt / (L : ℝ) ^ 2) * (2 * (L : ℝ)) *
            ∑ p, ∑ q, blockHVPathSum
              (fun k j => (u (⟨k.1 + 1, by omega⟩, j) - u (⟨k.1, by omega⟩, j)) ^ 2)
              (fun i k => (u (i, ⟨k.1 + 1, by omega⟩) - u (i, ⟨k.1, by omega⟩)) ^ 2) p q := by
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ (C_wt / (L : ℝ) ^ 2) * (2 * (L : ℝ)) * ((L : ℝ) ^ 3 * blockScalarSqGrad u) := by
          refine mul_le_mul_of_nonneg_left
            (blockHVPathSum_double_sum_le _ _ (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _))
            (by positivity)
      _ = 2 * C_wt * (L : ℝ) ^ 2 * blockScalarSqGrad u := by
          field_simp [hL_pos.ne']
  have hgrad_nn : 0 ≤ blockScalarSqGrad u :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : 4 * C_wt ≤ max (4 * C_wt) 2 := le_max_left _ _
  have h2 : (2 : ℝ) ≤ max (4 * C_wt) 2 := le_max_right _ _
  change ∑ p : Fin L × Fin L, (u p) ^ 2 ≤ max (4 * C_wt) 2 * (L : ℝ) ^ 2 * (blockScalarSqGrad u + Qu ^ 2)
  have ha : 4 * C_wt * (L : ℝ) ^ 2 * blockScalarSqGrad u ≤
      max (4 * C_wt) 2 * (L : ℝ) ^ 2 * blockScalarSqGrad u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hgrad_nn
  have hb : 2 * (L : ℝ) ^ 2 * Qu ^ 2 ≤ max (4 * C_wt) 2 * (L : ℝ) ^ 2 * Qu ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- `d`-component (tensored with `I_d`) block Poincaré inequality on `Fin d → ℝ` (`v1.tex:1022`). -/
public theorem vec_block_poincare {L d : ℕ} (hL : 1 ≤ L)
    (b_wt : (Fin L × Fin L) → ℝ) (hb_nn : ∀ p, 0 ≤ b_wt p)
    (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2)
    (u : (Fin L × Fin L) → (Fin d → ℝ)) :
    ∑ p : Fin L × Fin L, ∑ a : Fin d, (u p a) ^ 2 ≤
      max (4 * C_wt) 2 * (L : ℝ) ^ 2 *
        ((∑ a : Fin d, blockScalarSqGrad (fun p => u p a)) +
          ∑ a : Fin d, (∑ p : Fin L × Fin L, b_wt p * u p a) ^ 2) := by
  rw [Finset.sum_comm]
  calc ∑ a : Fin d, ∑ p : Fin L × Fin L, (u p a) ^ 2
      ≤ ∑ a : Fin d, max (4 * C_wt) 2 * (L : ℝ) ^ 2 *
          (blockScalarSqGrad (fun p => u p a) + (∑ p : Fin L × Fin L, b_wt p * u p a) ^ 2) :=
        Finset.sum_le_sum fun a _ =>
          scalar_block_poincare hL b_wt hb_nn hb_sum C_wt hC_wt hb_upper (fun p => u p a)
    _ = max (4 * C_wt) 2 * (L : ℝ) ^ 2 *
          ((∑ a : Fin d, blockScalarSqGrad (fun p => u p a)) +
            ∑ a : Fin d, (∑ p : Fin L × Fin L, b_wt p * u p a) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-- Lie-algebra-valued (`𝔤`-valued, tensored with `I_d`) block Poincaré inequality in Frobenius norm
(`v1.tex:1022`). -/
public theorem lie_block_poincare (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {L : ℕ} (hL : 1 ≤ L)
    (b_wt : (Fin L × Fin L) → ℝ) (hb_nn : ∀ p, 0 ≤ b_wt p)
    (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2)
    (U : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hU_mem : ∀ p, U p ∈ Submodule.span ℝ (Set.range T)) :
    ∑ p : Fin L × Fin L, frobNormSq (U p) ≤
      max (4 * C_wt) 2 * (L : ℝ) ^ 2 *
        (((∑ k : Fin (L - 1), ∑ j : Fin L,
            frobNormSq (U (⟨k.1 + 1, by omega⟩, j) - U (⟨k.1, by omega⟩, j))) +
          (∑ i : Fin L, ∑ k : Fin (L - 1),
            frobNormSq (U (i, ⟨k.1 + 1, by omega⟩) - U (i, ⟨k.1, by omega⟩)))) +
          frobNormSq (∑ p : Fin L × Fin L, (b_wt p : ℂ) • U p)) := by
  let u : (Fin L × Fin L) → Fin M.dim → ℝ := fun p a => frobInner (T a) (U p)
  have hparseval : ∀ X ∈ Submodule.span ℝ (Set.range T),
      frobNormSq X = ∑ a : Fin M.dim, (frobInner (T a) X) ^ 2 := by
    intro X hX
    have hexp := span_expand_orthonormal_30b T horth X hX
    conv_lhs => rw [hexp]
    unfold frobNormSq
    rw [frobInner_sum_left_30b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_sum_right_30b, Finset.sum_eq_single a]
    · rw [frobInner_smul_left_30b, frobInner_smul_right_30b, horth a a]; simp [sq]
    · intro b _ hba; rw [frobInner_smul_left_30b, frobInner_smul_right_30b, horth a b]; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hL_eq : ∑ p : Fin L × Fin L, frobNormSq (U p) = ∑ p, ∑ a, (u p a) ^ 2 :=
    Finset.sum_congr rfl fun p _ => hparseval (U p) (hU_mem p)
  have hQ_mem : (∑ p : Fin L × Fin L, (b_wt p : ℂ) • U p) ∈ Submodule.span ℝ (Set.range T) :=
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ (b_wt p) (hU_mem p)
  have hQ_eq : frobNormSq (∑ p : Fin L × Fin L, (b_wt p : ℂ) • U p) =
      ∑ a : Fin M.dim, (∑ p : Fin L × Fin L, b_wt p * u p a) ^ 2 := by
    rw [hparseval _ hQ_mem]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_sum_right_30b]
    congr 1
    refine Finset.sum_congr rfl fun p _ => frobInner_smul_right_30b _ _ _
  have hG_eq : ∑ a : Fin M.dim, blockScalarSqGrad (fun p => u p a) =
      (∑ k : Fin (L - 1), ∑ j : Fin L,
        frobNormSq (U (⟨k.1 + 1, by omega⟩, j) - U (⟨k.1, by omega⟩, j))) +
      (∑ i : Fin L, ∑ k : Fin (L - 1),
        frobNormSq (U (i, ⟨k.1 + 1, by omega⟩) - U (i, ⟨k.1, by omega⟩))) := by
    unfold blockScalarSqGrad
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hparseval _ (Submodule.sub_mem _ (hU_mem _) (hU_mem _))]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [u]; rw [frobInner_sub_right_30b]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hparseval _ (Submodule.sub_mem _ (hU_mem _) (hU_mem _))]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [u]; rw [frobInner_sub_right_30b]
  rw [hL_eq, ← hG_eq, hQ_eq]
  exact vec_block_poincare hL b_wt hb_nn hb_sum C_wt hC_wt hb_upper u

/-- Multi-block / exterior zero-extension block Poincaré inequality (`SharpO4 §5.2 p. 44`,
`v1.tex:1022`): extending a field `u : Ω → Fin d → ℝ` by zero outside any finite subset `Ω` of
block-indexed sites `B × (Fin L × Fin L)` yields `‖u‖²_Ω ≤ max (4 * C_wt) 2 * L² * (‖d(ext₀ u)‖² + ‖Q(ext₀ u)‖²)`,
automatically including all internal block edges and coarse rows incident to `Ω`. -/
public theorem exterior_zero_ext_block_poincare {Block : Type*} [Fintype Block] [DecidableEq Block]
    {L d : ℕ} (hL : 1 ≤ L) (b_wt : (Fin L × Fin L) → ℝ) (hb_nn : ∀ p, 0 ≤ b_wt p)
    (hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1)
    (C_wt : ℝ) (hC_wt : 0 < C_wt) (hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2)
    (Ω : Finset (Block × (Fin L × Fin L)))
    (u : (Block × (Fin L × Fin L)) → (Fin d → ℝ)) :
    let u0 : Block → (Fin L × Fin L) → (Fin d → ℝ) :=
      fun Y p => if (Y, p) ∈ Ω then u (Y, p) else 0
    ∑ x ∈ Ω, ∑ a : Fin d, (u x a) ^ 2 ≤
      max (4 * C_wt) 2 * (L : ℝ) ^ 2 *
        ((∑ Y : Block, ∑ a : Fin d, blockScalarSqGrad (fun p => u0 Y p a)) +
          ∑ Y : Block, ∑ a : Fin d, (∑ p : Fin L × Fin L, b_wt p * u0 Y p a) ^ 2) := by
  intro u0
  have hlhs : ∑ x ∈ Ω, ∑ a : Fin d, (u x a) ^ 2 =
      ∑ Y : Block, ∑ p : Fin L × Fin L, ∑ a : Fin d, (u0 Y p a) ^ 2 := by
    have hprod : ∑ x : Block × (Fin L × Fin L), ∑ a : Fin d, (u0 x.1 x.2 a) ^ 2 =
        ∑ Y : Block, ∑ p : Fin L × Fin L, ∑ a : Fin d, (u0 Y p a) ^ 2 :=
      Fintype.sum_prod_type (fun x : Block × (Fin L × Fin L) => ∑ a : Fin d, (u0 x.1 x.2 a) ^ 2)
    rw [← hprod]
    have hpt : ∀ x : Block × (Fin L × Fin L),
        (∑ a : Fin d, (u0 x.1 x.2 a) ^ 2) = if x ∈ Ω then ∑ a : Fin d, (u x a) ^ 2 else 0 := by
      intro ⟨Y, p⟩
      by_cases hx : (Y, p) ∈ Ω
      · simp [u0, hx]
      · simp [u0, hx]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hlhs]
  calc ∑ Y : Block, ∑ p : Fin L × Fin L, ∑ a : Fin d, (u0 Y p a) ^ 2
      ≤ ∑ Y : Block, max (4 * C_wt) 2 * (L : ℝ) ^ 2 *
          ((∑ a : Fin d, blockScalarSqGrad (fun p => u0 Y p a)) +
            ∑ a : Fin d, (∑ p : Fin L × Fin L, b_wt p * u0 Y p a) ^ 2) :=
        Finset.sum_le_sum fun Y _ =>
          vec_block_poincare hL b_wt hb_nn hb_sum C_wt hC_wt hb_upper (u0 Y)
    _ = max (4 * C_wt) 2 * (L : ℝ) ^ 2 *
          ((∑ Y : Block, ∑ a : Fin d, blockScalarSqGrad (fun p => u0 Y p a)) +
            ∑ Y : Block, ∑ a : Fin d, (∑ p : Fin L × Fin L, b_wt p * u0 Y p a) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-! ### 3. Smooth `C^∞` Compactly Supported `L/5` Bump Weights & `GroupObsSpec` (`SharpO4 §4 p. 34`) -/

/-- Canonical `C^∞` even nonnegative compactly supported 1D bump function supported on `(-1, 1)`:
`smoothBump1D x = exp(-1 / (1 - x²))` for `|x| < 1` and `0` for `|x| ≥ 1`. -/
noncomputable def smoothBump1D (x : ℝ) : ℝ :=
  expNegInvGlue (1 - x ^ 2)

public theorem contDiff_smoothBump1D : ContDiff ℝ (⊤ : ℕ∞) smoothBump1D :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

public lemma smoothBump1D_even (x : ℝ) : smoothBump1D (-x) = smoothBump1D x := by
  simp [smoothBump1D]

public lemma smoothBump1D_nonneg (x : ℝ) : 0 ≤ smoothBump1D x :=
  expNegInvGlue.nonneg _

public lemma smoothBump1D_eq_zero_iff (x : ℝ) : smoothBump1D x = 0 ↔ 1 ≤ |x| := by
  unfold smoothBump1D
  rw [expNegInvGlue.zero_iff_nonpos]
  constructor
  · intro h
    have h1 : 1 ≤ x ^ 2 := by linarith
    have h2 : (1 : ℝ) ^ 2 ≤ |x| ^ 2 := by rw [one_pow, sq_abs]; exact h1
    nlinarith [abs_nonneg x]
  · intro h
    have h1 : (1 : ℝ) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ zero_le_one h 2
    rw [one_pow, sq_abs] at h1
    linarith

public lemma smoothBump1D_pos_iff (x : ℝ) : 0 < smoothBump1D x ↔ |x| < 1 := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have hz := (smoothBump1D_eq_zero_iff x).mpr hge
    linarith
  · intro h
    refine lt_of_le_of_ne (smoothBump1D_nonneg x) ?_
    intro hz
    have hge := (smoothBump1D_eq_zero_iff x).mp hz.symm
    linarith

public lemma smoothBump1D_le_exp_neg_one (x : ℝ) : smoothBump1D x ≤ Real.exp (-1) := by
  unfold smoothBump1D
  have h1 : 1 - x ^ 2 ≤ 1 := by linarith [sq_nonneg x]
  have h2 := expNegInvGlue.monotone h1
  have hval : expNegInvGlue 1 = Real.exp (-1) := by unfold expNegInvGlue; simp
  rwa [hval] at h2

public lemma smoothBump1D_ge_on_half (x : ℝ) (hx : |x| ≤ 1 / 2) :
    Real.exp (-(4 / 3 : ℝ)) ≤ smoothBump1D x := by
  unfold smoothBump1D
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at h1; linarith
  have hge : (3 / 4 : ℝ) ≤ 1 - x ^ 2 := by linarith
  have h2 := expNegInvGlue.monotone hge
  have hval : expNegInvGlue (3 / 4 : ℝ) = Real.exp (-(4 / 3 : ℝ)) := by
    unfold expNegInvGlue
    have hnot : ¬((3 / 4 : ℝ) ≤ 0) := by norm_num
    simp only [hnot, ↓reduceIte]
    congr 1; norm_num
  rwa [hval] at h2

/-- Unnormalized 1D smooth `L/5`-supported centered bump on `Fin L`. -/
noncomputable def smoothL5BumpRaw1D (L : ℕ) (i : Fin L) : ℝ :=
  smoothBump1D (((i.val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5))

/-- Normalization sum `Z₁(L) = ∑ i : Fin L, smoothL5BumpRaw1D L i`. -/
noncomputable def smoothL5BumpZ1D (L : ℕ) : ℝ :=
  ∑ i : Fin L, smoothL5BumpRaw1D L i

/-- Normalized 1D smooth `L/5`-supported bump weight on `Fin L`. -/
noncomputable def smoothL5BumpWeight1D (L : ℕ) (i : Fin L) : ℝ :=
  smoothL5BumpRaw1D L i / smoothL5BumpZ1D L

/-- Normalized 2D product smooth `C^∞` `L/5`-supported bump weight on `Fin L × Fin L`
(`SharpO4 §4 p. 34`). -/
noncomputable def smoothL5BumpWeight (L : ℕ) (p : Fin L × Fin L) : ℝ :=
  smoothL5BumpWeight1D L p.1 * smoothL5BumpWeight1D L p.2

private lemma smoothL5BumpRaw1D_rev (L : ℕ) (i : Fin L) :
    smoothL5BumpRaw1D L (Fin.rev i) = smoothL5BumpRaw1D L i := by
  unfold smoothL5BumpRaw1D
  have hrev : ((Fin.rev i).val : ℝ) = (L : ℝ) - (i.val : ℝ) - 1 := by
    have h1 : (Fin.rev i).val = L - (i.val + 1) := Fin.val_rev i
    have hlt : i.val + 1 ≤ L := i.isLt
    rw [h1, Nat.cast_sub hlt, Nat.cast_add, Nat.cast_one]
    ring
  have hneg : (((Fin.rev i).val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5) =
      -(((i.val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5)) := by
    rw [hrev]; ring
  rw [hneg, smoothBump1D_even]

private lemma smoothL5BumpZ1D_lower {L : ℕ} (hL : 6 ≤ L) :
    ((L : ℝ) / 10) * Real.exp (-(4 / 3 : ℝ)) ≤ smoothL5BumpZ1D L := by
  let a : ℕ := (4 * L + 4) / 10
  let b : ℕ := (6 * L - 5) / 10
  have ha_le_b : a ≤ b := by dsimp only [a, b]; omega
  have hb_lt_L : b < L := by dsimp only [b]; omega
  have hcount : L ≤ 10 * (b - a + 1) := by dsimp only [a, b]; omega
  let S : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => a ≤ i.val ∧ i.val ≤ b)
  have hS_card : S.card = b - a + 1 := by
    have hbij : S = (Finset.Icc a b).attach.map
        ⟨fun x => ⟨x.1, by have := (Finset.mem_Icc.mp x.2).2; omega⟩,
         fun x y h => Subtype.ext (congrArg Fin.val h)⟩ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨i.val, ⟨h1, h2⟩, Fin.ext rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, hk⟩; rw [← hk]; exact ⟨h1, h2⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Icc]
    omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hS_ge : ∀ i ∈ S, Real.exp (-(4 / 3 : ℝ)) ≤ smoothL5BumpRaw1D L i := by
    intro i hi
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    have h10_lo : 4 * L ≤ 10 * i.val + 5 := by dsimp only [a] at h1; omega
    have h10_hi : 10 * i.val + 5 ≤ 6 * L := by dsimp only [b] at h2; omega
    have hr_lo : 4 * (L : ℝ) ≤ 10 * (i.val : ℝ) + 5 := by exact_mod_cast h10_lo
    have hr_hi : 10 * (i.val : ℝ) + 5 ≤ 6 * (L : ℝ) := by exact_mod_cast h10_hi
    have habs : |((i.val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) / 5),
        div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) / 5), abs_le]
      constructor <;> linarith
    exact smoothBump1D_ge_on_half _ habs
  have hS_card_r : (L : ℝ) / 10 ≤ (S.card : ℝ) := by
    rw [hS_card]
    have hc : (L : ℝ) ≤ 10 * ((b - a + 1 : ℕ) : ℝ) := by exact_mod_cast hcount
    linarith
  unfold smoothL5BumpZ1D
  calc ((L : ℝ) / 10) * Real.exp (-(4 / 3 : ℝ))
      ≤ (S.card : ℝ) * Real.exp (-(4 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hS_card_r (Real.exp_pos _).le
    _ = ∑ _i ∈ S, Real.exp (-(4 / 3 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, smoothL5BumpRaw1D L i := Finset.sum_le_sum hS_ge
    _ ≤ ∑ i : Fin L, smoothL5BumpRaw1D L i :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => smoothBump1D_nonneg _)

public lemma smoothL5BumpZ1D_pos {L : ℕ} (hL : 6 ≤ L) : 0 < smoothL5BumpZ1D L := by
  have h := smoothL5BumpZ1D_lower hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hpos : 0 < ((L : ℝ) / 10) * Real.exp (-(4 / 3 : ℝ)) := by positivity
  linarith

public lemma smoothL5BumpWeight_nonneg (L : ℕ) (hL : 6 ≤ L) (p : Fin L × Fin L) :
    0 ≤ smoothL5BumpWeight L p := by
  unfold smoothL5BumpWeight smoothL5BumpWeight1D
  have hz := (smoothL5BumpZ1D_pos hL).le
  exact mul_nonneg (div_nonneg (smoothBump1D_nonneg _) hz) (div_nonneg (smoothBump1D_nonneg _) hz)

public lemma smoothL5BumpWeight_sum (L : ℕ) (hL : 6 ≤ L) :
    ∑ p : Fin L × Fin L, smoothL5BumpWeight L p = 1 := by
  have hz : smoothL5BumpZ1D L ≠ 0 := (smoothL5BumpZ1D_pos hL).ne'
  have h1D : ∑ i : Fin L, smoothL5BumpWeight1D L i = 1 := by
    unfold smoothL5BumpWeight1D
    rw [← Finset.sum_div]
    exact div_self hz
  unfold smoothL5BumpWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, h1D, mul_one]
  exact h1D

public lemma smoothL5BumpWeight_le (L : ℕ) (hL : 6 ≤ L) (p : Fin L × Fin L) :
    smoothL5BumpWeight L p ≤ 225 / (L : ℝ) ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have h3 : (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]
      have h1 : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    by_contra hgt
    push Not at hgt
    have : (3 / 2 : ℝ) ^ 3 < (Real.exp (1 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  have h1D : ∀ i : Fin L, smoothL5BumpWeight1D L i ≤ 15 / (L : ℝ) := by
    intro i
    unfold smoothL5BumpWeight1D
    have hnum := smoothBump1D_le_exp_neg_one (((i.val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5))
    have hden := smoothL5BumpZ1D_lower hL
    have hden_pos : 0 < ((L : ℝ) / 10) * Real.exp (-(4 / 3 : ℝ)) := by positivity
    calc smoothL5BumpRaw1D L i / smoothL5BumpZ1D L
        ≤ Real.exp (-1) / (((L : ℝ) / 10) * Real.exp (-(4 / 3 : ℝ))) :=
          div_le_div₀ (Real.exp_pos _).le hnum hden_pos hden
      _ = (10 * Real.exp (1 / 3 : ℝ)) / (L : ℝ) := by
          have hexp_eq : Real.exp (-1) / Real.exp (-(4 / 3 : ℝ)) = Real.exp (1 / 3 : ℝ) := by
            rw [← Real.exp_sub]; congr 1; ring
          calc Real.exp (-1) / (((L : ℝ) / 10) * Real.exp (-(4 / 3 : ℝ)))
              = (10 * (Real.exp (-1) / Real.exp (-(4 / 3 : ℝ)))) / (L : ℝ) := by
                field_simp [hL_pos.ne', (Real.exp_pos _).ne']
            _ = (10 * Real.exp (1 / 3 : ℝ)) / (L : ℝ) := by rw [hexp_eq]
      _ ≤ (10 * (3 / 2 : ℝ)) / (L : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hL_pos.le
      _ = 15 / (L : ℝ) := by ring
  unfold smoothL5BumpWeight
  have h1 := h1D p.1
  have h2 := h1D p.2
  have hnn2 : 0 ≤ smoothL5BumpWeight1D L p.2 :=
    div_nonneg (smoothBump1D_nonneg _) (smoothL5BumpZ1D_pos hL).le
  calc smoothL5BumpWeight1D L p.1 * smoothL5BumpWeight1D L p.2
      ≤ (15 / (L : ℝ)) * (15 / (L : ℝ)) := mul_le_mul h1 h2 hnn2 (by positivity)
    _ = 225 / (L : ℝ) ^ 2 := by ring

public lemma smoothL5BumpWeight_support (L : ℕ) (hL : 6 ≤ L) (p : Fin L × Fin L)
    (hout : (L : ℝ) / 5 ≤ |(p.1.val : ℝ) - ((L : ℝ) - 1) / 2| ∨
            (L : ℝ) / 5 ≤ |(p.2.val : ℝ) - ((L : ℝ) - 1) / 2|) :
    smoothL5BumpWeight L p = 0 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) / 5 := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    positivity
  unfold smoothL5BumpWeight smoothL5BumpWeight1D smoothL5BumpRaw1D
  rcases hout with h1 | h2
  · have hge : 1 ≤ |((p.1.val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5)| := by
      rw [abs_div, abs_of_pos hL_pos, one_le_div hL_pos]; exact h1
    rw [(smoothBump1D_eq_zero_iff _).mpr hge, zero_div, zero_mul]
  · have hge : 1 ≤ |((p.2.val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5)| := by
      rw [abs_div, abs_of_pos hL_pos, one_le_div hL_pos]; exact h2
    rw [(smoothBump1D_eq_zero_iff _).mpr hge, zero_div, mul_zero]

public lemma smoothL5BumpWeight_pos_inner (L : ℕ) (hL : 6 ≤ L) (p : Fin L × Fin L)
    (h1 : |(p.1.val : ℝ) - ((L : ℝ) - 1) / 2| ≤ (L : ℝ) / 10)
    (h2 : |(p.2.val : ℝ) - ((L : ℝ) - 1) / 2| ≤ (L : ℝ) / 10) :
    0 < smoothL5BumpWeight L p := by
  have hL_pos : (0 : ℝ) < (L : ℝ) / 5 := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    positivity
  unfold smoothL5BumpWeight smoothL5BumpWeight1D smoothL5BumpRaw1D
  have hp1 : 0 < smoothBump1D (((p.1.val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5)) := by
    rw [smoothBump1D_pos_iff, abs_div, abs_of_pos hL_pos, div_lt_one hL_pos]; linarith
  have hp2 : 0 < smoothBump1D (((p.2.val : ℝ) - ((L : ℝ) - 1) / 2) / ((L : ℝ) / 5)) := by
    rw [smoothBump1D_pos_iff, abs_div, abs_of_pos hL_pos, div_lt_one hL_pos]; linarith
  have hz := smoothL5BumpZ1D_pos hL
  positivity

public lemma smoothL5BumpWeight_rev (L : ℕ) (p : Fin L × Fin L) :
    smoothL5BumpWeight L (Fin.rev p.1, p.2) = smoothL5BumpWeight L p ∧
    smoothL5BumpWeight L (p.1, Fin.rev p.2) = smoothL5BumpWeight L p := by
  unfold smoothL5BumpWeight smoothL5BumpWeight1D
  exact ⟨by rw [smoothL5BumpRaw1D_rev], by rw [smoothL5BumpRaw1D_rev]⟩

public lemma smoothL5BumpWeight_first_moment_zero (L : ℕ) (hL : 6 ≤ L) :
    (∑ p : Fin L × Fin L, smoothL5BumpWeight L p * ((p.1.val : ℝ) - ((L : ℝ) - 1) / 2)) = 0 ∧
    (∑ p : Fin L × Fin L, smoothL5BumpWeight L p * ((p.2.val : ℝ) - ((L : ℝ) - 1) / 2)) = 0 := by
  have h1D : ∑ i : Fin L, smoothL5BumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2) = 0 := by
    have hrev : ∑ i : Fin L, smoothL5BumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2) =
        ∑ i : Fin L, smoothL5BumpWeight1D L (Fin.rev i) * (((Fin.rev i).val : ℝ) - ((L : ℝ) - 1) / 2) :=
      (Equiv.sum_comp Fin.revPerm (fun i : Fin L =>
        smoothL5BumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2))).symm
    have hneg : ∑ i : Fin L, smoothL5BumpWeight1D L (Fin.rev i) *
          (((Fin.rev i).val : ℝ) - ((L : ℝ) - 1) / 2) =
        -(∑ i : Fin L, smoothL5BumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hval : ((Fin.rev i).val : ℝ) = (L : ℝ) - (i.val : ℝ) - 1 := by
        have h1 : (Fin.rev i).val = L - (i.val + 1) := Fin.val_rev i
        have hlt : i.val + 1 ≤ L := i.isLt
        rw [h1, Nat.cast_sub hlt, Nat.cast_add, Nat.cast_one]; ring
      unfold smoothL5BumpWeight1D
      rw [smoothL5BumpRaw1D_rev, hval]; ring
    linarith
  have hsum1D : ∑ i : Fin L, smoothL5BumpWeight1D L i = 1 := by
    unfold smoothL5BumpWeight1D
    rw [← Finset.sum_div]
    exact div_self (smoothL5BumpZ1D_pos hL).ne'
  constructor
  · unfold smoothL5BumpWeight
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin L,
        ∑ j : Fin L, smoothL5BumpWeight1D L i * smoothL5BumpWeight1D L j *
          ((i.val : ℝ) - ((L : ℝ) - 1) / 2) =
        smoothL5BumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2) := by
      intro i
      calc ∑ j, smoothL5BumpWeight1D L i * smoothL5BumpWeight1D L j *
              ((i.val : ℝ) - ((L : ℝ) - 1) / 2)
          = (∑ j, smoothL5BumpWeight1D L j) *
              (smoothL5BumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = smoothL5BumpWeight1D L i * ((i.val : ℝ) - ((L : ℝ) - 1) / 2) := by
            rw [hsum1D, one_mul]
    simp_rw [hrow]; exact h1D
  · unfold smoothL5BumpWeight
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin L,
        ∑ j : Fin L, smoothL5BumpWeight1D L i * smoothL5BumpWeight1D L j *
          ((j.val : ℝ) - ((L : ℝ) - 1) / 2) = 0 := by
      intro i
      calc ∑ j, smoothL5BumpWeight1D L i * smoothL5BumpWeight1D L j *
              ((j.val : ℝ) - ((L : ℝ) - 1) / 2)
          = smoothL5BumpWeight1D L i *
              ∑ j, smoothL5BumpWeight1D L j * ((j.val : ℝ) - ((L : ℝ) - 1) / 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [h1D, mul_zero]
    simp_rw [hrow]; simp

/-- Concrete `GroupObsSpec M L` instantiated with the smooth `C^∞` `L/5`-supported bump weights
`smoothL5BumpWeight L` (`L ≥ 6`) and any tube radius `0 < δ_obs ≤ generalTubeMaxRadius M hM`. -/
noncomputable def smoothL5GroupObsSpec (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (L : ℕ) (hL : 6 ≤ L)
    (δ_obs : ℝ) (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM) :
    GroupObsSpec M L :=
  generalGroupObsSpecOfWeightsAndRadius M hM L δ_obs hδ_pos hδ_le
    (smoothL5BumpWeight L)
    (smoothL5BumpWeight_nonneg L hL)
    (smoothL5BumpWeight_sum L hL)
    225 (by norm_num)
    (smoothL5BumpWeight_le L hL)

/-- Exact Borel measurability of `cfg ↦ spec.proj (blockMatrixMean M spec cfg)` for the
smooth `C^∞` `L/5`-supported bump specification `smoothL5GroupObsSpec`. -/
public theorem smoothL5GroupObsSpec_proj_meas (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (L : ℕ) (hL : 6 ≤ L)
    (δ_obs : ℝ) (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM) :
    let spec := smoothL5GroupObsSpec M hM L hL δ_obs hδ_pos hδ_le
    Measurable (fun cfg : (Fin L × Fin L) → M.G => spec.proj (blockMatrixMean M spec cfg)) :=
  generalGroupObsSpecOfWeightsAndRadius_proj_meas M hM L δ_obs hδ_pos hδ_le
    (smoothL5BumpWeight L)
    (smoothL5BumpWeight_nonneg L hL)
    (smoothL5BumpWeight_sum L hL)
    225 (by norm_num)
    (smoothL5BumpWeight_le L hL)

end PCMMassGap
