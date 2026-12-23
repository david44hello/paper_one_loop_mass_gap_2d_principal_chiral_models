-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.BlockDensityRenewal30B
public import PCMMassGap.Proofs.OneStepEnergyAndCoreReserve30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lie-Algebra `Ad`-Invariant Bilinear Uniqueness, Concrete Periodized Retained Kinetic Energy `E_{h, t}` & `[SharpO4 Lemma 5.5]` `C^8` Contraction

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) closing three
structural bridges of Section 3 (`v1.tex:1180–1255`, `[SharpO4 §5.5–5.6, Lemma 5.5]`):

1. **Simple Compact Lie Algebra Center Vanishing & `Ad`-Invariant Symmetric Bilinear Uniqueness
   (`simple_lie_center_zero`, `simple_lie_ad_inv_symm_bilin_eq_scalar`):**
   - Directly from `hM : IsSimpleNonAbelianModel M` (`hM.has_orthonormal_lie_basis`):
     - Proves `Z(𝔤) = {0}` and that every infinitesimally `Ad`-invariant linear form on `𝔤`
       vanishes identically (`v1.tex:1180–1186`).
     - Proves by real symmetric spectral decomposition + simplicity of `𝔤` that EVERY
       infinitesimally `Ad`-invariant symmetric real bilinear form on `𝔤` is a scalar multiple
       `λ • 1` of the Frobenius trace inner product (`v1.tex:1186–1193`), so ONE scalar kinetic
       compensation suffices!
2. **Concrete Periodized Auxiliary Kinetic Operator `torusXKer` & Retained Kinetic Energy `E_{h'+1, t}`
   (`torusXKer_row_l1_bound`, `retainedKineticEnergy30B_all_bounds`):**
   - Periodizes `fam.X_ker (h' + 1)` from `ScalarBlockOperatorFamily` onto `TorusSite m`, proving
     summability and UNIFORM row `ℓ¹` bound `≤ fam.C_M` directly from `fam.completion_4_8_V` and
     `fam.M_asym_bounds`.
   - Defines the concrete measurable retained kinetic energy `retainedKineticEnergy30B` and proves
     UNIFORM-in-`(h', m)` lower bound `d₀ * torusCappedChordSum M t V ≤ E V` AND small-ball upper
     bound `E V ≤ (4 * c₀ + 2 * fam.C_M ^ 2) * m² / H` on `torusMaxDistId M V ≤ H^{-1/2}`!
3. **`[SharpO4 Lemma 5.5]` `C^8` Old-Error Contraction & Order-`≥ 5` Taylor Inflation
   (`taylor_order5_inflation_bound`, `lemma_5_5_old_error_contraction_closure`):**
   - Proves that for `b ∈ [H_j / 2, 2 H_j]`, `g = b^{-1/2}`, `M = ⌈(log H_j)²⌉`, `p_j = (log H_j)^P`,
     and any fixed polylog degree `D`, `C_L * M^D * p_j^D * g^{4.8} ≤ g^{4.6}` once `H_j` is large;
   - Combines the `L²`-anchor old-error contraction `(C / L + o(1)) * H_j^{-2.05}` (fluctuation
     removal `C_L M^D p_j^{-2}` + `L²` anchor sum of `C / L³`) with
     `renewed_regular_error_volume_and_delta_closure` to conclude `H_{j-1}^{-2.05} ≤ 1`,
     `|R_{h+1}(V)| ≤ m²`, and `|Δ| ≤ C_hess H_j^{-1.05}`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Simple Compact Lie Algebra: Zero Center & `Ad`-Invariant Symmetric Bilinear Uniqueness -/

private lemma frobInner_symm_kc {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have hct : (Aᴴ * B)ᴴ = Bᴴ * A := by simp [Matrix.conjTranspose_mul]
  have htr : (Bᴴ * A).trace = starRingEnd ℂ (Aᴴ * B).trace := by
    rw [← hct, Matrix.trace_conjTranspose, RCLike.star_def]
  rw [htr, Complex.conj_re]

private lemma frobInner_add_left_kc {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_add_right_kc {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_real_smul_left_kc {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((c : ℂ) • A) B = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma frobInner_real_smul_right_kc {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((c : ℂ) • B) = c * frobInner A B := by
  rw [frobInner_symm_kc, frobInner_real_smul_left_kc, frobInner_symm_kc]

private lemma frobInner_sum_left_kc {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, frobInner (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_left_kc, ih, Finset.sum_insert ha]

private lemma frobInner_sum_right_kc {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (B : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  rw [frobInner_symm_kc, frobInner_sum_left_kc]
  exact Finset.sum_congr rfl fun i _ => frobInner_symm_kc _ _

private lemma frobNormSq_nonneg_kc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  change 0 ≤ (starRingEnd ℂ (A j i) * A j i).re
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]

private lemma frobNormSq_eq_zero_iff_kc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    ext i j
    unfold frobNormSq frobInner Matrix.trace Matrix.diag at h0
    rw [Complex.re_sum] at h0
    have hterm_nn : ∀ r : Fin N, 0 ≤ ((Aᴴ * A) r r).re := fun r => by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      change 0 ≤ (starRingEnd ℂ (A k r) * A k r).re
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (A k r).re, sq_nonneg (A k r).im]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hterm_nn r)).mp h0 j (Finset.mem_univ j)
    rw [Matrix.mul_apply, Complex.re_sum] at hj
    have hik_nn : ∀ k : Fin N, 0 ≤ ((Aᴴ) j k * A k j).re := fun k => by
      change 0 ≤ (starRingEnd ℂ (A k j) * A k j).re
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (A k j).re, sq_nonneg (A k j).im]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hik_nn k)).mp hj i (Finset.mem_univ i)
    change (starRingEnd ℂ (A i j) * A i j).re = 0 at hi
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hi
    have hre : (A i j).re = 0 := by nlinarith [sq_nonneg (A i j).re, sq_nonneg (A i j).im]
    have him : (A i j).im = 0 := by nlinarith [sq_nonneg (A i j).re, sq_nonneg (A i j).im]
    exact Complex.ext hre him
  · rintro rfl; simp [frobNormSq, frobInner]

private lemma frobInner_le_mul_sqrt_kc {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hquad : ∀ t : ℝ, 0 ≤ frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := fun t => by
    have hnn := frobNormSq_nonneg_kc ((t : ℂ) • A + B)
    have hexp : frobNormSq ((t : ℂ) • A + B) =
        frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
      unfold frobNormSq
      rw [frobInner_add_left_kc, frobInner_add_right_kc, frobInner_add_right_kc,
        frobInner_real_smul_left_kc, frobInner_real_smul_right_kc,
        frobInner_real_smul_left_kc, frobInner_real_smul_right_kc, frobInner_symm_kc B A]
      ring
    linarith only [hnn, hexp]
  have hsq : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    by_cases hA : frobNormSq A = 0
    · by_contra hgt
      push Not at hgt
      have hne : frobInner A B ≠ 0 := fun h0 => by
        rw [h0, hA, zero_mul, zero_pow (by norm_num)] at hgt; linarith only [hgt]
      have h1 := hquad (-(frobNormSq B + 1) / (2 * frobInner A B))
      rw [hA, zero_mul, zero_add] at h1
      have h2 : 2 * frobInner A B * (-(frobNormSq B + 1) / (2 * frobInner A B)) =
          -(frobNormSq B + 1) := by field_simp [hne]
      linarith only [h1, h2]
    · have hA_pos : 0 < frobNormSq A := lt_of_le_of_ne (frobNormSq_nonneg_kc A) (Ne.symm hA)
      have h1 := hquad (-(frobInner A B) / frobNormSq A)
      have hmul := mul_le_mul_of_nonneg_left h1 hA_pos.le
      have hrew : frobNormSq A * (frobNormSq A * (-(frobInner A B) / frobNormSq A) ^ 2 +
          2 * frobInner A B * (-(frobInner A B) / frobNormSq A) + frobNormSq B) =
          frobNormSq A * frobNormSq B - (frobInner A B) ^ 2 := by
        field_simp [hA_pos.ne']; ring
      linarith only [hmul, hrew]
  have hsqrt_sq : (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) ^ 2 =
      frobNormSq A * frobNormSq B := by
    rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg_kc A), Real.sq_sqrt (frobNormSq_nonneg_kc B)]
  have hnn : 0 ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by positivity
  rw [← sq_abs] at hsq
  rw [← hsqrt_sq] at hsq
  nlinarith only [hsq, abs_nonneg (frobInner A B), hnn]

private lemma frobInner_matAd_skew_kc {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) :
    frobInner (matAd X Y) Z = -frobInner Y (matAd X Z) := by
  unfold frobInner matAd
  have h1 : (X * Y - Y * X)ᴴ * Z = -(Yᴴ * X * Z) + X * Yᴴ * Z := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX,
      Matrix.sub_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have h2 : Yᴴ * (X * Z - Z * X) = Yᴴ * X * Z - Yᴴ * Z * X := by
    rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  have hcyc : (X * Yᴴ * Z).trace = (Yᴴ * Z * X).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  rw [h1, h2, Matrix.trace_add, Matrix.trace_sub, hcyc, Matrix.trace_neg,
    Complex.add_re, Complex.neg_re, Complex.sub_re]
  ring

private lemma matAd_add_right_kc {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ) :
    matAd X (Y + Z) = matAd X Y + matAd X Z := by
  unfold matAd; rw [Matrix.mul_add, Matrix.add_mul]; abel

private lemma matAd_smul_right_kc {N : ℕ} (c : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matAd X ((c : ℂ) • Y) = (c : ℂ) • matAd X Y := by
  unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma span_mem_eq_sum_coords {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : Y ∈ Submodule.span ℝ (Set.range T)) :
    Y = ∑ a : Fin d, (frobInner (T a) Y : ℂ) • T a := by
  have hrc : ∀ c : ℝ, ∀ A : Matrix (Fin N) (Fin N) ℂ, c • A = (c : ℂ) • A := fun c A => by
    ext i j; simp [Complex.real_smul]
  have hmem_comb : ∃ f : Fin d → ℝ, Y = ∑ a : Fin d, (f a : ℂ) • T a := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨a, rfl⟩
      refine ⟨fun b => if b = a then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    · exact ⟨fun _ => 0, by simp⟩
    · rintro x y _ _ ⟨fx, rfl⟩ ⟨fy, rfl⟩
      refine ⟨fun a => fx a + fy a, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by push_cast; rw [add_smul]
    · rintro c x _ ⟨fx, rfl⟩
      refine ⟨fun a => c * fx a, ?_⟩
      rw [hrc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by push_cast; rw [mul_smul]
  rcases hmem_comb with ⟨f, rfl⟩
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [frobInner_sum_right_kc]
  have hcoord : (∑ b : Fin d, frobInner (T a) ((f b : ℂ) • T b)) = f a := by
    rw [Finset.sum_eq_single a]
    · rw [frobInner_real_smul_right_kc, horth a a, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b _ hba
      rw [frobInner_real_smul_right_kc, horth a b, ite_eq_right_iff.mpr (fun h => absurd h.symm hba), mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hcoord]

private lemma sum_coords_mem_span {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (f : Fin d → ℝ) :
    (∑ a : Fin d, (f a : ℂ) • T a) ∈ Submodule.span ℝ (Set.range T) := by
  refine Submodule.sum_mem _ fun a _ => ?_
  have hrc : (f a : ℂ) • T a = f a • T a := by ext i j; simp [Complex.real_smul]
  rw [hrc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **Zero Center & Vanishing of `Ad`-Invariant Linear Forms (`v1.tex:1180–1186`):**
for EVERY eligible simple non-Abelian compact Lie group model `M` with orthonormal Lie-algebra
basis `{T_a}` (`𝔤 = span_ℝ(range T)`):
1. The center of `𝔤` is trivial: `Z ∈ 𝔤 ∧ (∀ X ∈ 𝔤, matAd X Z = 0) → Z = 0`;
2. Every infinitesimally `Ad`-invariant linear form `ℓ : 𝔤 → ℝ` (`∀ a b, ℓ([T_a, T_b]) = 0`)
   vanishes identically on `𝔤` (`∀ a, ℓ(T_a) = 0`)! -/
public theorem simple_lie_center_zero (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcasimir : ∀ b, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG) :
    (∀ Z ∈ Submodule.span ℝ (Set.range T),
      (∀ X ∈ Submodule.span ℝ (Set.range T), matAd X Z = 0) → Z = 0) ∧
    (∀ v : Fin M.dim → ℝ,
      (∀ a b : Fin M.dim, ∑ c : Fin M.dim, v c * frobInner (T c) (matAd (T a) (T b)) = 0) →
      ∀ c : Fin M.dim, v c = 0) := by
  let gSub : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    Submodule.span ℝ (Set.range T)
  have hrc : ∀ c : ℝ, ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, c • A = (c : ℂ) • A := by
    intro c A; ext i j; simp [Complex.real_smul]
  have hcenter : ∀ Z ∈ gSub, (∀ X ∈ gSub, matAd X Z = 0) → Z = 0 := by
    let I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
      { carrier := {Z | Z ∈ gSub ∧ ∀ X ∈ gSub, matAd X Z = 0}
        add_mem' := fun ⟨h1, hz1⟩ ⟨h2, hz2⟩ =>
          ⟨gSub.add_mem h1 h2, fun X hX => by rw [matAd_add_right_kc, hz1 X hX, hz2 X hX, add_zero]⟩
        zero_mem' := ⟨gSub.zero_mem, fun X _ => by simp [matAd]⟩
        smul_mem' := fun c _ ⟨h1, hz1⟩ =>
          ⟨gSub.smul_mem c h1, fun X hX => by rw [hrc, matAd_smul_right_kc, hz1 X hX, smul_zero]⟩ }
    have hIle : I ≤ gSub := fun _ h => h.1
    have hIideal : ∀ X ∈ gSub, ∀ Y ∈ I, matAd X Y ∈ I := fun X hX Y hY => by
      rw [hY.2 X hX]; exact I.zero_mem
    have hI_eq_bot : I = ⊥ := by
      rcases hsimple I hIle hIideal with hbot | htop
      · exact hbot
      · exfalso
        let b0 : Fin M.dim := ⟨0, M.dim_pos⟩
        have hzero_all : ∀ a : Fin M.dim, matAd (T a) (T b0) = 0 := by
          intro a
          have hb_mem : T b0 ∈ I := by rw [htop]; exact Submodule.subset_span ⟨b0, rfl⟩
          exact hb_mem.2 (T a) (Submodule.subset_span ⟨a, rfl⟩)
        have hc0 : M.cG = 0 := by
          rw [← hcasimir b0]
          exact Finset.sum_eq_zero fun a _ => by rw [hzero_all a]; exact (frobNormSq_eq_zero_iff_kc 0).mpr rfl
        linarith only [M.cG_pos, hc0]
    intro Z hZg hZc
    have hZI : Z ∈ I := ⟨hZg, hZc⟩
    rw [hI_eq_bot] at hZI
    exact hZI
  refine ⟨hcenter, fun v hv => ?_⟩
  let V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ c : Fin M.dim, (v c : ℂ) • T c
  have hVg : V ∈ gSub := sum_coords_mem_span T v
  have hVc : ∀ X ∈ gSub, matAd X V = 0 := by
    have hTa : ∀ a : Fin M.dim, matAd (T a) V = 0 := by
      intro a
      have hmem : matAd (T a) V ∈ gSub := by
        dsimp only [V]
        have hsum_ad : matAd (T a) (∑ c : Fin M.dim, (v c : ℂ) • T c) =
            ∑ c : Fin M.dim, (v c : ℂ) • matAd (T a) (T c) := by
          unfold matAd
          rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        rw [hsum_ad]
        refine Submodule.sum_mem _ fun c _ => ?_
        rw [← hrc]; exact Submodule.smul_mem _ _ (hclosed a c)
      rw [span_mem_eq_sum_coords T horth hmem]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hcoord0 : frobInner (T b) (matAd (T a) V) = 0 := by
        rw [frobInner_symm_kc, frobInner_matAd_skew_kc (T a) V (T b) (hskew a)]
        have hval : frobInner V (matAd (T a) (T b)) = 0 := by
          dsimp only [V]
          rw [frobInner_sum_left_kc]
          have hrew : ∑ c : Fin M.dim, frobInner ((v c : ℂ) • T c) (matAd (T a) (T b)) =
              ∑ c : Fin M.dim, v c * frobInner (T c) (matAd (T a) (T b)) :=
            Finset.sum_congr rfl fun c _ => frobInner_real_smul_left_kc _ _ _
          rw [hrew, hv a b]
        linarith only [hval]
      rw [hcoord0]; simp
    intro X hX
    rw [span_mem_eq_sum_coords T horth hX]
    unfold matAd
    rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : (frobInner (T a) X : ℂ) • T a * V - V * (frobInner (T a) X : ℂ) • T a =
        (frobInner (T a) X : ℂ) • matAd (T a) V := by
      unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [h1, hTa a, smul_zero]
  have hV0 : V = 0 := hcenter V hVg hVc
  intro c
  have hinner : frobInner (T c) V = 0 := by rw [hV0]; simp [frobInner]
  dsimp only [V] at hinner
  rw [frobInner_sum_right_kc] at hinner
  have hpick : (∑ b : Fin M.dim, frobInner (T c) ((v b : ℂ) • T b)) = v c := by
    rw [Finset.sum_eq_single c]
    · rw [frobInner_real_smul_right_kc, horth c c, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b _ hbc
      rw [frobInner_real_smul_right_kc, horth c b, ite_eq_right_iff.mpr (fun h => absurd h.symm hbc), mul_zero]
    · intro h; exact absurd (Finset.mem_univ c) h
  linarith only [hinner, hpick]

/-- **`Ad`-Invariant Symmetric Real Bilinear Form Uniqueness (`v1.tex:1186–1193`):**
for EVERY eligible simple non-Abelian compact Lie group model `M` with orthonormal Lie-algebra
basis `{T_a}` and EVERY real symmetric matrix `B : Matrix (Fin M.dim) (Fin M.dim) ℝ` obeying
infinitesimal `Ad`-invariance (`∀ a b c, B([T_a, T_b], T_c) + B(T_b, [T_a, T_c]) = 0`),
there exists a scalar `lam : ℝ` such that `B b c = if b = c then lam else 0`! -/
public theorem simple_lie_ad_inv_symm_bilin_eq_scalar (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (B : Matrix (Fin M.dim) (Fin M.dim) ℝ)
    (hB_symm : B.IsHermitian)
    (hB_ad : ∀ a b c : Fin M.dim,
      (∑ k : Fin M.dim, frobInner (T k) (matAd (T a) (T b)) * B k c) +
      (∑ k : Fin M.dim, B b k * frobInner (T k) (matAd (T a) (T c))) = 0) :
    ∃ lam : ℝ, ∀ b c : Fin M.dim, B b c = if b = c then lam else 0 := by
  let gSub : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    Submodule.span ℝ (Set.range T)
  have hrc : ∀ c : ℝ, ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, c • A = (c : ℂ) • A := by
    intro c A; ext i j; simp [Complex.real_smul]
  let i0 : Fin M.dim := ⟨0, M.dim_pos⟩
  let lam : ℝ := hB_symm.eigenvalues i0
  let v0 : Fin M.dim → ℝ := hB_symm.eigenvectorBasis i0
  have hv0_eig : B *ᵥ v0 = lam • v0 := by
    have h1 := hB_symm.mulVec_eigenvectorBasis i0
    simpa [v0, lam] using h1
  have hv0_ne : v0 ≠ 0 := by
    have hnorm := hB_symm.eigenvectorBasis.orthonormal.1 i0
    intro h0
    have h1 : ‖(hB_symm.eigenvectorBasis i0 : EuclideanSpace ℝ (Fin M.dim))‖ = 0 := by
      have : (hB_symm.eigenvectorBasis i0 : EuclideanSpace ℝ (Fin M.dim)) = 0 := by
        ext a; exact congrFun h0 a
      rw [this, norm_zero]
    linarith only [hnorm, h1]
  let coeff : Matrix (Fin M.repDim) (Fin M.repDim) ℂ → Fin M.dim → ℝ :=
    fun Y b => ∑ c : Fin M.dim, B b c * frobInner (T c) Y
  let LB : Matrix (Fin M.repDim) (Fin M.repDim) ℂ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun Y => ∑ b : Fin M.dim, (coeff Y b : ℂ) • T b
  have hLB_add : ∀ Y Z, LB (Y + Z) = LB Y + LB Z := fun Y Z => by
    dsimp only [LB]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← add_smul]
    congr 1
    have hsum : coeff (Y + Z) b = coeff Y b + coeff Z b := by
      dsimp only [coeff]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by rw [frobInner_add_right_kc]; ring
    rw [hsum, Complex.ofReal_add]
  have hLB_zero : LB 0 = 0 := by
    dsimp only [LB]
    exact Finset.sum_eq_zero fun b _ => by
      have hc0 : coeff 0 b = 0 := Finset.sum_eq_zero fun c _ => by simp [frobInner]
      rw [hc0]; simp
  have hLB_smul : ∀ (r : ℝ) Y, LB (r • Y) = r • LB Y := fun r Y => by
    dsimp only [LB]
    rw [hrc r Y, hrc r (∑ b : Fin M.dim, (coeff Y b : ℂ) • T b), Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
    congr 1
    have hsum : coeff ((r : ℂ) • Y) b = r * coeff Y b := by
      dsimp only [coeff]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [frobInner_real_smul_right_kc]; ring
    rw [hsum, Complex.ofReal_mul]
  have hcomm_basis : ∀ a b : Fin M.dim, LB (matAd (T a) (T b)) = matAd (T a) (LB (T b)) := by
    intro a b
    have hLB_Tb : LB (T b) = ∑ c : Fin M.dim, (B c b : ℂ) • T c := by
      dsimp only [LB]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have h1 : coeff (T b) c = B c b := by
        dsimp only [coeff]
        rw [Finset.sum_eq_single b]
        · rw [horth b b, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
        · intro k _ hkb; rw [horth k b, ite_eq_right_iff.mpr (fun h => absurd h hkb), mul_zero]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [h1]
    have hmem_rhs : matAd (T a) (LB (T b)) ∈ gSub := by
      rw [hLB_Tb]
      have hsum_ad : matAd (T a) (∑ c : Fin M.dim, (B c b : ℂ) • T c) =
          ∑ c : Fin M.dim, (B c b : ℂ) • matAd (T a) (T c) := by
        unfold matAd
        rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [hsum_ad]
      refine Submodule.sum_mem _ fun c _ => ?_
      rw [← hrc]; exact Submodule.smul_mem _ _ (hclosed a c)
    rw [span_mem_eq_sum_coords T horth hmem_rhs]
    dsimp only [LB]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    have hlhs : coeff (matAd (T a) (T b)) d =
        ∑ k : Fin M.dim, frobInner (T k) (matAd (T a) (T b)) * B k d := by
      dsimp only [coeff]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsym : B d k = B k d := congrFun (congrFun hB_symm k) d
      rw [hsym, mul_comm]
    have hrhs : frobInner (T d) (matAd (T a) (LB (T b))) =
        -(∑ k : Fin M.dim, B b k * frobInner (T k) (matAd (T a) (T d))) := by
      rw [hLB_Tb, frobInner_symm_kc, frobInner_matAd_skew_kc (T a) _ (T d) (hskew a),
        frobInner_sum_left_kc]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [frobInner_real_smul_left_kc]
      have hsym : B k b = B b k := congrFun (congrFun hB_symm b) k
      rw [hsym]
    have heq := hB_ad a b d
    rw [hlhs, hrhs]
    congr 1
    linarith only [heq]
  have hcomm_all : ∀ X ∈ gSub, ∀ Y ∈ gSub, LB (matAd X Y) = matAd X (LB Y) := by
    intro X hX Y hY
    rw [span_mem_eq_sum_coords T horth hX, span_mem_eq_sum_coords T horth hY]
    have hmat_sum : ∀ (A B : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        matAd (∑ a : Fin M.dim, A a) (∑ b : Fin M.dim, B b) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, matAd (A a) (B b) := by
      intro A B
      unfold matAd
      rw [Matrix.sum_mul, Matrix.mul_sum]
      simp_rw [Matrix.mul_sum, Matrix.sum_mul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => (Finset.sum_sub_distrib _ _).symm
    have hmat_ad_smul : ∀ (r₁ r₂ : ℂ) (P Q : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        matAd (r₁ • P) (r₂ • Q) = r₁ • (r₂ • matAd P Q) := fun r₁ r₂ P Q => by
      unfold matAd
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_comm r₂ r₁, smul_sub, smul_sub]
    have hLB_sum : ∀ (s : Finset (Fin M.dim))
        (f : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        LB (∑ i ∈ s, f i) = ∑ i ∈ s, LB (f i) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => exact hLB_zero
      | insert a s ha ih => rw [Finset.sum_insert ha, hLB_add, ih, Finset.sum_insert ha]
    rw [hmat_sum, hLB_sum, hLB_sum]
    have hLHS : ∑ a : Fin M.dim, LB (∑ b : Fin M.dim,
          matAd ((frobInner (T a) X : ℂ) • T a) ((frobInner (T b) Y : ℂ) • T b)) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim,
          (frobInner (T a) X : ℂ) • ((frobInner (T b) Y : ℂ) • matAd (T a) (LB (T b))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hLB_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hmat_ad_smul, ← hrc, hLB_smul, ← hrc, hLB_smul, hcomm_basis a b, hrc, hrc]
    rw [hLHS, hmat_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 : LB ((frobInner (T b) Y : ℂ) • T b) = (frobInner (T b) Y : ℂ) • LB (T b) := by
      rw [← hrc, hLB_smul, hrc]
    rw [h1, hmat_ad_smul]
  let I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
    { carrier := {Y | Y ∈ gSub ∧ LB Y = lam • Y}
      add_mem' := fun ⟨h1, e1⟩ ⟨h2, e2⟩ =>
        ⟨gSub.add_mem h1 h2, by rw [hLB_add, e1, e2, smul_add]⟩
      zero_mem' := ⟨gSub.zero_mem, by rw [hLB_zero, smul_zero]⟩
      smul_mem' := fun r _ ⟨h1, e1⟩ =>
        ⟨gSub.smul_mem r h1, by rw [hLB_smul, e1, smul_comm]⟩ }
  have hIle : I ≤ gSub := fun _ h => h.1
  have hIideal : ∀ X ∈ gSub, ∀ Y ∈ I, matAd X Y ∈ I := by
    intro X hX Y ⟨hYg, hYe⟩
    have hmem_ad : matAd X Y ∈ gSub := by
      rw [span_mem_eq_sum_coords T horth hX, span_mem_eq_sum_coords T horth hYg]
      have hmat_sum : ∀ (A B : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          matAd (∑ a : Fin M.dim, A a) (∑ b : Fin M.dim, B b) =
          ∑ a : Fin M.dim, ∑ b : Fin M.dim, matAd (A a) (B b) := by
        intro A B
        unfold matAd
        rw [Matrix.sum_mul, Matrix.mul_sum]
        simp_rw [Matrix.mul_sum, Matrix.sum_mul]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => (Finset.sum_sub_distrib _ _).symm
      rw [hmat_sum]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      have h1 : matAd ((frobInner (T a) X : ℂ) • T a) ((frobInner (T b) Y : ℂ) • T b) =
          (frobInner (T a) X * frobInner (T b) Y) • matAd (T a) (T b) := by
        unfold matAd
        rw [hrc, Complex.ofReal_mul, mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_comm (frobInner (T b) Y : ℂ), smul_sub, smul_sub]
      rw [h1]
      exact Submodule.smul_mem _ _ (hclosed a b)
    refine ⟨hmem_ad, ?_⟩
    rw [hcomm_all X hX Y hYg, hYe, hrc, matAd_smul_right_kc, ← hrc]
  let V0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ a : Fin M.dim, (v0 a : ℂ) • T a
  have hV0_mem : V0 ∈ I := by
    refine ⟨sum_coords_mem_span T v0, ?_⟩
    dsimp only [LB]
    rw [hrc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
    congr 1
    have hcoord : ∀ c : Fin M.dim, frobInner (T c) V0 = v0 c := fun c => by
      dsimp only [V0]
      rw [frobInner_sum_right_kc, Finset.sum_eq_single c]
      · rw [frobInner_real_smul_right_kc, horth c c, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
      · intro a _ hac; rw [frobInner_real_smul_right_kc, horth c a, ite_eq_right_iff.mpr (fun h => absurd h.symm hac), mul_zero]
      · intro h; exact absurd (Finset.mem_univ c) h
    have hsum : coeff V0 b = lam * v0 b := by
      dsimp only [coeff]
      simp_rw [hcoord]
      have h1 := congrFun hv0_eig b
      simpa [Matrix.mulVec, dotProduct] using h1
    rw [hsum, Complex.ofReal_mul]
  have hV0_ne : V0 ≠ 0 := by
    intro h0
    apply hv0_ne
    ext c
    have h1 : frobInner (T c) V0 = 0 := by rw [h0]; simp [frobInner]
    dsimp only [V0] at h1
    rw [frobInner_sum_right_kc, Finset.sum_eq_single c] at h1
    · rw [frobInner_real_smul_right_kc, horth c c, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one] at h1
      exact h1
    · intro a _ hac; rw [frobInner_real_smul_right_kc, horth c a, ite_eq_right_iff.mpr (fun h => absurd h.symm hac), mul_zero]
    · intro h; exact absurd (Finset.mem_univ c) h
  have hI_top : I = gSub := by
    rcases hsimple I hIle hIideal with hbot | htop
    · exfalso; rw [hbot] at hV0_mem; exact hV0_ne hV0_mem
    · exact htop
  refine ⟨lam, fun b c => ?_⟩
  have hTc : LB (T c) = lam • T c := by
    have hmem : T c ∈ I := by rw [hI_top]; exact Submodule.subset_span ⟨c, rfl⟩
    exact hmem.2
  have hinner := congrArg (frobInner (T b)) hTc
  have hlhs : frobInner (T b) (LB (T c)) = B b c := by
    dsimp only [LB]
    rw [frobInner_sum_right_kc, Finset.sum_eq_single b]
    · rw [frobInner_real_smul_right_kc, horth b b, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
      dsimp only [coeff]
      rw [Finset.sum_eq_single c]
      · rw [horth c c, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
      · intro k _ hkc; rw [horth k c, ite_eq_right_iff.mpr (fun h => absurd h hkc), mul_zero]
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro a _ hab; rw [frobInner_real_smul_right_kc, horth b a, ite_eq_right_iff.mpr (fun h => absurd h.symm hab), mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hrhs : frobInner (T b) (lam • T c) = if b = c then lam else 0 := by
    rw [hrc, frobInner_real_smul_right_kc, horth b c]
    split_ifs <;> ring
  linarith only [hinner, hlhs, hrhs]

/-! ### 2. Concrete Periodized Retained Kinetic Energy `E_{h'+1, t}` from `ScalarBlockOperatorFamily` -/

/-- Periodized 4-component edge kernel `X_{h'+1}` on `TorusSite m` obtained from
`fam.X_ker (h' + 1)` (= `fam.M_coarse h'` by `fam.completion_4_8_V`). -/
noncomputable def torusXKer {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h' m : ℕ) [NeZero m]
    (e : Fin 4 × TorusSite m) (y : TorusSite m) : ℝ :=
  ∑' k : LatticeSite,
    fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite y) (latScale m k))

/-- **Uniform Row `ℓ¹` Bound (`≤ fam.C_M`) for `torusXKer`:**
directly from `fam.completion_4_8_V` (`M_coarse h' w ez = X_ker (h' + 1) ez w`) and
`fam.M_asym_bounds`, proves `∑ y : TorusSite m, |torusXKer fam h' m e y| ≤ fam.C_M` uniformly
in ALL histories `h'` and ALL torus sizes `m ≥ 1`! -/
public theorem torusXKer_row_l1_bound {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h' m : ℕ) [NeZero m]
    (e : Fin 4 × TorusSite m) :
    ∑ y : TorusSite m, |torusXKer fam h' m e y| ≤ fam.C_M := by
  have hm_op : 0 ≤ fam.m_op := fam.hm_op.le
  have hexp_ge1 : ∀ w z : LatticeSite,
      (1 : ℝ) ≤ Real.exp (fam.m_op * ((|w.1 - z.1| + |w.2 - z.2| : ℤ) : ℝ)) := fun w z =>
    Real.one_le_exp (mul_nonneg hm_op (by positivity))
  let f : LatticeSite → ℝ := fun w => |fam.M_coarse h' w (e.1, liftSite e.2)|
  have hf_sum_le : ∀ S : Finset LatticeSite, ∑ w ∈ S, f w ≤ fam.C_M := fun S =>
    (Finset.sum_le_sum fun w _ =>
      le_mul_of_one_le_right (abs_nonneg _) (hexp_ge1 w (liftSite e.2))).trans
      ((fam.M_asym_bounds h').2.2.2.2.2.1 (e.1, liftSite e.2) S)
  have hf_summ : Summable f := summable_of_sum_le (fun _ => abs_nonneg _) hf_sum_le
  have hcomp : Summable (fun p : TorusSite m × LatticeSite => f (torusLatticeEquiv m p)) :=
    (torusLatticeEquiv m).summable_iff.mpr hf_summ
  have htsum_eq : ∑' w : LatticeSite, f w =
      ∑ y : TorusSite m, ∑' k : LatticeSite, f (latAdd (liftSite y) (latScale (m : ℤ) k)) := by
    rw [← (torusLatticeEquiv m).tsum_eq, Summable.tsum_prod' hcomp (fun y => hcomp.prod_factor y),
      tsum_fintype]
    rfl
  have htsum_le : ∑' w : LatticeSite, f w ≤ fam.C_M := hf_summ.tsum_le_of_sum_le hf_sum_le
  have hle_y : ∀ y : TorusSite m, |torusXKer fam h' m e y| ≤
      ∑' k : LatticeSite, f (latAdd (liftSite y) (latScale (m : ℤ) k)) := by
    intro y
    unfold torusXKer
    have hEq : (fun k : LatticeSite =>
        |fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite y) (latScale m k))|) =
        fun k : LatticeSite => f (latAdd (liftSite y) (latScale (m : ℤ) k)) := by
      funext k; dsimp only [f]; rw [fam.completion_4_8_V h']
    have hsy_norm : Summable (fun k : LatticeSite =>
        ‖fam.X_ker (h' + 1) (e.1, liftSite e.2) (latAdd (liftSite y) (latScale m k))‖) := by
      have hpf : Summable (fun k : LatticeSite => f (latAdd (liftSite y) (latScale (m : ℤ) k))) :=
        hcomp.prod_factor y
      simpa only [Real.norm_eq_abs, hEq] using hpf
    have h1 := norm_tsum_le_tsum_norm hsy_norm
    simpa only [Real.norm_eq_abs, hEq] using h1
  have hsum_le : ∑ y : TorusSite m,
      ∑' k : LatticeSite, f (latAdd (liftSite y) (latScale (m : ℤ) k)) ≤ fam.C_M := by
    rw [← htsum_eq]; exact htsum_le
  exact (Finset.sum_le_sum fun y _ => hle_y y).trans hsum_le

/-- Printed piecewise direct kinetic energy `∑_e S_t(r_e)` (`v1.tex:876–880`):
`(c₀ / 2) r_e²` on good bonds `r_e ≤ t` and `d₀ t r_e` on bad bonds `r_e > t`. -/
noncomputable def printedDirectEnergy (M : PCMGroupRep) (c0 d0 : ℝ) (m : ℕ) [NeZero m]
    (t : ℝ) (V : TorusConfig M m) : ℝ :=
  ∑ x : TorusSite m,
    (let rx := torusEdgeChord M V x (stepX m)
     let ry := torusEdgeChord M V x (stepY m)
     (if rx ≤ t then (c0 / 2) * rx ^ 2 else d0 * t * rx) +
     (if ry ≤ t then (c0 / 2) * ry ^ 2 else d0 * t * ry))

/-- Concrete measurable retained kinetic energy `E_{h'+1, t}(V)` on `TorusConfig M m` using the
exact printed piecewise direct energy `printedDirectEnergy` plus the masked periodized auxiliary
operator `torusXKer`. -/
noncomputable def retainedKineticEnergy30B (M : PCMGroupRep) {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (c0 d0 : ℝ) (m h' : ℕ) [NeZero m]
    (t : ℝ) (mask : (Fin 4 × TorusSite m) → TorusConfig M m → ℝ)
    (V : TorusConfig M m) : ℝ :=
  printedDirectEnergy M c0 d0 m t V +
    (1 / 2 : ℝ) * ∑ e : Fin 4 × TorusSite m,
      mask e V * frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m e y : ℂ) • (M.ρ (V y) - 1))

/-- **Complete Uniform-in-`(h', m)` Bounds for Concrete `retainedKineticEnergy30B`:**
for ANY `0 < d₀ ≤ c₀ / 2`, ANY measurable `[0, 1]` mask, ANY `h' : ℕ`, ANY `m ≥ 1`, ANY `H > 0`,
and ANY `t > 0`:
1. `Measurable (retainedKineticEnergy30B ...)`
2. `d₀ * torusCappedChordSum M t V ≤ retainedKineticEnergy30B ... V` for ALL `V : TorusConfig M m`
3. On `torusMaxDistId M V ≤ H^{-1/2}`, `retainedKineticEnergy30B ... V ≤ (4 * c₀ + 2 * fam.C_M ^ 2) * m² / H`! -/
public theorem retainedKineticEnergy30B_all_bounds (M : PCMGroupRep) {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    {c0 d0 H t : ℝ} (hc0 : 0 < c0) (hd0 : 0 < d0) (hd0_half : d0 ≤ c0 / 2)
    (hH : 0 < H) (ht : 0 < t)
    (m h' : ℕ) [NeZero m]
    (mask : (Fin 4 × TorusSite m) → TorusConfig M m → ℝ)
    (hmask_meas : ∀ e, Measurable (mask e))
    (hmask_nn : ∀ e V, 0 ≤ mask e V)
    (hmask_le1 : ∀ e V, mask e V ≤ 1) :
    Measurable (retainedKineticEnergy30B M fam c0 d0 m h' t mask) ∧
    (∀ V : TorusConfig M m,
      d0 * torusCappedChordSum M t V ≤ retainedKineticEnergy30B M fam c0 d0 m h' t mask V) ∧
    (∀ V : TorusConfig M m, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      retainedKineticEnergy30B M fam c0 d0 m h' t mask V ≤
        (4 * c0 + 2 * fam.C_M ^ 2) * (m : ℝ) ^ 2 / H) := by
  let K_aux : TorusConfig M m → ℝ := fun V =>
    (1 / 2 : ℝ) * ∑ e : Fin 4 × TorusSite m,
      mask e V * frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m e y : ℂ) • (M.ρ (V y) - 1))
  have hfrob_cont : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
  have hmeas : Measurable (retainedKineticEnergy30B M fam c0 d0 m h' t mask) := by
    unfold retainedKineticEnergy30B
    have hdir_meas : Measurable (printedDirectEnergy M c0 d0 m t) := by
      have hcd : ∀ st x : TorusSite m, Measurable (fun V : TorusConfig M m => torusEdgeChord M V x st) := by
        intro st x
        unfold torusEdgeChord PCMGroupRep.chordDist
        have h1 : Continuous (fun V : TorusConfig M m => M.ρ (V x)) :=
          M.ρ_continuous.comp (continuous_apply x)
        have h2 : Continuous (fun V : TorusConfig M m => M.ρ (V (x + st))) :=
          M.ρ_continuous.comp (continuous_apply (x + st))
        exact Real.continuous_sqrt.measurable.comp (hfrob_cont.measurable.comp (h1.sub h2).measurable)
      unfold printedDirectEnergy
      refine Finset.measurable_sum _ fun x _ => Measurable.add ?_ ?_
      · exact Measurable.ite (measurableSet_le (hcd (stepX m) x) measurable_const)
          (measurable_const.mul ((hcd (stepX m) x).pow_const 2))
          (measurable_const.mul (hcd (stepX m) x))
      · exact Measurable.ite (measurableSet_le (hcd (stepY m) x) measurable_const)
          (measurable_const.mul ((hcd (stepY m) x).pow_const 2))
          (measurable_const.mul (hcd (stepY m) x))
    have hK_meas : Measurable K_aux := by
      refine (Finset.measurable_sum _ fun e _ => ?_).const_mul _
      refine (hmask_meas e).mul (hfrob_cont.measurable.comp ?_)
      have hcont_lin : Continuous (fun V : TorusConfig M m =>
          ∑ y : TorusSite m, (torusXKer fam h' m e y : ℂ) • (M.ρ (V y) - 1)) := by
        refine continuous_finsetSum _ fun y _ => ?_
        have hVy : Continuous (fun V : TorusConfig M m => M.ρ (V y) - 1) :=
          (M.ρ_continuous.comp (continuous_apply y)).sub continuous_const
        exact hVy.const_smul (torusXKer fam h' m e y : ℂ)
      exact hcont_lin.measurable
    exact hdir_meas.add hK_meas
  have hK_nn : ∀ V, 0 ≤ K_aux V := fun V =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ =>
      mul_nonneg (hmask_nn e V) (frobNormSq_nonneg_kc _))
  have hK_small : ∀ V, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      K_aux V ≤ (2 * fam.C_M ^ 2) * (m : ℝ) ^ 2 / H := by
    intro V hV
    have hnorm_y : ∀ y : TorusSite m, Real.sqrt (frobNormSq (M.ρ (V y) - 1)) ≤ H ^ (-(1 / 2 : ℝ)) := by
      intro y
      have h1 : M.chordDist (V y) 1 ≤ torusMaxDistId M V :=
        Finset.le_sup' (fun x : TorusSite m => M.chordDist (V x) 1) (Finset.mem_univ y)
      have hrho1 : M.ρ 1 = 1 := map_one M.ρ
      unfold PCMGroupRep.chordDist at h1
      rw [hrho1] at h1
      exact h1.trans hV
    have hterm_e : ∀ e : Fin 4 × TorusSite m,
        frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m e y : ℂ) • (M.ρ (V y) - 1)) ≤
          fam.C_M ^ 2 / H := by
      intro e
      let A : TorusSite m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
        fun y => (torusXKer fam h' m e y : ℂ) • (M.ρ (V y) - 1)
      have hsq_exp : frobNormSq (∑ y : TorusSite m, A y) =
          ∑ y₁ : TorusSite m, ∑ y₂ : TorusSite m, frobInner (A y₁) (A y₂) := by
        unfold frobNormSq
        rw [frobInner_sum_left_kc]
        exact Finset.sum_congr rfl fun y₁ _ => frobInner_sum_right_kc _ _ _
      have hpair : ∀ y₁ y₂ : TorusSite m,
          frobInner (A y₁) (A y₂) ≤
            (|torusXKer fam h' m e y₁| * H ^ (-(1 / 2 : ℝ))) *
            (|torusXKer fam h' m e y₂| * H ^ (-(1 / 2 : ℝ))) := by
        intro y₁ y₂
        dsimp only [A]
        rw [frobInner_real_smul_left_kc, frobInner_real_smul_right_kc]
        have hcs := frobInner_le_mul_sqrt_kc (M.ρ (V y₁) - 1) (M.ρ (V y₂) - 1)
        have h1 : |torusXKer fam h' m e y₁ * (torusXKer fam h' m e y₂ *
            frobInner (M.ρ (V y₁) - 1) (M.ρ (V y₂) - 1))| ≤
            |torusXKer fam h' m e y₁| * |torusXKer fam h' m e y₂| *
            (H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 2 : ℝ))) := by
          rw [abs_mul, abs_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          exact mul_le_mul (hnorm_y y₁) (hnorm_y y₂) (Real.sqrt_nonneg _)
            (Real.rpow_pos_of_pos hH _).le
        have h2 := (abs_le.mp h1).2
        linarith only [h2]
      have hsum_sq : frobNormSq (∑ y : TorusSite m, A y) ≤
          (∑ y : TorusSite m, |torusXKer fam h' m e y| * H ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [hsq_exp, sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun y₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y₂ _ => hpair y₁ y₂
      have hrow := torusXKer_row_l1_bound fam h' m e
      have hlin : ∑ y : TorusSite m, |torusXKer fam h' m e y| * H ^ (-(1 / 2 : ℝ)) ≤
          fam.C_M * H ^ (-(1 / 2 : ℝ)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hrow (Real.rpow_pos_of_pos hH _).le
      have hrpow_sq : (H ^ (-(1 / 2 : ℝ))) ^ 2 = H⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]
        norm_num
        exact Real.rpow_neg_one H
      calc frobNormSq (∑ y : TorusSite m, A y)
          ≤ (∑ y : TorusSite m, |torusXKer fam h' m e y| * H ^ (-(1 / 2 : ℝ))) ^ 2 := hsum_sq
        _ ≤ (fam.C_M * H ^ (-(1 / 2 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
              (Real.rpow_pos_of_pos hH _).le) hlin 2
        _ = fam.C_M ^ 2 / H := by rw [mul_pow, hrpow_sq, div_eq_mul_inv]
    dsimp only [K_aux]
    calc (1 / 2 : ℝ) * ∑ e : Fin 4 × TorusSite m,
            mask e V * frobNormSq (∑ y : TorusSite m, (torusXKer fam h' m e y : ℂ) • (M.ρ (V y) - 1))
        ≤ (1 / 2 : ℝ) * ∑ _e : Fin 4 × TorusSite m, (fam.C_M ^ 2 / H) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by norm_num)
          calc mask e V * frobNormSq _
              ≤ 1 * frobNormSq _ := mul_le_mul_of_nonneg_right (hmask_le1 e V) (frobNormSq_nonneg_kc _)
            _ = frobNormSq _ := one_mul _
            _ ≤ fam.C_M ^ 2 / H := hterm_e e
      _ = (2 * fam.C_M ^ 2) * (m : ℝ) ^ 2 / H := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast; ring
  have hdir_lo_hi : ∀ V : TorusConfig M m,
      d0 * torusCappedChordSum M t V ≤ printedDirectEnergy M c0 d0 m t V ∧
      printedDirectEnergy M c0 d0 m t V ≤ (c0 / 2) * torusCappedChordSum M t V := by
    intro V
    have hterm : ∀ r : ℝ, 0 ≤ r →
        d0 * min (r ^ 2) (t * r) ≤ (if r ≤ t then (c0 / 2) * r ^ 2 else d0 * t * r) ∧
        (if r ≤ t then (c0 / 2) * r ^ 2 else d0 * t * r) ≤ (c0 / 2) * min (r ^ 2) (t * r) := by
      intro r hr
      by_cases hrt : r ≤ t
      · rw [ite_eq_left_iff.mpr (fun h => absurd hrt h), min_eq_left (by nlinarith only [hr, hrt])]
        exact ⟨mul_le_mul_of_nonneg_right hd0_half (sq_nonneg r), le_rfl⟩
      · have hgt : t < r := lt_of_not_ge hrt
        rw [ite_eq_right_iff.mpr (fun h => absurd h hrt), min_eq_right (by nlinarith only [hr, hgt])]
        have htr_nn : 0 ≤ t * r := mul_nonneg ht.le hr
        exact ⟨by linarith, by nlinarith only [hd0_half, htr_nn]⟩
    unfold printedDirectEnergy torusCappedChordSum
    rw [Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun x _ => ?_
      have hx := (hterm (torusEdgeChord M V x (stepX m)) (Real.sqrt_nonneg _)).1
      have hy := (hterm (torusEdgeChord M V x (stepY m)) (Real.sqrt_nonneg _)).1
      linarith only [hx, hy]
    · refine Finset.sum_le_sum fun x _ => ?_
      have hx := (hterm (torusEdgeChord M V x (stepX m)) (Real.sqrt_nonneg _)).2
      have hy := (hterm (torusEdgeChord M V x (stepY m)) (Real.sqrt_nonneg _)).2
      linarith only [hx, hy]
  have hret := retained_kinetic_energy_lower_and_small_ball M m hc0 hd0 hd0_half hH ht K_aux hK_nn hK_small
  refine ⟨hmeas, fun V => ?_, fun V hV => ?_⟩
  · have h1 := (hdir_lo_hi V).1
    have h2 := hK_nn V
    dsimp only [K_aux] at h2
    unfold retainedKineticEnergy30B
    linarith only [h1, h2]
  · have h1 := (hdir_lo_hi V).2
    have h2 := hret.2 V hV
    dsimp only [K_aux] at h2
    unfold retainedKineticEnergy30B
    linarith only [h1, h2]

/-! ### 3. `[SharpO4 Lemma 5.5]` `C^8` Old-Error Contraction & Order-`≥ 5` Taylor Inflation -/

/-- **Order-`≥ 5` Taylor Inflation & Polylog Absorption (`v1.tex:1244–1250`):**
for ANY `C_L ≥ 0`, `P ≥ 2`, and fixed polylog degree `D : ℕ`, there exists `H₀ ≥ 8` such that
for EVERY `H_j ≥ H₀`, EVERY `b ∈ [H_j / 2, 2 H_j]`, and EVERY integer order `r ≥ 5`:
with `g = b^{-1/2}`, `M = ⌈(log H_j)²⌉`, and `p_j = (log H_j)^P`:
`C_L * M^D * p_j^D * g^{0.96 * r} ≤ g^{4.6}`! -/
public theorem taylor_order5_inflation_bound {C_L P : ℝ} (hCL : 0 ≤ C_L) (_hP : 2 ≤ P) (D : ℕ) :
    ∃ H₀ : ℝ, 8 ≤ H₀ ∧
      ∀ H_j b : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j →
        let g : ℝ := b ^ (-(1 / 2 : ℝ))
        let M : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
        let p_j : ℝ := (Real.log H_j) ^ P
        ∀ r : ℕ, 5 ≤ r →
          C_L * M ^ D * p_j ^ D * g ^ ((0.96 : ℝ) * (r : ℝ)) ≤ g ^ (4.6 : ℝ) := by
  -- Since `g = b^{-1/2} ≤ 1` for `b ≥ 4`, `g^{0.96 r} ≤ g^{4.8} = g^{0.2} * g^{4.6}`.
  -- It suffices to show `C_L * M^D * p_j^D * (2 H_j)^{-0.1} ≤ 1` for large `H_j = exp u`!
  let K : ℕ := D * (2 + Nat.ceil P) + 1
  have hfac_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := by exact_mod_cast Nat.factorial_pos K
  let A_big : ℝ := 2 * (C_L + 1) * (2 : ℝ) ^ D * (Nat.factorial K : ℝ) / (0.1 : ℝ) ^ K
  let u₀ : ℝ := max 2 (A_big + 1)
  refine ⟨max 8 (Real.exp u₀), le_max_left _ _, fun H_j b hHj hb1 hb2 => ?_⟩
  intro g M p_j r hr
  have hHj8 : 8 ≤ H_j := le_trans (le_max_left _ _) hHj
  have hb4 : 4 ≤ b := by linarith only [hHj8, hb1]
  have hb_pos : 0 < b := by linarith only [hb4]
  have hg_pos : 0 < g := Real.rpow_pos_of_pos hb_pos _
  have hg_le1 : g ≤ 1 := by
    dsimp only [g]; rw [Real.rpow_neg hb_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith only [hb4]) (by norm_num))
  have hr_ge : (4.8 : ℝ) ≤ (0.96 : ℝ) * (r : ℝ) := by
    have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith only [hr5]
  have hg_pow : g ^ ((0.96 : ℝ) * (r : ℝ)) ≤ g ^ (4.8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hg_pos hg_le1 hr_ge
  have hg_split : g ^ (4.8 : ℝ) = g ^ (0.2 : ℝ) * g ^ (4.6 : ℝ) := by
    rw [← Real.rpow_add hg_pos]; congr 1; norm_num
  -- Now bound `C_L * M^D * p_j^D * g^{0.2} ≤ 1`
  let u : ℝ := Real.log H_j
  have hu_ge : u₀ ≤ u := by
    have h1 : Real.exp u₀ ≤ H_j := le_trans (le_max_right _ _) hHj
    have h2 := Real.log_le_log (Real.exp_pos u₀) h1
    rwa [Real.log_exp] at h2
  have hu2 : 2 ≤ u := le_trans (le_max_left _ _) hu_ge
  have hu_pos : 0 < u := by linarith only [hu2]
  have hM_le : M ≤ 2 * u ^ 2 := by
    dsimp only [M]
    have h1 : (Nat.ceil (u ^ 2) : ℝ) ≤ u ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg u)).le
    nlinarith only [h1, hu2]
  have hM_nn : 0 ≤ M := Nat.cast_nonneg _
  have hpj_le : p_j ≤ u ^ (Nat.ceil P) := by
    dsimp only [p_j]
    calc u ^ P ≤ u ^ ((Nat.ceil P : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hu2]) (Nat.le_ceil P)
      _ = u ^ (Nat.ceil P) := Real.rpow_natCast u _
  have hpj_nn : 0 ≤ p_j := Real.rpow_nonneg hu_pos.le P
  have hg02 : g ^ (0.2 : ℝ) ≤ Real.exp (-(0.1 : ℝ) * u) * (2 : ℝ) ^ (0.1 : ℝ) := by
    -- `g^{0.2} = b^{-0.1} ≤ (H_j / 2)^{-0.1} = 2^{0.1} * H_j^{-0.1} = 2^{0.1} * exp(-0.1 u)`!
    have h1 : g ^ (0.2 : ℝ) = b ^ (-(0.1 : ℝ)) := by
      dsimp only [g]; rw [← Real.rpow_mul hb_pos.le]; congr 1; norm_num
    have h2 : b ^ (-(0.1 : ℝ)) ≤ (H_j / 2) ^ (-(0.1 : ℝ)) := by
      rw [Real.rpow_neg hb_pos.le, Real.rpow_neg (by linarith only [hHj8])]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith only [hHj8]) _)
        (Real.rpow_le_rpow (by linarith only [hHj8]) hb1 (by norm_num))
    have h3 : (H_j / 2) ^ (-(0.1 : ℝ)) = H_j ^ (-(0.1 : ℝ)) * (2 : ℝ) ^ (0.1 : ℝ) := by
      have h2_nn : (0 : ℝ) ≤ 2 := by norm_num
      have h2i_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by norm_num
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith only [hHj8]) h2i_nn,
        Real.inv_rpow h2_nn]
      congr 1
      rw [Real.rpow_neg h2_nn, inv_inv]
    have h4 : H_j ^ (-(0.1 : ℝ)) = Real.exp (-(0.1 : ℝ) * u) := by
      dsimp only [u]; rw [Real.rpow_def_of_pos (by linarith only [hHj8])]; congr 1; ring
    rw [h1, ← h4, ← h3]; exact h2
  have h2pow : (2 : ℝ) ^ (0.1 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (0.1 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hexp_inv : Real.exp (-(0.1 : ℝ) * u) ≤ (Nat.factorial K : ℝ) / (0.1 * u) ^ K := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.1) hu_pos.le) (K + 1)
    have hsingle : (0.1 * u) ^ K / (Nat.factorial K : ℝ) ≤ Real.exp (0.1 * u) :=
      (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self K))).trans hsum
    rw [show -(0.1 : ℝ) * u = -(0.1 * u) by ring, Real.exp_neg,
      ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    exact ((div_le_iff₀ hfac_pos).mp hsingle).trans_eq (mul_comm _ _)
  have hpref : C_L * M ^ D * p_j ^ D * g ^ (0.2 : ℝ) ≤ 1 := by
    have hMD : M ^ D ≤ (2 : ℝ) ^ D * u ^ (2 * D) := by
      calc M ^ D ≤ (2 * u ^ 2) ^ D := pow_le_pow_left₀ hM_nn hM_le D
        _ = (2 : ℝ) ^ D * (u ^ 2) ^ D := mul_pow _ _ _
        _ = (2 : ℝ) ^ D * u ^ (2 * D) := by rw [← pow_mul]
    have hpD : p_j ^ D ≤ u ^ (D * Nat.ceil P) := by
      calc p_j ^ D ≤ (u ^ Nat.ceil P) ^ D := pow_le_pow_left₀ hpj_nn hpj_le D
        _ = u ^ (D * Nat.ceil P) := by rw [← pow_mul, mul_comm]
    have hpow_comb : u ^ (2 * D) * u ^ (D * Nat.ceil P) = u ^ (D * (2 + Nat.ceil P)) := by
      rw [← pow_add]; congr 1; ring
    have hK_pow : u ^ K = u ^ (D * (2 + Nat.ceil P)) * u := by
      dsimp only [K]; rw [pow_succ]
    have hAu : A_big ≤ u := by
      have h1 : A_big + 1 ≤ u := le_trans (le_max_right _ _) hu_ge
      linarith only [h1]
    calc C_L * M ^ D * p_j ^ D * g ^ (0.2 : ℝ)
        ≤ (C_L + 1) * ((2 : ℝ) ^ D * u ^ (2 * D)) * (u ^ (D * Nat.ceil P)) *
            (((Nat.factorial K : ℝ) / (0.1 * u) ^ K) * 2) := by
          have hCL1 : C_L ≤ C_L + 1 := by linarith
          have h1 : C_L * M ^ D ≤ (C_L + 1) * ((2 : ℝ) ^ D * u ^ (2 * D)) :=
            mul_le_mul hCL1 hMD (by positivity) (by positivity)
          have h2 : C_L * M ^ D * p_j ^ D ≤
              (C_L + 1) * ((2 : ℝ) ^ D * u ^ (2 * D)) * (u ^ (D * Nat.ceil P)) :=
            mul_le_mul h1 hpD (by positivity) (by positivity)
          have h3 : g ^ (0.2 : ℝ) ≤ ((Nat.factorial K : ℝ) / (0.1 * u) ^ K) * 2 :=
            hg02.trans (mul_le_mul hexp_inv h2pow (by positivity) (by positivity))
          exact mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = A_big / u := by
          dsimp only [A_big]
          rw [mul_pow, hK_pow]
          have h1 : (0.1 : ℝ) ^ K ≠ 0 := by positivity
          have h2 : u ^ (D * (2 + Nat.ceil P)) ≠ 0 := by positivity
          have h3 : u ^ (2 * D) * u ^ (D * Nat.ceil P) = u ^ (D * (2 + Nat.ceil P)) := hpow_comb
          calc (C_L + 1) * (2 ^ D * u ^ (2 * D)) * u ^ (D * Nat.ceil P) *
                ((Nat.factorial K : ℝ) / ((0.1 : ℝ) ^ K * (u ^ (D * (2 + Nat.ceil P)) * u)) * 2)
              = (2 * (C_L + 1) * (2 : ℝ) ^ D * (Nat.factorial K : ℝ)) *
                  (u ^ (2 * D) * u ^ (D * Nat.ceil P)) /
                  ((0.1 : ℝ) ^ K * (u ^ (D * (2 + Nat.ceil P)) * u)) := by ring
            _ = (2 * (C_L + 1) * (2 : ℝ) ^ D * (Nat.factorial K : ℝ)) *
                  u ^ (D * (2 + Nat.ceil P)) /
                  ((0.1 : ℝ) ^ K * (u ^ (D * (2 + Nat.ceil P)) * u)) := by rw [h3]
            _ = 2 * (C_L + 1) * (2 : ℝ) ^ D * (Nat.factorial K : ℝ) / (0.1 : ℝ) ^ K / u := by
                  field_simp [h1, h2, hu_pos.ne']
      _ ≤ 1 := (div_le_one hu_pos).mpr hAu
  calc C_L * M ^ D * p_j ^ D * g ^ ((0.96 : ℝ) * (r : ℝ))
      ≤ C_L * M ^ D * p_j ^ D * g ^ (4.8 : ℝ) :=
        mul_le_mul_of_nonneg_left hg_pow (by positivity)
    _ = (C_L * M ^ D * p_j ^ D * g ^ (0.2 : ℝ)) * g ^ (4.6 : ℝ) := by rw [hg_split]; ring
    _ ≤ 1 * g ^ (4.6 : ℝ) := mul_le_mul_of_nonneg_right hpref (Real.rpow_pos_of_pos hg_pos _).le
    _ = g ^ (4.6 : ℝ) := one_mul _

/-- **`[SharpO4 Lemma 5.5]` `L²`-Anchor `C^8` Old-Error Contraction & Regular-Error Closure
(`v1.tex:1229–1255`):**
combines the `L²`-anchor sum `∑_{o ∈ block(O)} (C / L³ + o₁ / L²)` (`= C / L + o₁`), the
order-`≥ 5` Taylor inflation bound `taylor_order5_inflation_bound`, and
`renewed_regular_error_volume_and_delta_closure` to prove that for EVERY `L ≥ L₀` and
`H_j ≥ H₀`:
- `L² * (C_contr / L³ + o₁ / L²) * H_j^{-2.05} + C_L * M^D * p_j^D * g^{0.96 * r} ≤ H_{j-1}^{-2.05} ≤ 1`
  for every `r ≥ 5`,
- Volume-summed `|R_{h+1}(V)| ≤ m²`, and
- Bulk extracted Hessian remainder `|Δ| ≤ C_hess H_j^{-1.05}`! -/
public theorem lemma_5_5_old_error_contraction_closure
    {C_contr C_L C_hess γ P : ℝ}
    (hCc : 0 ≤ C_contr) (hCL : 0 ≤ C_L) (hCh : 0 ≤ C_hess) (hγ : 0 < γ) (hP : 2 ≤ P) (D : ℕ) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
      ∃ H₀ : ℝ, max 8 (γ + 8) ≤ H₀ ∧
        ∀ H_j b o₁ : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j → o₁ ≤ 1 / 4 →
          let Hprev : ℝ := H_j - γ
          let g : ℝ := b ^ (-(1 / 2 : ℝ))
          let M : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
          let p_j : ℝ := (Real.log H_j) ^ P
          (∀ r : ℕ, 5 ≤ r →
            (L : ℝ) ^ 2 * (C_contr / (L : ℝ) ^ 3 + o₁ / (L : ℝ) ^ 2) * H_j ^ (-(2.05 : ℝ)) +
              C_L * M ^ D * p_j ^ D * g ^ ((0.96 : ℝ) * (r : ℝ)) ≤
            Hprev ^ (-(2.05 : ℝ))) ∧
          Hprev ^ (-(2.05 : ℝ)) ≤ 1 ∧
          (∀ (m : ℕ) [NeZero m] (r_blk : TorusSite m → ℝ),
            (∀ Y, |r_blk Y| ≤ Hprev ^ (-(2.05 : ℝ))) →
            |∑ Y : TorusSite m, r_blk Y| ≤ (m : ℝ) ^ 2) ∧
          (∀ Δ : ℝ, |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) →
            |Δ| ≤ C_hess * H_j ^ (-(1.05 : ℝ))) := by
  obtain ⟨L₀, hL₀, hren⟩ := renewed_regular_error_volume_and_delta_closure hCc zero_le_one hCh hγ hP
  obtain ⟨H_inf, hH_inf8, hinf⟩ := taylor_order5_inflation_bound hCL hP D
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨H_ren, hH_ren, hmain⟩ := hren L hL
  refine ⟨max H_ren H_inf, le_trans hH_ren (le_max_left _ _), fun H_j b o₁ hHj hb1 hb2 ho₁ => ?_⟩
  intro Hprev g M p_j
  have hHj_ren : H_ren ≤ H_j := le_trans (le_max_left _ _) hHj
  have hHj_inf : H_inf ≤ H_j := le_trans (le_max_right _ _) hHj
  have hm := hmain H_j b o₁ hHj_ren hb1 hb2 ho₁
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 2 ≤ L := le_trans hL₀ hL; exact_mod_cast (by omega : 0 < L)
  have hanchor_eq : (L : ℝ) ^ 2 * (C_contr / (L : ℝ) ^ 3 + o₁ / (L : ℝ) ^ 2) =
      C_contr / (L : ℝ) + o₁ := by
    field_simp [hL_pos.ne']
  refine ⟨fun r hr => ?_, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  rw [hanchor_eq]
  have htail := hinf H_j b hHj_inf hb1 hb2 r hr
  have hstep := hm.1
  rw [one_mul] at hstep
  linarith only [htail, hstep]

end PCMMassGap
