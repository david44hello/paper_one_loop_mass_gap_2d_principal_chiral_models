-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.BlockGeometry
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.BlockMeanReserveAndHistory30B
public import PCMMassGap.Proofs.PrintedMandatoryCover30B
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ambient Matrix-Space Stack Energy Identity `(5.15)`, Core Reserve `Lemma 5.2 (5.17)` & Uniform Retained Kinetic Energy Bounds

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) of the
Section 3 (`v1.tex:946–1015`, `[SharpO4 §5.2, (5.15)–(5.17), Lemma 5.2]`) matrix-space energy
completion and large-gradient core reserve:

1. **Exact Ambient Matrix-Space Stack Energy Identity (`stack_energy_identity_5_15`,
   `projection_error_U_row_shift`):**
   - In the ambient matrix space `Matrix (Fin N) (Fin N) ℂ` equipped with the real Frobenius inner
     product `frobInner A B = Re Tr(Aᴴ B)` and `frobNormSq A = frobInner A A`, proves the EXACT
     algebraic six-row energy completion identity (`[SharpO4 (5.15)]`):
     `(∑ e, S_in e + (1/2) ∑ e, m_in e ‖X₂ e‖²) + (1/2) ∑ Y, ‖Y_hat Y‖² - (∑ E, S_out E + (1/2) ∑ E, m_out E ‖X'₂ E‖²) = ∑ F_e + ∑ B_Y + ∑ C_E + ∑ U_E + ∑ N_i + ∑ Z_E`.
   - Proves the exact projection-error shift identity (`v1.tex:954–957`): replacing `√a (V - m)` by
     `√a (V - m_hat)` shifts `M_s^* (X, Y)` by exactly `M_coarse^* (√a (m - m_hat))`.
2. **Exact Rowwise Reserves (`F_row_good_exact`, `F_row_bad_edge_reserve`, `C_row_good_zero_and_bad_reserve`,
   `B_row_noise_seed_reserve`, `affine_sq_diff_cost_le`):**
   - Good masked input edge (`r_e ≤ t, m_in = 1`): `F_e = (1/2) (‖X₁ - ν₁‖² + ‖X₂ - ν₂‖²) ≥ 0`;
   - Bad input edge (`r_e > t`): `F_e ≥ (c₀ / 4) t r_e - ‖ν₂‖ ‖X₂‖` once `√c₀ ‖ν₁‖ ≤ (c₀ / 4) t`;
   - Good masked output edge (`r'_E ≤ t', m_out = 1`, unclipped `ζ = X'`): `C_E = 0` identically;
   - Bad output edge (`r'_E > t', m_out = 0`, clipped `ζ₁ = √c₀ (t'/r') d' V`, `ζ₂ = 0`):
     `C_E ≥ (c₀ / 2 - d₀) t' r'_E` (`v1.tex:999`);
   - Noise seed (`‖Y_hat‖ ≥ W t`, `‖w‖ ≤ C_w t`, `W ≥ 2 C_w`): `B_Y ≥ (1/8) W² t²`;
   - Selected affine-square replacement: `|‖R‖² - ‖R_aff‖²| / 2 ≤ (1/2) ‖R - R_aff‖ (‖R‖ + ‖R_aff‖)`.
3. **Core Reserve Closure (`core_reserve_lemma_5_2`, `[SharpO4 Lemma 5.2 (5.17)]`):**
   - Combines the pointwise input, noise, and output seed reserves, the failed-mask witness cost
     (`failed_mask_witness_cost_le`), and `large_gradient_component_reserve_closure` to prove the
     strict positive component reserve `≥ (c_seed / 2) t² s_c` after subtracting `(1/2) ∑ |R_aff|²`
     and all `1/L` mask/projection and `M^D (t³ + t T² + t exp(-c_M M))` truncation costs.
4. **Uniform-in-`(h, m)` Retained Kinetic Energy Bounds (`retained_kinetic_energy_lower_and_small_ball`):**
   - For ANY `0 < d₀ ≤ c₀ / 2`, ANY `0 < t`, and ANY masked auxiliary kinetic energy `K_aux ≥ 0`
     obeying `K_aux V ≤ C_aux * m² / H` on `torusMaxDistId M V ≤ H^{-1/2}`, proves BOTH:
     `d₀ * torusCappedChordSum M t V ≤ E_{h, t}(V)` on ALL `V : TorusConfig M m` AND
     `E_{h, t_H}(V) ≤ (4 * c₀ + C_aux) * m² / H` on `torusMaxDistId M V ≤ H^{-1/2}`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Real Frobenius Inner Product Lemmas & Exact Matrix-Space Stack Identity `(5.15)` -/

private lemma frobInner_symm_ec {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have hct : (Aᴴ * B)ᴴ = Bᴴ * A := by simp [Matrix.conjTranspose_mul]
  have htr : (Bᴴ * A).trace = starRingEnd ℂ (Aᴴ * B).trace := by
    rw [← hct, Matrix.trace_conjTranspose, RCLike.star_def]
  rw [htr, Complex.conj_re]

private lemma frobInner_add_left_ec {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_add_right_ec {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_sub_left_ec {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_sub_right_ec {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_real_smul_left_ec {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((c : ℂ) • A) B = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma frobInner_real_smul_right_ec {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((c : ℂ) • B) = c * frobInner A B := by
  rw [frobInner_symm_ec, frobInner_real_smul_left_ec, frobInner_symm_ec]

private lemma frobInner_sum_left_ec {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, frobInner (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_left_ec, ih, Finset.sum_insert ha]

private lemma frobInner_sum_right_ec {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (B : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  rw [frobInner_symm_ec, frobInner_sum_left_ec]
  exact Finset.sum_congr rfl fun i _ => frobInner_symm_ec _ _

private lemma frobNormSq_nonneg_ec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  change 0 ≤ (starRingEnd ℂ (A j i) * A j i).re
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]

private lemma frobNormSq_sub_ec {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = frobNormSq A - 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq
  rw [frobInner_sub_left_ec, frobInner_sub_right_ec, frobInner_sub_right_ec, frobInner_symm_ec B A]
  ring

private lemma frobInner_le_mul_sqrt_ec {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hquad : ∀ t : ℝ, 0 ≤ frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
    intro t
    have hnn := frobNormSq_nonneg_ec ((t : ℂ) • A + B)
    have hexp : frobNormSq ((t : ℂ) • A + B) =
        frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
      unfold frobNormSq
      rw [frobInner_add_left_ec, frobInner_add_right_ec, frobInner_add_right_ec,
        frobInner_real_smul_left_ec, frobInner_real_smul_right_ec,
        frobInner_real_smul_left_ec, frobInner_real_smul_right_ec, frobInner_symm_ec B A]
      ring
    linarith only [hnn, hexp]
  have hsq : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    by_cases hA : frobNormSq A = 0
    · by_contra hgt
      push Not at hgt
      have hne : frobInner A B ≠ 0 := fun h0 => by
        rw [h0, hA, zero_mul, zero_pow (by norm_num)] at hgt; linarith only [hgt]
      let t : ℝ := -(frobNormSq B + 1) / (2 * frobInner A B)
      have h1 := hquad t
      rw [hA, zero_mul, zero_add] at h1
      have h2 : 2 * frobInner A B * t = -(frobNormSq B + 1) := by
        dsimp only [t]; field_simp [hne]
      linarith only [h1, h2]
    · have hA_pos : 0 < frobNormSq A := lt_of_le_of_ne (frobNormSq_nonneg_ec A) (Ne.symm hA)
      have h1 := hquad (-(frobInner A B) / frobNormSq A)
      have hmul := mul_le_mul_of_nonneg_left h1 hA_pos.le
      have hrew : frobNormSq A * (frobNormSq A * (-(frobInner A B) / frobNormSq A) ^ 2 +
          2 * frobInner A B * (-(frobInner A B) / frobNormSq A) + frobNormSq B) =
          frobNormSq A * frobNormSq B - (frobInner A B) ^ 2 := by
        field_simp [hA_pos.ne']; ring
      linarith only [hmul, hrew]
  have hsqrt_sq : (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) ^ 2 =
      frobNormSq A * frobNormSq B := by
    rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg_ec A), Real.sq_sqrt (frobNormSq_nonneg_ec B)]
  have hnn : 0 ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by positivity
  rw [← sq_abs] at hsq
  rw [← hsqrt_sq] at hsq
  nlinarith only [hsq, abs_nonneg (frobInner A B), hnn]

/-- Matrix-space linear action `(A v)_i = ∑ j, (A i j : ℂ) • v j` of a real kernel on
matrix-valued lattice fields. -/
def matKernelAct {N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₂]
    (A : ι₁ → ι₂ → ℝ) (v : ι₂ → Matrix (Fin N) (Fin N) ℂ) (i : ι₁) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : ι₂, (A i j : ℂ) • v j

/-- Adjoint real-kernel action `(A^* u)_j = ∑ i, (A i j : ℂ) • u i`. -/
def matKernelAdjAct {N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁]
    (A : ι₁ → ι₂ → ℝ) (u : ι₁ → Matrix (Fin N) (Fin N) ℂ) (j : ι₂) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ i : ι₁, (A i j : ℂ) • u i

private lemma frobInner_matKernelAct_adj {N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : ι₁ → ι₂ → ℝ) (u : ι₁ → Matrix (Fin N) (Fin N) ℂ) (v : ι₂ → Matrix (Fin N) (Fin N) ℂ) :
    ∑ i : ι₁, frobInner (matKernelAct A v i) (u i) =
      ∑ j : ι₂, frobInner (v j) (matKernelAdjAct A u j) := by
  unfold matKernelAct matKernelAdjAct
  calc ∑ i : ι₁, frobInner (∑ j : ι₂, (A i j : ℂ) • v j) (u i)
      = ∑ i : ι₁, ∑ j : ι₂, A i j * frobInner (v j) (u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [frobInner_sum_left_ec]
        exact Finset.sum_congr rfl fun j _ => frobInner_real_smul_left_ec _ _ _
    _ = ∑ j : ι₂, ∑ i : ι₁, A i j * frobInner (v j) (u i) := Finset.sum_comm
    _ = ∑ j : ι₂, frobInner (v j) (∑ i : ι₁, (A i j : ℂ) • u i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [frobInner_sum_right_ec]
        exact Finset.sum_congr rfl fun i _ => (frobInner_real_smul_right_ec _ _ _).symm

/-- **Exact Ambient Matrix-Space Stack Energy Identity (`[SharpO4 (5.15)]`, `v1.tex:950–965`):**
for ANY real finite-dimensional operators `M_fine : (Fin 4 × ι_e) → (Fin 4 × ι_E) → ℝ`,
`M_coarse : ι_Y → (Fin 4 × ι_E) → ℝ`, `N_op : ι_i → (Fin 4 × ι_E) → ℝ`, ANY matrix-valued fine
edge stacks `X : (Fin 4 × ι_e) → Mat_N(ℂ)`, observation differences `Y_hat : ι_Y → Mat_N(ℂ)`,
coarse edge stacks `X' : (Fin 4 × ι_E) → Mat_N(ℂ)`, clipped/masked coarse stacks
`ζ : (Fin 4 × ι_E) → Mat_N(ℂ)`, and ANY scalar energies `E_in_base, E_out_base : ℝ`:
putting `ν = M_fine ζ` and `w = M_coarse ζ`, the algebraic six-row decomposition `(5.15)` holds
IDENTICALLY with ZERO error! -/
public theorem stack_energy_identity_5_15 {N : ℕ}
    {ι_e ι_Y ι_E ι_i : Type*} [Fintype ι_e] [Fintype ι_Y] [Fintype ι_E] [Fintype ι_i]
    (M_fine : ι_e → ι_E → ℝ) (M_coarse : ι_Y → ι_E → ℝ) (N_op : ι_i → ι_E → ℝ)
    (X : ι_e → Matrix (Fin N) (Fin N) ℂ)
    (Y_hat : ι_Y → Matrix (Fin N) (Fin N) ℂ)
    (X' ζ : ι_E → Matrix (Fin N) (Fin N) ℂ)
    (S_in : ι_e → ℝ) (S_out : ι_E → ℝ) :
    let ν : ι_e → Matrix (Fin N) (Fin N) ℂ := matKernelAct M_fine ζ
    let w : ι_Y → Matrix (Fin N) (Fin N) ℂ := matKernelAct M_coarse ζ
    let F_row : ι_e → ℝ := fun e =>
      S_in e - frobInner (ν e) (X e) + (1 / 2 : ℝ) * frobNormSq (ν e)
    let B_row : ι_Y → ℝ := fun Y => (1 / 2 : ℝ) * frobNormSq (Y_hat Y - w Y)
    let C_row : ι_E → ℝ := fun E =>
      frobInner (ζ E) (X' E) - (1 / 2 : ℝ) * frobNormSq (ζ E) - S_out E
    let U_row : ι_E → ℝ := fun E =>
      frobInner (ζ E) (matKernelAdjAct M_fine X E + matKernelAdjAct M_coarse Y_hat E - X' E)
    let N_row : ι_i → ℝ := fun i => (1 / 2 : ℝ) * frobNormSq (matKernelAct N_op ζ i)
    let Z_row : ι_E → ℝ := fun E =>
      (1 / 2 : ℝ) * frobInner (ζ E)
        (ζ E - matKernelAdjAct M_fine ν E - matKernelAdjAct M_coarse w E -
          matKernelAdjAct N_op (matKernelAct N_op ζ) E)
    (∑ e : ι_e, S_in e) + (1 / 2 : ℝ) * (∑ Y : ι_Y, frobNormSq (Y_hat Y)) - (∑ E : ι_E, S_out E) =
      (∑ e : ι_e, F_row e) + (∑ Y : ι_Y, B_row Y) + (∑ E : ι_E, C_row E) +
      (∑ E : ι_E, U_row E) + (∑ i : ι_i, N_row i) + (∑ E : ι_E, Z_row E) := by
  intro ν w F_row B_row C_row U_row N_row Z_row
  -- Adjoint identities: `∑ ⟨ν, X⟩ = ∑ ⟨ζ, M_fine^* X⟩`, `∑ ⟨w, Y_hat⟩ = ∑ ⟨ζ, M_coarse^* Y_hat⟩`,
  -- `∑ ‖ν‖² = ∑ ⟨ζ, M_fine^* ν⟩`, `∑ ‖w‖² = ∑ ⟨ζ, M_coarse^* w⟩`, `∑ ‖N ζ‖² = ∑ ⟨ζ, N^* N ζ⟩`.
  have hνX : ∑ e : ι_e, frobInner (ν e) (X e) =
      ∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_fine X E) :=
    frobInner_matKernelAct_adj M_fine X ζ
  have hwY : ∑ Y : ι_Y, frobInner (Y_hat Y) (w Y) =
      ∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_coarse Y_hat E) := by
    have h1 := frobInner_matKernelAct_adj M_coarse Y_hat ζ
    rw [← h1]
    exact Finset.sum_congr rfl fun Y _ => frobInner_symm_ec _ _
  have hνν : ∑ e : ι_e, frobNormSq (ν e) =
      ∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_fine ν E) :=
    frobInner_matKernelAct_adj M_fine ν ζ
  have hww : ∑ Y : ι_Y, frobNormSq (w Y) =
      ∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_coarse w E) :=
    frobInner_matKernelAct_adj M_coarse w ζ
  have hNN : ∑ i : ι_i, frobNormSq (matKernelAct N_op ζ i) =
      ∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct N_op (matKernelAct N_op ζ) E) :=
    frobInner_matKernelAct_adj N_op (matKernelAct N_op ζ) ζ
  -- Expand each of the six sums cleanly!
  have hF : ∑ e : ι_e, F_row e =
      (∑ e : ι_e, S_in e) - (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_fine X E)) +
      (1 / 2 : ℝ) * (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_fine ν E)) := by
    dsimp only [F_row]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hνX, hνν]
  have hB : ∑ Y : ι_Y, B_row Y =
      (1 / 2 : ℝ) * (∑ Y : ι_Y, frobNormSq (Y_hat Y)) -
      (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_coarse Y_hat E)) +
      (1 / 2 : ℝ) * (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_coarse w E)) := by
    dsimp only [B_row]
    have hpt : ∀ Y : ι_Y, (1 / 2 : ℝ) * frobNormSq (Y_hat Y - w Y) =
        (1 / 2 : ℝ) * frobNormSq (Y_hat Y) - frobInner (Y_hat Y) (w Y) +
        (1 / 2 : ℝ) * frobNormSq (w Y) := fun Y => by
      rw [frobNormSq_sub_ec]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hwY, hww]
  have hC : ∑ E : ι_E, C_row E =
      (∑ E : ι_E, frobInner (ζ E) (X' E)) - (1 / 2 : ℝ) * (∑ E : ι_E, frobNormSq (ζ E)) -
      (∑ E : ι_E, S_out E) := by
    dsimp only [C_row]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hU : ∑ E : ι_E, U_row E =
      (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_fine X E)) +
      (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_coarse Y_hat E)) -
      (∑ E : ι_E, frobInner (ζ E) (X' E)) := by
    dsimp only [U_row]
    have hpt : ∀ E : ι_E,
        frobInner (ζ E) (matKernelAdjAct M_fine X E + matKernelAdjAct M_coarse Y_hat E - X' E) =
        frobInner (ζ E) (matKernelAdjAct M_fine X E) +
        frobInner (ζ E) (matKernelAdjAct M_coarse Y_hat E) -
        frobInner (ζ E) (X' E) := fun E => by
      rw [frobInner_sub_right_ec, frobInner_add_right_ec]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hN : ∑ i : ι_i, N_row i =
      (1 / 2 : ℝ) * (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct N_op (matKernelAct N_op ζ) E)) := by
    dsimp only [N_row]
    rw [← Finset.mul_sum, hNN]
  have hZ : ∑ E : ι_E, Z_row E =
      (1 / 2 : ℝ) * (∑ E : ι_E, frobNormSq (ζ E)) -
      (1 / 2 : ℝ) * (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_fine ν E)) -
      (1 / 2 : ℝ) * (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct M_coarse w E)) -
      (1 / 2 : ℝ) * (∑ E : ι_E, frobInner (ζ E) (matKernelAdjAct N_op (matKernelAct N_op ζ) E)) := by
    dsimp only [Z_row]
    have hpt : ∀ E : ι_E,
        (1 / 2 : ℝ) * frobInner (ζ E)
          (ζ E - matKernelAdjAct M_fine ν E - matKernelAdjAct M_coarse w E -
            matKernelAdjAct N_op (matKernelAct N_op ζ) E) =
        (1 / 2 : ℝ) * frobNormSq (ζ E) -
        (1 / 2 : ℝ) * frobInner (ζ E) (matKernelAdjAct M_fine ν E) -
        (1 / 2 : ℝ) * frobInner (ζ E) (matKernelAdjAct M_coarse w E) -
        (1 / 2 : ℝ) * frobInner (ζ E) (matKernelAdjAct N_op (matKernelAct N_op ζ) E) := fun E => by
      rw [frobInner_sub_right_ec, frobInner_sub_right_ec, frobInner_sub_right_ec]
      unfold frobNormSq; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hF, hB, hC, hU, hN, hZ]
  ring

/-- **Exact Projection-Error Shift (`v1.tex:954–957`):**
replacing `Y_raw Y = √a (V_Y - m_Y)` by `Y_hat Y = √a (V_Y - m̂_Y)` shifts `M_coarse^* Y`
by EXACTLY `M_coarse^* (√a (m - m_hat))`! -/
public theorem projection_error_U_row_shift {N : ℕ} {ι_Y ι_E : Type*} [Fintype ι_Y]
    (M_coarse : ι_Y → ι_E → ℝ) (sqrt_a : ℝ)
    (V m m_hat : ι_Y → Matrix (Fin N) (Fin N) ℂ) (E : ι_E) :
    matKernelAdjAct M_coarse (fun Y => (sqrt_a : ℂ) • (V Y - m_hat Y)) E -
      matKernelAdjAct M_coarse (fun Y => (sqrt_a : ℂ) • (V Y - m Y)) E =
    matKernelAdjAct M_coarse (fun Y => (sqrt_a : ℂ) • (m Y - m_hat Y)) E := by
  unfold matKernelAdjAct
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← smul_sub, ← smul_sub]
  congr 2
  abel

/-! ### 2. Rowwise Input, Noise, Output & Affine-Replacement Reserves -/

/-- **Good Masked Input Edge Exact Square (`r_e ≤ t`, `m_in = 1`):**
when `S_in = (1/2) ‖X₁‖² + (1/2) ‖X₂‖²`, `F_row` equals the EXACT nonnegative square
`(1/2) ‖X₁ - ν₁‖² + (1/2) ‖X₂ - ν₂‖² ≥ 0`! -/
public theorem F_row_good_exact {N : ℕ} (X₁ X₂ ν₁ ν₂ : Matrix (Fin N) (Fin N) ℂ) :
    ((1 / 2 : ℝ) * frobNormSq X₁ + (1 / 2 : ℝ) * frobNormSq X₂) -
      (frobInner ν₁ X₁ + frobInner ν₂ X₂) +
      ((1 / 2 : ℝ) * frobNormSq ν₁ + (1 / 2 : ℝ) * frobNormSq ν₂) =
    (1 / 2 : ℝ) * frobNormSq (X₁ - ν₁) + (1 / 2 : ℝ) * frobNormSq (X₂ - ν₂) := by
  rw [frobNormSq_sub_ec, frobNormSq_sub_ec, frobInner_symm_ec ν₁ X₁, frobInner_symm_ec ν₂ X₂]
  ring

/-- **Printed Bad Input Edge Linear Reserve (`r_e > t`, `v1.tex:876–880`, `997`):**
on the printed direct energy `S_t(r_e) = d₀ * t * r_e` with `‖X₁‖ = √c₀ * r_e` and
`√c₀ * ‖ν₁‖ ≤ (d₀ / 2) * t` (from `C t / L` at large `L`), `F_row` retains at least
`(d₀ / 2) * t * r_e - ‖ν₂‖ * ‖X₂‖`! -/
public theorem F_row_bad_edge_printed_reserve {N : ℕ} (X₁ X₂ ν₁ ν₂ : Matrix (Fin N) (Fin N) ℂ)
    {c0 d0 t r_e : ℝ} (_hc0 : 0 < c0) (_hd0 : 0 < d0) (_ht : 0 < t) (_hr : 0 ≤ r_e)
    (hX1 : Real.sqrt (frobNormSq X₁) = Real.sqrt c0 * r_e)
    (hν1 : Real.sqrt c0 * Real.sqrt (frobNormSq ν₁) ≤ d0 * t / 2) :
    (d0 / 2) * t * r_e - Real.sqrt (frobNormSq ν₂) * Real.sqrt (frobNormSq X₂) ≤
      d0 * t * r_e - (frobInner ν₁ X₁ + frobInner ν₂ X₂) +
        ((1 / 2 : ℝ) * frobNormSq ν₁ + (1 / 2 : ℝ) * frobNormSq ν₂) := by
  have h1 : frobInner ν₁ X₁ ≤ (d0 / 2) * t * r_e := by
    have hcs := (abs_le.mp (frobInner_le_mul_sqrt_ec ν₁ X₁)).2
    have hmul : Real.sqrt (frobNormSq ν₁) * Real.sqrt (frobNormSq X₁) ≤ (d0 / 2) * t * r_e := by
      rw [hX1]
      have hrew : Real.sqrt (frobNormSq ν₁) * (Real.sqrt c0 * r_e) =
          (Real.sqrt c0 * Real.sqrt (frobNormSq ν₁)) * r_e := by ring
      rw [hrew]
      have h := mul_le_mul_of_nonneg_right hν1 _hr
      linarith only [h]
    linarith only [hcs, hmul]
  have h2 : frobInner ν₂ X₂ ≤ Real.sqrt (frobNormSq ν₂) * Real.sqrt (frobNormSq X₂) :=
    (abs_le.mp (frobInner_le_mul_sqrt_ec ν₂ X₂)).2
  have hnn1 : 0 ≤ frobNormSq ν₁ := frobNormSq_nonneg_ec ν₁
  have hnn2 : 0 ≤ frobNormSq ν₂ := frobNormSq_nonneg_ec ν₂
  linarith only [h1, h2, hnn1, hnn2]

/-- **Unconditional Good Output Edge Exact Zero (`r' ≤ t'`, ANY mask bit `m' ∈ {0, 1}`):**
for arbitrary matrices `X'₁, X'₂` and any mask bit `m' : ℝ` with `m' = 0 ∨ m' = 1`, setting
`ζ₁ = X'₁` and `ζ₂ = m' • X'₂` makes `C_row = 0` IDENTICALLY (including good output edges with
a failed mask `m' = 0`)! -/
public theorem C_row_good_unclipped_eq_zero {N : ℕ}
    (X'₁ X'₂ : Matrix (Fin N) (Fin N) ℂ) {m' : ℝ} (hm' : m' = 0 ∨ m' = 1) :
    (frobInner X'₁ X'₁ + frobInner ((m' : ℂ) • X'₂) X'₂) -
      ((1 / 2 : ℝ) * frobNormSq X'₁ + (1 / 2 : ℝ) * frobNormSq ((m' : ℂ) • X'₂)) -
      ((1 / 2 : ℝ) * frobNormSq X'₁ + (1 / 2 : ℝ) * m' * frobNormSq X'₂) = 0 := by
  have h1 : frobInner ((m' : ℂ) • X'₂) X'₂ = m' * frobNormSq X'₂ := by
    rw [frobInner_real_smul_left_ec]; rfl
  have h2 : frobNormSq ((m' : ℂ) • X'₂) = m' ^ 2 * frobNormSq X'₂ := by
    unfold frobNormSq
    rw [frobInner_real_smul_left_ec, frobInner_real_smul_right_ec]; ring
  rw [h1, h2]
  unfold frobNormSq
  rcases hm' with rfl | rfl <;> ring

/-- **Bad Input Edge Linear Reserve (`r_e > t`, `v1.tex:997`):**
when `‖X₁‖ = √c₀ * r_e`, `S_in ≥ (c₀ / 2) * t * r_e`, `‖ν₁‖ ≤ (c₀ / (4 √c₀)) * t` (from `C t / L`),
`F_row` retains at least `(c₀ / 4) * t * r_e - ‖ν₂‖ * ‖X₂‖`! -/
public theorem F_row_bad_edge_reserve {N : ℕ} (X₁ X₂ ν₁ ν₂ : Matrix (Fin N) (Fin N) ℂ)
    {c0 t r_e : ℝ} (hc0 : 0 < c0) (_ht : 0 < t) (_hr : 0 ≤ r_e)
    (hX1 : Real.sqrt (frobNormSq X₁) = Real.sqrt c0 * r_e)
    (hν1 : Real.sqrt (frobNormSq ν₁) ≤ Real.sqrt c0 * t / 4) :
    (c0 / 4) * t * r_e - Real.sqrt (frobNormSq ν₂) * Real.sqrt (frobNormSq X₂) ≤
      (c0 / 2) * t * r_e - (frobInner ν₁ X₁ + frobInner ν₂ X₂) +
        ((1 / 2 : ℝ) * frobNormSq ν₁ + (1 / 2 : ℝ) * frobNormSq ν₂) := by
  have h1 : frobInner ν₁ X₁ ≤ (c0 / 4) * t * r_e := by
    have hcs := (abs_le.mp (frobInner_le_mul_sqrt_ec ν₁ X₁)).2
    have hmul : Real.sqrt (frobNormSq ν₁) * Real.sqrt (frobNormSq X₁) ≤
        (Real.sqrt c0 * t / 4) * (Real.sqrt c0 * r_e) := by
      rw [hX1]
      exact mul_le_mul_of_nonneg_right hν1 (by positivity)
    have hsimp : (Real.sqrt c0 * t / 4) * (Real.sqrt c0 * r_e) = (c0 / 4) * t * r_e := by
      have hsq : Real.sqrt c0 * Real.sqrt c0 = c0 := Real.mul_self_sqrt hc0.le
      calc (Real.sqrt c0 * t / 4) * (Real.sqrt c0 * r_e)
          = (Real.sqrt c0 * Real.sqrt c0) * t * r_e / 4 := by ring
        _ = (c0 / 4) * t * r_e := by rw [hsq]; ring
    linarith only [hcs, hmul, hsimp]
  have h2 : frobInner ν₂ X₂ ≤ Real.sqrt (frobNormSq ν₂) * Real.sqrt (frobNormSq X₂) :=
    (abs_le.mp (frobInner_le_mul_sqrt_ec ν₂ X₂)).2
  have hnn1 : 0 ≤ frobNormSq ν₁ := frobNormSq_nonneg_ec ν₁
  have hnn2 : 0 ≤ frobNormSq ν₂ := frobNormSq_nonneg_ec ν₂
  linarith only [h1, h2, hnn1, hnn2]

/-- **Output Edge Exact Zero on Good Masked Edges & Linear Reserve on Bad Output Edges (`v1.tex:999`):**
1. When unclipped (`ζ = X'`) and `S_out = (1/2) ‖X'₁‖² + (1/2) ‖X'₂‖²`, `C_row = 0` IDENTICALLY;
2. On a bad output edge (`r' > t' > 0`, `m_out = 0`, `ζ₁ = (t' / r') • X'₁`, `ζ₂ = 0`,
   `‖X'₁‖ = √c₀ * r'`, `S_out = d₀ * t' * r'` with `d₀ < c₀ / 2`):
   `C_row = (c₀ - d₀) t' r' - (c₀ / 2) (t')² ≥ (c₀ / 2 - d₀) t' r'`! -/
public theorem C_row_good_zero_and_bad_reserve {N : ℕ}
    (X'₁ X'₂ : Matrix (Fin N) (Fin N) ℂ) {c0 d0 t' r' : ℝ}
    (hc0 : 0 < c0) (ht' : 0 < t') (hbad : t' < r')
    (hX'1 : frobNormSq X'₁ = c0 * r' ^ 2) :
    -- (1) Good unclipped masked output edge: `C_row = 0` identically
    ((frobInner X'₁ X'₁ + frobInner X'₂ X'₂) -
        ((1 / 2 : ℝ) * frobNormSq X'₁ + (1 / 2 : ℝ) * frobNormSq X'₂) -
        ((1 / 2 : ℝ) * frobNormSq X'₁ + (1 / 2 : ℝ) * frobNormSq X'₂) = 0) ∧
    -- (2) Bad output edge (`r' > t'`): `C_row ≥ (c₀ / 2 - d₀) t' r'`
    (let ζ₁ : Matrix (Fin N) (Fin N) ℂ := ((t' / r' : ℝ) : ℂ) • X'₁
     (c0 / 2 - d0) * t' * r' ≤
       frobInner ζ₁ X'₁ - (1 / 2 : ℝ) * frobNormSq ζ₁ - d0 * t' * r') := by
  constructor
  · unfold frobNormSq; ring
  · intro ζ₁
    have hr'_pos : 0 < r' := lt_trans ht' hbad
    have hinner : frobInner ζ₁ X'₁ = c0 * t' * r' := by
      dsimp only [ζ₁]
      rw [frobInner_real_smul_left_ec]
      change (t' / r') * frobNormSq X'₁ = _
      rw [hX'1]
      field_simp [hr'_pos.ne']
    have hnorm : frobNormSq ζ₁ = c0 * t' ^ 2 := by
      dsimp only [ζ₁]
      unfold frobNormSq
      rw [frobInner_real_smul_left_ec, frobInner_real_smul_right_ec]
      change (t' / r') * ((t' / r') * frobNormSq X'₁) = _
      rw [hX'1]
      field_simp [hr'_pos.ne']
    rw [hinner, hnorm]
    have htr : c0 * t' ^ 2 ≤ c0 * t' * r' := by
      have hpos : 0 < c0 * t' := mul_pos hc0 ht'
      rw [sq]; nlinarith only [hpos, hbad]
    linarith only [htr]

/-- **Noise Seed Reserve (`v1.tex:998`):**
whenever `‖Y_hat‖ ≥ W * t` and `‖w‖ ≤ C_w * t` with `2 * C_w ≤ W` and `0 ≤ t`,
`B_row = (1/2) ‖Y_hat - w‖² ≥ (1/8) * W² * t²`! -/
public theorem B_row_noise_seed_reserve {N : ℕ} (Y_hat w : Matrix (Fin N) (Fin N) ℂ)
    {W C_w t : ℝ} (hW : 0 ≤ W) (_hCw : 0 ≤ C_w) (hW2 : 2 * C_w ≤ W) (ht : 0 ≤ t)
    (hY : W * t ≤ Real.sqrt (frobNormSq Y_hat))
    (hw : Real.sqrt (frobNormSq w) ≤ C_w * t) :
    (1 / 8 : ℝ) * W ^ 2 * t ^ 2 ≤ (1 / 2 : ℝ) * frobNormSq (Y_hat - w) := by
  have hcs := (abs_le.mp (frobInner_le_mul_sqrt_ec Y_hat w)).2
  have hsub : (Real.sqrt (frobNormSq Y_hat) - Real.sqrt (frobNormSq w)) ^ 2 ≤
      frobNormSq (Y_hat - w) := by
    rw [frobNormSq_sub_ec]
    have hsqY : Real.sqrt (frobNormSq Y_hat) ^ 2 = frobNormSq Y_hat :=
      Real.sq_sqrt (frobNormSq_nonneg_ec Y_hat)
    have hsqw : Real.sqrt (frobNormSq w) ^ 2 = frobNormSq w :=
      Real.sq_sqrt (frobNormSq_nonneg_ec w)
    nlinarith only [hcs, hsqY, hsqw]
  have hdiff : (W / 2) * t ≤ Real.sqrt (frobNormSq Y_hat) - Real.sqrt (frobNormSq w) := by
    nlinarith only [hY, hw, hW2, ht]
  have hsq : ((W / 2) * t) ^ 2 ≤ (Real.sqrt (frobNormSq Y_hat) - Real.sqrt (frobNormSq w)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff 2
  linarith only [hsub, hsq, show (1 / 8 : ℝ) * W ^ 2 * t ^ 2 = (1 / 2 : ℝ) * ((W / 2) * t) ^ 2 by ring]

/-- **Selected Affine-Square Replacement Cost:**
for ANY two matrices `R, R_aff`, `|(1/2) ‖R‖² - (1/2) ‖R_aff‖²| ≤ (1/2) ‖R - R_aff‖ (‖R‖ + ‖R_aff‖)`! -/
public theorem affine_sq_diff_cost_le {N : ℕ} (R R_aff : Matrix (Fin N) (Fin N) ℂ) :
    |(1 / 2 : ℝ) * frobNormSq R - (1 / 2 : ℝ) * frobNormSq R_aff| ≤
      (1 / 2 : ℝ) * Real.sqrt (frobNormSq (R - R_aff)) *
        (Real.sqrt (frobNormSq R) + Real.sqrt (frobNormSq R_aff)) := by
  have hdiff_id : frobNormSq R - frobNormSq R_aff = frobInner (R - R_aff) (R + R_aff) := by
    unfold frobNormSq
    rw [frobInner_sub_left_ec, frobInner_add_right_ec, frobInner_add_right_ec, frobInner_symm_ec R_aff R]
    ring
  have hcs := frobInner_le_mul_sqrt_ec (R - R_aff) (R + R_aff)
  have htri : Real.sqrt (frobNormSq (R + R_aff)) ≤
      Real.sqrt (frobNormSq R) + Real.sqrt (frobNormSq R_aff) := by
    have hcs2 := (abs_le.mp (frobInner_le_mul_sqrt_ec R R_aff)).2
    have hsq_add : frobNormSq (R + R_aff) ≤
        (Real.sqrt (frobNormSq R) + Real.sqrt (frobNormSq R_aff)) ^ 2 := by
      have hexp : frobNormSq (R + R_aff) = frobNormSq R + 2 * frobInner R R_aff + frobNormSq R_aff := by
        unfold frobNormSq
        rw [frobInner_add_left_ec, frobInner_add_right_ec, frobInner_add_right_ec, frobInner_symm_ec R_aff R]
        ring
      have h1 : Real.sqrt (frobNormSq R) ^ 2 = frobNormSq R := Real.sq_sqrt (frobNormSq_nonneg_ec R)
      have h2 : Real.sqrt (frobNormSq R_aff) ^ 2 = frobNormSq R_aff :=
        Real.sq_sqrt (frobNormSq_nonneg_ec R_aff)
      nlinarith only [hexp, hcs2, h1, h2]
    exact (Real.sqrt_le_sqrt hsq_add).trans_eq (Real.sqrt_sq (by positivity))
  calc |(1 / 2 : ℝ) * frobNormSq R - (1 / 2 : ℝ) * frobNormSq R_aff|
      = (1 / 2 : ℝ) * |frobNormSq R - frobNormSq R_aff| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ = (1 / 2 : ℝ) * |frobInner (R - R_aff) (R + R_aff)| := by rw [hdiff_id]
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (frobNormSq (R - R_aff)) * Real.sqrt (frobNormSq (R + R_aff))) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (frobNormSq (R - R_aff)) *
          (Real.sqrt (frobNormSq R) + Real.sqrt (frobNormSq R_aff))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)) (by norm_num)
    _ = (1 / 2 : ℝ) * Real.sqrt (frobNormSq (R - R_aff)) *
          (Real.sqrt (frobNormSq R) + Real.sqrt (frobNormSq R_aff)) := by ring

/-! ### 3. Core Reserve Closure (`[SharpO4 Lemma 5.2 (5.17)]`) -/

/-- **Core Reserve Closure (`[SharpO4 Lemma 5.2 (5.17)]`, `v1.tex:996–1015`):**
combines positive seed energy `≥ c_seed t² s_c`, `1/L` failed-mask & projection-error costs
`≤ (C_mask / L) t² s_c`, and selected affine-square & truncation costs
`≤ C_L M^D s_c (t³ + t T² + t exp(-c_M M))`, choosing `L₀` FIRST and `H₀ ≥ 8` SECOND so that
EVERY primary component with `s_c ≥ 0` seeds retains strictly positive core reserve
`E_assigned - E_selected_aff ≥ (c_seed / 2) t² s_c`! -/
public theorem core_reserve_lemma_5_2
    {c_seed C_mask C_L c_M P : ℝ}
    (hcs : 0 < c_seed) (hCm : 0 ≤ C_mask) (hCL : 0 ≤ C_L) (hcM : 0 < c_M) (hP : 2 ≤ P) (D : ℕ) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
      ∃ H₀ : ℝ, 8 ≤ H₀ ∧
        ∀ H_j : ℝ, H₀ ≤ H_j →
          let M : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
          let p_j : ℝ := (Real.log H_j) ^ P
          let t : ℝ := H_j ^ (-(1 / 2 : ℝ)) * p_j
          let T : ℝ := H_j ^ (-(0.49 : ℝ))
          ∀ (s_c E_assigned E_sel_aff : ℝ), 0 ≤ s_c →
            (c_seed - C_mask / (L : ℝ)) * t ^ 2 * s_c -
                C_L * M ^ D * s_c * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M)) ≤
              E_assigned - E_sel_aff →
            (c_seed / 2) * t ^ 2 * s_c ≤ E_assigned - E_sel_aff := by
  obtain ⟨L₀, hL₀, hstep⟩ := large_gradient_component_reserve_closure hcs hCm hCL hcM hP D
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨H₀, hH₀, hH⟩ := hstep L hL
  refine ⟨H₀, hH₀, fun H_j hHj => ?_⟩
  intro M p_j t T s_c E_assigned E_sel_aff hsc hlow
  have hm := (hH H_j hHj).2.2 s_c hsc
  exact hm.trans hlow

/-! ### 4. Uniform-in-`(h, m)` Retained Kinetic Energy Bounds -/

/-- **Uniform-in-`(h, m)` Retained Kinetic Energy Lower & Small-Ball Bounds:**
for ANY `0 < d₀ ≤ c₀ / 2`, ANY `0 < t`, and ANY nonnegative auxiliary kinetic term
`K_aux : TorusConfig M m → ℝ` obeying `K_aux V ≤ C_aux * m² / H` on `torusMaxDistId M V ≤ H^{-1/2}`
(e.g. `(1/2) ∑_e m_e ‖(ℓ_h d V)_e‖²` with uniform row bound `‖ℓ_h‖ ≤ C_M`!), the retained kinetic
energy `E(V) = (c₀ / 2) * torusCappedChordSum M t V + K_aux V` satisfies:
1. `d₀ * torusCappedChordSum M t V ≤ E V` for EVERY `V : TorusConfig M m` (uniform in `h, m`!);
2. On the small ball `torusMaxDistId M V ≤ H^{-1/2}` (`H > 0`),
   `E V ≤ (4 * c₀ + C_aux) * m² / H` (uniform in `h, m`!)! -/
public theorem retained_kinetic_energy_lower_and_small_ball (M : PCMGroupRep)
    (m : ℕ) [NeZero m] {c0 d0 H t C_aux : ℝ}
    (_hc0 : 0 < c0) (_hd0 : 0 < d0) (hd0_half : d0 ≤ c0 / 2) (hH : 0 < H) (ht : 0 < t)
    (K_aux : TorusConfig M m → ℝ)
    (hK_nn : ∀ V, 0 ≤ K_aux V)
    (hK_small : ∀ V, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      K_aux V ≤ C_aux * (m : ℝ) ^ 2 / H) :
    let E : TorusConfig M m → ℝ := fun V => (c0 / 2) * torusCappedChordSum M t V + K_aux V
    (∀ V : TorusConfig M m, d0 * torusCappedChordSum M t V ≤ E V) ∧
    (∀ V : TorusConfig M m, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      E V ≤ (4 * c0 + C_aux) * (m : ℝ) ^ 2 / H) := by
  intro E
  constructor
  · intro V
    have hcc_nn : 0 ≤ torusCappedChordSum M t V := by
      unfold torusCappedChordSum
      refine Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_
      · exact le_min (sq_nonneg _) (mul_nonneg ht.le (Real.sqrt_nonneg _))
      · exact le_min (sq_nonneg _) (mul_nonneg ht.le (Real.sqrt_nonneg _))
    have h1 : d0 * torusCappedChordSum M t V ≤ (c0 / 2) * torusCappedChordSum M t V :=
      mul_le_mul_of_nonneg_right hd0_half hcc_nn
    dsimp only [E]
    linarith only [h1, hK_nn V]
  · intro V hV
    have hcc := Proofs.group_block_geometry_checks_proof.{0, 0}.2.2.2 M m H t V hH hV
    have hK := hK_small V hV
    have h1 : (c0 / 2) * torusCappedChordSum M t V ≤ (c0 / 2) * (8 * (m : ℝ) ^ 2 / H) :=
      mul_le_mul_of_nonneg_left hcc (by linarith only [_hc0])
    have h2 : (c0 / 2) * (8 * (m : ℝ) ^ 2 / H) + C_aux * (m : ℝ) ^ 2 / H =
        (4 * c0 + C_aux) * (m : ℝ) ^ 2 / H := by ring
    dsimp only [E]
    linarith only [h1, hK, h2]

end PCMMassGap
