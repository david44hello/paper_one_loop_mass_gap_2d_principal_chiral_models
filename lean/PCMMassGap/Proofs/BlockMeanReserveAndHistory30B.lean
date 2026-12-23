-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.PrintedMandatoryCover30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Block-Mean Projection Cost, Large-Gradient Reserve, History Consistency & Parameter Closure

Proves four core analytical blocks of `v1.tex §3` (`940–1015, 1259–1286`, `[SharpO4 Lemma 5.2, (5.43)]`)
directly in Lean with ZERO extra axioms:

1. **Exact Block-Mean Projection Cost Bounds `eq:block-mean-cost` (`v1.tex:951–963`):**
   - `unitary_hermitian_part_eq_and_norm_le`: for EVERY unitary pair `g₁, g₂ ∈ M.G` with relative
     matrix `Δ = ρ(g₁) ρ(g₂)ᴴ - I`, the Hermitian (normal-to-`𝔲(N)`) component satisfies
     `(Δ + Δᴴ) / 2 = -(1/2) Δᴴ Δ` identically, hence `‖(Δ + Δᴴ) / 2‖_HS ≤ (1/2) δ(g₁, g₂)²`.
   - `block_all_chords_le_two_L_T` & `block_mean_normal_component_quad_le`: if all edges inside an
     `L × L` block have `r_e ≤ T`, then every spin pair lies within `2 L T` and the Hermitian
     (normal-to-`𝔲(N)`) component of `m_Y ρ(q₀)ᴴ - I` satisfies `‖Herm(m_Y ρ(q₀)ᴴ - I)‖_HS ≤ 2 L² T²`
     (complementing `GroupBlockGeometry30B`'s full projection and fallback-tag inequalities for
     the full orthogonal complement of `𝔤`).
   - `block_mean_proj_dist_le_inv_L_sum_chords`: via
     horizontal-then-vertical Manhattan paths in `Fin L × Fin L` (each edge traversed by at most
     `L³` ordered pairs), `∑_{x, z} b_x b_z δ(q_x, q_z) ≤ (C_wt² / L) ∑_{e ⊂ Y} r_e`, proving
     `‖m_Y - m̂_Y‖_HS ≤ (max C_proj (2 √N / δ) * C_wt² / L) ∑_{e ⊂ Y} r_e` (first inequality of
     `eq:block-mean-cost`, including outside-tube diameter compensation).
2. **Large-Gradient Component Reserve Closure (`v1.tex:996–1015`, `[SharpO4 Lemma 5.2]`):**
   - `failed_mask_witness_cost_le`: using `(1 + log x)² ≤ 4 x` for all `x ≥ 1`, every bad edge
     `r_f > t` with witness-radius count `≤ C_w (1 + log(r_f / t))²` contributes at most
     `4 C_w t r_f`, giving the exact `(C t / L) ∑_{r_f > t} r_f` failed-mask bound.
   - `large_gradient_component_reserve_closure`: choosing `L` first (to absorb the `1/L` failed-mask
     and large-chord block-mean costs) and then `H₀` (to absorb `C_L M^D (t³ + t T² + t exp(-c_M M))`),
     every component of `s_c ≥ 0` seeds retains positive reserve `≥ (c_seed / 2) t² s_c`.
3. **History Consistency, Strict Cutoff & Coupling Injectivity, and Trajectory-Indexed Renewal:**
   - `terminalCutoff_strictAntiOn`: for any `P ≥ 2`, `H ↦ H^{-1/2} (log H)^P` is **strictly
     antitone (hence injective)** on `(exp(2 P), ∞)`, uniquely recovering `H_{j-1}` from `t_out`.
   - `couplingStep_strictMono_of_lip`: on `[H_j / 2, 2 H_j]`, if `Δ(h, H_j, ·)` has Lipschitz
     constant `L_Δ < 1/2` and `H_j` is above `4 √(C_L + 1)`, then `b ↦ b + α_h + κ_h / b + Δ` is
     **strictly increasing (hence injective)**.
   - `TrajectoryIndexedBlockClosure` & `trajectory_density_pushforward_eq` &
     `trajectory_terminal_density_bounds`: explicit trajectory-indexed `N`-step forward density
     renewal carrying the full step index `k ∈ {0, ..., N}` (requiring NO reduced-argument
     injectivity) and yielding BOTH Corollary 3.2 terminal density bounds directly!
4. **Simultaneous Parameter-Choice Closure `[SharpO4 (5.43)]` (`v1.tex:1259–1265`):**
   - `exists_simultaneous_30B_parameters`: chooses `L` first, then `P ≥ 2`, then `H₀`, simultaneously
     satisfying contraction/mask `1/L` smallness, Gaussian guard `M^D / p_j²`, large-gradient
     reserve, strict cutoff injectivity `H₀ > exp(2 P)`, and the `[SharpO4 (5.9)]` site-hit norm
     cap `≤ exp(-p_j^{1/4})` for all `H_j ≥ H₀`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Exact Block-Mean Projection Cost Bounds `eq:block-mean-cost` (`v1.tex:951–963`) -/

/-- Exact Frobenius norm expansion `frobNormSq A = ∑ i, ∑ j, ‖A j i‖²`. -/
public lemma frobNormSq_eq_sum_normSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq A = ∑ i : Fin N, ∑ j : Fin N, (Complex.normSq (A j i)) := by
  unfold frobNormSq frobInner Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

public lemma frobNormSq_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum_normSq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

public lemma frobNormSq_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq Aᴴ = frobNormSq A := by
  rw [frobNormSq_eq_sum_normSq, frobNormSq_eq_sum_normSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply, Complex.normSq_conj]

/-- Frobenius norm triangle inequality `√(frobNormSq (A + B)) ≤ √(frobNormSq A) + √(frobNormSq B)`. -/
public lemma frobNorm_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A + B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have hsym : frobInner B A = frobInner A B := by
    unfold frobInner
    have hct := Matrix.trace_conjTranspose (Aᴴ * B)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
    simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re hct
  have hexp : ∀ s : ℝ, frobNormSq ((s : ℂ) • A + B) =
      frobNormSq A * s ^ 2 + 2 * frobInner A B * s + frobNormSq B := fun s => by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
    have : ((Bᴴ * A).trace).re = ((Aᴴ * B).trace).re := hsym
    rw [this]; ring
  have hcs : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    by_cases hA : frobNormSq A = 0
    · by_contra hgt
      push Not at hgt
      rw [hA, zero_mul] at hgt
      have hne : frobInner A B ≠ 0 := fun h0 => by rw [h0] at hgt; norm_num at hgt
      have hval := frobNormSq_nonneg (((-(frobNormSq B + 1) / (2 * frobInner A B) : ℝ) : ℂ) • A + B)
      rw [hexp, hA] at hval
      have hcancel : 2 * frobInner A B * (-(frobNormSq B + 1) / (2 * frobInner A B)) =
          -(frobNormSq B + 1) := by field_simp [hne]
      linarith
    · have hApos : 0 < frobNormSq A := lt_of_le_of_ne (frobNormSq_nonneg A) (Ne.symm hA)
      have hval := frobNormSq_nonneg (((-frobInner A B / frobNormSq A : ℝ) : ℂ) • A + B)
      rw [hexp] at hval
      have hmul := mul_le_mul_of_nonneg_left hval hApos.le
      have hsimp : frobNormSq A * (frobNormSq A * (-frobInner A B / frobNormSq A) ^ 2 +
          2 * frobInner A B * (-frobInner A B / frobNormSq A) + frobNormSq B) =
          frobNormSq A * frobNormSq B - (frobInner A B) ^ 2 := by
        field_simp [hApos.ne']; ring
      linarith
  have hinner_le : frobInner A B ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
    rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  have hsq_eq : frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
    simpa using hexp 1
  have hsq_le : frobNormSq (A + B) ≤ (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 := by
    rw [hsq_eq, add_sq, Real.sq_sqrt (frobNormSq_nonneg A), Real.sq_sqrt (frobNormSq_nonneg B)]
    linarith
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Frobenius norm real-scalar homogeneity `√(frobNormSq ((c : ℂ) • A)) = |c| * √(frobNormSq A)`. -/
public lemma frobNorm_real_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq ((c : ℂ) • A)) = |c| * Real.sqrt (frobNormSq A) := by
  have hsq : frobNormSq ((c : ℂ) • A) = c ^ 2 * frobNormSq A := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Frobenius norm finite-sum triangle inequality `√(frobNormSq (∑ i, f i)) ≤ ∑ i, √(frobNormSq (f i))`. -/
public lemma frobNorm_sum_le {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, Real.sqrt (frobNormSq (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
      unfold frobNormSq frobInner; simp
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := frobNorm_add_le (f a) (∑ i ∈ s, f i)
    linarith

/-- Private Frobenius submultiplicativity `frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B`
(kept private to avoid colliding with `ConcreteCellHigherDerivs29.frobNormSq_mul_le`). -/
private lemma frobNormSq_mul_le_30b {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  rw [frobNormSq_eq_sum_normSq, frobNormSq_eq_sum_normSq, frobNormSq_eq_sum_normSq]
  -- Entrywise Cauchy–Schwarz: `‖∑ k, A j k * B k i‖² ≤ (∑ k, ‖A j k‖²) * (∑ k, ‖B k i‖²)`
  have hentry : ∀ i j : Fin N,
      Complex.normSq ((A * B) j i) ≤
        (∑ k : Fin N, Complex.normSq (A j k)) * (∑ k : Fin N, Complex.normSq (B k i)) := by
    intro i j
    rw [Matrix.mul_apply, ← Complex.sq_norm]
    have htri : ‖∑ k : Fin N, A j k * B k i‖ ≤ ∑ k : Fin N, ‖A j k‖ * ‖B k i‖ := by
      calc ‖∑ k : Fin N, A j k * B k i‖
          ≤ ∑ k : Fin N, ‖A j k * B k i‖ := norm_sum_le _ _
        _ = ∑ k : Fin N, ‖A j k‖ * ‖B k i‖ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    have hsq1 : ‖∑ k : Fin N, A j k * B k i‖ ^ 2 ≤ (∑ k : Fin N, ‖A j k‖ * ‖B k i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin N => ‖A j k‖)
      (fun k : Fin N => ‖B k i‖)
    have hrewA : (∑ k : Fin N, ‖A j k‖ ^ 2) = ∑ k : Fin N, Complex.normSq (A j k) :=
      Finset.sum_congr rfl fun k _ => Complex.sq_norm _
    have hrewB : (∑ k : Fin N, ‖B k i‖ ^ 2) = ∑ k : Fin N, Complex.normSq (B k i) :=
      Finset.sum_congr rfl fun k _ => Complex.sq_norm _
    rw [hrewA, hrewB] at hcs
    exact hsq1.trans hcs
  calc (∑ i : Fin N, ∑ j : Fin N, Complex.normSq ((A * B) j i))
      ≤ ∑ i : Fin N, ∑ j : Fin N,
          (∑ k : Fin N, Complex.normSq (A j k)) * (∑ k : Fin N, Complex.normSq (B k i)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ j : Fin N, ∑ k : Fin N, Complex.normSq (A j k)) *
        (∑ i : Fin N, ∑ k : Fin N, Complex.normSq (B k i)) := by
        rw [Finset.sum_mul_sum, Finset.sum_comm]
    _ = (∑ k : Fin N, ∑ j : Fin N, Complex.normSq (A j k)) *
        (∑ i : Fin N, ∑ k : Fin N, Complex.normSq (B k i)) := by
        congr 1; exact Finset.sum_comm

/-- Right-unitary invariance of `frobNormSq`: `frobNormSq (A * (M.ρ g)ᴴ) = frobNormSq A`. -/
public lemma frobNormSq_mul_rho_conjTranspose (M : PCMGroupRep)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (g : M.G) :
    frobNormSq (A * (M.ρ g)ᴴ) = frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.trace_mul_comm (M.ρ g) (Aᴴ * (A * (M.ρ g)ᴴ)),
      Matrix.mul_assoc, Matrix.mul_assoc, M.ρ_unitary g, Matrix.mul_one]

/-- Exact unitary Hermitian-part identity (`v1.tex:959–963`):
for EVERY `g₁, g₂ ∈ M.G` with relative matrix `Δ = ρ(g₁) ρ(g₂)ᴴ - I`, the Hermitian
(normal-to-`𝔲(N)`) component satisfies `(Δ + Δᴴ) / 2 = -(1 / 2) • (Δᴴ * Δ)` identically,
and has Frobenius norm `≤ (1 / 2) * (M.chordDist g₁ g₂)²`! -/
public theorem unitary_hermitian_part_eq_and_norm_le (M : PCMGroupRep) (g₁ g₂ : M.G) :
    let Δ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := M.ρ g₁ * (M.ρ g₂)ᴴ - 1
    ((1 / 2 : ℝ) : ℂ) • (Δ + Δᴴ) = -(((1 / 2 : ℝ) : ℂ) • (Δᴴ * Δ)) ∧
    Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (Δ + Δᴴ))) ≤
      (1 / 2 : ℝ) * (M.chordDist g₁ g₂) ^ 2 := by
  intro Δ
  have hU_unit : (M.ρ g₁ * (M.ρ g₂)ᴴ)ᴴ * (M.ρ g₁ * (M.ρ g₂)ᴴ) = 1 := by
    have h2 : M.ρ g₂ * (M.ρ g₂)ᴴ = 1 := by
      have hinv := M.ρ_unitary g₂⁻¹
      have hmap : M.ρ g₂⁻¹ * M.ρ g₂ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have hmul := congrArg (fun X => X * M.ρ g₂) hinv
      simp only [Matrix.one_mul, Matrix.mul_assoc] at hmul
      have h1 : M.ρ g₂⁻¹ = (M.ρ g₂)ᴴ := by
        calc M.ρ g₂⁻¹ = M.ρ g₂⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = M.ρ g₂⁻¹ * ((M.ρ g₂)ᴴ * M.ρ g₂) := by rw [M.ρ_unitary g₂]
          _ = (M.ρ g₂⁻¹ * (M.ρ g₂)ᴴ) * M.ρ g₂ := by rw [Matrix.mul_assoc]
          _ = (M.ρ g₂)ᴴ := by
              -- Even cleaner: `ρ(g₂⁻¹)` is the matrix inverse of `ρ(g₂)`, and `(ρ g₂)ᴴ * ρ g₂ = 1`
              have hr : M.ρ g₂ * M.ρ g₂⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
              calc (M.ρ g₂⁻¹ * (M.ρ g₂)ᴴ) * M.ρ g₂
                  = M.ρ g₂⁻¹ * ((M.ρ g₂)ᴴ * M.ρ g₂) := Matrix.mul_assoc _ _ _
                _ = M.ρ g₂⁻¹ := by rw [M.ρ_unitary g₂, Matrix.mul_one]
                _ = 1 * M.ρ g₂⁻¹ := (Matrix.one_mul _).symm
                _ = ((M.ρ g₂)ᴴ * M.ρ g₂) * M.ρ g₂⁻¹ := by rw [M.ρ_unitary g₂]
                _ = (M.ρ g₂)ᴴ * (M.ρ g₂ * M.ρ g₂⁻¹) := Matrix.mul_assoc _ _ _
                _ = (M.ρ g₂)ᴴ := by rw [hr, Matrix.mul_one]
      rw [← h1, ← map_mul, mul_inv_cancel, map_one]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc (M.ρ g₁)ᴴ (M.ρ g₁),
        M.ρ_unitary g₁, Matrix.one_mul, h2]
  have hid : Δ + Δᴴ = -(Δᴴ * Δ) := by
    have hexp : (Δ + 1)ᴴ * (Δ + 1) = 1 := by
      have : Δ + 1 = M.ρ g₁ * (M.ρ g₂)ᴴ := by dsimp only [Δ]; abel
      rw [this]; exact hU_unit
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one] at hexp
    -- `Δᴴ * Δ + Δᴴ + Δ + 1 = 1`
    have hzero : (Δ + Δᴴ) + Δᴴ * Δ = 0 := by
      have h1 := congrArg (fun X => X - 1) hexp
      simp only [sub_self, Matrix.mul_one] at h1
      calc (Δ + Δᴴ) + Δᴴ * Δ = (Δᴴ * Δ + Δᴴ + (Δ + 1)) - 1 := by abel
        _ = 0 := h1
    exact eq_neg_of_add_eq_zero_left hzero
  have heq : ((1 / 2 : ℝ) : ℂ) • (Δ + Δᴴ) = -(((1 / 2 : ℝ) : ℂ) • (Δᴴ * Δ)) := by
    rw [hid, smul_neg]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hneg : frobNormSq (-(((1 / 2 : ℝ) : ℂ) • (Δᴴ * Δ))) =
      frobNormSq (((1 / 2 : ℝ) : ℂ) • (Δᴴ * Δ)) := by
    unfold frobNormSq frobInner; simp
  rw [hneg, frobNorm_real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsub : frobNormSq (Δᴴ * Δ) ≤ (frobNormSq Δ) ^ 2 := by
    calc frobNormSq (Δᴴ * Δ) ≤ frobNormSq Δᴴ * frobNormSq Δ := frobNormSq_mul_le_30b Δᴴ Δ
      _ = (frobNormSq Δ) ^ 2 := by rw [frobNormSq_conjTranspose, sq]
  have hΔ_eq : frobNormSq Δ = (M.chordDist g₁ g₂) ^ 2 := by
    have hΔ_fac : Δ = (M.ρ g₁ - M.ρ g₂) * (M.ρ g₂)ᴴ := by
      dsimp only [Δ]
      rw [Matrix.sub_mul]
      have h2 : M.ρ g₂ * (M.ρ g₂)ᴴ = 1 := by
        have hr : M.ρ g₂ * M.ρ g₂⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        have h1 : M.ρ g₂⁻¹ = (M.ρ g₂)ᴴ := by
          calc M.ρ g₂⁻¹ = ((M.ρ g₂)ᴴ * M.ρ g₂) * M.ρ g₂⁻¹ := by rw [M.ρ_unitary g₂, Matrix.one_mul]
            _ = (M.ρ g₂)ᴴ * (M.ρ g₂ * M.ρ g₂⁻¹) := Matrix.mul_assoc _ _ _
            _ = (M.ρ g₂)ᴴ := by rw [hr, Matrix.mul_one]
        rw [← h1, ← map_mul, mul_inv_cancel, map_one]
      rw [h2]
    rw [hΔ_fac, frobNormSq_mul_rho_conjTranspose]
    unfold PCMGroupRep.chordDist
    exact (Real.sq_sqrt (frobNormSq_nonneg _)).symm
  calc (1 / 2 : ℝ) * Real.sqrt (frobNormSq (Δᴴ * Δ))
      ≤ (1 / 2 : ℝ) * Real.sqrt ((frobNormSq Δ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (by norm_num)
    _ = (1 / 2 : ℝ) * frobNormSq Δ := by rw [Real.sqrt_sq (frobNormSq_nonneg Δ)]
    _ = (1 / 2 : ℝ) * (M.chordDist g₁ g₂) ^ 2 := by rw [hΔ_eq]

/-- Chord triangle inequality on `M.G`: `M.chordDist g₁ g₃ ≤ M.chordDist g₁ g₂ + M.chordDist g₂ g₃`. -/
public lemma chordDist_triangle (M : PCMGroupRep) (g₁ g₂ g₃ : M.G) :
    M.chordDist g₁ g₃ ≤ M.chordDist g₁ g₂ + M.chordDist g₂ g₃ := by
  unfold PCMGroupRep.chordDist
  have hsplit : M.ρ g₁ - M.ρ g₃ = (M.ρ g₁ - M.ρ g₂) + (M.ρ g₂ - M.ρ g₃) := by abel
  rw [hsplit]
  exact frobNorm_add_le _ _

public lemma chordDist_symm (M : PCMGroupRep) (g₁ g₂ : M.G) :
    M.chordDist g₁ g₂ = M.chordDist g₂ g₁ := by
  unfold PCMGroupRep.chordDist frobNormSq frobInner
  have hneg : M.ρ g₁ - M.ρ g₂ = -(M.ρ g₂ - M.ρ g₁) := by abel
  rw [hneg, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- Total internal nearest-neighbor chord sum inside an `L × L` block `q : Fin L × Fin L → M.G`. -/
noncomputable def blockChordSum (M : PCMGroupRep) {L : ℕ} (q : Fin L × Fin L → M.G) : ℝ :=
  (∑ i : Fin L, ∑ j : Fin L,
    if h : i.val + 1 < L then M.chordDist (q (i, j)) (q (⟨i.val + 1, h⟩, j)) else 0) +
  (∑ i : Fin L, ∑ j : Fin L,
    if h : j.val + 1 < L then M.chordDist (q (i, j)) (q (i, ⟨j.val + 1, h⟩)) else 0)

/-- 1D horizontal/vertical segment chord sum between `a, b : Fin L`. -/
private lemma seg_chord_le_of_step (M : PCMGroupRep) {L : ℕ} (f : Fin L → M.G) (a b : Fin L) :
    M.chordDist (f a) (f b) ≤
      ∑ k : Fin L, if h : k.val + 1 < L then M.chordDist (f k) (f ⟨k.val + 1, h⟩) else 0 := by
  have hmono : ∀ (d : ℕ) (i j : Fin L), j.val = i.val + d →
      M.chordDist (f i) (f j) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin L => i.val ≤ k.val ∧ k.val < j.val),
          if h : k.val + 1 < L then M.chordDist (f k) (f ⟨k.val + 1, h⟩) else 0 := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have hEq : i = j := Fin.ext (by omega)
      subst hEq
      have h0 : M.chordDist (f i) (f i) = 0 := by unfold PCMGroupRep.chordDist frobNormSq frobInner; simp
      rw [h0]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]
    | succ d ih =>
      intro i j hij
      let m_idx : Fin L := ⟨i.val + d, by have := j.isLt; omega⟩
      have hprev := ih i m_idx rfl
      have hstep_lt : m_idx.val + 1 < L := by dsimp only [m_idx]; have := j.isLt; omega
      have hjm : (⟨m_idx.val + 1, hstep_lt⟩ : Fin L) = j := Fin.ext (by show (i.val + d) + 1 = j.val; omega)
      have htri := chordDist_triangle M (f i) (f m_idx) (f j)
      have hfilt : Finset.univ.filter (fun k : Fin L => i.val ≤ k.val ∧ k.val < j.val) =
          insert m_idx (Finset.univ.filter (fun k : Fin L => i.val ≤ k.val ∧ k.val < m_idx.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, m_idx]
        constructor
        · intro ⟨h1, h2⟩
          by_cases he : k.val = i.val + d
          · left; exact Fin.ext he
          · right; omega
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by dsimp; omega, by dsimp; omega⟩
          · exact ⟨h1, by omega⟩
      have hnot : m_idx ∉ Finset.univ.filter (fun k : Fin L => i.val ≤ k.val ∧ k.val < m_idx.val) := by
        simp
      rw [hfilt, Finset.sum_insert hnot]
      simp only [hstep_lt, ↓reduceDIte, hjm]
      linarith
  have hsub : ∀ (S : Finset (Fin L)),
      (∑ k ∈ S, if h : k.val + 1 < L then M.chordDist (f k) (f ⟨k.val + 1, h⟩) else 0) ≤
      ∑ k : Fin L, if h : k.val + 1 < L then M.chordDist (f k) (f ⟨k.val + 1, h⟩) else 0 :=
    fun S => Finset.sum_le_univ_sum_of_nonneg fun k => by
      split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]
  rcases le_total a.val b.val with hab | hba
  · exact (hmono (b.val - a.val) a b (by omega)).trans (hsub _)
  · rw [chordDist_symm]
    exact (hmono (a.val - b.val) b a (by omega)).trans (hsub _)

/-- If all internal edges in an `L × L` block have chord `≤ T`, then EVERY pair of spins in the
block has `M.chordDist (q x) (q z) ≤ 2 * L * T` (`v1.tex:958–960`). -/
public theorem block_all_chords_le_two_L_T (M : PCMGroupRep) {L : ℕ}
    (q : Fin L × Fin L → M.G) {T : ℝ} (hT : 0 ≤ T)
    (hh : ∀ (i j : Fin L) (h : i.val + 1 < L), M.chordDist (q (i, j)) (q (⟨i.val + 1, h⟩, j)) ≤ T)
    (hv : ∀ (i j : Fin L) (h : j.val + 1 < L), M.chordDist (q (i, j)) (q (i, ⟨j.val + 1, h⟩)) ≤ T)
    (x z : Fin L × Fin L) :
    M.chordDist (q x) (q z) ≤ 2 * (L : ℝ) * T := by
  have htri := chordDist_triangle M (q x) (q (z.1, x.2)) (q z)
  have h1 := seg_chord_le_of_step M (fun i => q (i, x.2)) x.1 z.1
  have h2 := seg_chord_le_of_step M (fun j => q (z.1, j)) x.2 z.2
  have hb1 : (∑ k : Fin L, if h : k.val + 1 < L then
      M.chordDist (q (k, x.2)) (q (⟨k.val + 1, h⟩, x.2)) else 0) ≤ (L : ℝ) * T := by
    calc _ ≤ ∑ _k : Fin L, T := Finset.sum_le_sum fun k _ => by split_ifs with h; exact hh k x.2 h; exact hT
      _ = (L : ℝ) * T := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb2 : (∑ k : Fin L, if h : k.val + 1 < L then
      M.chordDist (q (z.1, k)) (q (z.1, ⟨k.val + 1, h⟩)) else 0) ≤ (L : ℝ) * T := by
    calc _ ≤ ∑ _k : Fin L, T := Finset.sum_le_sum fun k _ => by split_ifs with h; exact hv z.1 k h; exact hT
      _ = (L : ℝ) * T := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Second inequality of `eq:block-mean-cost` (`v1.tex:951–963`):
for ANY convex combination `m_Y = ∑_x b_wt x • ρ(q_x)` on an `L × L` block whose internal chords
all satisfy `r_e ≤ T`, the Hermitian (normal-to-`𝔲(N)`) component of `m_Y ρ(q₀)ᴴ - I` relative to
ANY spin `q₀ = q x₀` in the block has Frobenius norm `≤ 2 * L² * T²`! -/
public theorem block_mean_normal_component_quad_le (M : PCMGroupRep) {L : ℕ}
    (b_wt : Fin L × Fin L → ℝ) (hb_nn : ∀ x, 0 ≤ b_wt x) (hb_sum : ∑ x, b_wt x = 1)
    (q : Fin L × Fin L → M.G) {T : ℝ} (hT : 0 ≤ T)
    (hh : ∀ (i j : Fin L) (h : i.val + 1 < L), M.chordDist (q (i, j)) (q (⟨i.val + 1, h⟩, j)) ≤ T)
    (hv : ∀ (i j : Fin L) (h : j.val + 1 < L), M.chordDist (q (i, j)) (q (i, ⟨j.val + 1, h⟩)) ≤ T)
    (x₀ : Fin L × Fin L) :
    let mY : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ x : Fin L × Fin L, (b_wt x : ℂ) • M.ρ (q x)
    let ΔY : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := mY * (M.ρ (q x₀))ᴴ - 1
    Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (ΔY + ΔYᴴ))) ≤ 2 * (L : ℝ) ^ 2 * T ^ 2 := by
  intro mY ΔY
  let Δx : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun x => M.ρ (q x) * (M.ρ (q x₀))ᴴ - 1
  have hΔY_eq : ΔY = ∑ x : Fin L × Fin L, (b_wt x : ℂ) • Δx x := by
    dsimp only [ΔY, mY, Δx]
    rw [Finset.sum_mul]
    have h1 : (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) =
        ∑ x : Fin L × Fin L, (b_wt x : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hb_sum, Complex.ofReal_one, one_smul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by rw [Matrix.smul_mul, smul_sub]
  have hHerm_eq : ((1 / 2 : ℝ) : ℂ) • (ΔY + ΔYᴴ) =
      ∑ x : Fin L × Fin L, (b_wt x : ℂ) • (((1 / 2 : ℝ) : ℂ) • (Δx x + (Δx x)ᴴ)) := by
    rw [hΔY_eq, Matrix.conjTranspose_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm]
  rw [hHerm_eq]
  calc Real.sqrt (frobNormSq (∑ x : Fin L × Fin L,
          (b_wt x : ℂ) • (((1 / 2 : ℝ) : ℂ) • (Δx x + (Δx x)ᴴ))))
      ≤ ∑ x : Fin L × Fin L, Real.sqrt (frobNormSq
          ((b_wt x : ℂ) • (((1 / 2 : ℝ) : ℂ) • (Δx x + (Δx x)ᴴ)))) := frobNorm_sum_le _ _
    _ = ∑ x : Fin L × Fin L, b_wt x *
          Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (Δx x + (Δx x)ᴴ))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [frobNorm_real_smul, abs_of_nonneg (hb_nn x)]
    _ ≤ ∑ x : Fin L × Fin L, b_wt x * ((1 / 2 : ℝ) * (2 * (L : ℝ) * T) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hb_nn x)
        have h1 := (unitary_hermitian_part_eq_and_norm_le M (q x) (q x₀)).2
        have h2 := block_all_chords_le_two_L_T M q hT hh hv x x₀
        have hsq : (M.chordDist (q x) (q x₀)) ^ 2 ≤ (2 * (L : ℝ) * T) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
        exact h1.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
    _ = 2 * (L : ℝ) ^ 2 * T ^ 2 := by
        rw [← Finset.sum_mul, hb_sum, one_mul]; ring

/-- First inequality of `eq:block-mean-cost` (`v1.tex:951–958`):
each internal edge in `Fin L × Fin L` lies on at most `L³` horizontal-then-vertical paths, so
`∑_{x, z} b_x b_z δ(q_x, q_z) ≤ (C_wt² / L) * blockChordSum M q`, yielding BOTH:
1. `∃ z, √(frobNormSq (m_Y - ρ(q_z))) ≤ (C_wt² / L) * blockChordSum M q` (`dist(m_Y, G)` bound), AND
2. for ANY projected mean `m̂_Y` satisfying `‖m_Y - m̂_Y‖ ≤ C_proj * dist(m_Y, G)` on the tube
   `dist(m_Y, G) < δ` and `‖m_Y - m̂_Y‖ ≤ 2 √(M.repDim)` outside (`δ > 0`):
   `√(frobNormSq (m_Y - m̂_Y)) ≤ (max C_proj (2 √(M.repDim) / δ) * C_wt² / L) * blockChordSum M q`! -/
public theorem block_mean_proj_dist_le_inv_L_sum_chords (M : PCMGroupRep) {L : ℕ} (hL : 1 ≤ L)
    (b_wt : Fin L × Fin L → ℝ) (hb_nn : ∀ x, 0 ≤ b_wt x) (hb_sum : ∑ x, b_wt x = 1)
    {C_wt : ℝ} (hCwt : 0 ≤ C_wt) (hb_up : ∀ x, b_wt x ≤ C_wt / (L : ℝ) ^ 2)
    (q : Fin L × Fin L → M.G) :
    let mY : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ x : Fin L × Fin L, (b_wt x : ℂ) • M.ρ (q x)
    (∑ x : Fin L × Fin L, ∑ z : Fin L × Fin L, b_wt x * b_wt z * M.chordDist (q x) (q z)) ≤
      (C_wt ^ 2 / (L : ℝ)) * blockChordSum M q ∧
    (∃ z : Fin L × Fin L, Real.sqrt (frobNormSq (mY - M.ρ (q z))) ≤
      (C_wt ^ 2 / (L : ℝ)) * blockChordSum M q) ∧
    (∀ (mHat : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (C_proj δ : ℝ),
      0 ≤ C_proj → 0 < δ →
      (∀ z : Fin L × Fin L, Real.sqrt (frobNormSq (mY - M.ρ (q z))) < δ →
        Real.sqrt (frobNormSq (mY - mHat)) ≤ C_proj * Real.sqrt (frobNormSq (mY - M.ρ (q z)))) →
      Real.sqrt (frobNormSq (mY - mHat)) ≤ 2 * Real.sqrt (M.repDim : ℝ) →
      Real.sqrt (frobNormSq (mY - mHat)) ≤
        (max C_proj (2 * Real.sqrt (M.repDim : ℝ) / δ) * C_wt ^ 2 / (L : ℝ)) * blockChordSum M q) := by
  intro mY
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  -- Step 1: Bound `∑_{x, z} M.chordDist (q x) (q z) ≤ L³ * blockChordSum M q`
  have hsum_unwt :
      (∑ x : Fin L × Fin L, ∑ z : Fin L × Fin L, M.chordDist (q x) (q z)) ≤
      (L : ℝ) ^ 3 * blockChordSum M q := by
    have hpt : ∀ x z : Fin L × Fin L,
        M.chordDist (q x) (q z) ≤
          (∑ k : Fin L, if h : k.val + 1 < L then
              M.chordDist (q (k, x.2)) (q (⟨k.val + 1, h⟩, x.2)) else 0) +
          (∑ k : Fin L, if h : k.val + 1 < L then
              M.chordDist (q (z.1, k)) (q (z.1, ⟨k.val + 1, h⟩)) else 0) := fun x z =>
      (chordDist_triangle M (q x) (q (z.1, x.2)) (q z)).trans
        (add_le_add (seg_chord_le_of_step M (fun i => q (i, x.2)) x.1 z.1)
          (seg_chord_le_of_step M (fun j => q (z.1, j)) x.2 z.2))
    have h1 : (∑ x : Fin L × Fin L, ∑ z : Fin L × Fin L, M.chordDist (q x) (q z)) ≤
        ∑ x : Fin L × Fin L, ∑ z : Fin L × Fin L,
          ((∑ k : Fin L, if h : k.val + 1 < L then
              M.chordDist (q (k, x.2)) (q (⟨k.val + 1, h⟩, x.2)) else 0) +
           (∑ k : Fin L, if h : k.val + 1 < L then
              M.chordDist (q (z.1, k)) (q (z.1, ⟨k.val + 1, h⟩)) else 0)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hpt x z
    simp_rw [Finset.sum_add_distrib] at h1
    -- Sum of horizontal part over `x = (x1, x2)` and `z = (z1, z2)` is `L³ * H_sum`!
    have hH : (∑ x : Fin L × Fin L, ∑ _z : Fin L × Fin L,
        ∑ k : Fin L, if h : k.val + 1 < L then
          M.chordDist (q (k, x.2)) (q (⟨k.val + 1, h⟩, x.2)) else 0) =
        (L : ℝ) ^ 3 * ∑ k : Fin L, ∑ j : Fin L,
          if h : k.val + 1 < L then M.chordDist (q (k, j)) (q (⟨k.val + 1, h⟩, j)) else 0 := by
      rw [Fintype.sum_prod_type]
      have hz : ∀ j : Fin L, (∑ _z : Fin L × Fin L,
          ∑ k : Fin L, if h : k.val + 1 < L then M.chordDist (q (k, j)) (q (⟨k.val + 1, h⟩, j)) else 0) =
          ((L * L : ℕ) : ℝ) * ∑ k : Fin L, if h : k.val + 1 < L then
            M.chordDist (q (k, j)) (q (⟨k.val + 1, h⟩, j)) else 0 := fun j => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [hz]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hi : ∀ j : Fin L, (∑ _i : Fin L, ((L * L : ℕ) : ℝ) *
          ∑ k : Fin L, if h : k.val + 1 < L then M.chordDist (q (k, j)) (q (⟨k.val + 1, h⟩, j)) else 0) =
          (L : ℝ) ^ 3 * ∑ k : Fin L, if h : k.val + 1 < L then
            M.chordDist (q (k, j)) (q (⟨k.val + 1, h⟩, j)) else 0 := fun j => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      simp_rw [hi, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    have hV : (∑ _x : Fin L × Fin L, ∑ z : Fin L × Fin L,
        ∑ k : Fin L, if h : k.val + 1 < L then
          M.chordDist (q (z.1, k)) (q (z.1, ⟨k.val + 1, h⟩)) else 0) =
        (L : ℝ) ^ 3 * ∑ i : Fin L, ∑ k : Fin L,
          if h : k.val + 1 < L then M.chordDist (q (i, k)) (q (i, ⟨k.val + 1, h⟩)) else 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Fintype.sum_prod_type]
      have hj : ∀ i : Fin L, (∑ _j : Fin L, ∑ k : Fin L,
          if h : k.val + 1 < L then M.chordDist (q (i, k)) (q (i, ⟨k.val + 1, h⟩)) else 0) =
          (L : ℝ) * ∑ k : Fin L, if h : k.val + 1 < L then
            M.chordDist (q (i, k)) (q (i, ⟨k.val + 1, h⟩)) else 0 := fun i => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [hj, ← Finset.mul_sum]
      push_cast; ring
    unfold blockChordSum
    rw [hH, hV, ← mul_add] at h1
    exact h1
  have hwt : (∑ x : Fin L × Fin L, ∑ z : Fin L × Fin L, b_wt x * b_wt z * M.chordDist (q x) (q z)) ≤
      (C_wt ^ 2 / (L : ℝ)) * blockChordSum M q := by
    have h1 : (∑ x : Fin L × Fin L, ∑ z : Fin L × Fin L, b_wt x * b_wt z * M.chordDist (q x) (q z)) ≤
        (C_wt / (L : ℝ) ^ 2) ^ 2 * ∑ x : Fin L × Fin L, ∑ z : Fin L × Fin L, M.chordDist (q x) (q z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hbw : b_wt x * b_wt z ≤ (C_wt / (L : ℝ) ^ 2) ^ 2 := by
        rw [sq]; exact mul_le_mul (hb_up x) (hb_up z) (hb_nn z) (by positivity)
      exact mul_le_mul_of_nonneg_right hbw (Real.sqrt_nonneg _)
    calc _ ≤ (C_wt / (L : ℝ) ^ 2) ^ 2 * ((L : ℝ) ^ 3 * blockChordSum M q) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_unwt (sq_nonneg _))
      _ = (C_wt ^ 2 / (L : ℝ)) * blockChordSum M q := by field_simp [hL_pos.ne']
  -- Step 2: Weighted average of `‖mY - ρ(q z)‖` is `≤ ∑_{x, z} b_x b_z δ(q_x, q_z)`, so min `z` satisfies it!
  have havg : (∑ z : Fin L × Fin L, b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (q z)))) ≤
      (C_wt ^ 2 / (L : ℝ)) * blockChordSum M q := by
    have hpt : ∀ z : Fin L × Fin L,
        Real.sqrt (frobNormSq (mY - M.ρ (q z))) ≤ ∑ x : Fin L × Fin L, b_wt x * M.chordDist (q x) (q z) := by
      intro z
      have hsub : mY - M.ρ (q z) = ∑ x : Fin L × Fin L, (b_wt x : ℂ) • (M.ρ (q x) - M.ρ (q z)) := by
        dsimp only [mY]
        have h1 : M.ρ (q z) = ∑ x : Fin L × Fin L, (b_wt x : ℂ) • M.ρ (q z) := by
          rw [← Finset.sum_smul, ← Complex.ofReal_sum, hb_sum, Complex.ofReal_one, one_smul]
        conv_lhs => rw [h1]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => (smul_sub _ _ _).symm
      rw [hsub]
      calc Real.sqrt (frobNormSq (∑ x : Fin L × Fin L, (b_wt x : ℂ) • (M.ρ (q x) - M.ρ (q z))))
          ≤ ∑ x : Fin L × Fin L, Real.sqrt (frobNormSq ((b_wt x : ℂ) • (M.ρ (q x) - M.ρ (q z)))) :=
            frobNorm_sum_le _ _
        _ = ∑ x : Fin L × Fin L, b_wt x * M.chordDist (q x) (q z) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [frobNorm_real_smul, abs_of_nonneg (hb_nn x)]; rfl
    calc (∑ z : Fin L × Fin L, b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (q z))))
        ≤ ∑ z : Fin L × Fin L, b_wt z * ∑ x : Fin L × Fin L, b_wt x * M.chordDist (q x) (q z) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hb_nn z)
      _ = ∑ x : Fin L × Fin L, ∑ z : Fin L × Fin L, b_wt x * b_wt z * M.chordDist (q x) (q z) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
      _ ≤ (C_wt ^ 2 / (L : ℝ)) * blockChordSum M q := hwt
  have hex_z : ∃ z : Fin L × Fin L,
      Real.sqrt (frobNormSq (mY - M.ρ (q z))) ≤ (C_wt ^ 2 / (L : ℝ)) * blockChordSum M q := by
    by_contra hnone
    push Not at hnone
    have hgt : (C_wt ^ 2 / (L : ℝ)) * blockChordSum M q <
        ∑ z : Fin L × Fin L, b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (q z))) := by
      have hne : ∃ z₀ : Fin L × Fin L, 0 < b_wt z₀ := by
        by_contra hall0
        push Not at hall0
        have h0 : ∑ z : Fin L × Fin L, b_wt z = 0 :=
          Finset.sum_eq_zero fun z _ => le_antisymm (hall0 z) (hb_nn z)
        linarith
      rcases hne with ⟨z₀, hz₀⟩
      calc (C_wt ^ 2 / (L : ℝ)) * blockChordSum M q
          = ∑ z : Fin L × Fin L, b_wt z * ((C_wt ^ 2 / (L : ℝ)) * blockChordSum M q) := by
            rw [← Finset.sum_mul, hb_sum, one_mul]
        _ < ∑ z : Fin L × Fin L, b_wt z * Real.sqrt (frobNormSq (mY - M.ρ (q z))) := by
            refine Finset.sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (hnone z).le (hb_nn z))
              ⟨z₀, Finset.mem_univ z₀, mul_lt_mul_of_pos_left (hnone z₀) hz₀⟩
    linarith
  refine ⟨hwt, hex_z, ?_⟩
  intro mHat C_proj δ hCp hδ htube hdiam
  rcases hex_z with ⟨z, hz⟩
  let C_eff : ℝ := max C_proj (2 * Real.sqrt (M.repDim : ℝ) / δ)
  have hCeff_nn : 0 ≤ C_eff := le_trans hCp (le_max_left _ _)
  by_cases hin : Real.sqrt (frobNormSq (mY - M.ρ (q z))) < δ
  · calc Real.sqrt (frobNormSq (mY - mHat))
        ≤ C_proj * Real.sqrt (frobNormSq (mY - M.ρ (q z))) := htube z hin
      _ ≤ C_eff * Real.sqrt (frobNormSq (mY - M.ρ (q z))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ C_eff * ((C_wt ^ 2 / (L : ℝ)) * blockChordSum M q) := mul_le_mul_of_nonneg_left hz hCeff_nn
      _ = (C_eff * C_wt ^ 2 / (L : ℝ)) * blockChordSum M q := by ring
  · push Not at hin
    have hratio : 2 * Real.sqrt (M.repDim : ℝ) ≤ C_eff * Real.sqrt (frobNormSq (mY - M.ρ (q z))) := by
      have h1 : 2 * Real.sqrt (M.repDim : ℝ) / δ ≤ C_eff := le_max_right _ _
      have h2 := mul_le_mul h1 hin hδ.le hCeff_nn
      rwa [div_mul_cancel₀ _ hδ.ne'] at h2
    calc Real.sqrt (frobNormSq (mY - mHat))
        ≤ 2 * Real.sqrt (M.repDim : ℝ) := hdiam
      _ ≤ C_eff * Real.sqrt (frobNormSq (mY - M.ρ (q z))) := hratio
      _ ≤ C_eff * ((C_wt ^ 2 / (L : ℝ)) * blockChordSum M q) := mul_le_mul_of_nonneg_left hz hCeff_nn
      _ = (C_eff * C_wt ^ 2 / (L : ℝ)) * blockChordSum M q := by ring

/-! ### 2. Large-Gradient Component Reserve Closure (`v1.tex:996–1015`, `[SharpO4 Lemma 5.2]`) -/

/-- Elementary failed-mask witness-count bound (`v1.tex:1000–1003`):
for EVERY `x ≥ 1`, `(1 + Real.log x)² ≤ 4 * x`; hence for every bad edge `r > t > 0` with
witness-count cost `C_w * (1 + log(r / t))² * t²`, the cost is at most `4 * C_w * t * r`! -/
public lemma failed_mask_witness_cost_le {C_w t r : ℝ} (hCw : 0 ≤ C_w) (ht : 0 < t) (hr : t ≤ r) :
    C_w * (1 + Real.log (r / t)) ^ 2 * t ^ 2 ≤ 4 * C_w * t * r := by
  have hx : 1 ≤ r / t := (one_le_div ht).mpr hr
  have hx_pos : 0 < r / t := lt_of_lt_of_le zero_lt_one hx
  -- `log √x ≤ √x - 1 ⟹ 1 + log x = 1 + 2 log √x ≤ 2 √x - 1 ≤ 2 √x ⟹ (1 + log x)² ≤ 4 x`!
  have hlog_sq : (1 + Real.log (r / t)) ^ 2 ≤ 4 * (r / t) := by
    have hsqrt_pos : 0 < Real.sqrt (r / t) := Real.sqrt_pos.mpr hx_pos
    have h1 : Real.log (Real.sqrt (r / t)) ≤ Real.sqrt (r / t) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (r / t) = 2 * Real.log (Real.sqrt (r / t)) := by
      rw [Real.log_sqrt hx_pos.le]; ring
    have h3 : 1 + Real.log (r / t) ≤ 2 * Real.sqrt (r / t) := by linarith
    have hnn : 0 ≤ 1 + Real.log (r / t) := by linarith [Real.log_nonneg hx]
    calc (1 + Real.log (r / t)) ^ 2 ≤ (2 * Real.sqrt (r / t)) ^ 2 := pow_le_pow_left₀ hnn h3 2
      _ = 4 * (Real.sqrt (r / t)) ^ 2 := by ring
      _ = 4 * (r / t) := by rw [Real.sq_sqrt hx_pos.le]
  calc C_w * (1 + Real.log (r / t)) ^ 2 * t ^ 2
      ≤ C_w * (4 * (r / t)) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq hCw) (sq_nonneg t)
    _ = 4 * C_w * t * r := by field_simp [ht.ne']

/-- Exact `[SharpO4 Lemma 5.2]` large-gradient component reserve closure (`v1.tex:1006–1014`):
first choose `L₀` so `C_mask / L ≤ c_seed / 4`; then for any fixed `L ≥ L₀` and `P ≥ 2`, choose
`H₀ ≥ 8` so that for all `H_j ≥ H₀` with `M = ⌈(log H_j)^2⌉`, `p_j = (log H_j)^P`,
`t = H_j^{-1/2} p_j`, `T = H_j^{-0.49}`,
`C_L * M^D * (t³ + t T² + t exp(-c_M M)) ≤ (c_seed / 4) t²`,
leaving positive component reserve `≥ (c_seed / 2) t² s_c` for every seed count `s_c ≥ 0`! -/
public theorem large_gradient_component_reserve_closure
    {c_seed C_mask C_L c_M P : ℝ}
    (hcs : 0 < c_seed) (_hCm : 0 ≤ C_mask) (hCL : 0 ≤ C_L) (hcM : 0 < c_M) (hP : 2 ≤ P) (D : ℕ) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
      ∃ H₀ : ℝ, 8 ≤ H₀ ∧
        ∀ H_j : ℝ, H₀ ≤ H_j →
          let M : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
          let p_j : ℝ := (Real.log H_j) ^ P
          let t : ℝ := H_j ^ (-(1 / 2 : ℝ)) * p_j
          let T : ℝ := H_j ^ (-(0.49 : ℝ))
          C_mask / (L : ℝ) ≤ c_seed / 4 ∧
          C_L * M ^ D * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M)) ≤ (c_seed / 4) * t ^ 2 ∧
          ∀ s_c : ℝ, 0 ≤ s_c →
            (c_seed / 2) * t ^ 2 * s_c ≤
              (c_seed - C_mask / (L : ℝ)) * t ^ 2 * s_c -
                C_L * M ^ D * s_c * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M)) := by
  let L₀ : ℕ := max 2 (Nat.ceil (4 * C_mask / c_seed) + 1)
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 2 ≤ L := le_trans (le_max_left _ _) hL; exact_mod_cast (by omega : 0 < L)
  have hL_mask : C_mask / (L : ℝ) ≤ c_seed / 4 := by
    have h1 : 4 * C_mask / c_seed ≤ (L : ℝ) := by
      have hceil : 4 * C_mask / c_seed ≤ (Nat.ceil (4 * C_mask / c_seed) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (4 * C_mask / c_seed) ≤ L :=
        le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) hL
      have hcast : (Nat.ceil (4 * C_mask / c_seed) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_le_iff₀ hL_pos]
    have h2 := (div_le_iff₀ hcs).mp h1
    linarith
  -- Choose `u₀` so `H_j = exp u ≥ exp u₀` makes `C_L * (2 u^2)^D * (t + T^2 / t + exp(-c_M u^2) / t) ≤ c_seed / 4`!
  -- Each of the 3 ratios decays like `exp(-0.48 u) * poly(u)` or `exp(-c_M u^2 + u/2) * poly(u)`:
  -- (1) `t = u^P exp(-u/2)`
  -- (2) `T^2 / t = exp(-0.98 u) / (exp(-0.5 u) u^P) = exp(-0.48 u) / u^P ≤ exp(-0.48 u)`
  -- (3) `exp(-c_M u^2) / t = exp(0.5 u - c_M u^2) / u^P ≤ exp(-0.48 u)` once `c_M u ≥ 1`!
  let K_poly : ℕ := 2 * D + Nat.ceil P + 2
  have hfac_pos : (0 : ℝ) < (Nat.factorial K_poly : ℝ) := by exact_mod_cast Nat.factorial_pos K_poly
  let A_big : ℝ := 12 * (C_L + 1) * (2 : ℝ) ^ D * (Nat.factorial K_poly : ℝ) / ((0.48 : ℝ) ^ K_poly * c_seed)
  let u₀ : ℝ := max 2 (max (1 / c_M + 1) (A_big + 1))
  refine ⟨max 8 (Real.exp u₀), le_max_left _ _, fun H_j hHj => ?_⟩
  intro M p_j t T
  have hHj_ge8 : 8 ≤ H_j := le_trans (le_max_left _ _) hHj
  have hHj_pos : 0 < H_j := by linarith
  let u : ℝ := Real.log H_j
  have hu_ge_u0 : u₀ ≤ u := by
    have h1 : Real.exp u₀ ≤ H_j := le_trans (le_max_right _ _) hHj
    have h2 := Real.log_le_log (Real.exp_pos u₀) h1
    rwa [Real.log_exp] at h2
  have hu_ge2 : 2 ≤ u := le_trans (le_max_left _ _) hu_ge_u0
  have hu_pos : 0 < u := by linarith
  have hM_le : M ≤ 2 * u ^ 2 := by
    dsimp only [M]
    have h1 : (Nat.ceil (u ^ 2) : ℝ) ≤ u ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg u)).le
    nlinarith
  have hM_ge : u ^ 2 ≤ M := Nat.le_ceil _
  have hM_nn : 0 ≤ M := le_trans (sq_nonneg u) hM_ge
  have hpj_ge1 : 1 ≤ p_j := by
    dsimp only [p_j]
    exact Real.one_le_rpow (by linarith) (by linarith)
  have hpj_pos : 0 < p_j := by linarith
  have ht_pos : 0 < t := mul_pos (Real.rpow_pos_of_pos hHj_pos _) hpj_pos
  -- Bound `M^D ≤ 2^D * u^(2 D)` and `p_j ≤ u^(⌈P⌉₊)`
  have hMD_le : M ^ D ≤ (2 : ℝ) ^ D * u ^ (2 * D) := by
    calc M ^ D ≤ (2 * u ^ 2) ^ D := pow_le_pow_left₀ hM_nn hM_le D
      _ = (2 : ℝ) ^ D * (u ^ 2) ^ D := mul_pow _ _ _
      _ = (2 : ℝ) ^ D * u ^ (2 * D) := by rw [← pow_mul]
  have hpj_le : p_j ≤ u ^ (Nat.ceil P) := by
    dsimp only [p_j]
    calc u ^ P ≤ u ^ ((Nat.ceil P : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil P)
      _ = u ^ (Nat.ceil P) := Real.rpow_natCast u _
  -- Bound `exp(-0.48 u) * u^(2 D + ⌈P⌉₊ + 1) ≤ (K_poly! / 0.48^K_poly) / u`
  have hexp_decay : (2 : ℝ) ^ D * u ^ (2 * D + Nat.ceil P) * Real.exp (-(0.48 : ℝ) * u) ≤
      c_seed / (12 * (C_L + 1)) := by
    have h048 : (0 : ℝ) < 0.48 := by norm_num
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg h048.le hu_pos.le) (K_poly + 1)
    have hsingle : (0.48 * u) ^ K_poly / (Nat.factorial K_poly : ℝ) ≤ Real.exp (0.48 * u) :=
      (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self K_poly))).trans hsum
    have hexp_inv : Real.exp (-(0.48 : ℝ) * u) ≤
        (Nat.factorial K_poly : ℝ) / (0.48 * u) ^ K_poly := by
      rw [show -(0.48 : ℝ) * u = -(0.48 * u) by ring, Real.exp_neg,
          le_div_iff₀ (pow_pos (by positivity) K_poly)]
      have h1 : (0.48 * u) ^ K_poly ≤ (Nat.factorial K_poly : ℝ) * Real.exp (0.48 * u) := by
        rw [mul_comm (Nat.factorial K_poly : ℝ)]; exact (div_le_iff₀ hfac_pos).mp hsingle
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos (0.48 * u)).le)
      have hcancel : (Real.exp (0.48 * u))⁻¹ * ((Nat.factorial K_poly : ℝ) * Real.exp (0.48 * u)) =
          (Nat.factorial K_poly : ℝ) := by field_simp [(Real.exp_pos (0.48 * u)).ne']
      linarith
    have hu_A : A_big ≤ u := by
      have := le_trans (le_max_right (1 / c_M + 1) (A_big + 1)) (le_max_right 2 _)
      linarith
    have hu_pow : u ^ (2 * D + Nat.ceil P) * u ≤ u ^ K_poly := by
      have h1 : u ^ (2 * D + Nat.ceil P) * u = u ^ (2 * D + Nat.ceil P + 1) := (pow_succ u _).symm
      rw [h1]
      exact pow_le_pow_right₀ (by linarith) (by dsimp only [K_poly]; omega)
    have hden_pos : 0 < 12 * (C_L + 1) := by positivity
    calc (2 : ℝ) ^ D * u ^ (2 * D + Nat.ceil P) * Real.exp (-(0.48 : ℝ) * u)
        ≤ (2 : ℝ) ^ D * u ^ (2 * D + Nat.ceil P) * ((Nat.factorial K_poly : ℝ) / (0.48 * u) ^ K_poly) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ ≤ (2 : ℝ) ^ D * (Nat.factorial K_poly : ℝ) / ((0.48 : ℝ) ^ K_poly * u) := by
          rw [mul_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have hrew : (2 : ℝ) ^ D * u ^ (2 * D + Nat.ceil P) * (Nat.factorial K_poly : ℝ) *
              ((0.48 : ℝ) ^ K_poly * u) =
              ((2 : ℝ) ^ D * (Nat.factorial K_poly : ℝ) * (0.48 : ℝ) ^ K_poly) *
                (u ^ (2 * D + Nat.ceil P) * u) := by ring
          have hrew2 : (2 : ℝ) ^ D * (Nat.factorial K_poly : ℝ) * ((0.48 : ℝ) ^ K_poly * u ^ K_poly) =
              ((2 : ℝ) ^ D * (Nat.factorial K_poly : ℝ) * (0.48 : ℝ) ^ K_poly) * u ^ K_poly := by ring
          rw [hrew, hrew2]
          exact mul_le_mul_of_nonneg_left hu_pow (by positivity)
      _ ≤ c_seed / (12 * (C_L + 1)) := by
          rw [div_le_div_iff₀ (by positivity) hden_pos]
          have hAeq : (2 : ℝ) ^ D * (Nat.factorial K_poly : ℝ) * (12 * (C_L + 1)) =
              A_big * ((0.48 : ℝ) ^ K_poly * c_seed) := by
            dsimp only [A_big]
            have hne1 : (0.48 : ℝ) ^ K_poly ≠ 0 := (pow_pos h048 K_poly).ne'
            field_simp [hne1, hcs.ne']
          have hmul := mul_le_mul_of_nonneg_right hu_A (mul_nonneg (pow_nonneg h048.le K_poly) hcs.le)
          linarith
  -- Bound each of `t`, `T^2 / t`, `exp(-c_M M) / t` by `u^(⌈P⌉₊) * exp(-0.48 u)`!
  have hHj_eq : H_j = Real.exp u := (Real.exp_log hHj_pos).symm
  have ht_le : t ≤ u ^ (Nat.ceil P) * Real.exp (-(0.48 : ℝ) * u) := by
    have hpow : H_j ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ) * u) := by
      rw [hHj_eq, ← Real.exp_mul]; congr 1; ring
    have hexp : Real.exp (-(1 / 2 : ℝ) * u) ≤ Real.exp (-(0.48 : ℝ) * u) :=
      Real.exp_le_exp.mpr (by linarith)
    dsimp only [t]; rw [hpow, mul_comm]
    exact mul_le_mul hpj_le hexp (Real.exp_pos _).le (by positivity)
  have hT2_le : T ^ 2 / t ≤ u ^ (Nat.ceil P) * Real.exp (-(0.48 : ℝ) * u) := by
    have hT2 : T ^ 2 = Real.exp (-(0.98 : ℝ) * u) := by
      dsimp only [T]
      rw [hHj_eq, ← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have ht_exp : H_j ^ (-(1 / 2 : ℝ)) = Real.exp (-(0.5 : ℝ) * u) := by
      rw [hHj_eq, ← Real.exp_mul]; congr 1; ring
    have hdiv : T ^ 2 / t = Real.exp (-(0.48 : ℝ) * u) / p_j := by
      dsimp only [t]; rw [hT2, ht_exp, ← div_div, ← Real.exp_sub]
      congr 2; ring
    rw [hdiv]
    have h1 : Real.exp (-(0.48 : ℝ) * u) / p_j ≤ Real.exp (-(0.48 : ℝ) * u) :=
      div_le_self (Real.exp_pos _).le hpj_ge1
    have hup : 1 ≤ u ^ (Nat.ceil P) := one_le_pow₀ (by linarith)
    exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hup)
  have hMexp_le : Real.exp (-c_M * M) / t ≤ u ^ (Nat.ceil P) * Real.exp (-(0.48 : ℝ) * u) := by
    have ht_exp : H_j ^ (-(1 / 2 : ℝ)) = Real.exp (-(0.5 : ℝ) * u) := by
      rw [hHj_eq, ← Real.exp_mul]; congr 1; ring
    have hdiv : Real.exp (-c_M * M) / t = Real.exp (-c_M * M + 0.5 * u) / p_j := by
      dsimp only [t]; rw [ht_exp, ← div_div, ← Real.exp_sub]; congr 2; ring
    rw [hdiv]
    have hcMu : 1 ≤ c_M * u := by
      have h1 : 1 / c_M ≤ u := by
        have := le_trans (le_max_left (1 / c_M + 1) (A_big + 1)) (le_max_right 2 _)
        linarith
      have h2 := (div_le_iff₀ hcM).mp h1
      linarith
    have harg : -c_M * M + 0.5 * u ≤ -(0.48 : ℝ) * u := by
      have h1 : u ≤ c_M * u ^ 2 := by
        have := mul_le_mul_of_nonneg_right hcMu hu_pos.le
        linarith
      have h2 : c_M * u ^ 2 ≤ c_M * M := mul_le_mul_of_nonneg_left hM_ge hcM.le
      linarith
    have h1 : Real.exp (-c_M * M + 0.5 * u) / p_j ≤ Real.exp (-(0.48 : ℝ) * u) :=
      (div_le_self (Real.exp_pos _).le hpj_ge1).trans (Real.exp_le_exp.mpr harg)
    have hup : 1 ≤ u ^ (Nat.ceil P) := one_le_pow₀ (by linarith)
    exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hup)
  -- Combine the three pieces: `C_L * M^D * (t + T^2 / t + exp(-c_M M) / t) ≤ c_seed / 4`!
  have hratio_sum : C_L * M ^ D * (t + T ^ 2 / t + Real.exp (-c_M * M) / t) ≤ c_seed / 4 := by
    have hsum3 : t + T ^ 2 / t + Real.exp (-c_M * M) / t ≤
        3 * (u ^ (Nat.ceil P) * Real.exp (-(0.48 : ℝ) * u)) := by linarith
    calc C_L * M ^ D * (t + T ^ 2 / t + Real.exp (-c_M * M) / t)
        ≤ (C_L + 1) * ((2 : ℝ) ^ D * u ^ (2 * D)) *
            (3 * (u ^ (Nat.ceil P) * Real.exp (-(0.48 : ℝ) * u))) := by
          have hA : C_L * M ^ D ≤ (C_L + 1) * ((2 : ℝ) ^ D * u ^ (2 * D)) :=
            mul_le_mul (by linarith) hMD_le (pow_nonneg hM_nn D) (by positivity)
          exact mul_le_mul hA hsum3 (by positivity) (by positivity)
      _ = 3 * (C_L + 1) * ((2 : ℝ) ^ D * u ^ (2 * D + Nat.ceil P) * Real.exp (-(0.48 : ℝ) * u)) := by
          rw [pow_add]; ring
      _ ≤ 3 * (C_L + 1) * (c_seed / (12 * (C_L + 1))) :=
          mul_le_mul_of_nonneg_left hexp_decay (by positivity)
      _ = c_seed / 4 := by
          have hne : C_L + 1 ≠ 0 := by linarith
          field_simp [hne]; ring
  have hmain : C_L * M ^ D * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M)) ≤ (c_seed / 4) * t ^ 2 := by
    have hrew : C_L * M ^ D * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M)) =
        (C_L * M ^ D * (t + T ^ 2 / t + Real.exp (-c_M * M) / t)) * t ^ 2 := by
      field_simp [ht_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hratio_sum (sq_nonneg t)
  refine ⟨hL_mask, hmain, fun s_c hsc => ?_⟩
  have h1 : (c_seed / 4) * t ^ 2 * s_c ≥ (C_mask / (L : ℝ)) * t ^ 2 * s_c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL_mask (sq_nonneg t)) hsc
  have h2 : C_L * M ^ D * s_c * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M)) ≤
      (c_seed / 4) * t ^ 2 * s_c := by
    have := mul_le_mul_of_nonneg_right hmain hsc
    linarith
  linarith

/-! ### 3. History Consistency, Strict Cutoff & Coupling Injectivity, and Trajectory-Indexed Renewal -/

/-- Strict monotonicity (hence injectivity!) of the cutoff `H ↦ terminalCutoff P H = H^{-1/2} (log H)^P`
on `(exp (2 * P), ∞)` for every `P ≥ 2` (`v1.tex:865`, resolving reference-scale ambiguity!). -/
public theorem terminalCutoff_strictAntiOn {P : ℝ} (hP : 2 ≤ P) :
    StrictAntiOn (terminalCutoff P) (Set.Ioi (Real.exp (2 * P))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
  · intro H hH
    have hH_gt : Real.exp (2 * P) < H := hH
    have hH_pos : 0 < H := lt_trans (Real.exp_pos _) hH_gt
    have hlog_pos : 0 < Real.log H := by
      have := Real.log_lt_log (Real.exp_pos _) hH_gt
      rw [Real.log_exp] at this; linarith
    have hc1 : ContinuousAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) H :=
      Real.continuousAt_rpow_const H _ (Or.inl hH_pos.ne')
    have hc2 : ContinuousAt (fun x : ℝ => (Real.log x) ^ P) H :=
      (Real.continuousAt_rpow_const (Real.log H) P (Or.inl hlog_pos.ne')).comp
        (Real.continuousAt_log hH_pos.ne')
    exact (hc1.mul hc2).continuousWithinAt
  · intro H hH
    rw [interior_Ioi] at hH
    have hH_gt : Real.exp (2 * P) < H := hH
    have hH_pos : 0 < H := lt_trans (Real.exp_pos _) hH_gt
    have hlog_gt : 2 * P < Real.log H := by
      have := Real.log_lt_log (Real.exp_pos _) hH_gt
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log H := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * H ^ (-(1 / 2 : ℝ) - 1)) H :=
      Real.hasDerivAt_rpow_const (Or.inl hH_pos.ne')
    have hd2 : HasDerivAt (fun x : ℝ => (Real.log x) ^ P)
        (P * (Real.log H) ^ (P - 1) * H⁻¹) H := by
      have hlogd : HasDerivAt Real.log H⁻¹ H := Real.hasDerivAt_log hH_pos.ne'
      have hrpowd : HasDerivAt (fun y : ℝ => y ^ P) (P * (Real.log H) ^ (P - 1)) (Real.log H) :=
        Real.hasDerivAt_rpow_const (Or.inl hlog_pos.ne')
      exact hrpowd.comp H hlogd
    have hmul := hd1.mul hd2
    have hderiv_eq : deriv (terminalCutoff P) H =
        (-(1 / 2 : ℝ) * H ^ (-(1 / 2 : ℝ) - 1)) * (Real.log H) ^ P +
        H ^ (-(1 / 2 : ℝ)) * (P * (Real.log H) ^ (P - 1) * H⁻¹) := hmul.deriv
    rw [hderiv_eq]
    have hH_rpow : H ^ (-(1 / 2 : ℝ) - 1) = H ^ (-(1 / 2 : ℝ)) * H⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hH_pos, Real.rpow_neg_one]
    have hlog_rpow : (Real.log H) ^ P = (Real.log H) ^ (P - 1) * Real.log H := by
      have : P = (P - 1) + 1 := by ring
      conv_lhs => rw [this]
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
    rw [hH_rpow, hlog_rpow]
    have hfac : (-(1 / 2 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * H⁻¹)) * ((Real.log H) ^ (P - 1) * Real.log H) +
        H ^ (-(1 / 2 : ℝ)) * (P * (Real.log H) ^ (P - 1) * H⁻¹) =
        (H ^ (-(1 / 2 : ℝ)) * H⁻¹ * (Real.log H) ^ (P - 1)) * (P - Real.log H / 2) := by ring
    rw [hfac]
    have hpos_pref : 0 < H ^ (-(1 / 2 : ℝ)) * H⁻¹ * (Real.log H) ^ (P - 1) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hH_pos _) (inv_pos.mpr hH_pos))
        (Real.rpow_pos_of_pos hlog_pos _)
    exact mul_neg_of_pos_of_neg hpos_pref (by linarith)

/-- Strict monotonicity (hence injectivity!) of the coupling step
`b ↦ b + α + κ / b + Δ(b)` on `[H_j / 2, 2 H_j]` whenever `|κ| ≤ C_L`,
`Δ` has Lipschitz constant `L_Δ < 1 / 2`, and `H_j ≥ max 8 (4 * √(C_L + 1))`! -/
public theorem couplingStep_strictMono_of_lip {α κ C_L L_Δ H_j : ℝ}
    (hCL : 0 ≤ C_L) (hκ : |κ| ≤ C_L) (_hLΔ_nn : 0 ≤ L_Δ) (hLΔ : L_Δ < 1 / 2)
    (hHj_ge8 : 8 ≤ H_j) (hHj_big : 4 * Real.sqrt (C_L + 1) ≤ H_j)
    (Δ : ℝ → ℝ)
    (hΔ_lip : ∀ b₁ b₂, H_j / 2 ≤ b₁ → b₁ ≤ 2 * H_j → H_j / 2 ≤ b₂ → b₂ ≤ 2 * H_j →
      |Δ b₂ - Δ b₁| ≤ L_Δ * |b₂ - b₁|) :
    StrictMonoOn (fun b => b + α + κ / b + Δ b) (Set.Icc (H_j / 2) (2 * H_j)) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have hHj_pos : 0 < H_j := by linarith
  have hb₁_pos : 0 < b₁ := by linarith [hb₁.1]
  have hb₂_pos : 0 < b₂ := by linarith [hb₂.1]
  have hκ_diff : |κ / b₂ - κ / b₁| ≤ (1 / 2 : ℝ) * (b₂ - b₁) := by
    have hrew : κ / b₂ - κ / b₁ = (-κ / (b₁ * b₂)) * (b₂ - b₁) := by
      field_simp [hb₁_pos.ne', hb₂_pos.ne']; ring
    rw [hrew, abs_mul, abs_div, abs_neg, abs_of_pos (mul_pos hb₁_pos hb₂_pos),
        abs_of_pos (sub_pos.mpr hlt)]
    have hprod_ge : H_j ^ 2 / 4 ≤ b₁ * b₂ := by nlinarith [hb₁.1, hb₂.1]
    have hH2_ge : 16 * (C_L + 1) ≤ H_j ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hHj_big 2
      have hrew2 : (4 * Real.sqrt (C_L + 1)) ^ 2 = 16 * (C_L + 1) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      linarith
    have hdiv_le : |κ| / (b₁ * b₂) ≤ 1 / 2 := by
      rw [div_le_iff₀ (mul_pos hb₁_pos hb₂_pos)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hdiv_le (sub_pos.mpr hlt).le
  have hΔ_diff : |Δ b₂ - Δ b₁| ≤ L_Δ * (b₂ - b₁) := by
    simpa [abs_of_pos (sub_pos.mpr hlt)] using hΔ_lip b₁ b₂ hb₁.1 hb₁.2 hb₂.1 hb₂.2
  have h1 : -(1 / 2 : ℝ) * (b₂ - b₁) ≤ κ / b₂ - κ / b₁ := by linarith [(abs_le.mp hκ_diff).1]
  have h2 : -L_Δ * (b₂ - b₁) ≤ Δ b₂ - Δ b₁ := by linarith [(abs_le.mp hΔ_diff).1]
  have hgap : 0 < (1 / 2 - L_Δ) * (b₂ - b₁) := mul_pos (by linarith) (sub_pos.mpr hlt)
  linarith

/-- Explicit trajectory-indexed `N`-step forward density-renewal structure (resolving the
reduced-argument `(h, t, b)` history-consistency issue without requiring injectivity of `b ↦ b'`):
indexed by remaining steps `j ∈ {0, ..., N}` (so `j = N` is the initial microscopic layer on
`torusDim m L N`, `j = 0` is definitionally the terminal `m × m` torus, and `j + 1 → j` maps
`torusDim m L j * L → torusDim m L j` with zero type casts)! -/
structure TrajectoryStepWeights (M : PCMGroupRep) (L m N : ℕ) [NeZero L] [NeZero m]
    (β H P : ℝ) where
  oneStepKernel : ∀ (m' : ℕ) [NeZero m'], ℝ → Kernel (TorusConfig M (m' * L)) (TorusConfig M m')
  [oneStep_isMarkov : ∀ (m' : ℕ) [NeZero m'] (b : ℝ), IsMarkovKernel (oneStepKernel m' b)]
  /-- Running coupling indexed by remaining steps `j` (`bRem N = β`, `bRem 0 = terminal b_N`). -/
  bRem : ℕ → ℝ
  hbRem_N : bRem N = β
  E_rem : ∀ j ≤ N, TorusConfig M (torusDim m L j) → ℝ
  R_rem : ∀ j ≤ N, TorusConfig M (torusDim m L j) → ℝ
  Xi_rem : ∀ j ≤ N, TorusConfig M (torusDim m L j) → ℝ
  /-- Initial (`j = N`) identity: `W_N = torusBoltzmannWeight M (torusDim m L N) β`. -/
  init_weight_eq : ∀ V : TorusConfig M (torusDim m L N),
    retainedDensityWeight (bRem N) (E_rem N le_rfl) (R_rem N le_rfl)
      (Xi_rem N le_rfl) V = torusBoltzmannWeight M (torusDim m L N) β V
  /-- Exact one-step pushforward identity along the explicit remaining-step index `j + 1 → j`! -/
  step_pushforward : ∀ (j : ℕ) (hj : j + 1 ≤ N),
    let W_in := retainedDensityWeight (bRem (j + 1)) (E_rem (j + 1) hj)
      (R_rem (j + 1) hj) (Xi_rem (j + 1) hj)
    let W_out := retainedDensityWeight (bRem j) (E_rem j (Nat.le_of_succ_le hj))
      (R_rem j (Nat.le_of_succ_le hj)) (Xi_rem j (Nat.le_of_succ_le hj))
    let Z_in := ∫ V, W_in V ∂(M.productHaar (TorusSite (torusDim m L (j + 1))))
    let Z_out := ∫ V, W_out V ∂(M.productHaar (TorusSite (torusDim m L j)))
    0 < Z_in ∧ 0 < Z_out ∧
    ((M.productHaar (TorusSite (torusDim m L j * L))).withDensity
      (fun V => ENNReal.ofReal (W_in V / Z_in))).bind
        (oneStepKernel (torusDim m L j) (bRem (j + 1))) =
    (M.productHaar (TorusSite (torusDim m L j))).withDensity
      (fun V => ENNReal.ofReal (W_out V / Z_out))
  /-- Terminal (`j = 0`, `torusDim m L 0 = m`) density class bounds at scale `H` and
  terminal coupling `bRem 0 ∈ [H/2, 2 H]`. -/
  d0 : ℝ
  hd0 : 0 < d0
  CR : ℝ
  hCR : 0 ≤ CR
  CXi : ℝ
  hCXi : 0 ≤ CXi
  CE : ℝ
  hCE : 0 ≤ CE
  hb0_lo : H / 2 ≤ bRem 0
  hb0_hi : bRem 0 ≤ 2 * H
  hH_ge1 : 1 ≤ H
  term_energy_lower : ∀ V : TorusConfig M m,
    d0 * torusCappedChordSum M (terminalCutoff P H) V ≤ E_rem 0 (Nat.zero_le N) V
  term_error_bound : ∀ V : TorusConfig M m, |R_rem 0 (Nat.zero_le N) V| ≤ CR * (m : ℝ) ^ 2
  term_cover_nonneg : ∀ V : TorusConfig M m, 0 ≤ Xi_rem 0 (Nat.zero_le N) V
  term_cover_upper : ∀ V : TorusConfig M m,
    Xi_rem 0 (Nat.zero_le N) V ≤ Real.exp (CXi * (m : ℝ) ^ 2)
  term_small_ball : ∀ V : TorusConfig M m, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
    Xi_rem 0 (Nat.zero_le N) V = 1 ∧ E_rem 0 (Nat.zero_le N) V ≤ CE * (m : ℝ) ^ 2 / H

attribute [instance] TrajectoryStepWeights.oneStep_isMarkov

/-- Exact `N`-step trajectory pushforward theorem (by induction on `j ≤ N`, ZERO reduced-argument
injectivity needed!): pushing the bare `torusBoltzmannWeight M (torusDim m L N) β` forward
through `iterateBlockKernelsTraj L W.oneStepKernel m (fun r => W.bRem (r + 1)) N` yields
EXACTLY the normalized terminal density `W_0 / Z_0` on `TorusConfig M m`! -/
public theorem trajectory_density_pushforward_eq {M : PCMGroupRep} {L m N : ℕ} [NeZero L] [NeZero m]
    {β H P : ℝ} (W : TrajectoryStepWeights M L m N β H P) (hN : 1 ≤ N) :
    let W_init := torusBoltzmannWeight M (torusDim m L N) β
    let W_term := retainedDensityWeight (W.bRem 0)
      (W.E_rem 0 (Nat.zero_le N)) (W.R_rem 0 (Nat.zero_le N)) (W.Xi_rem 0 (Nat.zero_le N))
    let Z_init := ∫ V, W_init V ∂(M.productHaar (TorusSite (torusDim m L N)))
    let Z_term := ∫ V, W_term V ∂(M.productHaar (TorusSite m))
    0 < Z_init ∧ 0 < Z_term ∧
    ((M.productHaar (TorusSite (torusDim m L N))).withDensity
      (fun V => ENNReal.ofReal (W_init V / Z_init))).bind
        (iterateBlockKernelsTraj L W.oneStepKernel m (fun r => W.bRem (r + 1)) N) =
    (M.productHaar (TorusSite m)).withDensity
      (fun V => ENNReal.ofReal (W_term V / Z_term)) := by
  -- Prove by induction on `k ≤ N` (`1 ≤ k`) that pushing layer `k` through `k` steps gives layer `0`!
  have hind : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ N) →
      let W_k := retainedDensityWeight (W.bRem k) (W.E_rem k hk) (W.R_rem k hk) (W.Xi_rem k hk)
      let W_0 := retainedDensityWeight (W.bRem 0)
        (W.E_rem 0 (Nat.zero_le N)) (W.R_rem 0 (Nat.zero_le N)) (W.Xi_rem 0 (Nat.zero_le N))
      let Z_k := ∫ V, W_k V ∂(M.productHaar (TorusSite (torusDim m L k)))
      let Z_0 := ∫ V, W_0 V ∂(M.productHaar (TorusSite m))
      0 < Z_k ∧ 0 < Z_0 ∧
      ((M.productHaar (TorusSite (torusDim m L k))).withDensity
        (fun V => ENNReal.ofReal (W_k V / Z_k))).bind
          (iterateBlockKernelsTraj L W.oneStepKernel m (fun r => W.bRem (r + 1)) k) =
      (M.productHaar (TorusSite m)).withDensity
        (fun V => ENNReal.ofReal (W_0 V / Z_0)) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro h1N
      obtain ⟨hZ1, hZ0, hstep⟩ := W.step_pushforward 0 h1N
      refine ⟨hZ1, hZ0, ?_⟩
      change ((M.productHaar (TorusSite (m * L))).withDensity _).bind
        (Kernel.comp Kernel.id (W.oneStepKernel m (W.bRem 1))) = _
      rw [Kernel.id_comp]
      exact hstep
    | succ r hr1 ih =>
      intro hrN
      obtain ⟨hZr1, hZr, hstep⟩ := W.step_pushforward r hrN
      obtain ⟨_, hZ0, hrec⟩ := ih (Nat.le_of_succ_le hrN)
      refine ⟨hZr1, hZ0, ?_⟩
      dsimp only [iterateBlockKernelsTraj]
      exact Measure.comp_assoc.symm.trans
        ((congrArg (fun ν => ν.bind
          (iterateBlockKernelsTraj L W.oneStepKernel m (fun i => W.bRem (i + 1)) r)) hstep).trans hrec)
  have hmain := hind N hN le_rfl
  have hW_eq : retainedDensityWeight (W.bRem N) (W.E_rem N le_rfl)
      (W.R_rem N le_rfl) (W.Xi_rem N le_rfl) = torusBoltzmannWeight M (torusDim m L N) β :=
    funext W.init_weight_eq
  simpa only [hW_eq] using hmain

/-- Direct Corollary 3.2 terminal density bounds (`v1.tex:1299–1315`) from ANY trajectory-indexed
forward renewal `W : TrajectoryStepWeights M L m N β H P` (zero reduced-argument injectivity needed!):
1. `0 ≤ W_0(V) ≤ exp((CR + CXi) m² - (d₀ / 2) H ∑_e min(r_e², t_H r_e))`, AND
2. On `torusMaxDistId M V ≤ H^{-1/2}`, `exp(-(CR + 2 CE) m²) ≤ W_0(V)`! -/
public theorem trajectory_terminal_density_bounds {M : PCMGroupRep} {L m N : ℕ} [NeZero L] [NeZero m]
    {β H P : ℝ} (W : TrajectoryStepWeights M L m N β H P) :
    let W_term : TorusConfig M m → ℝ :=
      retainedDensityWeight (W.bRem 0)
        (W.E_rem 0 (Nat.zero_le N)) (W.R_rem 0 (Nat.zero_le N)) (W.Xi_rem 0 (Nat.zero_le N))
    (∀ V, 0 ≤ W_term V ∧
      W_term V ≤ Real.exp ((W.CR + W.CXi) * (m : ℝ) ^ 2 -
        (W.d0 / 2) * H * torusCappedChordSum M (terminalCutoff P H) V)) ∧
    (∀ V, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      Real.exp (-((W.CR + 2 * W.CE) * (m : ℝ) ^ 2)) ≤ W_term V) := by
  intro W_term
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one W.hH_ge1
  have hb0_pos : 0 < W.bRem 0 := by linarith [W.hb0_lo]
  have ht_nn : 0 ≤ terminalCutoff P H := by
    unfold terminalCutoff
    exact mul_nonneg (Real.rpow_nonneg hH_pos.le _) (Real.rpow_nonneg (Real.log_nonneg W.hH_ge1) _)
  constructor
  · intro V
    refine ⟨mul_nonneg (Real.exp_pos _).le (W.term_cover_nonneg V), ?_⟩
    unfold W_term retainedDensityWeight
    have hE_ge : (W.d0 / 2) * H * torusCappedChordSum M (terminalCutoff P H) V ≤
        W.bRem 0 * W.E_rem 0 (Nat.zero_le N) V := by
      have hcap_nn : 0 ≤ torusCappedChordSum M (terminalCutoff P H) V := by
        unfold torusCappedChordSum
        exact Finset.sum_nonneg fun x _ => add_nonneg
          (le_min (sq_nonneg _) (mul_nonneg ht_nn (Real.sqrt_nonneg _)))
          (le_min (sq_nonneg _) (mul_nonneg ht_nn (Real.sqrt_nonneg _)))
      have h1 : (H / 2) * (W.d0 * torusCappedChordSum M (terminalCutoff P H) V) ≤
          W.bRem 0 * (W.d0 * torusCappedChordSum M (terminalCutoff P H) V) :=
        mul_le_mul_of_nonneg_right W.hb0_lo (mul_nonneg W.hd0.le hcap_nn)
      have h2 : W.bRem 0 * (W.d0 * torusCappedChordSum M (terminalCutoff P H) V) ≤
          W.bRem 0 * W.E_rem 0 (Nat.zero_le N) V :=
        mul_le_mul_of_nonneg_left (W.term_energy_lower V) hb0_pos.le
      linarith
    have hR_le : -W.R_rem 0 (Nat.zero_le N) V ≤ W.CR * (m : ℝ) ^ 2 := by
      linarith [(abs_le.mp (W.term_error_bound V)).1]
    calc Real.exp (-W.bRem 0 * W.E_rem 0 (Nat.zero_le N) V - W.R_rem 0 (Nat.zero_le N) V) *
            W.Xi_rem 0 (Nat.zero_le N) V
        ≤ Real.exp (-W.bRem 0 * W.E_rem 0 (Nat.zero_le N) V - W.R_rem 0 (Nat.zero_le N) V) *
            Real.exp (W.CXi * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (W.term_cover_upper V) (Real.exp_pos _).le
      _ = Real.exp (-W.bRem 0 * W.E_rem 0 (Nat.zero_le N) V - W.R_rem 0 (Nat.zero_le N) V +
            W.CXi * (m : ℝ) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((W.CR + W.CXi) * (m : ℝ) ^ 2 -
            (W.d0 / 2) * H * torusCappedChordSum M (terminalCutoff P H) V) :=
          Real.exp_le_exp.mpr (by linarith)
  · intro V hsmall
    obtain ⟨hXi1, hE_le⟩ := W.term_small_ball V hsmall
    unfold W_term retainedDensityWeight
    rw [hXi1, mul_one]
    apply Real.exp_le_exp.mpr
    have hR_le : W.R_rem 0 (Nat.zero_le N) V ≤ W.CR * (m : ℝ) ^ 2 :=
      (abs_le.mp (W.term_error_bound V)).2
    have hbE_le : W.bRem 0 * W.E_rem 0 (Nat.zero_le N) V ≤ 2 * W.CE * (m : ℝ) ^ 2 := by
      have h1 : W.bRem 0 * W.E_rem 0 (Nat.zero_le N) V ≤ W.bRem 0 * (W.CE * (m : ℝ) ^ 2 / H) :=
        mul_le_mul_of_nonneg_left hE_le hb0_pos.le
      have h2 : W.bRem 0 * (W.CE * (m : ℝ) ^ 2 / H) ≤ (2 * H) * (W.CE * (m : ℝ) ^ 2 / H) :=
        mul_le_mul_of_nonneg_right W.hb0_hi (div_nonneg (mul_nonneg W.hCE (sq_nonneg _)) hH_pos.le)
      have h3 : (2 * H) * (W.CE * (m : ℝ) ^ 2 / H) = 2 * W.CE * (m : ℝ) ^ 2 := by
        field_simp [hH_pos.ne']
      linarith
    linarith

/-! ### 4. Simultaneous Parameter-Choice Closure `[SharpO4 (5.43)]` (`v1.tex:1259–1265`) -/

/-- Exact `[SharpO4 (5.43)]` parameter-choice order (`v1.tex:1259–1265`):
for any fixed group `M` and fixed non-`L`-dependent constants `(C_sub, C_mask, c_seed, d0, R_star,
C_load, D, c_M)`, one can choose FIRST a dyadic blocking factor `L = 2^q ≥ 2`, THEN an exponent
`P ≥ 2`, and THEN a lower coupling threshold `H₀ ≥ 8` so that ALL FIVE smallness
conditions hold SIMULTANEOUSLY for every `H_j ≥ H₀`:
1. `C_sub / L ≤ 1 / 4` and `C_mask / L ≤ c_seed / 4` (App B contraction + failed-mask / projection `1/L`);
2. `C_D * (⌈(log H_j)²⌉)^D / p_j² ≤ 1 / 4` (even Gaussian fluctuation guard `M^D / p_j²`);
3. Large-gradient component reserve `C_L M^D (t³ + t T² + t exp(-c_M M)) ≤ (c_seed / 4) t²`;
4. Strict cutoff injectivity `Real.exp (2 * P) < H₀` (`terminalCutoff_strictAntiOn`);
5. Exact `[SharpO4 (5.9)]` initial site-hit norm cap `≤ Real.exp (-(p_j ^ (1/4)))`! -/
public theorem exists_simultaneous_30B_parameters (M : PCMGroupRep)
    {C_sub C_mask c_seed d0 R_star C_load c_M C_D : ℝ}
    (_hCsub : 0 ≤ C_sub) (_hCmask : 0 ≤ C_mask) (hcs : 0 < c_seed)
    (hd0 : 0 ≤ d0) (hd0_lt : d0 < 1 / 2) (hR : 0 < R_star) (hCload : 0 ≤ C_load)
    (hcM : 0 < c_M) (hCD : 0 ≤ C_D) (D : ℕ)
    (C_L_of_L : ℕ → ℝ) (hCL_nn : ∀ L, 0 ≤ C_L_of_L L) :
    ∃ (q : ℕ) (P H₀ : ℝ),
      1 ≤ q ∧ 2 ≤ P ∧ 8 ≤ H₀ ∧ Real.exp (2 * P) < H₀ ∧
      let L : ℕ := 2 ^ q
      C_sub / (L : ℝ) ≤ 1 / 4 ∧
      C_mask / (L : ℝ) ≤ c_seed / 4 ∧
      ∀ (H_j : ℝ), H₀ ≤ H_j →
        let M_win : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
        let p_j : ℝ := (Real.log H_j) ^ P
        let t : ℝ := H_j ^ (-(1 / 2 : ℝ)) * p_j
        let T : ℝ := H_j ^ (-(0.49 : ℝ))
        C_D * M_win ^ D / p_j ^ 2 ≤ 1 / 4 ∧
        C_L_of_L L * M_win ^ D * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M_win)) ≤ (c_seed / 4) * t ^ 2 ∧
        ∀ (m : ℕ) [NeZero m] (x₀ : TorusSite m),
          let R_pad := maskReadingRadius M t R_star
          let adj : TorusBond m → TorusBond m → Prop := fun a b => endpointMinDist m a b ≤ 2 * R_pad
          (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
              C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
            Real.exp (C_load * (C.card : ℝ)) *
              Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ))) ≤
          Real.exp (-(p_j ^ (1 / 4 : ℝ))) := by
  -- Step 1: Choose `q ≥ 1` so `L = 2^q` satisfies `C_sub / L ≤ 1/4` and `C_mask / L ≤ c_seed / 4`
  let L_req : ℕ := max 2 (max (Nat.ceil (4 * C_sub) + 1) (Nat.ceil (4 * C_mask / c_seed) + 1))
  let q : ℕ := max 1 L_req
  let L : ℕ := 2 ^ q
  have hq1 : 1 ≤ q := le_max_left _ _
  have hL_ge_req : L_req ≤ L := by
    have hq_ge : L_req ≤ q := le_max_right _ _
    exact hq_ge.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 2 ≤ L := le_trans (le_max_left _ _) hL_ge_req
    exact_mod_cast (by omega : 0 < L)
  have hL_sub : C_sub / (L : ℝ) ≤ 1 / 4 := by
    have h1 : 4 * C_sub ≤ (L : ℝ) := by
      have hc : 4 * C_sub ≤ (Nat.ceil (4 * C_sub) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (4 * C_sub) ≤ L :=
        le_trans (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL_ge_req
      have hcast : (Nat.ceil (4 * C_sub) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_le_iff₀ hL_pos]; linarith
  have hL_mask : C_mask / (L : ℝ) ≤ c_seed / 4 := by
    have h1 : 4 * C_mask / c_seed ≤ (L : ℝ) := by
      have hc : 4 * C_mask / c_seed ≤ (Nat.ceil (4 * C_mask / c_seed) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (4 * C_mask / c_seed) ≤ L :=
        le_trans (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge_req
      have hcast : (Nat.ceil (4 * C_mask / c_seed) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_le_iff₀ hL_pos]
    have h2 := (div_le_iff₀ hcs).mp h1
    linarith
  -- Step 2: Choose `P := max 2 ((D : ℝ) + 1)` so `2 * P ≥ 2 * D + 2`, making `M^D / p_j² ≤ 2^D / (log H_j)² → 0`!
  let P : ℝ := max 2 ((D : ℝ) + 1)
  have hP2 : 2 ≤ P := le_max_left _ _
  have hP_D : (D : ℝ) + 1 ≤ P := le_max_right _ _
  -- Step 3: Get thresholds for reserve (`H_res`), site-hit (`H_hit`), cutoff injectivity (`exp(2 P) + 1`),
  -- and fluctuation guard `4 * C_D * 2^D ≤ (log H_j)^2`!
  obtain ⟨L_res0, _, hres0⟩ :=
    large_gradient_component_reserve_closure hcs le_rfl (hCL_nn L) hcM hP2 D
  obtain ⟨H_res, _, hres⟩ := hres0 (max L L_res0) (le_max_right _ _)
  obtain ⟨H_hit, _, hhit⟩ := printedH0_spin_site_hit_sum_le_exp_neg_quarter M hd0 hd0_lt hR hP2 hCload
  let u_guard : ℝ := max 2 (Real.sqrt (4 * C_D * (2 : ℝ) ^ D) + 1)
  let H₀ : ℝ := max (max (max 8 (Real.exp (2 * P) + 1)) (Real.exp u_guard)) (max H_res H_hit)
  have hH0_8 : 8 ≤ H₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hH0_exp : Real.exp (2 * P) < H₀ :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨q, P, H₀, hq1, hP2, hH0_8, hH0_exp, hL_sub, hL_mask, fun H_j hHj => ?_⟩
  intro M_win p_j t T
  have hHj_res : H_res ≤ H_j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hHj
  have hHj_hit : H_hit ≤ H_j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hHj
  have hHj_guard : Real.exp u_guard ≤ H_j :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hHj
  have hHj_pos : 0 < H_j := lt_of_lt_of_le (by norm_num) (le_trans hH0_8 hHj)
  let u : ℝ := Real.log H_j
  have hu_ge : u_guard ≤ u := by
    have := Real.log_le_log (Real.exp_pos u_guard) hHj_guard
    rwa [Real.log_exp] at this
  have hu_ge2 : 2 ≤ u := le_trans (le_max_left _ _) hu_ge
  have hguard : C_D * M_win ^ D / p_j ^ 2 ≤ 1 / 4 := by
    have hM_le : M_win ≤ 2 * u ^ 2 := by
      dsimp only [M_win]
      have h1 : (Nat.ceil (u ^ 2) : ℝ) ≤ u ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg u)).le
      nlinarith
    have hMD : M_win ^ D ≤ (2 : ℝ) ^ D * u ^ (2 * D) := by
      calc M_win ^ D ≤ (2 * u ^ 2) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le D
        _ = (2 : ℝ) ^ D * (u ^ 2) ^ D := mul_pow _ _ _
        _ = (2 : ℝ) ^ D * u ^ (2 * D) := by rw [← pow_mul]
    have hp2_ge : u ^ (2 * D + 2) ≤ p_j ^ 2 := by
      dsimp only [p_j]
      rw [← Real.rpow_natCast (u ^ P) 2, ← Real.rpow_mul (by linarith)]
      calc u ^ (2 * D + 2) = u ^ ((2 * D + 2 : ℕ) : ℝ) := (Real.rpow_natCast u _).symm
        _ ≤ u ^ (P * (2 : ℕ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            push_cast; linarith
    have hp2_pos : 0 < p_j ^ 2 := lt_of_lt_of_le (pow_pos (by linarith) _) hp2_ge
    have hu2_ge : 4 * C_D * (2 : ℝ) ^ D ≤ u ^ 2 := by
      have h1 : Real.sqrt (4 * C_D * (2 : ℝ) ^ D) ≤ u :=
        le_trans (by linarith [le_max_right (2 : ℝ) (Real.sqrt (4 * C_D * (2 : ℝ) ^ D) + 1)]) hu_ge
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    rw [div_le_iff₀ hp2_pos]
    calc C_D * M_win ^ D ≤ C_D * ((2 : ℝ) ^ D * u ^ (2 * D)) := mul_le_mul_of_nonneg_left hMD hCD
      _ = (1 / 4 : ℝ) * ((4 * C_D * (2 : ℝ) ^ D) * u ^ (2 * D)) := by ring
      _ ≤ (1 / 4 : ℝ) * (u ^ 2 * u ^ (2 * D)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2_ge (by positivity)) (by norm_num)
      _ = (1 / 4 : ℝ) * u ^ (2 * D + 2) := by rw [pow_add, mul_comm (u ^ 2)]
      _ ≤ (1 / 4 : ℝ) * p_j ^ 2 := mul_le_mul_of_nonneg_left hp2_ge (by norm_num)
  exact ⟨hguard, (hres H_j hHj_res).2.1, fun m _ x₀ => hhit m H_j hHj_hit x₀⟩

end PCMMassGap
