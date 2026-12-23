-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proofs for Section 1 & Abstract: Ricci Relation and `SU(N)` Adjoint Casimir
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix

/-- Proof of `PCMMassGap.ricci_one_loop_relation`. -/
public theorem ricci_one_loop_relation_proof (M : PCMGroupRep) :
    2 * Real.pi / M.ricciCoeff = M.oneLoopCoeff ∧
    M.oneLoopCoeff = 8 * Real.pi / M.cG ∧
    0 < M.ricciCoeff ∧
    0 < M.oneLoopCoeff := by
  have hcG : 0 < M.cG := M.cG_pos
  have hcGne : M.cG ≠ 0 := ne_of_gt hcG
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, rfl, ?_, ?_⟩
  · unfold PCMGroupRep.ricciCoeff PCMGroupRep.oneLoopCoeff
    field_simp [hcGne]
    ring
  · unfold PCMGroupRep.ricciCoeff
    linarith
  · unfold PCMGroupRep.oneLoopCoeff
    exact div_pos (by linarith) hcG

private lemma single_mul_apply_diag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (A * Matrix.single i j (1 : ℂ)) i j = A i i := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.single]
  · intro k _ hki
    simp [Matrix.single, Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma mul_single_apply_diag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (Matrix.single i j (1 : ℂ) * A) i j = A j j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.single]
  · intro k _ hkj
    simp [Matrix.single, Ne.symm hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma mul_single_mul_apply_diag {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (A * Matrix.single i j (1 : ℂ) * B) i j = A i i * B j j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · rw [single_mul_apply_diag]
  · intro k _ hkj
    have hzero : (A * Matrix.single i j (1 : ℂ)) i k = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      simp [Matrix.single, Ne.symm hkj]
    rw [hzero, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Proof of `PCMMassGap.suN_adjoint_casimir`. -/
public theorem suN_adjoint_casimir_proof (N : ℕ) (hN : 2 ≤ N) :
    (∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      adOperatorTrace X Y = 2 * (N : ℂ) * (X * Y).trace - 2 * X.trace * Y.trace) ∧
    (∀ X Y : Matrix (Fin N) (Fin N) ℂ, IsInSuN X → IsInSuN Y →
      -adOperatorTrace X Y = 2 * (N : ℂ) * (-(X * Y).trace)) ∧
    (suNGroupRep N hN).cG = 2 * (N : ℝ) ∧
    (suNGroupRep N hN).ricciCoeff = (N : ℝ) / 2 ∧
    (suNGroupRep N hN).oneLoopCoeff = 4 * Real.pi / (N : ℝ) := by
  have htrace : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      adOperatorTrace X Y = 2 * (N : ℂ) * (X * Y).trace - 2 * X.trace * Y.trace := by
    intro X Y
    unfold adOperatorTrace matAd
    have hterm : ∀ i j : Fin N,
        (X * (Y * Matrix.single i j (1 : ℂ) - Matrix.single i j (1 : ℂ) * Y) -
          (Y * Matrix.single i j (1 : ℂ) - Matrix.single i j (1 : ℂ) * Y) * X) i j =
          (X * Y) i i - X i i * Y j j - Y i i * X j j + (Y * X) j j := by
      intro i j
      have hexp :
          X * (Y * Matrix.single i j (1 : ℂ) - Matrix.single i j (1 : ℂ) * Y) -
            (Y * Matrix.single i j (1 : ℂ) - Matrix.single i j (1 : ℂ) * Y) * X =
          (X * Y) * Matrix.single i j (1 : ℂ) - X * Matrix.single i j (1 : ℂ) * Y -
            Y * Matrix.single i j (1 : ℂ) * X + Matrix.single i j (1 : ℂ) * (Y * X) := by
        noncomm_ring
      rw [hexp]
      simp only [Matrix.add_apply, Matrix.sub_apply,
        single_mul_apply_diag, mul_single_apply_diag, mul_single_mul_apply_diag]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (∑ x : Fin N, (N : ℂ) * (X * Y) x x) = (N : ℂ) * (X * Y).trace := by
      rw [← Finset.mul_sum]
      rfl
    have h2 : (∑ x : Fin N, ∑ y : Fin N, X x x * Y y y) = X.trace * Y.trace := by
      rw [Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
      rfl
    have h3 : (∑ x : Fin N, ∑ y : Fin N, Y x x * X y y) = Y.trace * X.trace := by
      rw [Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
      rfl
    have h4 : (∑ y : Fin N, (Y * X) y y) = (Y * X).trace := rfl
    rw [h1, h2, h3, h4, Matrix.trace_mul_comm Y X]
    ring
  refine ⟨htrace, ?_, rfl, ?_, ?_⟩
  · intro X Y hX hY
    rw [htrace X Y, hX.2, hY.2]
    ring
  · unfold PCMGroupRep.ricciCoeff suNGroupRep
    ring
  · unfold PCMGroupRep.oneLoopCoeff suNGroupRep
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos 1) hN)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp [hNne]
    ring

end PCMMassGap.Proofs
