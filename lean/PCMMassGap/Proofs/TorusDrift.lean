-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs for Section 4: Pinned Torus Coefficient and Bulk Drift
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix

/-! ### Exact finite torus Green-function determinant identity -/

private lemma torus_step_diff {n : ℕ} [NeZero n] (T : TorusGreenData n) :
    T.G 0 - T.G (stepX n) = torusRN n / 2 ∧ T.G 0 - T.G (stepY n) = torusRN n / 2 := by
  have hp := T.poisson 0
  unfold discreteLaplacian at hp
  simp only [zero_add, zero_sub, ↓reduceIte] at hp
  have hx := T.even (stepX n)
  have hy := T.even (stepY n)
  have hxy := T.axis_symm
  unfold torusRN
  constructor <;> linarith

private lemma torus_det_edge {n : ℕ} [NeZero n] (T : TorusGreenData n)
    (s : TorusSite n) (hs : T.G 0 - T.G s = torusRN n / 2) (x : TorusSite n) :
    T.cov x x * T.cov (x + s) (x + s) - T.cov x (x + s) ^ 2 =
      torusRN n * T.cov x x - (torusRN n / 2 + T.G (x + s) - T.G x) ^ 2 := by
  unfold TorusGreenData.cov
  have h1 : x - (x + s) = -s := by abel
  have h2 : T.G (x - (x + s)) = T.G s := by rw [h1, T.even s]
  have h3 : T.G s = T.G 0 - torusRN n / 2 := by linarith
  simp only [sub_self, h2, h3]
  ring

private lemma torus_sum_shift {n : ℕ} [NeZero n] (f : TorusSite n → ℝ) (s : TorusSite n) :
    ∑ x : TorusSite n, f (x + s) = ∑ x : TorusSite n, f x :=
  Equiv.sum_comp (Equiv.addRight s) f

private lemma torus_dirichlet_edge {n : ℕ} [NeZero n] (f : TorusSite n → ℝ) (s : TorusSite n) :
    ∑ x : TorusSite n, (f (x + s) - f x) ^ 2 =
      ∑ x : TorusSite n, f x * (2 * f x - f (x + s) - f (x - s)) := by
  have hsq : ∑ x : TorusSite n, (f (x + s) - f x) ^ 2 =
      (∑ x : TorusSite n, f (x + s) ^ 2) - 2 * (∑ x : TorusSite n, f (x + s) * f x) +
      ∑ x : TorusSite n, f x ^ 2 := by
    have hpt : ∀ x : TorusSite n, (f (x + s) - f x) ^ 2 =
        f (x + s) ^ 2 - 2 * (f (x + s) * f x) + f x ^ 2 := fun x => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hshift1 : ∑ x : TorusSite n, f (x + s) ^ 2 = ∑ x : TorusSite n, f x ^ 2 :=
    torus_sum_shift (fun x => f x ^ 2) s
  have hshift2 : ∑ x : TorusSite n, f (x + s) * f x = ∑ x : TorusSite n, f x * f (x - s) := by
    have h := torus_sum_shift (fun y => f y * f (y - s)) s
    simpa [add_sub_cancel_right] using h
  have hshift3 : ∑ x : TorusSite n, f (x + s) * f x = ∑ x : TorusSite n, f x * f (x + s) := by
    congr 1; ext x; ring
  have hrhs : ∑ x : TorusSite n, f x * (2 * f x - f (x + s) - f (x - s)) =
      2 * (∑ x : TorusSite n, f x ^ 2) - (∑ x : TorusSite n, f x * f (x + s)) -
      ∑ x : TorusSite n, f x * f (x - s) := by
    have hpt : ∀ x : TorusSite n,
        f x * (2 * f x - f (x + s) - f (x - s)) =
        2 * f x ^ 2 - f x * f (x + s) - f x * f (x - s) := fun x => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsq, hshift1, hrhs]
  linarith [hshift2, hshift3]

/-- Proof of `PCMMassGap.torus_green_determinant_identity`. -/
public theorem torus_green_determinant_identity_proof (n : ℕ) [NeZero n] (T : TorusGreenData n) :
    T.bracketHaarSum = -3 * T.G 0 - (n : ℝ) ^ 2 * (torusRN n) ^ 2 / 2 := by
  have ⟨hx, hy⟩ := torus_step_diff T
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 2 := by
    simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
  have hsum_cov : ∑ x : TorusSite n, T.cov x x = 2 * (n : ℝ) ^ 2 * T.G 0 := by
    have hpt : ∀ x : TorusSite n, T.cov x x = 2 * T.G 0 - 2 * T.G x := by
      intro x; unfold TorusGreenData.cov; simp; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, T.mean_zero, hcard]
    ring
  have hcross : ∀ s : TorusSite n,
      ∑ x : TorusSite n, (torusRN n / 2 + T.G (x + s) - T.G x) ^ 2 =
        (n : ℝ) ^ 2 * (torusRN n) ^ 2 / 4 + ∑ x : TorusSite n, (T.G (x + s) - T.G x) ^ 2 := by
    intro s
    have hpt : ∀ x : TorusSite n,
        (torusRN n / 2 + T.G (x + s) - T.G x) ^ 2 =
        (torusRN n) ^ 2 / 4 + torusRN n * (T.G (x + s) - T.G x) + (T.G (x + s) - T.G x) ^ 2 :=
      fun x => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, torus_sum_shift T.G s, sub_self, mul_zero,
      add_zero, hcard]
    ring
  have hdir : ∑ x : TorusSite n, (T.G (x + stepX n) - T.G x) ^ 2 +
      ∑ x : TorusSite n, (T.G (x + stepY n) - T.G x) ^ 2 = T.G 0 := by
    rw [torus_dirichlet_edge T.G (stepX n), torus_dirichlet_edge T.G (stepY n),
      ← Finset.sum_add_distrib]
    have hpt : ∀ x : TorusSite n,
        T.G x * (2 * T.G x - T.G (x + stepX n) - T.G (x - stepX n)) +
        T.G x * (2 * T.G x - T.G (x + stepY n) - T.G (x - stepY n)) =
        T.G x * discreteLaplacian T.G x := fun x => by unfold discreteLaplacian; ring
    simp_rw [hpt, T.poisson, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, T.mean_zero,
      zero_mul, sub_zero]
    rw [Finset.sum_eq_single (0 : TorusSite n)]
    · simp
    · intro x _ hx0; simp [hx0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  unfold TorusGreenData.bracketHaarSum
  simp_rw [torus_det_edge T (stepX n) hx, torus_det_edge T (stepY n) hy]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcross (stepX n), hcross (stepY n), hsum_cov]
  have h2r : 2 * (n : ℝ) ^ 2 * torusRN n = (n : ℝ) ^ 2 - 1 := by
    unfold torusRN
    field_simp [hn_ne]
  have hcomb :
      torusRN n * (2 * (n : ℝ) ^ 2 * T.G 0) + torusRN n * (2 * (n : ℝ) ^ 2 * T.G 0) -
        2 * (n : ℝ) ^ 2 * T.G 0 = -2 * T.G 0 := by
    have : torusRN n * (2 * (n : ℝ) ^ 2 * T.G 0) + torusRN n * (2 * (n : ℝ) ^ 2 * T.G 0) -
        2 * (n : ℝ) ^ 2 * T.G 0 =
        (2 * (2 * (n : ℝ) ^ 2 * torusRN n) - 2 * (n : ℝ) ^ 2) * T.G 0 := by ring
    rw [this, h2r]
    ring
  linarith

/-! ### Exact degree-4 skew-Hermitian chord identity -/

private lemma skew_pow_conjTranspose {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) :
    (X ^ 2)ᴴ = X ^ 2 ∧ (X ^ 3)ᴴ = -(X ^ 3) := by
  constructor
  · rw [sq, Matrix.conjTranspose_mul, hX]; simp
  · rw [pow_succ, Matrix.conjTranspose_mul, hX, sq, Matrix.conjTranspose_mul, hX]
    simp [Matrix.mul_assoc]

private lemma skew_ad_conjTranspose {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) : (matAd X Y)ᴴ = -matAd X Y := by
  unfold matAd
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, hY]
  simp

/-- Proof of `PCMMassGap.bch_fourth_order_chord_identity`. -/
public theorem bch_fourth_order_chord_identity_proof {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    chordFourthCoeff X Y =
      -(1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re) := by
  have ⟨hX2, hX3⟩ := skew_pow_conjTranspose X hX
  have ⟨hY2, hY3⟩ := skew_pow_conjTranspose Y hY
  have hXY := skew_ad_conjTranspose X Y hX hY
  have hA : (X ^ 2 - Y ^ 2)ᴴ * (X ^ 2 - Y ^ 2) =
      X ^ 4 - X ^ 2 * Y ^ 2 - Y ^ 2 * X ^ 2 + Y ^ 4 := by
    rw [Matrix.conjTranspose_sub, hX2, hY2]
    noncomm_ring
  have hB : (X - Y)ᴴ * (X ^ 3 - Y ^ 3) =
      -(X ^ 4) + X * Y ^ 3 + Y * X ^ 3 - Y ^ 4 := by
    rw [Matrix.conjTranspose_sub, hX, hY]
    noncomm_ring
  have hC : (X ^ 3 - Y ^ 3)ᴴ * (X - Y) =
      -(X ^ 4) + X ^ 3 * Y + Y ^ 3 * X - Y ^ 4 := by
    rw [Matrix.conjTranspose_sub, hX3, hY3]
    noncomm_ring
  have hD : (matAd X Y)ᴴ * matAd X Y =
      -(X * Y * X * Y) + X * Y ^ 2 * X + Y * X ^ 2 * Y - Y * X * Y * X := by
    rw [hXY]; unfold matAd; noncomm_ring
  have hE : (Y - X) ^ 4 =
      Y ^ 4 - Y ^ 3 * X - Y ^ 2 * X * Y + Y ^ 2 * X ^ 2 -
      Y * X * Y ^ 2 + Y * X * Y * X + Y * X ^ 2 * Y - Y * X ^ 3 -
      X * Y ^ 3 + X * Y ^ 2 * X + X * Y * X * Y - X * Y * X ^ 2 +
      X ^ 2 * Y ^ 2 - X ^ 2 * Y * X - X ^ 3 * Y + X ^ 4 := by
    noncomm_ring
  -- Trace cyclic equalities
  have ht1 : (Y ^ 2 * X ^ 2).trace = (X ^ 2 * Y ^ 2).trace := Matrix.trace_mul_comm _ _
  have ht2 : (X * Y ^ 2 * X).trace = (X ^ 2 * Y ^ 2).trace := by
    calc (X * Y ^ 2 * X).trace = (X * (X * Y ^ 2)).trace := Matrix.trace_mul_comm _ _
      _ = (X ^ 2 * Y ^ 2).trace := by simp [sq, Matrix.mul_assoc]
  have ht3 : (Y * X ^ 2 * Y).trace = (X ^ 2 * Y ^ 2).trace := by
    calc (Y * X ^ 2 * Y).trace = (Y * (Y * X ^ 2)).trace := Matrix.trace_mul_comm _ _
      _ = (Y ^ 2 * X ^ 2).trace := by simp [sq, Matrix.mul_assoc]
      _ = (X ^ 2 * Y ^ 2).trace := ht1
  have ht4 : (Y * X * Y * X).trace = (X * Y * X * Y).trace := by
    rw [Matrix.mul_assoc Y X Y, Matrix.mul_assoc X Y X]
    calc (Y * (X * Y) * X).trace = (X * (Y * (X * Y))).trace := Matrix.trace_mul_comm _ _
      _ = (X * (Y * X) * Y).trace := by simp [Matrix.mul_assoc]
  have ht5 : (Y ^ 3 * X).trace = (X * Y ^ 3).trace := Matrix.trace_mul_comm _ _
  have ht6 : (Y * X ^ 3).trace = (X ^ 3 * Y).trace := Matrix.trace_mul_comm _ _
  have ht7 : (Y ^ 2 * X * Y).trace = (X * Y ^ 3).trace := by
    calc (Y ^ 2 * X * Y).trace = (Y * (Y ^ 2 * X)).trace := Matrix.trace_mul_comm _ _
      _ = (Y ^ 3 * X).trace := by simp [pow_succ, Matrix.mul_assoc]
      _ = (X * Y ^ 3).trace := ht5
  have ht8 : (Y * X * Y ^ 2).trace = (X * Y ^ 3).trace := by
    calc (Y * X * Y ^ 2).trace = (Y ^ 2 * (Y * X)).trace := Matrix.trace_mul_comm _ _
      _ = (Y ^ 3 * X).trace := by simp [pow_succ, Matrix.mul_assoc]
      _ = (X * Y ^ 3).trace := ht5
  have ht9 : (X * Y * X ^ 2).trace = (X ^ 3 * Y).trace := by
    calc (X * Y * X ^ 2).trace = (X ^ 2 * (X * Y)).trace := Matrix.trace_mul_comm _ _
      _ = (X ^ 3 * Y).trace := by simp [pow_succ, Matrix.mul_assoc]
  have ht10 : (X ^ 2 * Y * X).trace = (X ^ 3 * Y).trace := by
    calc (X ^ 2 * Y * X).trace = (X * (X ^ 2 * Y)).trace := Matrix.trace_mul_comm _ _
      _ = (X ^ 3 * Y).trace := by simp [pow_succ, Matrix.mul_assoc]
  unfold chordFourthCoeff frobNormSq frobInner
  rw [hA, hB, hC, hD, hE]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg,
    Complex.add_re, Complex.sub_re, Complex.neg_re,
    ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10]
  ring

/-! ### Lemma 4.1: Pinned torus coefficient `A(n)` -/

/-- On every bond `(x, x + s)` (`s ∈ {stepX n, stepY n}`) of `(ℤ / nℤ)²`, the difference-field
variance `C_{xx} + C_{yy} - 2 C_{xy}` equals `torusRN n = (1 - n⁻²) / 2` (`§4`, Lemma 4.1). -/
private lemma cov_diff_eq_torusRN (n : ℕ) [NeZero n] (T : TorusGreenData n)
    (x : TorusSite n) (s : TorusSite n) (hs : s = stepX n ∨ s = stepY n) :
    T.cov x x + T.cov (x + s) (x + s) - 2 * T.cov x (x + s) = torusRN n := by
  have hpois := T.poisson 0
  unfold discreteLaplacian at hpois
  simp only [↓reduceIte, zero_add, zero_sub] at hpois
  have heX : T.G (-stepX n) = T.G (stepX n) := T.even (stepX n)
  have heY : T.G (-stepY n) = T.G (stepY n) := T.even (stepY n)
  have hsym := T.axis_symm
  have hGs : T.G s = T.G (stepX n) := by
    rcases hs with rfl | rfl
    · rfl
    · exact hsym.symm
  have hGneg : T.G (-s) = T.G s := T.even s
  have hcov_simp : T.cov x x + T.cov (x + s) (x + s) - 2 * T.cov x (x + s) =
      2 * (T.G 0 - T.G s) := by
    unfold TorusGreenData.cov
    have h1 : x - x = 0 := sub_self x
    have h2 : (x + s) - (x + s) = 0 := sub_self (x + s)
    have h3 : x - (x + s) = -s := by abel
    rw [h1, h2, h3, hGneg]
    ring
  rw [hcov_simp, hGs]
  unfold torusRN
  linarith

/-- Proof of `PCMMassGap.lemma_4_1_pinned_torus`, deriving the difference-field scaling `r_n²`,
the double-basis Casimir sum `∑_{a,b} |[a,b]|² = d c_G`, and the torus determinant identity
from the general Laplace + Isserlis Wick inputs. -/
public theorem lemma_4_1_pinned_torus_proof (M : PCMGroupRep) (PT : PinnedTorusSystem M)
    (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    PT.A_val n =
      cRhoConst M PT.quarticTraceExpect * (n : ℝ) ^ 2 * (torusRN n) ^ 2 -
        ((M.dim : ℝ) * M.cG / 8) * (PT.T_green n hn).G 0 := by
  set T := PT.T_green n hn
  have hdet := torus_green_determinant_identity_proof n T
  have hlap := PT.laplace_perturbation n hn
  have hcas : ∑ a : Fin M.dim, ∑ b : Fin M.dim, PT.commSqNorm a b = (M.dim : ℝ) * M.cG := by
    rw [Finset.sum_comm]
    simp_rw [PT.commSqNorm_row_sum]
    simp
  have hquartic_sum :
      ∑ x : TorusSite n,
        (PT.E_quartic n hn x (x + stepX n) + PT.E_quartic n hn x (x + stepY n)) =
      2 * (n : ℝ) ^ 2 * (torusRN n) ^ 2 * PT.quarticTraceExpect := by
    have hterm : ∀ x : TorusSite n,
        PT.E_quartic n hn x (x + stepX n) + PT.E_quartic n hn x (x + stepY n) =
        2 * (torusRN n) ^ 2 * PT.quarticTraceExpect := by
      intro x
      rw [PT.wick_quartic n hn x (x + stepX n), PT.wick_quartic n hn x (x + stepY n),
        cov_diff_eq_torusRN n T x (stepX n) (Or.inl rfl),
        cov_diff_eq_torusRN n T x (stepY n) (Or.inr rfl)]
      ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 2 := by
      simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
    rw [hcard]; ring
  have hcomm_diag :
      (1 / 24 : ℝ) * (∑ x : TorusSite n,
          (PT.E_comm n hn x (x + stepX n) + PT.E_comm n hn x (x + stepY n))) -
        (M.cG / 24) * (∑ x : TorusSite n, PT.E_diag n hn x) =
      ((M.dim : ℝ) * M.cG / 24) * T.bracketHaarSum := by
    have h1 : ∀ x : TorusSite n,
        PT.E_comm n hn x (x + stepX n) + PT.E_comm n hn x (x + stepY n) =
        ((M.dim : ℝ) * M.cG) *
          ((T.cov x x * T.cov (x + stepX n) (x + stepX n) - T.cov x (x + stepX n) ^ 2) +
           (T.cov x x * T.cov (x + stepY n) (x + stepY n) - T.cov x (x + stepY n) ^ 2)) := by
      intro x
      rw [PT.wick_comm n hn x (x + stepX n), PT.wick_comm n hn x (x + stepY n), hcas]
      ring
    have h2 : ∀ x : TorusSite n, PT.E_diag n hn x = (M.dim : ℝ) * T.cov x x :=
      fun x => PT.wick_diag n hn x
    simp_rw [h1, h2, ← Finset.mul_sum]
    unfold TorusGreenData.bracketHaarSum
    ring
  rw [hlap, hquartic_sum]
  have hcomb :
      (1 / 24 : ℝ) * (2 * (n : ℝ) ^ 2 * torusRN n ^ 2 * PT.quarticTraceExpect) +
        (1 / 24 : ℝ) * (∑ x : TorusSite n,
            (PT.E_comm n hn x (x + stepX n) + PT.E_comm n hn x (x + stepY n))) -
        (M.cG / 24) * (∑ x : TorusSite n, PT.E_diag n hn x) =
      ((n : ℝ) ^ 2 * torusRN n ^ 2 / 12) * PT.quarticTraceExpect +
        ((M.dim : ℝ) * M.cG / 24) * T.bracketHaarSum := by
    linarith [hcomm_diag]
  rw [hcomb, hdet]
  unfold cRhoConst
  ring

/-! ### Doubling cancellation, winding-series convergence, and Proposition 4.2 -/

private lemma nat_sq_le_two_pow : ∀ j : ℕ, 4 ≤ j → (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k : ℝ) + 1) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
    calc ((k + 1 : ℕ) : ℝ) ^ 2 = ((k : ℝ) + 1) ^ 2 := by push_cast; ring
      _ ≤ 2 * (k : ℝ) ^ 2 := hstep
      _ ≤ 2 * (2 : ℝ) ^ k := by linarith
      _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Proof of `PCMMassGap.doubling_cancellation_and_winding_sum`. -/
public theorem doubling_cancellation_and_winding_sum_proof :
    (∀ n : ℕ, 1 ≤ n →
      4 * (n : ℝ) ^ 2 * (torusRN n) ^ 2 - (2 * (n : ℝ)) ^ 2 * (torusRN (2 * n)) ^ 2 =
        -(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)) ∧
    (∀ (m L : ℕ) (c Cw : ℝ), 1 ≤ m → 2 ≤ L → 0 < c → 1 ≤ Cw →
      Summable (fun j : ℕ =>
        (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
          Real.exp (-c * (m : ℝ) * (L : ℝ) ^ j))) := by
  constructor
  · intro n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    unfold torusRN
    push_cast
    field_simp [hn_ne]
    ring
  · intro m L c Cw hm hL hc hCw
    set f : ℕ → ℝ := fun j =>
      (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
        Real.exp (-c * (m : ℝ) * (L : ℝ) ^ j)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos 0) hm)
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
    have hCw_pos : (0 : ℝ) < Cw := by linarith
    have hbase_pos : 0 < (L : ℝ) ^ 2 * Cw := by positivity
    set K : ℝ := 2 + Real.log ((L : ℝ) ^ 2 * Cw) + Real.log 2
    have hK_pos : 0 < K := by
      have h1 : 1 ≤ (L : ℝ) ^ 2 * Cw := by nlinarith
      have h2 : 0 ≤ Real.log ((L : ℝ) ^ 2 * Cw) := Real.log_nonneg h1
      have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    set j₀ : ℕ := max 4 (Nat.ceil (K / (c * (m : ℝ))))
    rw [← summable_nat_add_iff j₀]
    have hgeom : Summable (fun k : ℕ => ((m : ℝ) ^ 2 * Cw) * (1 / 2 : ℝ) ^ (k + j₀)) := by
      have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 : Summable (fun k : ℕ => ((m : ℝ) ^ 2 * Cw * (1 / 2 : ℝ) ^ j₀) * (1 / 2 : ℝ) ^ k) :=
        h1.mul_left _
      refine h2.congr (fun k => ?_)
      rw [pow_add]; ring
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeom
    · positivity
    · set j := k + j₀
      have hj4 : 4 ≤ j := le_trans (le_max_left _ _) (Nat.le_add_left j₀ k)
      have hj_ceil : K / (c * (m : ℝ)) ≤ (j : ℝ) := by
        have h1 : Nat.ceil (K / (c * (m : ℝ))) ≤ j :=
          le_trans (le_max_right _ _) (Nat.le_add_left j₀ k)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have hcm_pos : 0 < c * (m : ℝ) := mul_pos hc hm_pos
      have hK_le : K * (j : ℝ) ≤ c * (m : ℝ) * (L : ℝ) ^ j := by
        have h1 : K ≤ c * (m : ℝ) * (j : ℝ) := by
          have := (div_le_iff₀ hcm_pos).mp hj_ceil
          linarith
        have h2 : (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := nat_sq_le_two_pow j hj4
        have h3 : (2 : ℝ) ^ j ≤ (L : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) hL2 j
        have h4 : K * (j : ℝ) ≤ c * (m : ℝ) * (j : ℝ) ^ 2 := by
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          nlinarith
        have h5 : c * (m : ℝ) * (j : ℝ) ^ 2 ≤ c * (m : ℝ) * (L : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (le_trans h2 h3) (le_of_lt hcm_pos)
        linarith
      have h1j : 1 + (j : ℝ) ≤ Real.exp (j : ℝ) := by
        linarith [Real.add_one_le_exp (j : ℝ)]
      have h1j_sq : (1 + (j : ℝ)) ^ 2 ≤ Real.exp (2 * (j : ℝ)) := by
        have h0 : 0 ≤ 1 + (j : ℝ) := by positivity
        calc (1 + (j : ℝ)) ^ 2 ≤ (Real.exp (j : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1j 2
          _ = Real.exp (2 * (j : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hbase_eq : ((L : ℝ) ^ j) ^ 2 * Cw ^ j = Real.exp ((j : ℝ) * Real.log ((L : ℝ) ^ 2 * Cw)) := by
        calc ((L : ℝ) ^ j) ^ 2 * Cw ^ j = ((L : ℝ) ^ 2 * Cw) ^ j := by ring
          _ = (Real.exp (Real.log ((L : ℝ) ^ 2 * Cw))) ^ j := by rw [Real.exp_log hbase_pos]
          _ = Real.exp ((j : ℝ) * Real.log ((L : ℝ) ^ 2 * Cw)) := by rw [← Real.exp_nat_mul]
      have hhalf : (1 / 2 : ℝ) ^ j = Real.exp (-(j : ℝ) * Real.log 2) := by
        have h1 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
        rw [h1, ← Real.exp_nat_mul]
        ring_nf
      have hexp_le :
          Real.exp (2 * (j : ℝ)) * Real.exp ((j : ℝ) * Real.log ((L : ℝ) ^ 2 * Cw)) *
            Real.exp (-c * (m : ℝ) * (L : ℝ) ^ j) ≤ Real.exp (-(j : ℝ) * Real.log 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [K] at hK_le
        linarith
      have hf_eq : f j = ((m : ℝ) ^ 2 * Cw) *
          ((1 + (j : ℝ)) ^ 2 * (((L : ℝ) ^ j) ^ 2 * Cw ^ j) *
            Real.exp (-c * (m : ℝ) * (L : ℝ) ^ j)) := by
        dsimp only [f]
        rw [pow_succ Cw j]
        ring
      rw [hf_eq, hhalf]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hbase_eq]
      have hstep :
          (1 + (j : ℝ)) ^ 2 * Real.exp ((j : ℝ) * Real.log ((L : ℝ) ^ 2 * Cw)) *
            Real.exp (-c * (m : ℝ) * (L : ℝ) ^ j) ≤
          Real.exp (2 * (j : ℝ)) * Real.exp ((j : ℝ) * Real.log ((L : ℝ) ^ 2 * Cw)) *
            Real.exp (-c * (m : ℝ) * (L : ℝ) ^ j) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
        exact mul_le_mul_of_nonneg_right h1j_sq (le_of_lt (Real.exp_pos _))
      exact le_trans hstep hexp_le

/-- Proof of `PCMMassGap.prop_4_2_drift`. Uses `lemma_4_1_pinned_torus_proof` directly on the
same pinned torus system `PT` at `n = m L^s` and `2 n`. -/
public theorem prop_4_2_drift_proof (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (DR : DriftExternalInputs M B PT) :
    ∃ C₀ ≥ 0, ∀ s : ℕ,
      |(∑ h ∈ Finset.range s, B.alpha h) + blockGamma M B.L * (s : ℝ)| ≤ C₀ := by
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have h3d_pos : 0 < 3 * (M.dim : ℝ) / 2 := by positivity
  have hm1 : 1 ≤ DR.m := le_trans (by norm_num) DR.hm
  have hL_pos : (0 : ℝ) < (B.L : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos 1) B.hL)
  have hm_pos : (0 : ℝ) < (DR.m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos 0) hm1)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set Crho : ℝ := cRhoConst M PT.quarticTraceExpect
  set Wsum1 : ℝ := ∑' j : ℕ,
    ((1 + (j : ℝ)) ^ 2 * ((DR.m : ℝ) * (B.L : ℝ) ^ j) ^ 2 * DR.Cw ^ (j + 1) *
      Real.exp (-DR.c_wind * (DR.m : ℝ) * (B.L : ℝ) ^ j))
  set Wsum2 : ℝ := ∑' j : ℕ,
    ((1 + (j : ℝ)) ^ 2 * (((2 * DR.m : ℕ) : ℝ) * (B.L : ℝ) ^ j) ^ 2 * DR.Cw ^ (j + 1) *
      Real.exp (-DR.c_wind * ((2 * DR.m : ℕ) : ℝ) * (B.L : ℝ) ^ j))
  have hWsum1_nonneg : 0 ≤ Wsum1 :=
    tsum_nonneg (fun j => by
      have hCw0 : 0 ≤ DR.Cw := by linarith [DR.hCw]
      positivity)
  have hWsum2_nonneg : 0 ≤ Wsum2 :=
    tsum_nonneg (fun j => by
      have hCw0 : 0 ≤ DR.Cw := by linarith [DR.hCw]
      positivity)
  set Cnum : ℝ :=
    4 * DR.Clast DR.m + DR.Clast (2 * DR.m) + 4 * Wsum1 + Wsum2 + |Crho| * 3 +
    ((M.dim : ℝ) * M.cG / 8) * (5 * DR.CG + (3 * |Real.log (DR.m : ℝ)| + Real.log 2) / (2 * Real.pi))
  have hCnum_nonneg : 0 ≤ Cnum := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hcG : 0 ≤ M.cG := le_of_lt M.cG_pos
    have hCG := DR.hCG
    have hCl1 := DR.hClast DR.m
    have hCl2 := DR.hClast (2 * DR.m)
    positivity
  refine ⟨Cnum / (3 * (M.dim : ℝ) / 2), div_nonneg hCnum_nonneg (le_of_lt h3d_pos), ?_⟩
  intro s
  set n : ℕ := DR.m * B.L ^ s
  set Bs : ℝ := ∑ h ∈ Finset.range s, B.alpha h
  have hn4 : 4 ≤ n := by
    have hLs : 1 ≤ B.L ^ s := Nat.one_le_pow s B.L (lt_of_lt_of_le (Nat.succ_pos 1) B.hL)
    calc 4 ≤ DR.m := DR.hm
      _ = DR.m * 1 := (mul_one _).symm
      _ ≤ DR.m * B.L ^ s := Nat.mul_le_mul_left DR.m hLs
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn4
  have h2n4 : 4 ≤ 2 * n := by omega
  have _ : NeZero n := ⟨by omega⟩
  have _ : NeZero (2 * n) := ⟨by omega⟩
  have hAn := lemma_4_1_pinned_torus_proof M PT n hn4
  have hA2n := lemma_4_1_pinned_torus_proof M PT (2 * n) h2n4
  have hmatch1 := DR.layer_matching DR.m (Or.inl rfl) s
  have hmatch2 := DR.layer_matching (2 * DR.m) (Or.inr rfl) s
  dsimp only at hmatch1 hmatch2
  have h2m_mul : (2 * DR.m) * B.L ^ s = 2 * n := by dsimp only [n]; ring
  rw [h2m_mul] at hmatch2
  have hmatch : |4 * PT.A_val n - PT.A_val (2 * n) - (3 * (M.dim : ℝ) / 2) * Bs| ≤
      4 * DR.Clast DR.m + DR.Clast (2 * DR.m) + 4 * Wsum1 + Wsum2 := by
    have hcancel :
        4 * PT.A_val n - PT.A_val (2 * n) - (3 * (M.dim : ℝ) / 2) * Bs =
        4 * (PT.A_val n - (DR.v_layer s * (DR.m : ℝ) ^ 2 -
              ((M.dim : ℝ) * ((DR.m : ℝ) ^ 2 - 1) / 2) * Bs)) -
        (PT.A_val (2 * n) - (DR.v_layer s * ((2 * DR.m : ℕ) : ℝ) ^ 2 -
              ((M.dim : ℝ) * (((2 * DR.m : ℕ) : ℝ) ^ 2 - 1) / 2) * Bs)) := by
      push_cast
      ring
    rw [hcancel]
    calc |4 * (PT.A_val n - (DR.v_layer s * (DR.m : ℝ) ^ 2 -
              ((M.dim : ℝ) * ((DR.m : ℝ) ^ 2 - 1) / 2) * Bs)) -
          (PT.A_val (2 * n) - (DR.v_layer s * ((2 * DR.m : ℕ) : ℝ) ^ 2 -
              ((M.dim : ℝ) * (((2 * DR.m : ℕ) : ℝ) ^ 2 - 1) / 2) * Bs))|
        ≤ |4 * (PT.A_val n - (DR.v_layer s * (DR.m : ℝ) ^ 2 -
              ((M.dim : ℝ) * ((DR.m : ℝ) ^ 2 - 1) / 2) * Bs))| +
          |PT.A_val (2 * n) - (DR.v_layer s * ((2 * DR.m : ℕ) : ℝ) ^ 2 -
              ((M.dim : ℝ) * (((2 * DR.m : ℕ) : ℝ) ^ 2 - 1) / 2) * Bs)| := abs_sub _ _
      _ = 4 * |PT.A_val n - (DR.v_layer s * (DR.m : ℝ) ^ 2 -
              ((M.dim : ℝ) * ((DR.m : ℝ) ^ 2 - 1) / 2) * Bs)| +
          |PT.A_val (2 * n) - (DR.v_layer s * ((2 * DR.m : ℕ) : ℝ) ^ 2 -
              ((M.dim : ℝ) * (((2 * DR.m : ℕ) : ℝ) ^ 2 - 1) / 2) * Bs)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 4 * (DR.Clast DR.m + Wsum1) + (DR.Clast (2 * DR.m) + Wsum2) := by linarith
      _ = 4 * DR.Clast DR.m + DR.Clast (2 * DR.m) + 4 * Wsum1 + Wsum2 := by ring
  have hdoub := doubling_cancellation_and_winding_sum_proof.1 n hn1
  have hGn := DR.green_asymp n hn4
  have hG2n := DR.green_asymp (2 * n) h2n4
  set G0n : ℝ := (PT.T_green n hn4).G 0
  set G02n : ℝ := (PT.T_green (2 * n) h2n4).G 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos 0) hn1)
  have hlog2n : Real.log ((2 * n : ℕ) : ℝ) = Real.log 2 + Real.log (n : ℝ) := by
    push_cast
    exact Real.log_mul (by norm_num) (ne_of_gt hn_pos)
  have hlogn : Real.log (n : ℝ) = Real.log (DR.m : ℝ) + (s : ℝ) * Real.log (B.L : ℝ) := by
    have h1 : (n : ℝ) = (DR.m : ℝ) * (B.L : ℝ) ^ s := by push_cast [n]; rfl
    rw [h1, Real.log_mul (ne_of_gt hm_pos) (pow_ne_zero s (ne_of_gt hL_pos)), Real.log_pow]
  have hA_diff :
      4 * PT.A_val n - PT.A_val (2 * n) =
        Crho * (-(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)) -
        ((M.dim : ℝ) * M.cG / 8) * (4 * G0n - G02n) := by
    rw [hAn, hA2n]
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [hcast]
    have hlin :
        4 * (Crho * (n : ℝ) ^ 2 * torusRN n ^ 2 - (M.dim : ℝ) * M.cG / 8 * G0n) -
          (Crho * (2 * (n : ℝ)) ^ 2 * torusRN (2 * n) ^ 2 -
            (M.dim : ℝ) * M.cG / 8 * G02n) =
        Crho * (4 * (n : ℝ) ^ 2 * torusRN n ^ 2 - (2 * (n : ℝ)) ^ 2 * torusRN (2 * n) ^ 2) -
          (M.dim : ℝ) * M.cG / 8 * (4 * G0n - G02n) := by ring
    rw [hlin, hdoub]
  have hG_diff :
      |4 * G0n - G02n - (3 * (s : ℝ) * Real.log (B.L : ℝ)) / (2 * Real.pi)| ≤
        5 * DR.CG + (3 * |Real.log (DR.m : ℝ)| + Real.log 2) / (2 * Real.pi) := by
    have hrew :
        4 * G0n - G02n - (3 * (s : ℝ) * Real.log (B.L : ℝ)) / (2 * Real.pi) =
        4 * (G0n - Real.log (n : ℝ) / (2 * Real.pi)) -
        (G02n - Real.log ((2 * n : ℕ) : ℝ) / (2 * Real.pi)) +
        (3 * Real.log (DR.m : ℝ) - Real.log 2) / (2 * Real.pi) := by
      rw [hlog2n, hlogn]; ring
    rw [hrew]
    have h1 := abs_add_le
      (4 * (G0n - Real.log (n : ℝ) / (2 * Real.pi)) -
        (G02n - Real.log ((2 * n : ℕ) : ℝ) / (2 * Real.pi)))
      ((3 * Real.log (DR.m : ℝ) - Real.log 2) / (2 * Real.pi))
    have h3 : |4 * (G0n - Real.log (n : ℝ) / (2 * Real.pi))| ≤ 4 * DR.CG := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have h4 : |(3 * Real.log (DR.m : ℝ) - Real.log 2) / (2 * Real.pi)| ≤
        (3 * |Real.log (DR.m : ℝ)| + Real.log 2) / (2 * Real.pi) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc |3 * Real.log (DR.m : ℝ) - Real.log 2|
          ≤ |3 * Real.log (DR.m : ℝ)| + |Real.log 2| := abs_sub _ _
        _ = 3 * |Real.log (DR.m : ℝ)| + Real.log 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hlog2]
    have h5 : |4 * (G0n - Real.log (n : ℝ) / (2 * Real.pi)) -
        (G02n - Real.log ((2 * n : ℕ) : ℝ) / (2 * Real.pi))| ≤ 5 * DR.CG := by
      calc _ ≤ |4 * (G0n - Real.log (n : ℝ) / (2 * Real.pi))| +
              |G02n - Real.log ((2 * n : ℕ) : ℝ) / (2 * Real.pi)| := abs_sub _ _
        _ ≤ 4 * DR.CG + DR.CG := by linarith
        _ = 5 * DR.CG := by ring
    linarith
  have hdoub_abs : |-(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)| ≤ 3 := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    have hfrac_pos : 0 ≤ 15 / (16 * (n : ℝ) ^ 2) := by positivity
    have hfrac_le : 15 / (16 * (n : ℝ) ^ 2) ≤ 15 / 16 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hcoef_match :
      ((M.dim : ℝ) * M.cG / 8) * ((3 * (s : ℝ) * Real.log (B.L : ℝ)) / (2 * Real.pi)) =
        (3 * (M.dim : ℝ) / 2) * (blockGamma M B.L * (s : ℝ)) := by
    unfold blockGamma
    field_simp [ne_of_gt hpi_pos]
  have hscaled : |(3 * (M.dim : ℝ) / 2) * (Bs + blockGamma M B.L * (s : ℝ))| ≤ Cnum := by
    have hsplit :
        (3 * (M.dim : ℝ) / 2) * (Bs + blockGamma M B.L * (s : ℝ)) =
        -(4 * PT.A_val n - PT.A_val (2 * n) - (3 * (M.dim : ℝ) / 2) * Bs) +
        Crho * (-(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)) -
        ((M.dim : ℝ) * M.cG / 8) *
          (4 * G0n - G02n - (3 * (s : ℝ) * Real.log (B.L : ℝ)) / (2 * Real.pi)) := by
      rw [hA_diff]
      linarith [hcoef_match]
    rw [hsplit]
    have h1 := abs_sub
      (-(4 * PT.A_val n - PT.A_val (2 * n) - (3 * (M.dim : ℝ) / 2) * Bs) +
        Crho * (-(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)))
      (((M.dim : ℝ) * M.cG / 8) *
        (4 * G0n - G02n - (3 * (s : ℝ) * Real.log (B.L : ℝ)) / (2 * Real.pi)))
    have h2 := abs_add_le
      (-(4 * PT.A_val n - PT.A_val (2 * n) - (3 * (M.dim : ℝ) / 2) * Bs))
      (Crho * (-(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2)))
    rw [abs_neg] at h2
    have h3 : |Crho * (-(3 / 2 : ℝ) + 15 / (16 * (n : ℝ) ^ 2))| ≤ |Crho| * 3 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hdoub_abs (abs_nonneg _)
    have h4 : |((M.dim : ℝ) * M.cG / 8) *
        (4 * G0n - G02n - (3 * (s : ℝ) * Real.log (B.L : ℝ)) / (2 * Real.pi))| ≤
        ((M.dim : ℝ) * M.cG / 8) *
          (5 * DR.CG + (3 * |Real.log (DR.m : ℝ)| + Real.log 2) / (2 * Real.pi)) := by
      have hpos : 0 ≤ (M.dim : ℝ) * M.cG / 8 := by
        have hcG0 : 0 ≤ M.cG := le_of_lt M.cG_pos
        positivity
      rw [abs_mul, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left hG_diff hpos
    dsimp only [Cnum]
    linarith
  rw [abs_mul, abs_of_pos h3d_pos] at hscaled
  exact (le_div_iff₀' h3d_pos).mpr hscaled

end PCMMassGap.Proofs
