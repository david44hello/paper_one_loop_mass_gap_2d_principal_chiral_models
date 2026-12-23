-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpins30B
public import PCMMassGap.Proofs.SectionThreeGasEnvGaussLetter30B
public import PCMMassGap.Proofs.SectionThreeGasEnvGaussRows30B
public import PCMMassGap.Proofs.SectionThreeGasEnvGaussNums30B
import Mathlib

/-!
# Section 3, the gas of one step: envelopes of the nonlocal Gaussian letters

`v1.tex` lines 1099-1110. One class of letters of `letter_envelope`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- **Linear and quadratic term, determinant.** `lin` is the normal equation of the window problem: the
gradient of the rows at the prediction is `(A C_s - 1)` times the gradient at angle zero, at most `exp(-c R)`.
`quad` and `det` do not depend on `V`: expand the inverse in a Neumann series, `moeb` keeps the paths that visit
exactly the sites of `J`, each step costs `exp(-c R)`, and the first hop outside a window gives this factor. If
`J` is not joined by steps of length `2 R`, the value is zero. For `det` the integral over `u` converges, since
the integrand decays like `(1 + u)⁻²`.

TeX: 1099-1110. O4: (5.19)-(5.21), Appendix D.1. Tools: `principal_window_inv_residual_vanishes`,
`combes_thomas_resolvent_decay`, `one_residual_symm_window_cov_and_precision_diff`. -/
theorem env_gauss (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      (∀ x, 𝒟.LetterBound m (.lin x)) ∧ (∀ J, 𝒟.LetterBound m (.quad J)) ∧
      ∀ J, 𝒟.LetterBound m (.det J) := by
  obtain ⟨A, c, hA, hc, hcov⟩ := envq_cov_bounds
  have hn1 := envq_nums M hM T ch K d0 σ
    (fun L fam => envqK * (8 * (M.dim + 1)) * 20 ^ 8 * A L fam * A L fam + A L fam) c hc 14 44
  have hn2 := gas_nums M hM T ch K d0 σ 0 fun L _ => 100000 * (L : ℝ)
  refine ((hn1.and hn2).and ((envq_grad_size M hM T hT ch K d0 σ).and
    (envq_grad_along M hM T hT ch K hd0 hd0_lt hσ))).mono ?_
  rintro 𝒟 ⟨⟨⟨hp, hτ, hsmall⟩, hnum⟩, hg1, hg2⟩ m _ hm
  have hA1 := hA 𝒟.L 𝒟.fam
  have hτ0 : 0 < 𝒟.tiny 1 := Real.exp_pos _
  have hR1 : (100000 * (𝒟.L : ℝ)) ≤ 𝒟.R := (le_max_right _ _).trans hnum.A_le_R
  have hR1' : (100000 * (𝒟.L : ℝ)) ≤ 𝒟.R' := (le_max_right _ _).trans hnum.A_le_R'
  have hL6 : (6 : ℝ) ≤ 𝒟.L := by exact_mod_cast hnum.six_le
  have hR : (1 : ℝ) ≤ 𝒟.R := by linarith
  have hsq := Real.sqrt_nonneg 𝒟.b
  have hK : 0 < envqK := by unfold envqK; positivity
  have he := Real.exp_pos (-(c 𝒟.L 𝒟.fam * 𝒟.R))
  have hq1 : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ 14 * 𝒟.p ^ 14 * (1 + Real.sqrt 𝒟.b) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (one_le_pow₀ hp)) (by linarith)
  have hdim : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  have hsm : A 𝒟.L 𝒟.fam * Real.exp (-(c 𝒟.L 𝒟.fam * 𝒟.R)) ≤ 1 := by
    refine le_trans ?_ (hsmall.trans (pow_le_one₀ hτ0.le (by linarith)))
    refine mul_le_mul_of_nonneg_right ?_ he.le
    calc A 𝒟.L 𝒟.fam ≤ (envqK * (8 * (M.dim + 1)) * 20 ^ 8 * A 𝒟.L 𝒟.fam * A 𝒟.L 𝒟.fam + A 𝒟.L 𝒟.fam) * 1 := by
          rw [mul_one]; exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hq1 (by positivity)
  have hok : 𝒟.envqOK (A 𝒟.L 𝒟.fam) (c 𝒟.L 𝒟.fam) :=
    { six_le := hnum.six_le, hist := hnum.hist, prec := hnum.prec, small := hsm
      rng := by exact_mod_cast hR1 }
  have hmat := hcov 𝒟 hok m
  have hnum' : 𝒟.envqNum (A 𝒟.L 𝒟.fam) (A 𝒟.L 𝒟.fam * Real.exp (-(c 𝒟.L 𝒟.fam * 𝒟.R))) :=
    { one_le_K := hA1, eps_pos := mul_pos (by linarith) he, one_le_p := hp
      one_le_R := by exact_mod_cast hR, tiny_le := hτ
      small := by
        refine le_trans ?_ hsmall
        have hp8 : 𝒟.p ^ 8 ≤ 𝒟.p ^ 14 := pow_le_pow_right₀ hp (by norm_num)
        have h1 : (0 : ℝ) ≤ envqK * (8 * (M.dim + 1)) * 20 ^ 8 * A 𝒟.L 𝒟.fam * A 𝒟.L 𝒟.fam := by positivity
        have h2 : (0 : ℝ) ≤ (𝒟.R : ℝ) ^ 14 * (1 + Real.sqrt 𝒟.b) := by positivity
        calc _ = (envqK * (8 * (M.dim + 1)) * 20 ^ 8 * A 𝒟.L 𝒟.fam * A 𝒟.L 𝒟.fam) *
              ((𝒟.R : ℝ) ^ 14 * (1 + Real.sqrt 𝒟.b) * 𝒟.p ^ 8) * Real.exp (-(c 𝒟.L 𝒟.fam * 𝒟.R)) := by ring
          _ ≤ (envqK * (8 * (M.dim + 1)) * 20 ^ 8 * A 𝒟.L 𝒟.fam * A 𝒟.L 𝒟.fam + A 𝒟.L 𝒟.fam) *
              ((𝒟.R : ℝ) ^ 14 * (1 + Real.sqrt 𝒟.b) * 𝒟.p ^ 14) * Real.exp (-(c 𝒟.L 𝒟.fam * 𝒟.R)) := by
                refine mul_le_mul_of_nonneg_right ?_ he.le
                exact mul_le_mul (le_add_of_nonneg_right (by linarith)) (mul_le_mul_of_nonneg_left hp8 h2)
                  (mul_nonneg h2 (by positivity)) (by linarith)
          _ = _ := by ring }
  have ht1 : 𝒟.t ≤ 1 := by
    have h1 := hnum.small
    rw [pow_zero, one_mul] at h1
    exact (le_mul_of_one_le_left hnum.t_pos.le hnum.one_le_A).trans h1
  refine ⟨fun x => ?_, 𝒟.envq_quad_letter m hnum' hmat, 𝒟.envq_det_letter m hnum' hmat⟩
  refine 𝒟.envq_lin_letter m hnum' hmat hnum.six_le hnum.R_le ?_ hnum.t_pos ht1 hnum.t'_pos (hg1 m) (hg2 m hm) x
  have : (1000 : ℝ) ≤ 𝒟.R' := by linarith
  exact_mod_cast this

end PCMMassGap
