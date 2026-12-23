-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.WindowResolvent30B
public import PCMMassGap.Proofs.FrozenAngleChartsAndHoleResolvent30B
public import PCMMassGap.Proofs.RawHessianAndPrimaryPattern30B
public import PCMMassGap.Proofs.OneResidualWindowAndProfileBound30B
public import PCMMassGap.Proofs.WeightedL1PrecisionDecayAndAppD30B
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recomputed Numerical Windows (Combes–Thomas + Exact Inside Cancellation), Single-Term Linear Residual & `{±1}^k` Multilinear Polarization

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) closing three
sharp links of `v1.tex §3` (`[SharpO4 §5.2–§5.5, (5.18)–(5.19)]`):

1. **Recomputed Numerical Principal Windows with Combes–Thomas Decay & Exact Inside Cancellation
   (`numerical_gram_recomputed_window_ct_and_residual`):**
   - For ANY symmetric numerical Gram `A_num` on `E_ext = {z // z ∈ holeExteriorSites m L H_hole}`
     with `0 < β ≤ holeCTRate fam / 4` and weighted `ℓ¹` perturbation
     `∀ x, ∑ y, |(A_num - A_ext) x y| * exp(β * dist x y) ≤ δ` (`0 ≤ δ ≤ holePrecLowerConst L / 8`):
     - proves `4 * (exp (β * s) - 1) ≤ exp (t * s) - 1` (`s ≥ 0`), yielding the exact `c_lo / 4`
       Combes–Thomas conjugation threshold on `A_num` (at lower bound `c_lo / 2`);
     - proves uniform shifted Combes–Thomas decay `(2 / (c_lo / 2 + u)) * exp(-β * dist x y)` for
       BOTH `(A_num + u • 1)⁻¹` AND every recomputed principal-window inverse
       `Π_u := principalWindowInvMat (A_num + u • 1) (holeExtWindow m L H_hole R_win)` (`u ≥ 0`);
     - proves exact inside-window residual vanishing `((A_num + u • 1) * Π_u - 1) y x = 0` for
       `dist y x ≤ R_win`, weighted `ℓ¹` bounds `≤ B_u` on `Π_u` (at `a = β / 2`), and weighted `ℓ¹`
       bounds `≤ ρ_u = W * B_u * exp(-(β / 4) * R_win)` on BOTH rows and columns of
       `E_u = (A_num + u • 1) * Π_u - 1` (at `γ = β / 4`)!
2. **Exact Single-Term Linear Residual `E_0 - 2 E_s = -(A * E_0ᵀ * A⁻¹)` & Sharp Combined `(D.1)`
   Budget (`single_term_linear_residual_and_combined_D1`):**
   - Proves the exact algebraic identities `2 • Es = E0 + A * E0ᵀ * A⁻¹` and
     `E0 - (2 : ℝ) • Es = -(A * E0ᵀ * A⁻¹)`, eliminating the extra `ρ_0` term from the linear
     residual and giving the sharp combined `(D.1)` coordinate budget
     `√(W_A * η * V_γ / (2 * (1 - η))) + √(W_A * B_0 * ρ_0 * M_F / (2 * g))`!
3. **Exact `{±1}^k` Symmetric Multilinear Polarization & `k^k / k!` Norm Bound
   (`symmetric_multilinear_polarization_and_norm_bound`):**
   - For ANY `k ≥ 1` (e.g. `1 ≤ k ≤ 8`) and ANY symmetric `k`-multilinear map
     `T : MultilinearMap ℝ (fun _ : Fin k => E) ℝ`, proves the exact `{±1}^k` polarization identity
     `∑ ε : Fin k → Bool, (∏ i, sgn (ε i)) * T (fun _ => ∑ i, sgn (ε i) • v i) = 2^k * k! * T v`,
     the convex-balanced admissible-direction bound `|T v| ≤ (k^k / k!) * C`, and the normed-space
     mixed-partial bound `|T v| ≤ (k^k / k!) * C * ∏ i, ‖v i‖` (independent of lattice size)!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Recomputed Numerical Principal Windows with Combes–Thomas Decay & Inside Cancellation -/

private lemma four_mul_exp_sub_one_le {β t s : ℝ} (hβ : 0 ≤ β) (h4 : 4 * β ≤ t) (hs : 0 ≤ s) :
    4 * (Real.exp (β * s) - 1) ≤ Real.exp (t * s) - 1 := by
  set x : ℝ := Real.exp (β * s)
  have hx1 : 1 ≤ x := Real.one_le_exp (mul_nonneg hβ hs)
  have hpoly : 4 * (x - 1) ≤ x ^ 4 - 1 := by
    have hfac : x ^ 4 - 1 = (x - 1) * (x ^ 3 + x ^ 2 + x + 1) := by ring
    have hge4 : 4 ≤ x ^ 3 + x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x - 1)]
    rw [hfac]
    nlinarith
  have hx4 : x ^ 4 ≤ Real.exp (t * s) := by
    dsimp only [x]
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
  linarith

/-- **Recomputed Numerical Principal Windows (`[SharpO4 §5.2–§5.3]`, `v1.tex:1014–1048`):**
for ANY symmetric numerical Gram `A_num` on `E_ext = {z // z ∈ holeExteriorSites m L H_hole}` with
`0 < β ≤ holeCTRate fam / 4` and weighted `ℓ¹` perturbation
`∀ x, ∑ y, |(A_num - A_ext) x y| * exp(β * dist x y) ≤ δ` (`0 ≤ δ ≤ holePrecLowerConst L / 8`),
setting `c := holePrecLowerConst L`, `a := β / 2`, `γ := β / 4`,
`W := famKExpConst fam + Real.exp 1 + δ`, `V_a := (2 / (1 - Real.exp (-a))) ^ 2`:
1. `A_num` has spectral bounds `[c / 2, holePrecUpperConst fam + δ]` and satisfies the exact `c / 4`
   Combes–Thomas conjugation threshold at rate `β`;
2. For EVERY shift `u ≥ 0`, with `Π_u := principalWindowInvMat (A_num + u • 1) (holeExtWindow m L H_hole R_win)`,
   `E_u := (A_num + u • 1) * Π_u - 1`, `B_u := 2 * V_a / (c / 2 + u)`, and
   `ρ_u := W * B_u * Real.exp (-γ * R_win)`:
   - BOTH `(A_num + u • 1)⁻¹` and `Π_u` obey the pointwise decay `(2 / (c / 2 + u)) * exp(-β * dist x y)`;
   - `E_u y x = 0` for EVERY inside pair `torusL1Dist (m * L) y.1 x.1 ≤ R_win`;
   - `Π_u` has weighted `ℓ¹` row & col sums `≤ B_u` at rate `a = β / 2`;
   - `E_u` has weighted `ℓ¹` row & col sums `≤ ρ_u` at rate `γ = β / 4`! -/
public theorem numerical_gram_recomputed_window_ct_and_residual
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win)
    (A_num : Matrix {z // z ∈ holeExteriorSites m L H_hole}
                    {z // z ∈ holeExteriorSites m L H_hole} ℝ)
    (hA_num : A_num.IsHermitian)
    {β δ : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ holeCTRate fam / 4)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ holePrecLowerConst L / 8)
    (hΔ_wl1 : ∀ x : {z // z ∈ holeExteriorSites m L H_hole},
      ∑ y, |(A_num - holeExteriorMatrix fam h m H_hole) x y| *
        Real.exp (β * torusL1Dist (m * L) x.1 y.1) ≤ δ) :
    let E_ext := {z // z ∈ holeExteriorSites m L H_hole}
    let c : ℝ := holePrecLowerConst L
    let a : ℝ := β / 2
    let γ : ℝ := β / 4
    let W : ℝ := famKExpConst fam + Real.exp 1 + δ
    let V_a : ℝ := (2 / (1 - Real.exp (-a))) ^ 2
    (∀ v : E_ext → ℝ, (c / 2) * ∑ x, v x ^ 2 ≤ dotProduct v (A_num *ᵥ v)) ∧
    (∀ v : E_ext → ℝ, dotProduct v (A_num *ᵥ v) ≤ (holePrecUpperConst fam + δ) * ∑ x, v x ^ 2) ∧
    (∀ x : E_ext, ∑ y : E_ext, |A_num x y| * (Real.exp (β * torusL1Dist (m * L) x.1 y.1) - 1) ≤ c / 4) ∧
    (∀ u : ℝ, 0 ≤ u →
      let Au := A_num + u • (1 : Matrix E_ext E_ext ℝ)
      let Pi_u := principalWindowInvMat Au (holeExtWindow m L H_hole R_win)
      let E_u := Au * Pi_u - 1
      let B_u : ℝ := 2 * V_a / (c / 2 + u)
      let ρ_u : ℝ := W * B_u * Real.exp (-γ * R_win)
      (∀ x y : E_ext, |Au⁻¹ x y| ≤ (2 / (c / 2 + u)) * Real.exp (-β * torusL1Dist (m * L) x.1 y.1)) ∧
      (∀ x y : E_ext, |Pi_u x y| ≤ (2 / (c / 2 + u)) * Real.exp (-β * torusL1Dist (m * L) x.1 y.1)) ∧
      (∀ y x : E_ext, torusL1Dist (m * L) y.1 x.1 ≤ R_win → E_u y x = 0) ∧
      (∀ x : E_ext, ∑ y : E_ext, |Pi_u x y| * Real.exp (a * torusL1Dist (m * L) x.1 y.1) ≤ B_u) ∧
      (∀ y : E_ext, ∑ x : E_ext, |Pi_u x y| * Real.exp (a * torusL1Dist (m * L) x.1 y.1) ≤ B_u) ∧
      (∀ x : E_ext, ∑ y : E_ext, |E_u x y| * Real.exp (γ * torusL1Dist (m * L) x.1 y.1) ≤ ρ_u) ∧
      (∀ y : E_ext, ∑ x : E_ext, |E_u x y| * Real.exp (γ * torusL1Dist (m * L) x.1 y.1) ≤ ρ_u)) := by
  intro E_ext c a γ W V_a
  let A_ext := holeExteriorMatrix fam h m H_hole
  let Δ : Matrix E_ext E_ext ℝ := A_num - A_ext
  let dist : E_ext → E_ext → ℝ := fun x y => torusL1Dist (m * L) x.1 y.1
  have hdist_self : ∀ x, dist x x = 0 := fun x => torusL1Dist_self (m * L) x.1
  have hdist_symm : ∀ x y, dist x y = dist y x := fun x y => torusL1Dist_symm (m * L) x.1 y.1
  have hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z :=
    fun x y z => torusL1Dist_triangle (m * L) x.1 y.1 z.1
  have hdist_nn : ∀ x y, 0 ≤ dist x y := fun x y => torusL1Dist_nonneg (m * L) x.1 y.1
  have hc_pos : 0 < c := holePrecLowerConst_pos hL
  have hCT_pos : 0 < holeCTRate fam := holeCTRate_pos hL fam
  have ha_pos : 0 < a := half_pos hβ_pos
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  -- Symmetry of `Δ = A_num - A_ext` gives equal row & col `ℓ¹` sums `≤ δ`
  have hΔ_sym : ∀ x y : E_ext, Δ y x = Δ x y := by
    have hT1 : A_numᵀ = A_num := by
      have := hA_num.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hT2 : A_extᵀ = A_ext := by
      have := hsp.1.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hT : Δᵀ = Δ := by dsimp only [Δ]; rw [Matrix.transpose_sub, hT1, hT2]
    exact fun x y => congrFun (congrFun hT x) y
  have hΔ_l1_row : ∀ x : E_ext, ∑ y : E_ext, |Δ x y| ≤ δ := fun x => by
    have h1 : ∑ y : E_ext, |Δ x y| ≤ ∑ y : E_ext, |Δ x y| * Real.exp (β * dist x y) :=
      Finset.sum_le_sum fun y _ => by
        have he1 : (1 : ℝ) ≤ Real.exp (β * dist x y) := Real.one_le_exp (mul_nonneg hβ_pos.le (hdist_nn x y))
        nlinarith [abs_nonneg (Δ x y)]
    exact h1.trans (hΔ_wl1 x)
  have hΔ_l1_col : ∀ y : E_ext, ∑ x : E_ext, |Δ x y| ≤ δ := fun y => by
    calc ∑ x : E_ext, |Δ x y| = ∑ x : E_ext, |Δ y x| := Finset.sum_congr rfl fun x _ => by rw [hΔ_sym y x]
      _ ≤ δ := hΔ_l1_row y
  have hΔ_op := schur_l2_op_le_of_row_col_l1 Δ hδ_nn hδ_nn hΔ_l1_row hΔ_l1_col
  have hΔ_quad : ∀ v : E_ext → ℝ, |dotProduct v (Δ *ᵥ v)| ≤ δ * ∑ x, v x ^ 2 := by
    intro v
    have hcs : (dotProduct v (Δ *ᵥ v)) ^ 2 ≤ (∑ x, v x ^ 2) * (∑ x, (Δ *ᵥ v) x ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (Δ *ᵥ v)
    have hsq : (dotProduct v (Δ *ᵥ v)) ^ 2 ≤ (δ * ∑ x, v x ^ 2) ^ 2 := by
      have h1 := hΔ_op v
      have hnn : 0 ≤ ∑ x : E_ext, v x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hδ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at h1
    exact h1
  -- 1. Spectral bounds on `A_num = A_ext + Δ`
  have hnum_lo : ∀ v : E_ext → ℝ, (c / 2) * ∑ x, v x ^ 2 ≤ dotProduct v (A_num *ᵥ v) := by
    intro v
    have hsplit : dotProduct v (A_num *ᵥ v) = dotProduct v (A_ext *ᵥ v) + dotProduct v (Δ *ᵥ v) := by
      have h1 : A_num = A_ext + Δ := by dsimp only [Δ]; abel
      conv_lhs => rw [h1, Matrix.add_mulVec, dotProduct_add]
    have hab := neg_le_of_abs_le (hΔ_quad v)
    have hnn : 0 ≤ ∑ x : E_ext, v x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hsplit]; nlinarith [hsp.2.1 v]
  have hnum_hi : ∀ v : E_ext → ℝ,
      dotProduct v (A_num *ᵥ v) ≤ (holePrecUpperConst fam + δ) * ∑ x, v x ^ 2 := by
    intro v
    have hsplit : dotProduct v (A_num *ᵥ v) = dotProduct v (A_ext *ᵥ v) + dotProduct v (Δ *ᵥ v) := by
      have h1 : A_num = A_ext + Δ := by dsimp only [Δ]; abel
      conv_lhs => rw [h1, Matrix.add_mulVec, dotProduct_add]
    have hab := le_of_abs_le (hΔ_quad v)
    rw [hsplit]; linarith [hsp.2.2.1 v]
  -- 2. Combes–Thomas conjugation bound `≤ c / 4` at rate `β ≤ holeCTRate fam / 4`!
  have hschur_num : ∀ x : E_ext, ∑ y : E_ext, |A_num x y| * (Real.exp (β * dist x y) - 1) ≤ c / 4 := by
    intro x
    have hpart_ext : ∑ y : E_ext, |A_ext x y| * (Real.exp (β * dist x y) - 1) ≤ c / 8 := by
      have h1 : 4 * ∑ y : E_ext, |A_ext x y| * (Real.exp (β * dist x y) - 1) ≤
          ∑ y : E_ext, |A_ext x y| * (Real.exp (holeCTRate fam * dist x y) - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hf := four_mul_exp_sub_one_le (t := holeCTRate fam) hβ_pos.le (by linarith) (hdist_nn x y)
        calc 4 * (|A_ext x y| * (Real.exp (β * dist x y) - 1))
            = |A_ext x y| * (4 * (Real.exp (β * dist x y) - 1)) := by ring
          _ ≤ |A_ext x y| * (Real.exp (holeCTRate fam * dist x y) - 1) :=
              mul_le_mul_of_nonneg_left hf (abs_nonneg _)
      have h2 : ∑ y : E_ext, |A_ext x y| * (Real.exp (holeCTRate fam * dist x y) - 1) ≤ c / 2 := by
        change ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
            |torusCondPrec fam h m x.1 z.1| * (Real.exp (holeCTRate fam * torusL1Dist (m * L) x.1 z.1) - 1) ≤ _
        rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
          (fun z => |torusCondPrec fam h m x.1 z| * (Real.exp (holeCTRate fam * torusL1Dist (m * L) x.1 z) - 1))]
        exact (Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (abs_nonneg _)
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hCT_pos.le (torusL1Dist_nonneg (m * L) x.1 z))))).trans
          (torusCondPrec_schur_conj_le hL fam h m x.1)
      linarith
    have hpart_Δ : ∑ y : E_ext, |Δ x y| * (Real.exp (β * dist x y) - 1) ≤ c / 8 := by
      have h1 : ∑ y : E_ext, |Δ x y| * (Real.exp (β * dist x y) - 1) ≤
          ∑ y : E_ext, |Δ x y| * Real.exp (β * dist x y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      exact (h1.trans (hΔ_wl1 x)).trans hδ_le
    calc ∑ y : E_ext, |A_num x y| * (Real.exp (β * dist x y) - 1)
        ≤ ∑ y : E_ext, (|A_ext x y| + |Δ x y|) * (Real.exp (β * dist x y) - 1) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_
            (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ_pos.le (hdist_nn x y))))
          have h1 : A_num x y = A_ext x y + Δ x y := by dsimp only [Δ]; simp
          rw [h1]; exact abs_add_le _ _
      _ = (∑ y : E_ext, |A_ext x y| * (Real.exp (β * dist x y) - 1)) +
          (∑ y : E_ext, |Δ x y| * (Real.exp (β * dist x y) - 1)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ c / 8 + c / 8 := add_le_add hpart_ext hpart_Δ
      _ = c / 4 := by ring
  -- Weighted `ℓ¹` bound on `A_num` at rate `a = β / 2` (and `A_numᵀ = A_num`)
  have hAnum_wl1_row : ∀ x : E_ext, ∑ y : E_ext, |A_num x y| * Real.exp (a * dist x y) ≤ W := by
    intro x
    have hAext_a : ∑ y : E_ext, |A_ext x y| * Real.exp (a * dist x y) ≤ famKExpConst fam + Real.exp 1 := by
      have h1 : ∑ y : E_ext, |A_ext x y| * Real.exp (a * dist x y) ≤
          ∑ y : E_ext, |A_ext x y| * Real.exp (holeCTRate fam * dist x y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by dsimp only [a]; nlinarith [hβ_pos, hdist_nn x y])) (abs_nonneg _)
      refine h1.trans ?_
      change ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
          |torusCondPrec fam h m x.1 z.1| * Real.exp (holeCTRate fam * torusL1Dist (m * L) x.1 z.1) ≤ _
      rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
        (fun z => |torusCondPrec fam h m x.1 z| * Real.exp (holeCTRate fam * torusL1Dist (m * L) x.1 z))]
      exact (Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
        (torusCondPrec_exp_row_sum_le hL fam h m x.1)
    have hΔ_a : ∑ y : E_ext, |Δ x y| * Real.exp (a * dist x y) ≤ δ := by
      have h1 : ∑ y : E_ext, |Δ x y| * Real.exp (a * dist x y) ≤
          ∑ y : E_ext, |Δ x y| * Real.exp (β * dist x y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by dsimp only [a]; nlinarith [hβ_pos, hdist_nn x y])) (abs_nonneg _)
      exact h1.trans (hΔ_wl1 x)
    calc ∑ y : E_ext, |A_num x y| * Real.exp (a * dist x y)
        ≤ ∑ y : E_ext, (|A_ext x y| + |Δ x y|) * Real.exp (a * dist x y) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : A_num x y = A_ext x y + Δ x y := by dsimp only [Δ]; simp
          rw [h1]; exact abs_add_le _ _
      _ = (∑ y : E_ext, |A_ext x y| * Real.exp (a * dist x y)) +
          (∑ y : E_ext, |Δ x y| * Real.exp (a * dist x y)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (famKExpConst fam + Real.exp 1) + δ := add_le_add hAext_a hΔ_a
  have hAnum_sym : ∀ x y : E_ext, A_num y x = A_num x y := fun x y => by
    have := congrFun (congrFun hA_num.eq x) y; simpa [Matrix.conjTranspose_apply] using this
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    have h0 : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
    linarith only [h0, Real.exp_pos 1, hδ_nn]
  have hvol_a : ∀ x : E_ext, ∑ y : E_ext, Real.exp (-a * dist x y) ≤ V_a := by
    intro x
    change ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
      Real.exp (-a * torusL1Dist (m * L) x.1 y.1) ≤ _
    rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
      (fun z => Real.exp (-a * torusL1Dist (m * L) x.1 z))]
    exact (Finset.sum_le_univ_sum_of_nonneg fun z => (Real.exp_pos _).le).trans
      (torus_exp_l1_sum_le (m * L) x.1 ha_pos)
  refine ⟨hnum_lo, hnum_hi, hschur_num, fun u hu => ?_⟩
  intro Au Pi_u E_u B_u ρ_u
  have hc2u_pos : 0 < c / 2 + u := by linarith
  -- 3a. Full inverse Combes–Thomas decay at rate `β`
  have hfull_ct : ∀ x y : E_ext, |Au⁻¹ x y| ≤ (2 / (c / 2 + u)) * Real.exp (-β * dist x y) := by
    intro x y
    exact combes_thomas_resolvent_decay A_num hA_num (c / 2) (half_pos hc_pos) hnum_lo
      dist hdist_self hdist_symm hdist_tri β hβ_pos.le (fun z => by linarith [hschur_num z]) u hu x y
  -- 3b. Recomputed principal-window inverse Combes–Thomas decay at rate `β`
  have hPi_ct : ∀ x y : E_ext, |Pi_u x y| ≤ (2 / (c / 2 + u)) * Real.exp (-β * dist x y) := by
    intro x y
    dsimp only [Pi_u, principalWindowInvMat]
    by_cases hx : x ∈ holeExtWindow m L H_hole R_win y
    · rw [dite_eq_left hx]
      by_cases hy : y ∈ holeExtWindow m L H_hole R_win y
      · rw [dite_eq_left hy]
        let Win := holeExtWindow m L H_hole R_win y
        let A_W : Matrix {z // z ∈ Win} {z // z ∈ Win} ℝ := Matrix.of fun p q => A_num p.1 q.1
        have hAW_herm : A_W.IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          ext p q; exact hAnum_sym p.1 q.1
        have hAW_lo : ∀ w : {z // z ∈ Win} → ℝ, (c / 2) * ∑ p, w p ^ 2 ≤ dotProduct w (A_W *ᵥ w) := by
          intro w
          let ext : E_ext → ℝ := fun z => if hz : z ∈ Win then w ⟨z, hz⟩ else 0
          have hnorm : ∑ z : E_ext, ext z ^ 2 = ∑ p : {z // z ∈ Win}, w p ^ 2 := by
            have hsub : ∑ z : E_ext, ext z ^ 2 = ∑ z ∈ Win, ext z ^ 2 := by
              rw [← Finset.sum_subset (Finset.subset_univ Win)]
              intro z _ hz; simp [ext, hz]
            rw [hsub, ← Finset.sum_coe_sort Win (fun z => ext z ^ 2)]
            exact Finset.sum_congr rfl fun p _ => by simp [ext, p.2]
          have hquad : dotProduct ext (A_num *ᵥ ext) = dotProduct w (A_W *ᵥ w) := by
            change ∑ z : E_ext, ext z * ∑ z' : E_ext, A_num z z' * ext z' = _
            have houter : ∑ z : E_ext, ext z * ∑ z' : E_ext, A_num z z' * ext z' =
                ∑ z ∈ Win, ext z * ∑ z' ∈ Win, A_num z z' * ext z' := by
              rw [← Finset.sum_subset (Finset.subset_univ Win)]
              · refine Finset.sum_congr rfl fun z _ => ?_
                congr 1
                rw [← Finset.sum_subset (Finset.subset_univ Win)]
                intro z' _ hz'; simp [ext, hz']
              · intro z _ hz; simp [ext, hz]
            rw [houter, ← Finset.sum_coe_sort Win]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_coe_sort Win]
            simp only [ext, dite_eq_left p.2]
            congr 1
            exact Finset.sum_congr rfl fun q _ => by simp [A_W]
          rw [← hnorm, ← hquad]; exact hnum_lo ext
        have hAW_schur : ∀ p : {z // z ∈ Win},
            ∑ q : {z // z ∈ Win}, |A_W p q| * (Real.exp (β * dist p.1 q.1) - 1) ≤ (c / 2) / 2 := by
          intro p
          have h1 : ∑ q : {z // z ∈ Win}, |A_W p q| * (Real.exp (β * dist p.1 q.1) - 1) ≤
              ∑ z : E_ext, |A_num p.1 z| * (Real.exp (β * dist p.1 z) - 1) := by
            change ∑ q : {z // z ∈ Win}, |A_num p.1 q.1| * (Real.exp (β * dist p.1 q.1) - 1) ≤ _
            rw [Finset.sum_coe_sort Win (fun z => |A_num p.1 z| * (Real.exp (β * dist p.1 z) - 1))]
            exact Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (abs_nonneg _)
              (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ_pos.le (hdist_nn p.1 z))))
          exact h1.trans (by linarith [hschur_num p.1])
        have hAWu_eq : (Matrix.of fun p q : {z // z ∈ Win} => Au p.1 q.1) =
            A_W + u • (1 : Matrix {z // z ∈ Win} {z // z ∈ Win} ℝ) := by
          ext p q
          simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            Au, A_W, smul_eq_mul]
          have hiff : (p.1 = q.1) ↔ (p = q) := ⟨Subtype.ext, congrArg Subtype.val⟩
          simp [hiff]
        rw [hAWu_eq]
        exact combes_thomas_resolvent_decay A_W hAW_herm (c / 2) (half_pos hc_pos) hAW_lo
          (fun p q => dist p.1 q.1) (fun p => hdist_self p.1) (fun p q => hdist_symm p.1 q.1)
          (fun p q r => hdist_tri p.1 q.1 r.1) β hβ_pos.le hAW_schur u hu ⟨x, hx⟩ ⟨y, hy⟩
      · rw [dite_eq_right hy, abs_zero]; positivity
    · rw [dite_eq_right hx, abs_zero]; positivity
  -- 3c. Exact inside-window residual vanishing `E_u y x = 0` for `dist y x ≤ R_win`
  have hEu_zero : ∀ y x : E_ext, dist y x ≤ R_win → E_u y x = 0 := by
    intro y x hdyx
    have hAu_herm : Au.IsHermitian := by
      dsimp only [Au]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, star_trivial, hA_num.eq]
    have hAu_lo : ∀ v : E_ext → ℝ, (c / 2 + u) * ∑ z, v z ^ 2 ≤ dotProduct v (Au *ᵥ v) := by
      intro v
      have h1 : dotProduct v (Au *ᵥ v) = dotProduct v (A_num *ᵥ v) + u * ∑ z, v z ^ 2 := by
        dsimp only [Au]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        congr 1; congr 1; unfold dotProduct; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]; linarith [hnum_lo v]
    have hx_in : x ∈ holeExtWindow m L H_hole R_win x := by
      simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and, torusL1Dist_self]
      exact hR
    have hy_in : y ∈ holeExtWindow m L H_hole R_win x := by
      simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [torusL1Dist_symm]; exact hdyx
    exact principal_window_inv_residual_vanishes Au hAu_herm (c / 2 + u) hc2u_pos hAu_lo
      (holeExtWindow m L H_hole R_win) x y hx_in hy_in
  -- 3d. Weighted `ℓ¹` row & col sums of `Pi_u` at rate `a = β / 2`
  have hPi_row : ∀ x : E_ext, ∑ y : E_ext, |Pi_u x y| * Real.exp (a * dist x y) ≤ B_u := by
    intro x
    calc ∑ y : E_ext, |Pi_u x y| * Real.exp (a * dist x y)
        ≤ ∑ y : E_ext, ((2 / (c / 2 + u)) * Real.exp (-β * dist x y)) * Real.exp (a * dist x y) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hPi_ct x y) (Real.exp_pos _).le
      _ = (2 / (c / 2 + u)) * ∑ y : E_ext, Real.exp (-a * dist x y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [a]; ring
      _ ≤ (2 / (c / 2 + u)) * V_a := mul_le_mul_of_nonneg_left (hvol_a x) (by positivity)
      _ = B_u := by dsimp only [B_u]; ring
  have hPi_col : ∀ y : E_ext, ∑ x : E_ext, |Pi_u x y| * Real.exp (a * dist x y) ≤ B_u := by
    intro y
    calc ∑ x : E_ext, |Pi_u x y| * Real.exp (a * dist x y)
        ≤ ∑ x : E_ext, ((2 / (c / 2 + u)) * Real.exp (-β * dist x y)) * Real.exp (a * dist x y) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hPi_ct x y) (Real.exp_pos _).le
      _ = (2 / (c / 2 + u)) * ∑ x : E_ext, Real.exp (-a * dist y x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            rw [mul_assoc, ← Real.exp_add, hdist_symm x y]; congr 2; dsimp only [a]; ring
      _ ≤ (2 / (c / 2 + u)) * V_a := mul_le_mul_of_nonneg_left (hvol_a y) (by positivity)
      _ = B_u := by dsimp only [B_u]; ring
  -- 3e. Weighted `ℓ¹` row & col sums of `E_u` at rate `γ = β / 4`:
  -- Outside `dist y x ≤ R_win`, BOTH `1 y x = 0` AND `u * Pi_u y x = 0`, so `E_u y x = (A_num * Pi_u) y x`!
  have hEu_outside : ∀ y x : E_ext, R_win < dist y x → E_u y x = (A_num * Pi_u) y x := by
    intro y x hgt
    have hne : y ≠ x := fun heq => by rw [heq, hdist_self] at hgt; linarith
    have hnot : y ∉ holeExtWindow m L H_hole R_win x := by
      simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      rwa [torusL1Dist_symm]
    have hPi0 : Pi_u y x = 0 := by dsimp only [Pi_u, principalWindowInvMat]; rw [dite_eq_right hnot]
    dsimp only [E_u, Au]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, ite_eq_right hne, hPi0, mul_zero, add_zero, sub_zero]
  have hEu_term_le : ∀ y x : E_ext,
      |E_u y x| * Real.exp (γ * dist y x) ≤
        Real.exp (-γ * R_win) * (|(A_num * Pi_u) y x| * Real.exp (a * dist y x)) := by
    intro y x
    by_cases hd : dist y x ≤ R_win
    · rw [hEu_zero y x hd, abs_zero, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    · have hgt : R_win < dist y x := lt_of_not_ge hd
      rw [hEu_outside y x hgt]
      have hexp : Real.exp (γ * dist y x) ≤ Real.exp (-γ * R_win) * Real.exp (a * dist y x) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [a, γ]; nlinarith [hβ_pos, hgt])
      calc |(A_num * Pi_u) y x| * Real.exp (γ * dist y x)
          ≤ |(A_num * Pi_u) y x| * (Real.exp (-γ * R_win) * Real.exp (a * dist y x)) :=
            mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
        _ = Real.exp (-γ * R_win) * (|(A_num * Pi_u) y x| * Real.exp (a * dist y x)) := by ring
  have hBu_nn : 0 ≤ B_u := by dsimp only [B_u, V_a]; positivity
  have hAPi_row := weighted_l1_mul_le dist hdist_tri ha_pos.le hW_nn hBu_nn A_num Pi_u hAnum_wl1_row hPi_row
  have hAPi_col : ∀ y : E_ext, ∑ x : E_ext, |(A_num * Pi_u) x y| * Real.exp (a * dist x y) ≤ W * B_u := by
    -- By symmetry of `dist`, `(A_num * Pi_u)ᵀ = Pi_uᵀ * A_num` has row sums `≤ B_u * W = W * B_u`!
    have hPiT_row : ∀ y : E_ext, ∑ z : E_ext, |Pi_uᵀ y z| * Real.exp (a * dist y z) ≤ B_u := fun y => by
      calc ∑ z : E_ext, |Pi_uᵀ y z| * Real.exp (a * dist y z)
          = ∑ z : E_ext, |Pi_u z y| * Real.exp (a * dist z y) :=
            Finset.sum_congr rfl fun z _ => by rw [Matrix.transpose_apply, hdist_symm y z]
        _ ≤ B_u := hPi_col y
    have hmul := weighted_l1_mul_le dist hdist_tri ha_pos.le hBu_nn hW_nn Pi_uᵀ A_num hPiT_row hAnum_wl1_row
    intro y
    have hT : (A_num * Pi_u)ᵀ = Pi_uᵀ * A_num := by
      have hAT : A_numᵀ = A_num := by
        have := hA_num.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
      rw [Matrix.transpose_mul, hAT]
    calc ∑ x : E_ext, |(A_num * Pi_u) x y| * Real.exp (a * dist x y)
        = ∑ x : E_ext, |(Pi_uᵀ * A_num) y x| * Real.exp (a * dist y x) :=
          Finset.sum_congr rfl fun x _ => by
            have := congrFun (congrFun hT y) x
            rw [Matrix.transpose_apply] at this
            rw [this, hdist_symm x y]
      _ ≤ B_u * W := hmul y
      _ = W * B_u := mul_comm _ _
  have hEu_row : ∀ x : E_ext, ∑ y : E_ext, |E_u x y| * Real.exp (γ * dist x y) ≤ ρ_u := by
    intro x
    calc ∑ y : E_ext, |E_u x y| * Real.exp (γ * dist x y)
        ≤ ∑ y : E_ext, Real.exp (-γ * R_win) * (|(A_num * Pi_u) x y| * Real.exp (a * dist x y)) :=
          Finset.sum_le_sum fun y _ => hEu_term_le x y
      _ = Real.exp (-γ * R_win) * ∑ y : E_ext, |(A_num * Pi_u) x y| * Real.exp (a * dist x y) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-γ * R_win) * (W * B_u) := mul_le_mul_of_nonneg_left (hAPi_row x) (Real.exp_pos _).le
      _ = ρ_u := by dsimp only [ρ_u]; ring
  have hEu_col : ∀ y : E_ext, ∑ x : E_ext, |E_u x y| * Real.exp (γ * dist x y) ≤ ρ_u := by
    intro y
    calc ∑ x : E_ext, |E_u x y| * Real.exp (γ * dist x y)
        ≤ ∑ x : E_ext, Real.exp (-γ * R_win) * (|(A_num * Pi_u) x y| * Real.exp (a * dist x y)) :=
          Finset.sum_le_sum fun x _ => hEu_term_le x y
      _ = Real.exp (-γ * R_win) * ∑ x : E_ext, |(A_num * Pi_u) x y| * Real.exp (a * dist x y) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-γ * R_win) * (W * B_u) := mul_le_mul_of_nonneg_left (hAPi_col y) (Real.exp_pos _).le
      _ = ρ_u := by dsimp only [ρ_u]; ring
  exact ⟨hfull_ct, hPi_ct, hEu_zero, hPi_row, hPi_col, hEu_row, hEu_col⟩

/-! ### 2. Exact Single-Term Linear Residual `E_0 - 2 E_s = -(A * E_0ᵀ * A⁻¹)` & Combined `(D.1)` -/

/-- **Exact Single-Term Linear Residual & Sharp Combined Numerical `(D.1)` Budget (`[SharpO4 (5.19)]`):**
for ANY symmetric invertible `A : Matrix V V ℝ`, approximate inverse `P0`, `C_s := (1/2) • (P0 + P0ᵀ)`,
`E0 := A * P0 - 1`, `Es := A * C_s - 1`:
1. Exact algebraic identities:
   `(2 : ℝ) • Es = E0 + A * E0ᵀ * A⁻¹` and **`E0 - (2 : ℝ) • Es = -(A * E0ᵀ * A⁻¹)`**!
2. With weighted `ℓ¹` bounds `W_A` on `A`, `B_0` on `A⁻¹`, `ρ_0` on `E0` and `E0ᵀ` (rate `γ ≥ 0`),
   exponential volume `V_γ`, forcing `‖F_lin‖_∞ ≤ M_F`, `g > 0`, and `η := (1 + W_A * B_0) * ρ_0 / 2 < 1`:
   - `r_lin := (1 / g) • ((E0 - (2 : ℝ) • Es) *ᵥ F_lin)` obeys `|r_lin x| ≤ W_A * B_0 * ρ_0 * M_F / g`
     (single-term linear bound, dropping the redundant `ρ_0` term!),
   - `IsUnit C_s.det` and `P_s := C_s⁻¹` obeys the sharp combined `(D.1)` budget:
     `∑ y, Real.sqrt (|(P_s - A) x y| / 2) + Real.sqrt (|r_lin x| / 2) ≤`
     `  Real.sqrt (W_A * η * V_γ / (2 * (1 - η))) + Real.sqrt (W_A * B_0 * ρ_0 * M_F / (2 * g))`! -/
public theorem single_term_linear_residual_and_combined_D1
    {V : Type*} [Fintype V] [DecidableEq V]
    (dist : V → V → ℝ) (hdist_nn : ∀ x y : V, 0 ≤ dist x y)
    (htri : ∀ x y z : V, dist x z ≤ dist x y + dist y z)
    (A P0 : Matrix V V ℝ) (hA : A.IsHermitian) (hA_unit : IsUnit A.det)
    {γ W_A B_0 ρ_0 V_γ M_F g : ℝ}
    (hγ : 0 ≤ γ) (hWA : 0 ≤ W_A) (hB0 : 0 ≤ B_0) (hρ0 : 0 ≤ ρ_0)
    (hVγ : 0 ≤ V_γ) (hMF : 0 ≤ M_F) (hg : 0 < g)
    (hA_wl1 : ∀ x, ∑ y, |A x y| * Real.exp (γ * dist x y) ≤ W_A)
    (hAinv_wl1 : ∀ x, ∑ y, |A⁻¹ x y| * Real.exp (γ * dist x y) ≤ B_0)
    (hE0_wl1 : ∀ x, ∑ y, |(A * P0 - 1) x y| * Real.exp (γ * dist x y) ≤ ρ_0)
    (hE0T_wl1 : ∀ x, ∑ y, |(A * P0 - 1)ᵀ x y| * Real.exp (γ * dist x y) ≤ ρ_0)
    (hvol : ∀ x, ∑ y, Real.exp (-γ * dist x y) ≤ V_γ)
    (F_lin : V → ℝ) (hF : ∀ x, |F_lin x| ≤ M_F) :
    let C_s : Matrix V V ℝ := (1 / 2 : ℝ) • (P0 + P0ᵀ)
    let E0 : Matrix V V ℝ := A * P0 - 1
    let Es : Matrix V V ℝ := A * C_s - 1
    let η : ℝ := (1 + W_A * B_0) * ρ_0 / 2
    let r_lin : V → ℝ := (1 / g) • ((E0 - (2 : ℝ) • Es) *ᵥ F_lin)
    (2 : ℝ) • Es = E0 + A * E0ᵀ * A⁻¹ ∧
    E0 - (2 : ℝ) • Es = -(A * E0ᵀ * A⁻¹) ∧
    (∀ x, |r_lin x| ≤ W_A * B_0 * ρ_0 * M_F / g) ∧
    (η < 1 →
      IsUnit C_s.det ∧
      ∀ x : V,
        (∑ y : V, Real.sqrt (|(C_s⁻¹ - A) x y| / 2)) + Real.sqrt (|r_lin x| / 2) ≤
          Real.sqrt (W_A * η * V_γ / (2 * (1 - η))) +
            Real.sqrt (W_A * B_0 * ρ_0 * M_F / (2 * g))) := by
  intro C_s E0 Es η r_lin
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hAT : Aᵀ = A := by
    have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hAinvT : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAT]
  -- 1. Exact algebraic identities `2 • Es = E0 + A * E0ᵀ * A⁻¹` and `E0 - 2 • Es = -(A * E0ᵀ * A⁻¹)`
  have hPiT : A * P0ᵀ - 1 = A * E0ᵀ * A⁻¹ := by
    have hsub : P0 - A⁻¹ = A⁻¹ * E0 := by
      dsimp only [E0]; rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAinvA, Matrix.one_mul]
    have hsubT : P0ᵀ - A⁻¹ = E0ᵀ * A⁻¹ := by
      have h := congrArg Matrix.transpose hsub
      rw [Matrix.transpose_sub, Matrix.transpose_mul, hAinvT] at h; exact h
    calc A * P0ᵀ - 1 = A * P0ᵀ - A * A⁻¹ := by rw [hAAinv]
      _ = A * (P0ᵀ - A⁻¹) := (Matrix.mul_sub _ _ _).symm
      _ = A * (E0ᵀ * A⁻¹) := by rw [hsubT]
      _ = A * E0ᵀ * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
  have h2Es : (2 : ℝ) • Es = E0 + A * E0ᵀ * A⁻¹ := by
    have h1 : (2 : ℝ) • Es = (A * P0 - 1) + (A * P0ᵀ - 1) := by
      dsimp only [Es, C_s]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]
      have hsum : ∑ k : V, A i k * ((1 / 2 : ℝ) * (P0 k j + P0ᵀ k j)) =
          (1 / 2 : ℝ) * (∑ k : V, A i k * P0 k j) + (1 / 2 : ℝ) * (∑ k : V, A i k * P0ᵀ k j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]; ring
    rw [h1, hPiT]
  have hlin_mat : E0 - (2 : ℝ) • Es = -(A * E0ᵀ * A⁻¹) := by rw [h2Es]; abel
  -- 2. Weighted `ℓ¹` bound on `A * E0ᵀ * A⁻¹` and single-term linear bound on `r_lin`
  have hAE0T := weighted_l1_mul_le dist htri hγ hWA hρ0 A E0ᵀ hA_wl1 hE0T_wl1
  have hAE0TAinv := weighted_l1_mul_le dist htri hγ (mul_nonneg hWA hρ0) hB0 (A * E0ᵀ) A⁻¹
    hAE0T hAinv_wl1
  have hr_bd : ∀ x : V, |r_lin x| ≤ W_A * B_0 * ρ_0 * M_F / g := by
    intro x
    have hrow : ∑ y : V, |(E0 - (2 : ℝ) • Es) x y| ≤ W_A * B_0 * ρ_0 := by
      rw [hlin_mat]
      have h1 : ∑ y : V, |(-(A * E0ᵀ * A⁻¹)) x y| ≤
          ∑ y : V, |(A * E0ᵀ * A⁻¹) x y| * Real.exp (γ * dist x y) :=
        Finset.sum_le_sum fun y _ => by
          rw [Matrix.neg_apply, abs_neg]
          have he1 : (1 : ℝ) ≤ Real.exp (γ * dist x y) := Real.one_le_exp (mul_nonneg hγ (hdist_nn x y))
          nlinarith [abs_nonneg ((A * E0ᵀ * A⁻¹) x y)]
      exact (h1.trans (hAE0TAinv x)).trans_eq (by ring)
    dsimp only [r_lin]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hg)]
    have hmv : |((E0 - (2 : ℝ) • Es) *ᵥ F_lin) x| ≤ W_A * B_0 * ρ_0 * M_F := by
      calc |∑ y : V, (E0 - (2 : ℝ) • Es) x y * F_lin y|
          ≤ ∑ y : V, |(E0 - (2 : ℝ) • Es) x y * F_lin y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : V, |(E0 - (2 : ℝ) • Es) x y| * |F_lin y| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
        _ ≤ ∑ y : V, |(E0 - (2 : ℝ) • Es) x y| * M_F :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hF y) (abs_nonneg _)
        _ = (∑ y : V, |(E0 - (2 : ℝ) • Es) x y|) * M_F := (Finset.sum_mul _ _ _).symm
        _ ≤ (W_A * B_0 * ρ_0) * M_F := mul_le_mul_of_nonneg_right hrow hMF
    calc (1 / g) * |((E0 - (2 : ℝ) • Es) *ᵥ F_lin) x|
        ≤ (1 / g) * (W_A * B_0 * ρ_0 * M_F) := mul_le_mul_of_nonneg_left hmv (by positivity)
      _ = W_A * B_0 * ρ_0 * M_F / g := by ring
  refine ⟨h2Es, hlin_mat, hr_bd, fun hη_lt => ?_⟩
  -- 3. Combined `(D.1)` bound via `weighted_l1_neumann_inv_sub_one_le`
  have hEs_wl1 : ∀ x : V, ∑ y : V, |Es x y| * Real.exp (γ * dist x y) ≤ η := by
    intro x
    have hEs_eq : Es = (1 / 2 : ℝ) • E0 + (1 / 2 : ℝ) • (A * E0ᵀ * A⁻¹) := by
      ext i j
      have h := congrFun (congrFun h2Es i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h ⊢; linarith
    calc ∑ y : V, |Es x y| * Real.exp (γ * dist x y)
        ≤ ∑ y : V, ((1 / 2 : ℝ) * |E0 x y| + (1 / 2 : ℝ) * |(A * E0ᵀ * A⁻¹) x y|) *
            Real.exp (γ * dist x y) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [hEs_eq]
          change |(1 / 2 : ℝ) * E0 x y + (1 / 2 : ℝ) * (A * E0ᵀ * A⁻¹) x y| ≤ _
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ = (1 / 2 : ℝ) * (∑ y : V, |E0 x y| * Real.exp (γ * dist x y)) +
          (1 / 2 : ℝ) * (∑ y : V, |(A * E0ᵀ * A⁻¹) x y| * Real.exp (γ * dist x y)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (1 / 2 : ℝ) * ρ_0 + (1 / 2 : ℝ) * ((W_A * ρ_0) * B_0) :=
          add_le_add (mul_le_mul_of_nonneg_left (hE0_wl1 x) (by norm_num))
            (mul_le_mul_of_nonneg_left (hAE0TAinv x) (by norm_num))
      _ = η := by dsimp only [η]; ring
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  have hneu := weighted_l1_neumann_inv_sub_one_le dist hdist_nn htri hγ hη_nn hη_lt Es hEs_wl1
  have h1Es : 1 + Es = A * C_s := by dsimp only [Es]; abel
  have hCs_unit : IsUnit C_s.det := by
    have hdet : (1 + Es).det = A.det * C_s.det := by rw [h1Es, Matrix.det_mul]
    have hpu : IsUnit (A.det * C_s.det) := by rw [← hdet]; exact hneu.1
    exact (IsUnit.mul_iff.mp hpu).2
  have hdiff_id : C_s⁻¹ - A = ((1 + Es)⁻¹ - 1) * A := by
    have hPs : C_s⁻¹ = (1 + Es)⁻¹ * A := by
      have h1 : (1 + Es) * C_s⁻¹ = A := by
        rw [h1Es, Matrix.mul_assoc, Matrix.mul_nonsing_inv C_s hCs_unit, Matrix.mul_one]
      calc C_s⁻¹ = 1 * C_s⁻¹ := (Matrix.one_mul _).symm
        _ = ((1 + Es)⁻¹ * (1 + Es)) * C_s⁻¹ := by rw [hneu.2.2.1]
        _ = (1 + Es)⁻¹ * ((1 + Es) * C_s⁻¹) := Matrix.mul_assoc _ _ _
        _ = (1 + Es)⁻¹ * A := by rw [h1]
    rw [Matrix.sub_mul, Matrix.one_mul, ← hPs]
  have hdiff_wl1 : ∀ x : V, ∑ y : V, |(C_s⁻¹ - A) x y| * Real.exp (γ * dist x y) ≤
      (η / (1 - η)) * W_A := by
    intro x; rw [hdiff_id]
    exact weighted_l1_mul_le dist htri hγ (div_nonneg hη_nn (by linarith)) hWA
      ((1 + Es)⁻¹ - 1) A hneu.2.2.2 hA_wl1 x
  have hsq := sqrt_row_sum_le_of_exp_weighted_l1 dist (mul_nonneg (div_nonneg hη_nn (by linarith)) hWA)
    hVγ (C_s⁻¹ - A) hdiff_wl1 hvol
  refine ⟨hCs_unit, fun x => ?_⟩
  have hq : ∑ y : V, Real.sqrt (|(C_s⁻¹ - A) x y| / 2) ≤
      Real.sqrt (W_A * η * V_γ / (2 * (1 - η))) := by
    have hrew : ∑ y : V, Real.sqrt (|(C_s⁻¹ - A) x y| / 2) =
        (1 / Real.sqrt 2) * ∑ y : V, Real.sqrt |(C_s⁻¹ - A) x y| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by
        rw [Real.sqrt_div (abs_nonneg _), one_div, inv_mul_eq_div]
    rw [hrew]
    calc (1 / Real.sqrt 2) * ∑ y : V, Real.sqrt |(C_s⁻¹ - A) x y|
        ≤ (1 / Real.sqrt 2) * Real.sqrt ((η / (1 - η)) * W_A * V_γ) :=
          mul_le_mul_of_nonneg_left (hsq.2 x) (by positivity)
      _ = Real.sqrt ((η / (1 - η)) * W_A * V_γ / 2) := by
          rw [Real.sqrt_div (mul_nonneg (mul_nonneg (div_nonneg hη_nn (by linarith)) hWA) hVγ),
            one_div, inv_mul_eq_div]
      _ = Real.sqrt (W_A * η * V_γ / (2 * (1 - η))) := by
          congr 1; field_simp [(by linarith : (1 - η : ℝ) ≠ 0)]
  have hl : Real.sqrt (|r_lin x| / 2) ≤ Real.sqrt (W_A * B_0 * ρ_0 * M_F / (2 * g)) := by
    refine Real.sqrt_le_sqrt ?_
    have h1 := div_le_div_of_nonneg_right (hr_bd x) (by norm_num : (0 : ℝ) ≤ 2)
    refine h1.trans_eq ?_; ring
  exact add_le_add hq hl

/-! ### 3. Exact `{±1}^k` Symmetric Multilinear Polarization & `k^k / k!` Norm Bound -/

/-- **Exact `{±1}^k` Symmetric Multilinear Polarization Identity & `k^k / k!` Norm Bound
(`[SharpO4 §5.1, §5.5]`):**
for ANY `k ≥ 1`, real normed space `E`, and symmetric `k`-multilinear functional
`T : MultilinearMap ℝ (fun _ : Fin k => E) ℝ`:
1. Exact `{±1}^k` polarization identity (with `sgn b := if b then (1 : ℝ) else -1`):
   `∑ ε : Fin k → Bool, (∏ i, sgn (ε i)) * T (fun _ => ∑ i, sgn (ε i) • v i) = 2 ^ k * (k.factorial : ℝ) * T v`;
2. Convex-balanced admissible-direction bound: if `|T (fun _ => (k : ℝ)⁻¹ • ∑ i, sgn (ε i) • v i)| ≤ C`
   for all `ε : Fin k → Bool`, then `|T v| ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) * C`;
3. Normed-space mixed-partial bound: if `∀ w : E, |T (fun _ => w)| ≤ C * ‖w‖ ^ k` (`0 ≤ C`), then
   `∀ v : Fin k → E, |T v| ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) * C * ∏ i : Fin k, ‖v i‖`! -/
public theorem symmetric_multilinear_polarization_and_norm_bound
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k)
    (T : MultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    (hT_sym : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E), T (v ∘ σ) = T v) :
    let sgn : Bool → ℝ := fun b => if b then 1 else -1
    (∀ v : Fin k → E,
      ∑ ε : Fin k → Bool, (∏ i : Fin k, sgn (ε i)) *
          T (fun _ => ∑ i : Fin k, sgn (ε i) • v i) =
        (2 : ℝ) ^ k * (k.factorial : ℝ) * T v) ∧
    (∀ (v : Fin k → E) (C : ℝ), 0 ≤ C →
      (∀ ε : Fin k → Bool, |T (fun _ => ((k : ℝ)⁻¹) • ∑ i : Fin k, sgn (ε i) • v i)| ≤ C) →
      |T v| ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) * C) ∧
    (∀ (C : ℝ), 0 ≤ C → (∀ w : E, |T (fun _ => w)| ≤ C * ‖w‖ ^ k) →
      ∀ v : Fin k → E, |T v| ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) * C * ∏ i : Fin k, ‖v i‖) := by
  intro sgn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  -- 1. Exact `{±1}^k` polarization identity
  have hpol : ∀ v : Fin k → E,
      ∑ ε : Fin k → Bool, (∏ i : Fin k, sgn (ε i)) *
          T (fun _ => ∑ i : Fin k, sgn (ε i) • v i) =
        (2 : ℝ) ^ k * (k.factorial : ℝ) * T v := by
    intro v
    -- Expand `T (fun _ => ∑ i, sgn (ε i) • v i)` via `MultilinearMap.map_sum_finset`
    have hexp : ∀ ε : Fin k → Bool,
        T (fun _ => ∑ i : Fin k, sgn (ε i) • v i) =
          ∑ f : Fin k → Fin k, (∏ j : Fin k, sgn (ε (f j))) * T (fun j => v (f j)) := by
      intro ε
      have h1 := T.map_sum_finset
        (fun _ (i : Fin k) => sgn (ε i) • v i)
        (fun _ : Fin k => (Finset.univ : Finset (Fin k)))
      rw [h1]
      have hpi : (Fintype.piFinset fun _ : Fin k => (Finset.univ : Finset (Fin k))) = Finset.univ := by
        ext f; simp
      rw [hpi]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact T.map_smul_univ (fun j => sgn (ε (f j))) (fun j => v (f j))
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    -- For each `f : Fin k → Fin k`, evaluate `∑ ε, (∏ i, sgn (ε i)) * (∏ j, sgn (ε (f j)))`
    have hcoeff : ∀ f : Fin k → Fin k,
        (∑ ε : Fin k → Bool, (∏ i : Fin k, sgn (ε i)) * (∏ j : Fin k, sgn (ε (f j)))) =
          if Function.Bijective f then (2 : ℝ) ^ k else 0 := by
      intro f
      let cnt : Fin k → ℕ := fun i => (Finset.univ.filter (fun j : Fin k => f j = i)).card
      have hprod_f : ∀ ε : Fin k → Bool,
          (∏ i : Fin k, sgn (ε i)) * (∏ j : Fin k, sgn (ε (f j))) =
            ∏ i : Fin k, sgn (ε i) ^ (1 + cnt i) := by
        intro ε
        have hfib : ∏ j : Fin k, sgn (ε (f j)) = ∏ i : Fin k, sgn (ε i) ^ cnt i := by
          rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hconst : ∏ j ∈ Finset.univ.filter (fun j : Fin k => f j = i), sgn (ε (f j)) =
              ∏ _j ∈ Finset.univ.filter (fun j : Fin k => f j = i), sgn (ε i) :=
            Finset.prod_congr rfl fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [hj]
          rw [hconst, Finset.prod_const]
        rw [hfib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [pow_add, pow_one]
      simp_rw [hprod_f]
      have hfac_sum : ∑ ε : Fin k → Bool, ∏ i : Fin k, sgn (ε i) ^ (1 + cnt i) =
          ∏ i : Fin k, ∑ b : Bool, sgn b ^ (1 + cnt i) := by
        symm
        exact Fintype.prod_sum (fun (i : Fin k) (b : Bool) => sgn b ^ (1 + cnt i))
      rw [hfac_sum]
      by_cases hbij : Function.Bijective f
      · rw [ite_eq_left hbij]
        have hcnt1 : ∀ i : Fin k, cnt i = 1 := by
          intro i
          obtain ⟨j₀, hj₀⟩ := hbij.2 i
          have hflt : Finset.univ.filter (fun j : Fin k => f j = i) = {j₀} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hbij.1 (h.trans hj₀.symm), fun h => h ▸ hj₀⟩
          dsimp only [cnt]; rw [hflt, Finset.card_singleton]
        calc ∏ i : Fin k, ∑ b : Bool, sgn b ^ (1 + cnt i)
            = ∏ _i : Fin k, (2 : ℝ) := Finset.prod_congr rfl fun i _ => by
                rw [hcnt1 i]; simp [sgn]
          _ = (2 : ℝ) ^ k := by simp
      · rw [ite_eq_right hbij]
        -- Since `f : Fin k → Fin k` is not bijective, it is not surjective, so some `i₀` has `cnt i₀ = 0`!
        have hnot_surj : ¬ Function.Surjective f := fun hsurj =>
          hbij ((Finite.injective_iff_surjective).mpr hsurj |> fun hinj => ⟨hinj, hsurj⟩)
        have hex : ∃ i₀ : Fin k, ∀ j : Fin k, f j ≠ i₀ := by
          by_contra hall
          push Not at hall
          exact hnot_surj hall
        rcases hex with ⟨i₀, hi₀⟩
        have hcnt0 : cnt i₀ = 0 := by
          dsimp only [cnt]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; exact hi₀ j
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [hcnt0]; simp [sgn]
    have hterm_f : ∀ f : Fin k → Fin k,
        (∑ ε : Fin k → Bool,
          (∏ i : Fin k, sgn (ε i)) * ((∏ j : Fin k, sgn (ε (f j))) * T (fun j => v (f j)))) =
        (if Function.Bijective f then (2 : ℝ) ^ k else 0) * T (fun j => v (f j)) := by
      intro f
      have hmul : ∀ ε : Fin k → Bool,
          (∏ i : Fin k, sgn (ε i)) * ((∏ j : Fin k, sgn (ε (f j))) * T (fun j => v (f j))) =
          ((∏ i : Fin k, sgn (ε i)) * (∏ j : Fin k, sgn (ε (f j)))) * T (fun j => v (f j)) :=
        fun _ => by ring
      simp_rw [hmul, ← Finset.sum_mul, hcoeff f]
    simp_rw [hterm_f]
    -- Restrict sum to bijections `Equiv.Perm (Fin k)`, each equal to `2^k * T v` by `hT_sym`!
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter (p := fun f : Fin k → Fin k => Function.Bijective f)]
    have hbij_card : (Finset.univ.filter (fun f : Fin k → Fin k => Function.Bijective f)).card =
        k.factorial := by
      have hcard_perm : Fintype.card (Equiv.Perm (Fin k)) = k.factorial := by
        rw [Fintype.card_perm, Fintype.card_fin]
      rw [← hcard_perm, ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (σ : Equiv.Perm (Fin k)) _ => (σ : Fin k → Fin k)) ?_ ?_ ?_
      · intro σ _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact σ.bijective
      · intro σ₁ _ σ₂ _ h; exact Equiv.ext (congrFun h)
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact ⟨Equiv.ofBijective f hf, Finset.mem_univ _, rfl⟩
    have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin k → Fin k => Function.Bijective f),
        (2 : ℝ) ^ k * T (fun j => v (f j)) = (2 : ℝ) ^ k * T v := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      congr 1
      exact hT_sym (Equiv.ofBijective f hf) v
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hbij_card, nsmul_eq_mul]
    ring
  -- 2. Convex-balanced admissible-direction bound `|T v| ≤ (k^k / k!) * C`
  have hadm : ∀ (v : Fin k → E) (C : ℝ), 0 ≤ C →
      (∀ ε : Fin k → Bool, |T (fun _ => ((k : ℝ)⁻¹) • ∑ i : Fin k, sgn (ε i) • v i)| ≤ C) →
      |T v| ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) * C := by
    intro v C hC hbd
    have hscale : ∀ ε : Fin k → Bool,
        |T (fun _ => ∑ i : Fin k, sgn (ε i) • v i)| ≤ (k : ℝ) ^ k * C := by
      intro ε
      have heq : T (fun _ => ∑ i : Fin k, sgn (ε i) • v i) =
          (k : ℝ) ^ k * T (fun _ => ((k : ℝ)⁻¹) • ∑ i : Fin k, sgn (ε i) • v i) := by
        have h1 := T.map_smul_univ (fun _ : Fin k => (k : ℝ))
          (fun _ : Fin k => ((k : ℝ)⁻¹) • ∑ i : Fin k, sgn (ε i) • v i)
        have h2 : (fun _ : Fin k => (k : ℝ) • (((k : ℝ)⁻¹) • ∑ i : Fin k, sgn (ε i) • v i)) =
            (fun _ : Fin k => ∑ i : Fin k, sgn (ε i) • v i) := by
          ext _; rw [smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
        rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      rw [heq, abs_mul, abs_of_pos (pow_pos hk_pos k)]
      exact mul_le_mul_of_nonneg_left (hbd ε) (pow_nonneg hk_pos.le k)
    have hpol_v := hpol v
    have habs_lhs : |(2 : ℝ) ^ k * (k.factorial : ℝ) * T v| ≤
        (2 : ℝ) ^ k * ((k : ℝ) ^ k * C) := by
      rw [← hpol_v]
      calc |∑ ε : Fin k → Bool, (∏ i : Fin k, sgn (ε i)) *
              T (fun _ => ∑ i : Fin k, sgn (ε i) • v i)|
          ≤ ∑ ε : Fin k → Bool, |(∏ i : Fin k, sgn (ε i)) *
              T (fun _ => ∑ i : Fin k, sgn (ε i) • v i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ε : Fin k → Bool, ((k : ℝ) ^ k * C) := by
            refine Finset.sum_le_sum fun ε _ => ?_
            rw [abs_mul, Finset.abs_prod]
            have hp1 : ∏ i : Fin k, |sgn (ε i)| = 1 := by
              have h1 : ∀ i : Fin k, |sgn (ε i)| = 1 := fun i => by cases ε i <;> simp [sgn]
              simp [h1]
            rw [hp1, one_mul]; exact hscale ε
        _ = (2 : ℝ) ^ k * ((k : ℝ) ^ k * C) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
            push_cast; rfl
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k),
      abs_of_pos hfac_pos] at habs_lhs
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hcancel : (k.factorial : ℝ) * |T v| ≤ (k : ℝ) ^ k * C := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos]; linarith
  -- 3. Normed-space mixed-partial bound `|T v| ≤ (k^k / k!) * C * ∏ ‖v i‖`
  refine ⟨hpol, hadm, fun C hC hdiag v => ?_⟩
  by_cases hzero : ∃ i : Fin k, ‖v i‖ = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    have hprod0 : ∏ i : Fin k, ‖v i‖ = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    rw [hprod0, mul_zero]
    -- Show `|T v| = 0` by scaling slot `i₀` by `t`? Wait: `‖v i₀‖ = 0` in a seminormed space gives
    -- `‖t • v i₀‖ = 0`, so apply `hadm` to `v` rescaled by `t` on slot `i₀`!
    by_contra hlt
    push Not at hlt
    -- For ANY `M > 0`, scale `v' i := if i = i₀ then M • v i₀ else v i`: `T v' = M * T v`,
    -- while `‖∑ sgn (ε i) • v' i‖ ≤ ∑_{i ≠ i₀} ‖v i‖` (independent of `M`!)!
    let S_norm : ℝ := ∑ i : Fin k, ‖v i‖
    let vM : ℝ → Fin k → E := fun M i => if i = i₀ then M • v i₀ else v i
    have hM_bd : ∀ M : ℝ, 0 < M → M * |T v| ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) * (C * S_norm ^ k) := by
      intro M hM
      have hTvM : T (vM M) = M * T v := by
        have hupd : vM M = Function.update v i₀ (M • v i₀) := by
          ext i; by_cases hi : i = i₀ <;> simp [vM, hi]
        rw [hupd, T.map_update_smul, Function.update_eq_self, smul_eq_mul]
      have hsub := hadm (vM M) (C * S_norm ^ k) (mul_nonneg hC (pow_nonneg
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) k)) fun ε => ?_
      · rw [hTvM, abs_mul, abs_of_pos hM] at hsub; exact hsub
      · have hnorm_w : ‖((k : ℝ)⁻¹) • ∑ i : Fin k, sgn (ε i) • vM M i‖ ≤ S_norm := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
          have hsum_le : ‖∑ i : Fin k, sgn (ε i) • vM M i‖ ≤ S_norm := by
            calc ‖∑ i : Fin k, sgn (ε i) • vM M i‖
                ≤ ∑ i : Fin k, ‖sgn (ε i) • vM M i‖ := norm_sum_le _ _
              _ = ∑ i : Fin k, ‖v i‖ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [norm_smul, Real.norm_eq_abs]
                  have hs1 : |sgn (ε i)| = 1 := by cases ε i <;> simp [sgn]
                  rw [hs1, one_mul]
                  by_cases hi : i = i₀
                  · subst hi; simp [vM, norm_smul, hi₀]
                  · simp [vM, hi]
          have hk1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
          have hS_nn : 0 ≤ S_norm := Finset.sum_nonneg fun _ _ => norm_nonneg _
          nlinarith [norm_nonneg (∑ i : Fin k, sgn (ε i) • vM M i)]
        exact (hdiag _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_w k) hC)
    set B0 := ((k : ℝ) ^ k / (k.factorial : ℝ)) * (C * S_norm ^ k)
    have hB0_nn : 0 ≤ B0 := mul_nonneg (by positivity)
      (mul_nonneg hC (pow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) k))
    have hcontra := hM_bd (B0 / |T v| + 1) (by positivity)
    have hval : (B0 / |T v| + 1) * |T v| = B0 + |T v| := by field_simp [hlt.ne']
    linarith
  · push Not at hzero
    have hpos : ∀ i : Fin k, 0 < ‖v i‖ := fun i => lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hzero i))
    let u : Fin k → E := fun i => (‖v i‖)⁻¹ • v i
    have hu_norm : ∀ i : Fin k, ‖u i‖ = 1 := fun i => by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos i)),
        inv_mul_cancel₀ (hpos i).ne']
    have hT_scale : T v = (∏ i : Fin k, ‖v i‖) * T u := by
      have hv_eq : v = fun i => ‖v i‖ • u i := by
        ext i; dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (hpos i).ne', one_smul]
      conv_lhs => rw [hv_eq]
      exact T.map_smul_univ (fun i => ‖v i‖) u
    have hu_bd : |T u| ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) * C := by
      refine hadm u C hC fun ε => ?_
      have hnorm_w : ‖((k : ℝ)⁻¹) • ∑ i : Fin k, sgn (ε i) • u i‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
        have hsum_le : ‖∑ i : Fin k, sgn (ε i) • u i‖ ≤ (k : ℝ) := by
          calc ‖∑ i : Fin k, sgn (ε i) • u i‖
              ≤ ∑ i : Fin k, ‖sgn (ε i) • u i‖ := norm_sum_le _ _
            _ = ∑ _i : Fin k, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [norm_smul, Real.norm_eq_abs, hu_norm i, mul_one]
                cases ε i <;> simp [sgn]
            _ = (k : ℝ) := by simp
        calc (k : ℝ)⁻¹ * ‖∑ i : Fin k, sgn (ε i) • u i‖
            ≤ (k : ℝ)⁻¹ * (k : ℝ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hk_pos.le)
          _ = 1 := inv_mul_cancel₀ hk_pos.ne'
      calc |T (fun _ => ((k : ℝ)⁻¹) • ∑ i : Fin k, sgn (ε i) • u i)|
          ≤ C * ‖((k : ℝ)⁻¹) • ∑ i : Fin k, sgn (ε i) • u i‖ ^ k := hdiag _
        _ ≤ C * 1 ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_w k) hC
        _ = C := by rw [one_pow, mul_one]
    rw [hT_scale, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
    calc (∏ i : Fin k, ‖v i‖) * |T u|
        ≤ (∏ i : Fin k, ‖v i‖) * (((k : ℝ) ^ k / (k.factorial : ℝ)) * C) :=
          mul_le_mul_of_nonneg_left hu_bd (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * C * ∏ i : Fin k, ‖v i‖ := by ring

end PCMMassGap
