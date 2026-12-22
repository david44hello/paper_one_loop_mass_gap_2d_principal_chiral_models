-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.RawHessianAndPrimaryPattern30B
public import PCMMassGap.Proofs.OneResidualWindowAndProfileBound30B
public import PCMMassGap.Proofs.PhysicalTensorWindowAndLocality30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted `ℓ¹` Precision-Difference Decay, Concrete `(D.1)` Square-Root Row Sums & `(5.19)` Edge Opening

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) closing the
exponentially weighted `ℓ¹` path-decay algebra and concrete `(5.19)` edge-opening Lemma D.1/D.2
budget verification of `v1.tex §3` (`[SharpO4 §5.3–§5.5, App D]`):

1. **Weighted `ℓ¹` Matrix Algebra & Square-Root Row-Sum Conversion (`weighted_l1_mul_le`,
   `weighted_l1_neumann_inv_sub_one_le`, `sqrt_row_sum_le_of_exp_weighted_l1`):**
   - For ANY finite index `V`, triangle-inequality distance `dist : V → V → ℝ`, and rate `α ≥ 0`:
     - submultiplicativity of the exponentially weighted `ℓ¹` row norm,
     - exact algebraic Neumann inverse decay `((1 + E)⁻¹ - 1)` with weighted `ℓ¹` norm
       `≤ η / (1 - η)` whenever `E` has weighted `ℓ¹` norm `≤ η < 1` (via `B = -E - E * B`, no
       infinite series!), and
     - Cauchy-Schwarz conversion `∑ y, √|K x y| ≤ √(W_K * V_α)` from weighted `ℓ¹` norm `W_K` and
       exponential volume sum `V_α`!
2. **Concrete Finite-Torus Exponential Decay of `P_s - A_ext` & Exact `(D.1)` Square-Root Row-Sum
   Bound (`physical_symm_window_precision_diff_decay_and_D1_budget`):**
   - On the concrete finite torus `holeExteriorSites m L H_hole` with `A_ext = holeExteriorMatrix`,
     `Pi_ext = holeWindowApproxInv`, `C_s = (Pi_ext + Pi_extᵀ)/2`, `P_s = C_s⁻¹`:
     - proves `E_sym = A_ext * C_s - 1 = (1/2) • E_win + (1/2) • (A_ext * E_winᵀ * A_ext⁻¹)` has
       weighted `ℓ¹` norm `≤ η_sym` decaying as `exp(-(holeCTRate fam / 4) * R_win)`,
     - proves `P_s - A_ext = ((1 + E_sym)⁻¹ - 1) * A_ext` has weighted `ℓ¹` norm
       `≤ W_diff = (η_sym / (1 - η_sym)) * W_A`, entrywise exponential decay
       `|(P_s - A_ext) x y| ≤ W_diff * exp(-(holeCTRate fam / 2) * torusL1Dist (m * L) x.1 y.1)`,
       and exact `(D.1)` square-root row-sum bound
       `∑ y, Real.sqrt (|(P_s - A_ext) x y| / 2) ≤ Real.sqrt (W_diff * V_α / 2)` (decaying as
       `exp(-(holeCTRate fam / 8) * R_win)`, uniform in `m` and `H_hole`)!
3. **Exact `(5.19)` Quadratic + Linear Edge Opening & `(D.1)` / `(D.2)` Verification
   (`recentering_5_19_edge_opening_and_appD_budgets`, `appD_support_log_bound_of_small`):**
   - Factors `Real.exp ((1 / 2) * dotProduct Z (B *ᵥ Z) - dotProduct r Z)` for ANY symmetric `B`
     into `∏_{p ∈ E_quad} (1 + R_quad p Z) * ∏_{i} (1 + R_lin i Z)` with explicit `DependsOnlyOn`,
     exact Appendix D ratio envelopes (`e_quad (i,j) = |B i j| / 2`, `e_lin i = |r i| / 2`), exact
     `(D.1)` coordinate-incidence identity matching the row sum `∑ j, √(|B k j| / 2) + √(|r k| / 2)`,
     and explicit `(D.2)` small-amplitude log threshold!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Exponentially Weighted `ℓ¹` Algebra & Square-Root Row-Sum Bound -/

/-- **Submultiplicativity of Exponentially Weighted `ℓ¹` Matrix Row Norms:**
for any triangle-inequality distance `dist : V → V → ℝ` and rate `α ≥ 0`, if `M₁` has weighted `ℓ¹`
row sums `≤ W₁` and `M₂` has weighted `ℓ¹` row sums `≤ W₂` (`0 ≤ W₁, W₂`), then `M₁ * M₂` has
weighted `ℓ¹` row sums `≤ W₁ * W₂`. -/
public theorem weighted_l1_mul_le {V : Type*} [Fintype V]
    (dist : V → V → ℝ) (htri : ∀ x y z : V, dist x z ≤ dist x y + dist y z)
    {α W₁ W₂ : ℝ} (hα : 0 ≤ α) (_hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂)
    (M₁ M₂ : Matrix V V ℝ)
    (hM₁ : ∀ x : V, ∑ y : V, |M₁ x y| * Real.exp (α * dist x y) ≤ W₁)
    (hM₂ : ∀ y : V, ∑ z : V, |M₂ y z| * Real.exp (α * dist y z) ≤ W₂) :
    ∀ x : V, ∑ z : V, |(M₁ * M₂) x z| * Real.exp (α * dist x z) ≤ W₁ * W₂ := by
  intro x
  have hstep : ∀ z : V, |(M₁ * M₂) x z| * Real.exp (α * dist x z) ≤
      ∑ y : V, (|M₁ x y| * Real.exp (α * dist x y)) * (|M₂ y z| * Real.exp (α * dist y z)) := by
    intro z
    rw [Matrix.mul_apply]
    calc |∑ y : V, M₁ x y * M₂ y z| * Real.exp (α * dist x z)
        ≤ (∑ y : V, |M₁ x y * M₂ y z|) * Real.exp (α * dist x z) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ = ∑ y : V, |M₁ x y| * |M₂ y z| * Real.exp (α * dist x z) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => by rw [abs_mul]
      _ ≤ ∑ y : V, (|M₁ x y| * Real.exp (α * dist x y)) * (|M₂ y z| * Real.exp (α * dist y z)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hexp : Real.exp (α * dist x z) ≤
              Real.exp (α * dist x y) * Real.exp (α * dist y z) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by nlinarith [htri x y z])
          calc |M₁ x y| * |M₂ y z| * Real.exp (α * dist x z)
              ≤ |M₁ x y| * |M₂ y z| * (Real.exp (α * dist x y) * Real.exp (α * dist y z)) :=
                mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = (|M₁ x y| * Real.exp (α * dist x y)) * (|M₂ y z| * Real.exp (α * dist y z)) := by ring
  calc ∑ z : V, |(M₁ * M₂) x z| * Real.exp (α * dist x z)
      ≤ ∑ z : V, ∑ y : V, (|M₁ x y| * Real.exp (α * dist x y)) *
          (|M₂ y z| * Real.exp (α * dist y z)) := Finset.sum_le_sum fun z _ => hstep z
    _ = ∑ y : V, ∑ z : V, (|M₁ x y| * Real.exp (α * dist x y)) *
          (|M₂ y z| * Real.exp (α * dist y z)) := Finset.sum_comm
    _ = ∑ y : V, (|M₁ x y| * Real.exp (α * dist x y)) *
          (∑ z : V, |M₂ y z| * Real.exp (α * dist y z)) :=
        Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ y : V, (|M₁ x y| * Real.exp (α * dist x y)) * W₂ :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hM₂ y)
          (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ = (∑ y : V, |M₁ x y| * Real.exp (α * dist x y)) * W₂ := (Finset.sum_mul _ _ _).symm
    _ ≤ W₁ * W₂ := mul_le_mul_of_nonneg_right (hM₁ x) hW₂

/-- **Weighted `ℓ¹` Neumann Inverse Bound (`(1 + E)⁻¹ - 1`, Algebraic — Zero Infinite Series!):**
if `E : Matrix V V ℝ` has exponentially weighted `ℓ¹` row sums `≤ η < 1` (with `dist ≥ 0`, `α ≥ 0`
and triangle inequality), then `1 + E` is invertible (`IsUnit (1 + E).det`), `(1 + E) * (1 + E)⁻¹ = 1`,
and `B := (1 + E)⁻¹ - 1` has exponentially weighted `ℓ¹` row sums `≤ η / (1 - η)`! -/
public theorem weighted_l1_neumann_inv_sub_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (dist : V → V → ℝ) (hdist_nn : ∀ x y : V, 0 ≤ dist x y)
    (htri : ∀ x y z : V, dist x z ≤ dist x y + dist y z)
    {α η : ℝ} (hα : 0 ≤ α) (hη_nn : 0 ≤ η) (hη_lt : η < 1)
    (E : Matrix V V ℝ)
    (hE : ∀ x : V, ∑ y : V, |E x y| * Real.exp (α * dist x y) ≤ η) :
    IsUnit (1 + E).det ∧
    (1 + E) * (1 + E)⁻¹ = 1 ∧
    (1 + E)⁻¹ * (1 + E) = 1 ∧
    ∀ x : V, ∑ y : V, |((1 + E)⁻¹ - 1) x y| * Real.exp (α * dist x y) ≤ η / (1 - η) := by
  -- 1. Unweighted row sums `≤ η < 1` imply `1 + E` is injective hence invertible!
  have hE_l1 : ∀ x : V, ∑ y : V, |E x y| ≤ η := fun x => by
    have hle : ∑ y : V, |E x y| ≤ ∑ y : V, |E x y| * Real.exp (α * dist x y) :=
      Finset.sum_le_sum fun y _ => by
        have he1 : (1 : ℝ) ≤ Real.exp (α * dist x y) :=
          Real.one_le_exp (mul_nonneg hα (hdist_nn x y))
        nlinarith [abs_nonneg (E x y)]
    exact hle.trans (hE x)
  have hinj : Function.Injective (Matrix.mulVecLin (1 + E)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_cases hne : ∃ x : V, v x ≠ 0
    · exfalso
      have hnonempty : (Finset.univ : Finset V).Nonempty := by
        rcases hne with ⟨x, _⟩; exact ⟨x, Finset.mem_univ x⟩
      obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ (fun x => |v x|) hnonempty
      have hpos : 0 < |v x₀| := by
        rcases hne with ⟨x, hx⟩
        exact lt_of_lt_of_le (abs_pos.mpr hx) (hx₀_max x (Finset.mem_univ x))
      have hv0 : ((1 + E) *ᵥ v) x₀ = 0 := congrFun hv x₀
      have hveq : v x₀ = -(E *ᵥ v) x₀ := by
        have h1 : ((1 + E) *ᵥ v) x₀ = v x₀ + (E *ᵥ v) x₀ := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec]; rfl
        linarith
      have hbd : |v x₀| ≤ η * |v x₀| := by
        calc |v x₀| = |(E *ᵥ v) x₀| := by rw [hveq, abs_neg]
          _ = |∑ y : V, E x₀ y * v y| := rfl
          _ ≤ ∑ y : V, |E x₀ y * v y| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ y : V, |E x₀ y| * |v y| := Finset.sum_congr rfl fun y _ => abs_mul _ _
          _ ≤ ∑ y : V, |E x₀ y| * |v x₀| := Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hx₀_max y (Finset.mem_univ y)) (abs_nonneg _)
          _ = (∑ y : V, |E x₀ y|) * |v x₀| := (Finset.sum_mul _ _ _).symm
          _ ≤ η * |v x₀| := mul_le_mul_of_nonneg_right (hE_l1 x₀) hpos.le
      nlinarith
    · funext x
      by_contra hx
      exact hne ⟨x, hx⟩
  have hunit : IsUnit (1 + E).det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv0⟩
    exact hv_ne (hinj (by rw [Matrix.mulVecLin_apply, hv0, map_zero]))
  have hmulR : (1 + E) * (1 + E)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + E) hunit
  have hmulL : (1 + E)⁻¹ * (1 + E) = 1 := Matrix.nonsing_inv_mul (1 + E) hunit
  refine ⟨hunit, hmulR, hmulL, ?_⟩
  -- 2. Algebraic contraction `B = -E - E * B` gives `S ≤ η + η * S`, hence `S ≤ η / (1 - η)`!
  set B : Matrix V V ℝ := (1 + E)⁻¹ - 1
  have hB_id : B = -E - E * B := by
    have h1 : (1 + E) * B = -E := by
      dsimp only [B]
      rw [Matrix.mul_sub, hmulR, Matrix.mul_one]
      abel
    have h2 : (1 + E) * B = B + E * B := by rw [Matrix.add_mul, Matrix.one_mul]
    rw [h2] at h1
    calc B = (B + E * B) - E * B := by abel
      _ = -E - E * B := by rw [h1]
  by_cases hV : IsEmpty V
  · intro x; exact (hV.false x).elim
  · have hne : (Finset.univ : Finset V).Nonempty :=
      Finset.univ_nonempty_iff.mpr (not_isEmpty_iff.mp hV)
    let rowSum : V → ℝ := fun x => ∑ y : V, |B x y| * Real.exp (α * dist x y)
    obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ rowSum hne
    set S : ℝ := rowSum x₀
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun y _ =>
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hB_le_S : ∀ x : V, ∑ y : V, |B x y| * Real.exp (α * dist x y) ≤ S :=
      fun x => hx₀_max x (Finset.mem_univ x)
    have hEB : ∑ y : V, |(E * B) x₀ y| * Real.exp (α * dist x₀ y) ≤ η * S :=
      weighted_l1_mul_le dist htri hα hη_nn hS_nn E B hE hB_le_S x₀
    have hS_step : S ≤ η + η * S := by
      calc S = ∑ y : V, |(-E - E * B) x₀ y| * Real.exp (α * dist x₀ y) := by
              dsimp only [S, rowSum]; rw [← hB_id]
        _ ≤ ∑ y : V, (|E x₀ y| + |(E * B) x₀ y|) * Real.exp (α * dist x₀ y) := by
              refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              change |-E x₀ y - (E * B) x₀ y| ≤ |E x₀ y| + |(E * B) x₀ y|
              have h1 := abs_sub (-E x₀ y) ((E * B) x₀ y)
              rwa [abs_neg] at h1
        _ = (∑ y : V, |E x₀ y| * Real.exp (α * dist x₀ y)) +
            (∑ y : V, |(E * B) x₀ y| * Real.exp (α * dist x₀ y)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ η + η * S := add_le_add (hE x₀) hEB
    have hS_le : S ≤ η / (1 - η) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - η)]
      nlinarith
    exact fun x => (hB_le_S x).trans hS_le

/-- **Square-Root Row-Sum Bound from Exponentially Weighted `ℓ¹` Decay (`(D.1)` Bridge):**
if `K : Matrix V V ℝ` has exponentially weighted `ℓ¹` row sums `≤ W_K` at rate `α` and the
exponential volume sum obeys `∑ y, exp(-α * dist x y) ≤ V_α`, then for EVERY `x : V`:
1. Entrywise decay: `∀ y, |K x y| ≤ W_K * Real.exp (-α * dist x y)`;
2. Square-root row sum: `∑ y, Real.sqrt |K x y| ≤ Real.sqrt (W_K * V_α)`! -/
public theorem sqrt_row_sum_le_of_exp_weighted_l1 {V : Type*} [Fintype V]
    (dist : V → V → ℝ) {α W_K V_α : ℝ} (hW : 0 ≤ W_K) (_hV : 0 ≤ V_α)
    (K : Matrix V V ℝ)
    (hK : ∀ x : V, ∑ y : V, |K x y| * Real.exp (α * dist x y) ≤ W_K)
    (hvol : ∀ x : V, ∑ y : V, Real.exp (-α * dist x y) ≤ V_α) :
    (∀ x y : V, |K x y| ≤ W_K * Real.exp (-α * dist x y)) ∧
    (∀ x : V, ∑ y : V, Real.sqrt |K x y| ≤ Real.sqrt (W_K * V_α)) := by
  refine ⟨?_, ?_⟩
  · intro x y
    have hterm : |K x y| * Real.exp (α * dist x y) ≤ W_K :=
      (Finset.single_le_sum (f := fun z => |K x z| * Real.exp (α * dist x z))
        (fun z _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        (Finset.mem_univ y)).trans (hK x)
    have hmul := mul_le_mul_of_nonneg_right hterm (Real.exp_pos (-α * dist x y)).le
    have hcancel : Real.exp (α * dist x y) * Real.exp (-α * dist x y) = 1 := by
      rw [← Real.exp_add]; have : α * dist x y + -α * dist x y = 0 := by ring
      rw [this, Real.exp_zero]
    rw [mul_assoc, hcancel, mul_one] at hmul
    exact hmul
  · intro x
    have hrew : ∑ y : V, Real.sqrt |K x y| =
        ∑ y : V, Real.sqrt (|K x y| * Real.exp (α * dist x y)) *
          Real.sqrt (Real.exp (-α * dist x y)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Real.sqrt_mul (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le), mul_assoc,
        ← Real.exp_add]
      have h0 : α * dist x y + -α * dist x y = 0 := by ring
      rw [h0, Real.exp_zero, mul_one]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun y => Real.sqrt (|K x y| * Real.exp (α * dist x y)))
      (fun y => Real.sqrt (Real.exp (-α * dist x y)))
    have hs1 : ∑ y : V, Real.sqrt (|K x y| * Real.exp (α * dist x y)) ^ 2 =
        ∑ y : V, |K x y| * Real.exp (α * dist x y) :=
      Finset.sum_congr rfl fun y _ => Real.sq_sqrt (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    have hs2 : ∑ y : V, Real.sqrt (Real.exp (-α * dist x y)) ^ 2 =
        ∑ y : V, Real.exp (-α * dist x y) :=
      Finset.sum_congr rfl fun y _ => Real.sq_sqrt (Real.exp_pos _).le
    rw [hs1, hs2] at hcs
    have hsq : (∑ y : V, Real.sqrt |K x y|) ^ 2 ≤ W_K * V_α := by
      rw [hrew]
      exact hcs.trans (mul_le_mul (hK x) (hvol x)
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hW)
    calc ∑ y : V, Real.sqrt |K x y|
        = Real.sqrt ((∑ y : V, Real.sqrt |K x y|) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)).symm
      _ ≤ Real.sqrt (W_K * V_α) := Real.sqrt_le_sqrt hsq

/-! ### 2. Concrete Finite-Torus Exponential Decay of `P_s - A_ext` & Exact `(D.1)` Row-Sum Bound -/

/-- **Concrete Finite-Torus Exponential Decay of `P_s - A_ext` & Exact `(D.1)` Square-Root Row-Sum
Bound (`[SharpO4 §5.3–§5.5, App D]`):**
on `E_ext = {z // z ∈ holeExteriorSites m L H_hole}` with `A_ext = holeExteriorMatrix fam h m H_hole`,
`Pi_ext = holeWindowApproxInv fam h m H_hole R_win`, `C_s = (1/2) • (Pi_ext + Pi_extᵀ)`, and
`P_s = C_s⁻¹`:
with `α := holeCTRate fam / 2`, `W_A := famKExpConst fam + Real.exp 1`,
`V_α := (2 / (1 - Real.exp (-α))) ^ 2`, `V_half := (2 / (1 - Real.exp (-(α / 2)))) ^ 2`,
`W_inv := (2 / holePrecLowerConst L) * V_α`,
`η_win := (2 / holePrecLowerConst L) * W_A * V_half * Real.exp (-(α / 2) * R_win)`, and
`η_sym := ((1 + W_A * W_inv) / 2) * η_win`:
1. The symmetrized window residual `E_sym := A_ext * C_s - 1` satisfies
   `∀ x, ∑ y, |E_sym x y| * Real.exp (α * torusL1Dist (m * L) x.1 y.1) ≤ η_sym`.
2. Whenever `η_sym < 1`, `C_s` is invertible (`IsUnit C_s.det`), `P_s - A_ext = ((1 + E_sym)⁻¹ - 1) * A_ext`,
   and with `W_diff := (η_sym / (1 - η_sym)) * W_A`:
   - `∀ x, ∑ y, |(P_s - A_ext) x y| * Real.exp (α * torusL1Dist (m * L) x.1 y.1) ≤ W_diff`,
   - `∀ x y, |(P_s - A_ext) x y| ≤ W_diff * Real.exp (-α * torusL1Dist (m * L) x.1 y.1)`,
   - **Exact `(D.1)` square-root row-sum bound** (decaying as `exp(-(holeCTRate fam / 8) * R_win)`,
     uniform in `m` and `H_hole`!):
     `∀ x, ∑ y, Real.sqrt (|(P_s - A_ext) x y| / 2) ≤ Real.sqrt (W_diff * V_α / 2)`! -/
public theorem physical_symm_window_precision_diff_decay_and_D1_budget
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win) :
    let α : ℝ := holeCTRate fam / 2
    let W_A : ℝ := famKExpConst fam + Real.exp 1
    let V_α : ℝ := (2 / (1 - Real.exp (-α))) ^ 2
    let V_half : ℝ := (2 / (1 - Real.exp (-(α / 2)))) ^ 2
    let W_inv : ℝ := (2 / holePrecLowerConst L) * V_α
    let η_win : ℝ := (2 / holePrecLowerConst L) * W_A * V_half * Real.exp (-(α / 2) * R_win)
    let η_sym : ℝ := ((1 + W_A * W_inv) / 2) * η_win
    let A_ext := holeExteriorMatrix fam h m H_hole
    let Pi_ext := holeWindowApproxInv fam h m H_hole R_win
    let C_s := (1 / 2 : ℝ) • (Pi_ext + Pi_extᵀ)
    let E_sym := A_ext * C_s - 1
    let P_s := C_s⁻¹
    (∀ x, ∑ y, |E_sym x y| * Real.exp (α * torusL1Dist (m * L) x.1 y.1) ≤ η_sym) ∧
    (η_sym < 1 →
      let W_diff : ℝ := (η_sym / (1 - η_sym)) * W_A
      IsUnit C_s.det ∧
      C_s * P_s = 1 ∧ P_s * C_s = 1 ∧
      (∀ x, ∑ y, |(P_s - A_ext) x y| * Real.exp (α * torusL1Dist (m * L) x.1 y.1) ≤ W_diff) ∧
      (∀ x y, |(P_s - A_ext) x y| ≤ W_diff * Real.exp (-α * torusL1Dist (m * L) x.1 y.1)) ∧
      (∀ x, ∑ y, Real.sqrt (|(P_s - A_ext) x y| / 2) ≤ Real.sqrt (W_diff * V_α / 2))) := by
  intro α W_A V_α V_half W_inv η_win η_sym A_ext Pi_ext C_s E_sym P_s
  let E_ext := {z // z ∈ holeExteriorSites m L H_hole}
  let dist : E_ext → E_ext → ℝ := fun x y => torusL1Dist (m * L) x.1 y.1
  have hdist_nn : ∀ x y : E_ext, 0 ≤ dist x y := fun x y => torusL1Dist_nonneg (m * L) x.1 y.1
  have hdist_symm : ∀ x y : E_ext, dist x y = dist y x := fun x y => torusL1Dist_symm (m * L) x.1 y.1
  have hdist_tri : ∀ x y z : E_ext, dist x z ≤ dist x y + dist y z :=
    fun x y z => torusL1Dist_triangle (m * L) x.1 y.1 z.1
  have hCT_pos : 0 < holeCTRate fam := holeCTRate_pos hL fam
  have hα_pos : 0 < α := half_pos hCT_pos
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hWA_nn : 0 ≤ W_A := by
    dsimp only [W_A]
    have h0 : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
    linarith only [h0, Real.exp_pos 1]
  have hVα_nn : 0 ≤ V_α := sq_nonneg _
  have hVhalf_nn : 0 ≤ V_half := sq_nonneg _
  have hWinv_nn : 0 ≤ W_inv := mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hVα_nn
  have hηwin_nn : 0 ≤ η_win := by
    dsimp only [η_win]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hWA_nn) hVhalf_nn)
      (Real.exp_pos _).le
  have hηsym_nn : 0 ≤ η_sym := by
    dsimp only [η_sym]
    have h1 : 0 ≤ (1 + W_A * W_inv) / 2 := by nlinarith [mul_nonneg hWA_nn hWinv_nn]
    exact mul_nonneg h1 hηwin_nn
  -- Spectral & inverse properties of `A_ext`
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  have hpd := pd_shift_invertible_and_bounds A_ext hsp.1 (holePrecLowerConst L)
    (holePrecUpperConst fam) 0 hc_pos le_rfl hsp.2.1 hsp.2.2.1
  simp only [zero_smul, add_zero] at hpd
  have hA_unit : IsUnit A_ext.det := hpd.1
  have hAAinv : A_ext * A_ext⁻¹ = 1 := hpd.2.1
  have hAinvA : A_ext⁻¹ * A_ext = 1 := hpd.2.2.1
  have hAinvT : A_ext⁻¹ᵀ = A_ext⁻¹ := by
    have := hpd.2.2.2.1.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  -- Volume sums on `E_ext` via `RawHessianAndPrimaryPattern30B.torus_exp_l1_sum_le`
  have hvol_ext : ∀ r : ℝ, 0 < r → ∀ x : E_ext,
      ∑ y : E_ext, Real.exp (-r * dist x y) ≤ (2 / (1 - Real.exp (-r))) ^ 2 := by
    intro r hr x
    change ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
      Real.exp (-r * torusL1Dist (m * L) x.1 y.1) ≤ _
    rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
      (fun z => Real.exp (-r * torusL1Dist (m * L) x.1 z))]
    exact (Finset.sum_le_univ_sum_of_nonneg fun z => (Real.exp_pos _).le).trans
      (torus_exp_l1_sum_le (m * L) x.1 hr)
  have hvol_α : ∀ x : E_ext, ∑ y : E_ext, Real.exp (-α * dist x y) ≤ V_α :=
    hvol_ext α hα_pos
  have hvol_half : ∀ x : E_ext, ∑ y : E_ext, Real.exp (-(α / 2) * dist x y) ≤ V_half :=
    hvol_ext (α / 2) (half_pos hα_pos)
  -- 1. Weighted `ℓ¹` bound on `A_ext` at rate `α = holeCTRate fam / 2`
  have hA_wl1 : ∀ x : E_ext, ∑ y : E_ext, |A_ext x y| * Real.exp (α * dist x y) ≤ W_A := by
    intro x
    have hle : ∑ y : E_ext, |A_ext x y| * Real.exp (α * dist x y) ≤
        ∑ y : E_ext, |A_ext x y| * Real.exp (holeCTRate fam * dist x y) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by dsimp only [α]; nlinarith [hCT_pos, hdist_nn x y])) (abs_nonneg _)
    refine hle.trans ?_
    change ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
        |torusCondPrec fam h m x.1 z.1| * Real.exp (holeCTRate fam * torusL1Dist (m * L) x.1 z.1) ≤ _
    rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
      (fun z => |torusCondPrec fam h m x.1 z| * Real.exp (holeCTRate fam * torusL1Dist (m * L) x.1 z))]
    exact (Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
      (torusCondPrec_exp_row_sum_le hL fam h m x.1)
  -- 2. Weighted `ℓ¹` bound on `A_ext⁻¹` at rate `α = holeCTRate fam / 2`
  have hAinv_wl1 : ∀ x : E_ext, ∑ y : E_ext, |A_ext⁻¹ x y| * Real.exp (α * dist x y) ≤ W_inv := by
    intro x
    calc ∑ y : E_ext, |A_ext⁻¹ x y| * Real.exp (α * dist x y)
        ≤ ∑ y : E_ext, ((2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * dist x y)) *
            Real.exp (α * dist x y) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hct := hole_exterior_combes_thomas_decay hL fam hL_hist h m H_hole 0 le_rfl x y
          simpa only [zero_smul, add_zero] using hct
      _ = (2 / holePrecLowerConst L) * ∑ y : E_ext, Real.exp (-α * dist x y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_assoc, ← Real.exp_add]
          congr 2; dsimp only [α]; ring
      _ ≤ (2 / holePrecLowerConst L) * V_α :=
          mul_le_mul_of_nonneg_left (hvol_α x) (div_nonneg (by norm_num) hc_pos.le)
  -- 3. Entrywise and weighted `ℓ¹` row/col bounds on `E_win = A_ext * Pi_ext - 1`
  set E_win : Matrix E_ext E_ext ℝ := A_ext * Pi_ext - 1
  have hEwin_entry : ∀ y x : E_ext,
      |E_win y x| ≤
        if dist y x ≤ R_win then 0
        else (2 / holePrecLowerConst L) * W_A * Real.exp (-holeCTRate fam * dist y x) := by
    intro y x
    by_cases hd : dist y x ≤ R_win
    · rw [ite_eq_left hd]
      have hx_in : x ∈ holeExtWindow m L H_hole R_win x := by
        simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and, torusL1Dist_self]
        exact hR
      have hy_in : y ∈ holeExtWindow m L H_hole R_win x := by
        simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [torusL1Dist_symm]; exact hd
      have h0 := principal_window_inv_residual_vanishes A_ext hsp.1 (holePrecLowerConst L)
        hc_pos hsp.2.1 (holeExtWindow m L H_hole R_win) x y hx_in hy_in
      change |(A_ext * Pi_ext - 1) y x| ≤ 0
      unfold Pi_ext holeWindowApproxInv
      rw [h0, abs_zero]
    · rw [ite_eq_right hd]
      have hne : y ≠ x := fun heq => hd (by rw [heq]; dsimp only [dist]; rw [torusL1Dist_self]; exact hR)
      change |(A_ext * Pi_ext - 1) y x| ≤ _
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
        ite_eq_right hne, sub_zero]
      calc |∑ z : E_ext, A_ext y z * Pi_ext z x|
          ≤ ∑ z : E_ext, |A_ext y z| * |Pi_ext z x| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by rw [abs_mul])
        _ ≤ ∑ z : E_ext, ((2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * dist y x)) *
              (|A_ext y z| * Real.exp (holeCTRate fam * dist y z)) := by
            refine Finset.sum_le_sum fun z _ => ?_
            have hPi := holeWindowApproxInv_decay hL fam hL_hist h m H_hole R_win z x
            have htri := hdist_tri y z x
            have hexp : Real.exp (-holeCTRate fam * dist z x) ≤
                Real.exp (-holeCTRate fam * dist y x) * Real.exp (holeCTRate fam * dist y z) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hCT_pos, htri])
            calc |A_ext y z| * |Pi_ext z x|
                ≤ |A_ext y z| * ((2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * dist z x)) :=
                  mul_le_mul_of_nonneg_left hPi (abs_nonneg _)
              _ ≤ |A_ext y z| * ((2 / holePrecLowerConst L) *
                    (Real.exp (-holeCTRate fam * dist y x) * Real.exp (holeCTRate fam * dist y z))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hexp (div_nonneg (by norm_num) hc_pos.le))
                    (abs_nonneg _)
              _ = _ := by ring
        _ = ((2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * dist y x)) *
              ∑ z : E_ext, |A_ext y z| * Real.exp (holeCTRate fam * dist y z) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((2 / holePrecLowerConst L) * Real.exp (-holeCTRate fam * dist y x)) * W_A := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) (Real.exp_pos _).le)
            change ∑ z : {z // z ∈ holeExteriorSites m L H_hole},
              |torusCondPrec fam h m y.1 z.1| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z.1) ≤ _
            rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
              (fun z => |torusCondPrec fam h m y.1 z| * Real.exp (holeCTRate fam * torusL1Dist (m * L) y.1 z))]
            exact (Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
              (torusCondPrec_exp_row_sum_le hL fam h m y.1)
        _ = (2 / holePrecLowerConst L) * W_A * Real.exp (-holeCTRate fam * dist y x) := by ring
  have hEwin_term_wl1 : ∀ y x : E_ext,
      |E_win y x| * Real.exp (α * dist y x) ≤
        ((2 / holePrecLowerConst L) * W_A * Real.exp (-(α / 2) * R_win)) *
          Real.exp (-(α / 2) * dist y x) := by
    intro y x
    have hpt := hEwin_entry y x
    by_cases hd : dist y x ≤ R_win
    · rw [ite_eq_left hd] at hpt
      have h0 : |E_win y x| = 0 := le_antisymm hpt (abs_nonneg _)
      rw [h0, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hWA_nn)
        (Real.exp_pos _).le) (Real.exp_pos _).le
    · rw [ite_eq_right hd] at hpt
      have hgt : R_win < dist y x := lt_of_not_ge hd
      calc |E_win y x| * Real.exp (α * dist y x)
          ≤ ((2 / holePrecLowerConst L) * W_A * Real.exp (-holeCTRate fam * dist y x)) *
              Real.exp (α * dist y x) := mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
        _ = (2 / holePrecLowerConst L) * W_A * Real.exp (-α * dist y x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [α]; ring
        _ ≤ (2 / holePrecLowerConst L) * W_A *
              (Real.exp (-(α / 2) * R_win) * Real.exp (-(α / 2) * dist y x)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hWA_nn)
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hα_pos, hgt])
        _ = _ := by ring
  have hEwin_wl1 : ∀ y : E_ext, ∑ x : E_ext, |E_win y x| * Real.exp (α * dist y x) ≤ η_win := by
    intro y
    calc ∑ x : E_ext, |E_win y x| * Real.exp (α * dist y x)
        ≤ ∑ x : E_ext, ((2 / holePrecLowerConst L) * W_A * Real.exp (-(α / 2) * R_win)) *
            Real.exp (-(α / 2) * dist y x) := Finset.sum_le_sum fun x _ => hEwin_term_wl1 y x
      _ = ((2 / holePrecLowerConst L) * W_A * Real.exp (-(α / 2) * R_win)) *
            ∑ x : E_ext, Real.exp (-(α / 2) * dist y x) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 / holePrecLowerConst L) * W_A * Real.exp (-(α / 2) * R_win)) * V_half :=
          mul_le_mul_of_nonneg_left (hvol_half y)
            (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hWA_nn) (Real.exp_pos _).le)
      _ = η_win := by dsimp only [η_win]; ring
  have hEwinT_wl1 : ∀ x : E_ext, ∑ y : E_ext, |E_winᵀ x y| * Real.exp (α * dist x y) ≤ η_win := by
    intro x
    calc ∑ y : E_ext, |E_winᵀ x y| * Real.exp (α * dist x y)
        = ∑ y : E_ext, |E_win y x| * Real.exp (α * dist y x) :=
          Finset.sum_congr rfl fun y _ => by rw [Matrix.transpose_apply, hdist_symm x y]
      _ ≤ ∑ y : E_ext, ((2 / holePrecLowerConst L) * W_A * Real.exp (-(α / 2) * R_win)) *
            Real.exp (-(α / 2) * dist y x) := Finset.sum_le_sum fun y _ => hEwin_term_wl1 y x
      _ = ((2 / holePrecLowerConst L) * W_A * Real.exp (-(α / 2) * R_win)) *
            ∑ y : E_ext, Real.exp (-(α / 2) * dist x y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [hdist_symm y x]
      _ ≤ ((2 / holePrecLowerConst L) * W_A * Real.exp (-(α / 2) * R_win)) * V_half :=
          mul_le_mul_of_nonneg_left (hvol_half x)
            (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hWA_nn) (Real.exp_pos _).le)
      _ = η_win := by dsimp only [η_win]; ring
  -- 4. Exact identity `E_sym = (1/2) • E_win + (1/2) • (A_ext * E_winᵀ * A_ext⁻¹)` & weighted `ℓ¹` bound
  have hEsym_id : E_sym = (1 / 2 : ℝ) • E_win + (1 / 2 : ℝ) • (A_ext * E_winᵀ * A_ext⁻¹) := by
    have hPiT : A_ext * Pi_extᵀ - 1 = A_ext * E_winᵀ * A_ext⁻¹ := by
      have hsub : Pi_ext - A_ext⁻¹ = A_ext⁻¹ * E_win := by
        dsimp only [E_win]
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAinvA, Matrix.one_mul]
      have hsubT : Pi_extᵀ - A_ext⁻¹ = E_winᵀ * A_ext⁻¹ := by
        have h := congrArg Matrix.transpose hsub
        rw [Matrix.transpose_sub, Matrix.transpose_mul, hAinvT] at h
        exact h
      calc A_ext * Pi_extᵀ - 1 = A_ext * Pi_extᵀ - A_ext * A_ext⁻¹ := by rw [hAAinv]
        _ = A_ext * (Pi_extᵀ - A_ext⁻¹) := (Matrix.mul_sub _ _ _).symm
        _ = A_ext * (E_winᵀ * A_ext⁻¹) := by rw [hsubT]
        _ = A_ext * E_winᵀ * A_ext⁻¹ := (Matrix.mul_assoc _ _ _).symm
    have h1 : E_sym = (1 / 2 : ℝ) • (A_ext * Pi_ext - 1) + (1 / 2 : ℝ) • (A_ext * Pi_extᵀ - 1) := by
      dsimp only [E_sym, C_s]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        smul_eq_mul]
      have hsum : ∑ k : E_ext, A_ext i k * ((1 / 2 : ℝ) * (Pi_ext k j + Pi_extᵀ k j)) =
          (1 / 2 : ℝ) * (∑ k : E_ext, A_ext i k * Pi_ext k j) +
          (1 / 2 : ℝ) * (∑ k : E_ext, A_ext i k * Pi_extᵀ k j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]; ring
    rw [h1, hPiT]
  have hAEwinT : ∀ x : E_ext, ∑ y : E_ext, |(A_ext * E_winᵀ) x y| * Real.exp (α * dist x y) ≤ W_A * η_win :=
    weighted_l1_mul_le dist hdist_tri hα_pos.le hWA_nn hηwin_nn A_ext E_winᵀ hA_wl1 hEwinT_wl1
  have hAEwinTAinv : ∀ x : E_ext,
      ∑ y : E_ext, |(A_ext * E_winᵀ * A_ext⁻¹) x y| * Real.exp (α * dist x y) ≤ (W_A * η_win) * W_inv :=
    weighted_l1_mul_le dist hdist_tri hα_pos.le (mul_nonneg hWA_nn hηwin_nn) hWinv_nn
      (A_ext * E_winᵀ) A_ext⁻¹ hAEwinT hAinv_wl1
  have hEsym_wl1 : ∀ x : E_ext, ∑ y : E_ext, |E_sym x y| * Real.exp (α * dist x y) ≤ η_sym := by
    intro x
    calc ∑ y : E_ext, |E_sym x y| * Real.exp (α * dist x y)
        ≤ ∑ y : E_ext, ((1 / 2 : ℝ) * |E_win x y| +
            (1 / 2 : ℝ) * |(A_ext * E_winᵀ * A_ext⁻¹) x y|) * Real.exp (α * dist x y) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [hEsym_id]
          change |(1 / 2 : ℝ) * E_win x y + (1 / 2 : ℝ) * (A_ext * E_winᵀ * A_ext⁻¹) x y| ≤ _
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ = (1 / 2 : ℝ) * (∑ y : E_ext, |E_win x y| * Real.exp (α * dist x y)) +
          (1 / 2 : ℝ) * (∑ y : E_ext, |(A_ext * E_winᵀ * A_ext⁻¹) x y| * Real.exp (α * dist x y)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (1 / 2 : ℝ) * η_win + (1 / 2 : ℝ) * ((W_A * η_win) * W_inv) :=
          add_le_add (mul_le_mul_of_nonneg_left (hEwin_wl1 x) (by norm_num))
            (mul_le_mul_of_nonneg_left (hAEwinTAinv x) (by norm_num))
      _ = η_sym := by dsimp only [η_sym]; ring
  refine ⟨hEsym_wl1, fun hη_lt => ?_⟩
  -- 5. Neumann inversion of `1 + E_sym = A_ext * C_s` and weighted `ℓ¹` decay of `P_s - A_ext`!
  set W_diff : ℝ := (η_sym / (1 - η_sym)) * W_A
  have hWdiff_nn : 0 ≤ W_diff := mul_nonneg (div_nonneg hηsym_nn (by linarith)) hWA_nn
  have hneu := weighted_l1_neumann_inv_sub_one_le dist hdist_nn hdist_tri hα_pos.le hηsym_nn hη_lt
    E_sym hEsym_wl1
  have h1E_eq : 1 + E_sym = A_ext * C_s := by dsimp only [E_sym]; abel
  have hCs_unit : IsUnit C_s.det := by
    have hdet_eq : (1 + E_sym).det = A_ext.det * C_s.det := by rw [h1E_eq, Matrix.det_mul]
    have hprod_unit : IsUnit (A_ext.det * C_s.det) := by rw [← hdet_eq]; exact hneu.1
    exact (IsUnit.mul_iff.mp hprod_unit).2
  have hCsPs : C_s * P_s = 1 := Matrix.mul_nonsing_inv C_s hCs_unit
  have hPsCs : P_s * C_s = 1 := Matrix.nonsing_inv_mul C_s hCs_unit
  -- Exact identity `P_s - A_ext = ((1 + E_sym)⁻¹ - 1) * A_ext`!
  have hPs_eq : P_s = (1 + E_sym)⁻¹ * A_ext := by
    have h1 : (1 + E_sym) * P_s = A_ext := by rw [h1E_eq, Matrix.mul_assoc, hCsPs, Matrix.mul_one]
    calc P_s = 1 * P_s := (Matrix.one_mul _).symm
      _ = ((1 + E_sym)⁻¹ * (1 + E_sym)) * P_s := by rw [hneu.2.2.1]
      _ = (1 + E_sym)⁻¹ * ((1 + E_sym) * P_s) := Matrix.mul_assoc _ _ _
      _ = (1 + E_sym)⁻¹ * A_ext := by rw [h1]
  have hdiff_id : P_s - A_ext = ((1 + E_sym)⁻¹ - 1) * A_ext := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← hPs_eq]
  have hdiff_wl1 : ∀ x : E_ext,
      ∑ y : E_ext, |(P_s - A_ext) x y| * Real.exp (α * dist x y) ≤ W_diff := by
    intro x
    rw [hdiff_id]
    exact weighted_l1_mul_le dist hdist_tri hα_pos.le (div_nonneg hηsym_nn (by linarith)) hWA_nn
      ((1 + E_sym)⁻¹ - 1) A_ext hneu.2.2.2 hA_wl1 x
  have hsq_conv := sqrt_row_sum_le_of_exp_weighted_l1 dist hWdiff_nn hVα_nn (P_s - A_ext)
    hdiff_wl1 hvol_α
  refine ⟨hCs_unit, hCsPs, hPsCs, hdiff_wl1, hsq_conv.1, fun x => ?_⟩
  have hrew : ∑ y : E_ext, Real.sqrt (|(P_s - A_ext) x y| / 2) =
      (1 / Real.sqrt 2) * ∑ y : E_ext, Real.sqrt |(P_s - A_ext) x y| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by
      rw [Real.sqrt_div (abs_nonneg _), one_div, inv_mul_eq_div]
  rw [hrew]
  calc (1 / Real.sqrt 2) * ∑ y : E_ext, Real.sqrt |(P_s - A_ext) x y|
      ≤ (1 / Real.sqrt 2) * Real.sqrt (W_diff * V_α) :=
        mul_le_mul_of_nonneg_left (hsq_conv.2 x) (by positivity)
    _ = Real.sqrt (W_diff * V_α / 2) := by
        rw [Real.sqrt_div (mul_nonneg hWdiff_nn hVα_nn), one_div, inv_mul_eq_div]

/-! ### 3. Exact `(5.19)` Quadratic + Linear Edge Opening & `(D.1)` / `(D.2)` Verification -/

/-- **Explicit `(D.2)` Support-Size Log Threshold (`[SharpO4 App D]`):**
for any `c_* > 0`, support cardinality `s : ℕ`, and `0 < e ≤ Real.exp (-4 * (2 + 4 * c_* * s))`,
`(2 + 4 * c_* * (s : ℝ)) * Real.sqrt e ≤ (1 / 4 : ℝ) * Real.log (1 / e)`! -/
public theorem appD_support_log_bound_of_small {c_star e : ℝ} {s : ℕ}
    (hc_pos : 0 < c_star) (he_pos : 0 < e)
    (he_le : e ≤ Real.exp (-4 * (2 + 4 * c_star * (s : ℝ)))) :
    (2 + 4 * c_star * (s : ℝ)) * Real.sqrt e ≤ (1 / 4 : ℝ) * Real.log (1 / e) := by
  have hM_pos : 0 < 2 + 4 * c_star * (s : ℝ) := by positivity
  have he_le1 : e ≤ 1 := he_le.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hsqrt_le1 : Real.sqrt e ≤ 1 := by
    calc Real.sqrt e ≤ Real.sqrt 1 := Real.sqrt_le_sqrt he_le1
      _ = 1 := Real.sqrt_one
  have hlog_ge : 4 * (2 + 4 * c_star * (s : ℝ)) ≤ Real.log (1 / e) := by
    have hinv : Real.exp (4 * (2 + 4 * c_star * (s : ℝ))) ≤ 1 / e := by
      rw [le_div_iff₀ he_pos]
      have h1 := mul_le_mul_of_nonneg_left he_le (Real.exp_pos (4 * (2 + 4 * c_star * (s : ℝ)))).le
      rw [← Real.exp_add] at h1
      have h0 : 4 * (2 + 4 * c_star * (s : ℝ)) + -4 * (2 + 4 * c_star * (s : ℝ)) = 0 := by ring
      rw [h0, Real.exp_zero] at h1
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hinv
    rwa [Real.log_exp] at hlog
  calc (2 + 4 * c_star * (s : ℝ)) * Real.sqrt e
      ≤ (2 + 4 * c_star * (s : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsqrt_le1 hM_pos.le
    _ = 2 + 4 * c_star * (s : ℝ) := mul_one _
    _ ≤ (1 / 4 : ℝ) * Real.log (1 / e) := by linarith

/-- **Exact `(5.19)` Quadratic + Linear Edge Opening, Coordinate Locality & `(D.1)` Incidence Identity
(`[SharpO4 (5.19), §5.5, App D]`):**
for ANY symmetric matrix `B : Matrix (Fin D) (Fin D) ℝ` (`|B i j| ≤ 2`) and linear residual vector
`r : Fin D → ℝ` (`|r i| ≤ 2`), let `E_quad := Finset.univ.filter (fun p : Fin D × Fin D => p.1 ≤ p.2)`,
`R_quad p Z := if p.1 = p.2 then exp((1/2) * (B p.1 p.1 * Z p.1 ^ 2)) - 1 else exp((1/2) * ((2 * B p.1 p.2) * Z p.1 * Z p.2)) - 1`,
`R_lin i Z := exp(-(r i * Z i)) - 1`:
1. Exact product factorization:
   `Real.exp ((1 / 2) * dotProduct Z (B *ᵥ Z) - dotProduct r Z) = (∏ p ∈ E_quad, (1 + R_quad p Z)) * (∏ i : Fin D, (1 + R_lin i Z))`.
2. Every quadratic edge `p ∈ E_quad` obeys `DependsOnlyOn {p.1, p.2} (R_quad p)` and exact
   Appendix D ratio envelope with `e_quad p = |B p.1 p.2| / 2`.
3. Every linear edge `i : Fin D` obeys `DependsOnlyOn {i} (R_lin i)` and exact Appendix D ratio
   envelope with `e_lin i = |r i| / 2`.
4. Exact `(D.1)` coordinate-incidence identity for every coordinate `k : Fin D`:
   `(∑ p ∈ E_quad.filter (fun p => k ∈ ({p.1, p.2} : Finset (Fin D))), √(|B p.1 p.2| / 2)) + √(|r k| / 2) = (∑ j : Fin D, √(|B k j| / 2)) + √(|r k| / 2)`! -/
public theorem recentering_5_19_edge_opening_and_appD_budgets {D : ℕ}
    (B : Matrix (Fin D) (Fin D) ℝ) (hB_herm : B.IsHermitian)
    (r : Fin D → ℝ)
    (hB_le : ∀ i j : Fin D, |B i j| ≤ 2) (hr_le : ∀ i : Fin D, |r i| ≤ 2) :
    let E_quad : Finset (Fin D × Fin D) := Finset.univ.filter (fun p => p.1 ≤ p.2)
    let R_quad : Fin D × Fin D → (Fin D → ℝ) → ℝ := fun p Z =>
      if p.1 = p.2 then Real.exp ((1 / 2 : ℝ) * (B p.1 p.1 * Z p.1 ^ 2)) - 1
      else Real.exp ((1 / 2 : ℝ) * ((2 * B p.1 p.2) * Z p.1 * Z p.2)) - 1
    let R_lin : Fin D → (Fin D → ℝ) → ℝ := fun i Z => Real.exp (-(r i * Z i)) - 1
    (∀ Z : Fin D → ℝ,
      Real.exp ((1 / 2 : ℝ) * dotProduct Z (B *ᵥ Z) - dotProduct r Z) =
        (∏ p ∈ E_quad, (1 + R_quad p Z)) * (∏ i : Fin D, (1 + R_lin i Z))) ∧
    (∀ p ∈ E_quad,
      DependsOnlyOn ({p.1, p.2} : Finset (Fin D)) (R_quad p) ∧
      ∀ Z : Fin D → ℝ,
        |R_quad p Z| ≤ Real.sqrt (|B p.1 p.2| / 2) *
          Real.exp (2 * Real.sqrt (|B p.1 p.2| / 2) *
            (1 + ∑ k ∈ ({p.1, p.2} : Finset (Fin D)), Z k ^ 2))) ∧
    (∀ i : Fin D,
      DependsOnlyOn ({i} : Finset (Fin D)) (R_lin i) ∧
      ∀ Z : Fin D → ℝ,
        |R_lin i Z| ≤ Real.sqrt (|r i| / 2) *
          Real.exp (2 * Real.sqrt (|r i| / 2) * (1 + ∑ k ∈ ({i} : Finset (Fin D)), Z k ^ 2))) ∧
    (∀ k : Fin D,
      (∑ p ∈ E_quad.filter (fun p => k ∈ ({p.1, p.2} : Finset (Fin D))),
          Real.sqrt (|B p.1 p.2| / 2)) + Real.sqrt (|r k| / 2) =
        (∑ j : Fin D, Real.sqrt (|B k j| / 2)) + Real.sqrt (|r k| / 2)) := by
  intro E_quad R_quad R_lin
  have hB_sym : ∀ i j : Fin D, B j i = B i j := fun i j => by
    have := congrFun (congrFun hB_herm.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hscalar := scalar_edge_linear_and_logdet_ratio_envelopes (D := D)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Exact product factorization of `exp((1/2) ⟨Z, B Z⟩ - ⟨r, Z⟩)`
    intro Z
    have hprod_quad : ∏ p ∈ E_quad, (1 + R_quad p Z) =
        Real.exp ((1 / 2 : ℝ) * dotProduct Z (B *ᵥ Z)) := by
      have hterm : ∀ p ∈ E_quad, 1 + R_quad p Z =
          Real.exp (if p.1 = p.2 then (1 / 2 : ℝ) * (B p.1 p.1 * Z p.1 ^ 2)
                    else (1 / 2 : ℝ) * ((2 * B p.1 p.2) * Z p.1 * Z p.2)) := fun p _ => by
        dsimp only [R_quad]; split_ifs <;> ring
      rw [Finset.prod_congr rfl hterm, ← Real.exp_sum]
      congr 1
      -- Split `∑ i, ∑ j, Z i * B i j * Z j` into diagonal `i = j` and upper/lower pairs!
      have hquad_sum : dotProduct Z (B *ᵥ Z) =
          ∑ p ∈ E_quad, if p.1 = p.2 then B p.1 p.1 * Z p.1 ^ 2
                        else (2 * B p.1 p.2) * Z p.1 * Z p.2 := by
        have hfull : dotProduct Z (B *ᵥ Z) =
            ∑ p : Fin D × Fin D, B p.1 p.2 * Z p.1 * Z p.2 := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hfull]
        -- Partition `Fin D × Fin D` into `p.1 = p.2`, `p.1 < p.2`, and `p.2 < p.1`
        let S_eq := (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 = p.2)
        let S_lt := (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2)
        let S_gt := (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.2 < p.1)
        have hpart : (Finset.univ : Finset (Fin D × Fin D)) = S_eq ∪ (S_lt ∪ S_gt) := by
          ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
            S_eq, S_lt, S_gt, true_iff]
          rcases lt_trichotomy p.1 p.2 with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hd1 : Disjoint S_eq (S_lt ∪ S_gt) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_eq] at hp1
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_lt, S_gt] at hp2
          rcases hp2 with h | h <;> exact (ne_of_lt h) (by first | exact hp1 | exact hp1.symm)
        have hd2 : Disjoint S_lt S_gt := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt, S_gt] at hp1 hp2
          exact lt_asymm hp1 hp2
        have hgt_eq_lt : ∑ p ∈ S_gt, B p.1 p.2 * Z p.1 * Z p.2 =
            ∑ p ∈ S_lt, B p.1 p.2 * Z p.1 * Z p.2 := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_gt, S_lt] at hp ⊢
            exact hp
          · intro p₁ _ p₂ _ h
            exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro q hq
            refine ⟨(q.2, q.1), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_gt, S_lt] at hq ⊢
            exact hq
          · intro p _
            dsimp only
            rw [hB_sym p.2 p.1]; ring
        have hE_part : E_quad = S_eq ∪ S_lt := by
          ext p
          simp only [E_quad, S_eq, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact le_iff_eq_or_lt
        have hd_el : Disjoint S_eq S_lt := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_eq, S_lt] at hp1 hp2
          exact (ne_of_lt hp2) hp1
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, hgt_eq_lt,
          hE_part, Finset.sum_union hd_el]
        congr 1
        · refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_eq] at hp
          rw [ite_eq_left hp, hp]; ring
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt] at hp
          rw [ite_eq_right (ne_of_lt hp)]; ring
      rw [hquad_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have hprod_lin : ∏ i : Fin D, (1 + R_lin i Z) = Real.exp (-dotProduct r Z) := by
      have hterm : ∀ i : Fin D, 1 + R_lin i Z = Real.exp (-(r i * Z i)) := fun i => by
        dsimp only [R_lin]; ring
      simp_rw [hterm, ← Real.exp_sum, Finset.sum_neg_distrib]
      rfl
    rw [hprod_quad, hprod_lin, ← Real.exp_add, sub_eq_add_neg]
  · -- 2. Locality and Appendix D ratio envelope for every `p ∈ E_quad`
    intro p _
    by_cases hpeq : p.1 = p.2
    · have hpair : ({p.1, p.2} : Finset (Fin D)) = {p.1} := by rw [hpeq, Finset.pair_eq_singleton]
      have hR_eq : R_quad p = fun Z => Real.exp ((1 / 2 : ℝ) * (B p.1 p.1 * Z p.1 ^ 2)) - 1 := by
        ext Z; dsimp only [R_quad]; rw [ite_eq_left hpeq]
      rw [hpair, hR_eq, ← hpeq]
      exact hscalar.2.1 p.1 (B p.1 p.1) (hB_le p.1 p.1)
    · have hR_eq : R_quad p = fun Z => Real.exp ((1 / 2 : ℝ) * ((2 * B p.1 p.2) * Z p.1 * Z p.2)) - 1 := by
        ext Z; dsimp only [R_quad]; rw [ite_eq_right hpeq]
      rw [hR_eq]
      have h2B : |2 * B p.1 p.2| ≤ 4 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hB_le p.1 p.2]
      have hdiv : |2 * B p.1 p.2| / 4 = |B p.1 p.2| / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      have hres := hscalar.1 p.1 p.2 hpeq (2 * B p.1 p.2) h2B
      simpa only [hdiv] using hres
  · -- 3. Locality and Appendix D ratio envelope for every `i : Fin D`
    intro i
    exact hscalar.2.2.1 i (r i) (hr_le i)
  · -- 4. Exact `(D.1)` coordinate-incidence identity for every `k : Fin D`
    intro k
    congr 1
    -- Bijection `j : Fin D ↦ (min k j, max k j) ∈ E_quad.filter (fun p => k ∈ {p.1, p.2})`!
    symm
    refine Finset.sum_bij (fun j _ => (min k j, max k j)) ?_ ?_ ?_ ?_
    · intro j _
      simp only [E_quad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨min_le_max, ?_⟩
      rcases le_total k j with h | h
      · exact Or.inl (min_eq_left h).symm
      · exact Or.inr (max_eq_left h).symm
    · intro j₁ _ j₂ _ heq
      have hmin : min k j₁ = min k j₂ := congrArg Prod.fst heq
      have hmax : max k j₁ = max k j₂ := congrArg Prod.snd heq
      rcases le_total k j₁ with h1 | h1 <;> rcases le_total k j₂ with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2] at hmax; exact hmax
      · rw [min_eq_left h1, min_eq_right h2] at hmin
        rw [max_eq_right h1, max_eq_left h2] at hmax
        exact hmax.trans hmin
      · rw [min_eq_right h1, min_eq_left h2] at hmin
        rw [max_eq_left h1, max_eq_right h2] at hmax
        exact hmin.trans hmax
      · rw [min_eq_right h1, min_eq_right h2] at hmin; exact hmin
    · intro p hp
      simp only [E_quad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hp
      rcases hp.2 with rfl | rfl
      · refine ⟨p.2, Finset.mem_univ p.2, ?_⟩
        ext
        · exact min_eq_left hp.1
        · exact max_eq_right hp.1
      · refine ⟨p.1, Finset.mem_univ p.1, ?_⟩
        ext
        · exact min_eq_right hp.1
        · exact max_eq_left hp.1
    · intro j _
      dsimp only
      rcases le_total k j with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, hB_sym k j]

end PCMMassGap
