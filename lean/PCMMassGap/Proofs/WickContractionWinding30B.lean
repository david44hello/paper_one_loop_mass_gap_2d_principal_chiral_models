-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.DihedralPacketAndSchurCov30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unrestricted-Lift Wick Winding Bounds, All-Order Gaussian Stein / 6th-Order Wick Moments
& Kinetic-Limit History Difference

Pure-Lean formalization (standard axioms only) supplying the exact finite-vs-bulk
winding-error engine and higher-order Gaussian contraction identities needed for the Section 4
order-2 bulk recursion:

1. **Translation-Reindexed Torus Projections & Unrestricted-Lift Covariance Discrepancy:**
   - `projTorus n x`: canonical projection `ℤ² → TorusSite n`.
   - `torusC_projTorus_eq_tsum`, `torusP_projTorus_eq_tsum`: exact period-sum identities for
     arbitrary lifted sites `x, y : LatticeSite` (using `fam_trans_inv`).
   - `torusP_row_abs_sum_le`: `∑ y_t, |torusP fam h u x_t y_t| ≤ fam.C0`.
   - `fam_C_uniform_H_bounds`: with `H := fam.C_cov * (1 + 4 / fam.m_C)^2` and `0 < λ ≤ fam.m_C / 2`,
     `|fam.C_ker h x y| ≤ H`, `|torusC fam h u x_t y_t| ≤ H`, and
     `∑' y, |fam.C_ker h x y| * exp(λ * latDist x y) ≤ H`.
   - `torusC_sub_inf_unrestricted_le`: for ALL `x, y : LatticeSite` (with NO `|x - y| ≤ N/2`
     restriction!),
     `|torusC fam h u (projTorus (u * L) x) (projTorus (u * L) y) - fam.C_ker h x y| ≤ H * exp(-λ N) * exp(λ * latDist x y)`.
2. **One-Vertex & Two-Vertex Connected Wick Pairing Winding Discrepancy Bounds:**
   - `one_vertex_wick_pairing_winding_le`: for `p` covariance pairs and `q` unpaired `P`-slots
     with total fine offset sum `S`, exact `ℓ¹` output discrepancy
     `≤ p * H^p * P₀^q * exp(-λ N) * exp(λ S)` (`P₀ := max 1 fam.C0`).
   - `two_vertex_connected_wick_pairing_winding_le`: for `p + 1` covariance pairs (one
     distinguished crossing + `p` remaining pairs) and `q` unpaired `P`-slots, summing the second
     anchor over ANY residue class `A : Finset (TorusSite (u * L))`, reindexing the distinguished
     crossing into a single unrestricted lifted sum absorbs `exp(λ D₀)` into the weighted row sum
     `≤ H` and yields exact `ℓ¹` output discrepancy `≤ p * H^(p + 1) * P₀^q * exp(-λ N) * exp(λ S)`
     (in particular identically `0` when `p = 0`, a single crossing!).
3. **All-Order Pure-Lean Gaussian Stein Identity & 3rd / 6th Isserlis–Wick Moments:**
   - `centeredGaussProb_stein_prod`: for ANY `k : ℕ`, `i₀ : Fin N`, `idx : Fin k → Fin N`,
     `∫ z, z i₀ * ∏ r, z (idx r) ∂γ_Q = ∑ j, Cov i₀ (idx j) * ∫ z, ∏ r ∈ univ.erase j, z (idx r) ∂γ_Q`.
   - `centeredGaussProb_third_moment`: `∫ z, z i₁ * z i₂ * z i₃ ∂γ_Q = 0`.
   - `centeredGaussProb_wick_sixth`: exact 15-pairing 6th-order Isserlis–Wick moment for
     `centeredGaussProb Q` (pure Lean, zero external Gaussian axioms!).
4. **Full-Space Kinetic Compensation Limit History Difference (`kineticCompLimit_hist_diff_le`):**
   - For any `h ≤ hbar` and limits `c_h`, `c_hbar` of `kineticCompList fam h R` and
     `kineticCompList fam hbar R` in `FullQuadCoeffSpace (fam.m_op / 2)`,
     `weightedL1Norm (c_hbar - c_h) ≤ kineticCompConst fam.m_op * fam.C_hist * L^{-h}`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal
open MeasureTheory ProbabilityTheory Filter

/-! ### 1. Torus Projection, Translation Reindexing & Unrestricted-Lift Covariance Discrepancy -/

/-- Exact decomposition `x = liftSite (projTorus n x) + n • (x.1 / n, x.2 / n)`. -/
private lemma liftSite_projTorus_add (n : ℕ) [NeZero n] (x : LatticeSite) :
    latAdd (liftSite (projTorus n x)) (latScale (n : ℤ) (x.1 / (n : ℤ), x.2 / (n : ℤ))) = x :=
  (torusLatticeEquiv n).right_inv x

private lemma projTorus_liftSite (n : ℕ) [NeZero n] (z : TorusSite n) :
    projTorus n (liftSite z) = z := by
  cases z with
  | mk z1 z2 =>
    apply Prod.ext <;> simp [projTorus, liftSite]

private lemma projTorus_add_scale (n : ℕ) [NeZero n] (x k : LatticeSite) :
    projTorus n (latAdd x (latScale (n : ℤ) k)) = projTorus n x := by
  unfold projTorus latAdd latScale
  apply Prod.ext <;> simp

/-- Exact 1D exponential integer sum bound `∑' k : ℤ, exp(-α |k|) ≤ 1 + 2 / α`. -/
private lemma tsum_int_exp_neg_abs_le_wcw {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℤ => Real.exp (-α * ((|k| : ℤ) : ℝ))) ∧
    ∑' k : ℤ, Real.exp (-α * ((|k| : ℤ) : ℝ)) ≤ 1 + 2 / α := by
  have hlt1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => Real.exp (-α) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
  have hnat : Summable (fun n : ℕ => Real.exp (-α * (n : ℝ))) := by
    refine hgeom.congr fun n => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hpos_summ : Summable (fun n : ℕ => Real.exp (-α * ((n + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff 1).mpr hnat
  have hts_pos : ∑' n : ℕ, Real.exp (-α * ((n + 1 : ℕ) : ℝ)) = Real.exp (-α) * (1 - Real.exp (-α))⁻¹ := by
    have heq : (fun n : ℕ => Real.exp (-α * ((n + 1 : ℕ) : ℝ))) =
        fun n => Real.exp (-α) * Real.exp (-α) ^ n := by
      ext n
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1]
  let fZ : ℤ → ℝ := fun k => Real.exp (-α * ((|k| : ℤ) : ℝ))
  let fPos : ℤ → ℝ := fun k => if 0 ≤ k then fZ k else 0
  let fNeg : ℤ → ℝ := fun k => if 0 ≤ k then 0 else fZ k
  have hfPos_s : Summable fPos := by
    refine (Function.Injective.summable_iff (Nat.cast_injective (R := ℤ)) ?_).mp
      (hnat.congr fun n => by
        dsimp only [Function.comp_apply, fPos, fZ]
        rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.cast_nonneg n) h),
          abs_of_nonneg (Nat.cast_nonneg n)]; rfl)
    intro k hk
    have hneg : ¬ (0 : ℤ) ≤ k := by
      intro hle; exact hk ⟨k.toNat, Int.toNat_of_nonneg hle⟩
    simp [fPos, hneg]
  have hfNeg_s : Summable fNeg := by
    let gN : ℕ → ℤ := fun n => -((n + 1 : ℕ) : ℤ)
    have hgN_inj : Function.Injective gN := fun a b h => by dsimp only [gN] at h; omega
    have hcomp : Summable (fun n : ℕ => fNeg (gN n)) := hpos_summ.congr fun n => by
      dsimp only [fNeg, fZ, gN]
      have hlt : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]
      push_cast; rfl
    refine (Function.Injective.summable_iff hgN_inj ?_).mp hcomp
    intro k hk
    by_cases h0 : (0 : ℤ) ≤ k
    · simp [fNeg, h0]
    · exfalso; apply hk
      refine ⟨((-k) - 1).toNat, ?_⟩
      dsimp only [gN]; omega
  have hsumm : Summable fZ := (hfPos_s.add hfNeg_s).congr fun k => by
    dsimp only [fPos, fNeg]; split_ifs <;> ring
  have hts_int : ∑' k : ℤ, fZ k = 1 + 2 * (Real.exp (-α) * (1 - Real.exp (-α))⁻¹) := by
    have hsplitZ : ∑' k : ℤ, fZ k = (∑' k : ℤ, fPos k) + ∑' k : ℤ, fNeg k := by
      rw [← hfPos_s.tsum_add hfNeg_s]
      exact tsum_congr fun k => by dsimp only [fPos, fNeg]; split_ifs <;> ring
    have hpos_eq : ∑' k : ℤ, fPos k = ∑' n : ℕ, fZ (n : ℤ) := by
      rw [← tsum_subtype_eq_of_support_subset (s := Set.range (Nat.cast : ℕ → ℤ))]
      · let he : ℕ ≃ Set.range (Nat.cast : ℕ → ℤ) :=
          Equiv.ofBijective (fun n => ⟨(n : ℤ), ⟨n, rfl⟩⟩)
            ⟨fun a b h => by
               have hval : (a : ℤ) = (b : ℤ) := congrArg Subtype.val h
               exact Int.ofNat.inj hval,
             fun ⟨k, n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩
        rw [← he.tsum_eq]
        exact tsum_congr fun n => by
          change fPos (n : ℤ) = fZ (n : ℤ)
          dsimp only [fPos]
          exact ite_eq_left_iff.mpr (fun h => absurd (Nat.cast_nonneg n) h)
      · intro k hk
        simp only [Function.mem_support, fPos] at hk
        by_cases h0 : (0 : ℤ) ≤ k
        · exact ⟨k.toNat, Int.toNat_of_nonneg h0⟩
        · simp [h0] at hk
    have hneg_eq : ∑' k : ℤ, fNeg k = ∑' n : ℕ, fZ (-((n + 1 : ℕ) : ℤ)) := by
      let gN : ℕ → ℤ := fun n => -((n + 1 : ℕ) : ℤ)
      rw [← tsum_subtype_eq_of_support_subset (s := Set.range gN)]
      · let he : ℕ ≃ Set.range gN :=
          Equiv.ofBijective (fun n => ⟨gN n, ⟨n, rfl⟩⟩)
            ⟨fun a b h => by have := congrArg Subtype.val h; dsimp only [gN] at this; omega,
             fun ⟨k, n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩
        rw [← he.tsum_eq]
        exact tsum_congr fun n => by
          change fNeg (-((n + 1 : ℕ) : ℤ)) = fZ (-((n + 1 : ℕ) : ℤ))
          dsimp only [fNeg]
          have hlt : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
          exact ite_eq_right_iff.mpr (fun h => absurd h hlt)
      · intro k hk
        simp only [Function.mem_support, fNeg] at hk
        by_cases h0 : (0 : ℤ) ≤ k
        · simp [h0] at hk
        · exact ⟨((-k) - 1).toNat, by dsimp only [gN]; omega⟩
    have h0 : ∑' n : ℕ, fZ (n : ℤ) = 1 + ∑' n : ℕ, Real.exp (-α * ((n + 1 : ℕ) : ℝ)) := by
      have hs1 : Summable (fun n : ℕ => fZ (n : ℤ)) := hnat.congr fun n => by simp [fZ]
      rw [hs1.tsum_eq_zero_add]
      have h00 : fZ ((0 : ℕ) : ℤ) = 1 := by simp [fZ]
      rw [h00]
      exact congrArg (1 + ·) (tsum_congr fun n => by
        dsimp only [fZ]; rw [abs_of_nonneg (Nat.cast_nonneg (n + 1))]; push_cast; rfl)
    have hneg2 : ∑' n : ℕ, fZ (-((n + 1 : ℕ) : ℤ)) = ∑' n : ℕ, Real.exp (-α * ((n + 1 : ℕ) : ℝ)) :=
      tsum_congr fun n => by
        dsimp only [fZ]; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]; push_cast; rfl
    change ∑' k : ℤ, fZ k = _
    rw [hsplitZ, hpos_eq, hneg_eq, h0, hneg2, hts_pos]; ring
  have hratio_le : Real.exp (-α) * (1 - Real.exp (-α))⁻¹ ≤ 1 / α := by
    have h1 : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
    have hden_pos : 0 < 1 - Real.exp (-α) := by linarith
    have heq : Real.exp (-α) * (1 - Real.exp (-α))⁻¹ = (Real.exp α - 1)⁻¹ := by
      have hne2 : Real.exp α - 1 ≠ 0 := by linarith
      have hmul : Real.exp (-α) * Real.exp α = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [← div_eq_mul_inv, inv_eq_one_div]
      field_simp [hden_pos.ne', hne2]
      nlinarith
    rw [heq, one_div]
    exact inv_anti₀ hα (by linarith)
  refine ⟨hsumm, ?_⟩
  rw [hts_int]
  have h2 : 2 * (1 / α) = 2 / α := by ring
  linarith

/-- Elementary 2D exponential lattice sum bound `∑' z : ℤ², exp(-α latDist x z) ≤ (1 + 2 / α)^2`. -/
private lemma tsum_lattice_exp_neg_le_wcw {α : ℝ} (hα : 0 < α) (x : LatticeSite) :
    Summable (fun z : LatticeSite => Real.exp (-α * latDist x z)) ∧
    ∑' z : LatticeSite, Real.exp (-α * latDist x z) ≤ (1 + 2 / α) ^ 2 := by
  let g : ℤ → ℝ := fun a => Real.exp (-α * ((|a| : ℤ) : ℝ))
  have h1D : Summable g ∧ ∑' a : ℤ, g a ≤ 1 + 2 / α := tsum_int_exp_neg_abs_le_wcw hα
  have hg_nn : ∀ a : ℤ, 0 ≤ g a := fun _ => (Real.exp_pos _).le
  have hprod : Summable (fun d : ℤ × ℤ => g d.1 * g d.2) :=
    h1D.1.mul_of_nonneg h1D.1 hg_nn hg_nn
  let e : LatticeSite ≃ ℤ × ℤ :=
    { toFun := fun z => (x.1 - z.1, x.2 - z.2)
      invFun := fun d => (x.1 - d.1, x.2 - d.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  have hrew : ∀ z : LatticeSite, Real.exp (-α * latDist x z) = g (e z).1 * g (e z).2 := by
    intro z
    change Real.exp (-α * ((|x.1 - z.1| + |x.2 - z.2| : ℤ) : ℝ)) =
      Real.exp (-α * ((|x.1 - z.1| : ℤ) : ℝ)) * Real.exp (-α * ((|x.2 - z.2| : ℤ) : ℝ))
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2D_summ : Summable (fun z : LatticeSite => Real.exp (-α * latDist x z)) :=
    (e.summable_iff.mpr hprod).congr fun z => (hrew z).symm
  have h2D_eq : ∑' z : LatticeSite, Real.exp (-α * latDist x z) = (∑' a : ℤ, g a) ^ 2 := by
    simp_rw [hrew]
    rw [e.tsum_eq (fun d : ℤ × ℤ => g d.1 * g d.2),
      hprod.tsum_prod' (fun a => h1D.1.mul_left (g a))]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right, sq]
  refine ⟨h2D_summ, ?_⟩
  rw [h2D_eq]
  have hnn : 0 ≤ ∑' a : ℤ, g a := tsum_nonneg hg_nn
  exact sq_le_sq' (by linarith [h1D.2]) h1D.2

/-- Exact translation-reindexed image sum for `torusC` at arbitrary lifted sites `x, y : LatticeSite`. -/
public theorem torusC_projTorus_eq_tsum {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    (x y : LatticeSite) :
    torusC fam h u (projTorus (u * L) x) (projTorus (u * L) y) =
      ∑' k : LatticeSite, fam.C_ker h x (latAdd y (latScale ((u * L : ℕ) : ℤ) k)) := by
  unfold torusC
  let N : ℕ := u * L
  let qx : LatticeSite := (x.1 / (N : ℤ), x.2 / (N : ℤ))
  let qy : LatticeSite := (y.1 / (N : ℤ), y.2 / (N : ℤ))
  have hx : latAdd (liftSite (projTorus N x)) (latScale (N : ℤ) qx) = x :=
    liftSite_projTorus_add N x
  have hy : latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) qy) = y :=
    liftSite_projTorus_add N y
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun k => (k.1 + qx.1 - qy.1, k.2 + qx.2 - qy.2)
      invFun := fun k => (k.1 - qx.1 + qy.1, k.2 - qx.2 + qy.2)
      left_inv := fun ⟨a, b⟩ => by apply Prod.ext <;> dsimp only [] <;> ring
      right_inv := fun ⟨a, b⟩ => by apply Prod.ext <;> dsimp only [] <;> ring }
  rw [← eShift.tsum_eq (fun k => fam.C_ker h x (latAdd y (latScale (N : ℤ) k)))]
  refine tsum_congr fun k => ?_
  have hC_inv := (fam_trans_inv hL fam h).2.1 (latScale (u : ℤ) qx)
    (liftSite (projTorus N x)) (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) k))
  rw [← hC_inv]
  have h1 : latAdd (liftSite (projTorus N x)) (latScale (L : ℤ) (latScale (u : ℤ) qx)) = x := by
    refine Eq.trans ?_ hx
    apply Prod.ext <;> dsimp only [latAdd, latScale, N] <;> push_cast <;> ring
  have h2 : latAdd (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) k))
      (latScale (L : ℤ) (latScale (u : ℤ) qx)) =
      latAdd y (latScale (N : ℤ) (eShift k)) := by
    have h2' : latAdd (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) k))
        (latScale (L : ℤ) (latScale (u : ℤ) qx)) =
        latAdd (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) qy))
          (latScale (N : ℤ) (eShift k)) := by
      apply Prod.ext <;> dsimp only [latAdd, latScale, eShift, Equiv.coe_fn_mk, N] <;> push_cast <;> ring
    rw [h2', hy]
  rw [h1, h2]

/-- Exact translation-reindexed image sum for `torusP` at arbitrary lifted sites `x, y : LatticeSite`. -/
public theorem torusP_projTorus_eq_tsum {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    (x y : LatticeSite) :
    torusP fam h u (projTorus (u * L) x) (projTorus u y) =
      ∑' k : LatticeSite, fam.P h x (latAdd y (latScale (u : ℤ) k)) := by
  unfold torusP
  let N : ℕ := u * L
  let qx : LatticeSite := (x.1 / (N : ℤ), x.2 / (N : ℤ))
  let qy : LatticeSite := (y.1 / (u : ℤ), y.2 / (u : ℤ))
  have hx : latAdd (liftSite (projTorus N x)) (latScale (N : ℤ) qx) = x :=
    liftSite_projTorus_add N x
  have hy : latAdd (liftSite (projTorus u y)) (latScale (u : ℤ) qy) = y :=
    liftSite_projTorus_add u y
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun k => (k.1 + qx.1 - qy.1, k.2 + qx.2 - qy.2)
      invFun := fun k => (k.1 - qx.1 + qy.1, k.2 - qx.2 + qy.2)
      left_inv := fun ⟨a, b⟩ => by apply Prod.ext <;> dsimp only [] <;> ring
      right_inv := fun ⟨a, b⟩ => by apply Prod.ext <;> dsimp only [] <;> ring }
  rw [← eShift.tsum_eq (fun k => fam.P h x (latAdd y (latScale (u : ℤ) k)))]
  refine tsum_congr fun k => ?_
  have hP_inv := (fam_trans_inv hL fam h).2.2 (latScale (u : ℤ) qx)
    (liftSite (projTorus N x)) (latAdd (liftSite (projTorus u y)) (latScale (u : ℤ) k))
  rw [← hP_inv]
  have h1 : latAdd (liftSite (projTorus N x)) (latScale (L : ℤ) (latScale (u : ℤ) qx)) = x := by
    refine Eq.trans ?_ hx
    apply Prod.ext <;> dsimp only [latAdd, latScale, N] <;> push_cast <;> ring
  have h2 : latAdd (latAdd (liftSite (projTorus u y)) (latScale (u : ℤ) k)) (latScale (u : ℤ) qx) =
      latAdd y (latScale (u : ℤ) (eShift k)) := by
    have h2' : latAdd (latAdd (liftSite (projTorus u y)) (latScale (u : ℤ) k)) (latScale (u : ℤ) qx) =
        latAdd (latAdd (liftSite (projTorus u y)) (latScale (u : ℤ) qy))
          (latScale (u : ℤ) (eShift k)) := by
      apply Prod.ext <;> dsimp only [latAdd, latScale, eShift, Equiv.coe_fn_mk] <;> ring
    rw [h2', hy]
  rw [h1, h2]

/-- Uniform row `ℓ¹` bound for `torusP`: `∑ y_t : TorusSite u, |torusP fam h u x_t y_t| ≤ fam.C0`. -/
public theorem torusP_row_abs_sum_le {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    (x_t : TorusSite (u * L)) :
    ∑ y_t : TorusSite u, |torusP fam h u x_t y_t| ≤ fam.C0 := by
  have hP_exp : Summable (fun z : LatticeSite =>
        |fam.P h (liftSite x_t) z| * Real.exp (fam.m_op * siteDistToCoarse L (liftSite x_t) z)) ∧
      ∑' z : LatticeSite,
        |fam.P h (liftSite x_t) z| * Real.exp (fam.m_op * siteDistToCoarse L (liftSite x_t) z) ≤ fam.C0 :=
    ⟨summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 (liftSite x_t)),
     Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 (liftSite x_t))⟩
  have hP_abs : Summable (fun z : LatticeSite => |fam.P h (liftSite x_t) z|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) hP_exp.1
    have hd : 0 ≤ siteDistToCoarse L (liftSite x_t) z := by unfold siteDistToCoarse; positivity
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le hd))
  have hcomp : Summable (fun p : TorusSite u × LatticeSite =>
      |fam.P h (liftSite x_t) (torusLatticeEquiv u p)|) :=
    (torusLatticeEquiv u).summable_iff.mpr hP_abs
  have hterm : ∀ y_t : TorusSite u, |torusP fam h u x_t y_t| ≤
      ∑' k : LatticeSite, |fam.P h (liftSite x_t) (latAdd (liftSite y_t) (latScale (u : ℤ) k))| := by
    intro y_t
    unfold torusP
    have hs : Summable (fun k : LatticeSite =>
        |fam.P h (liftSite x_t) (latAdd (liftSite y_t) (latScale (u : ℤ) k))|) := hcomp.prod_factor y_t
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun k : LatticeSite => fam.P h (liftSite x_t) (latAdd (liftSite y_t) (latScale (u : ℤ) k)))
      (by simpa only [Real.norm_eq_abs] using hs)
  have hsplit : (∑ y_t : TorusSite u, ∑' k : LatticeSite,
        |fam.P h (liftSite x_t) (latAdd (liftSite y_t) (latScale (u : ℤ) k))|) =
      ∑' z : LatticeSite, |fam.P h (liftSite x_t) z| := by
    rw [← (torusLatticeEquiv u).tsum_eq, Summable.tsum_prod' hcomp (fun z => hcomp.prod_factor z),
      tsum_fintype]
    rfl
  have hle : ∑' z : LatticeSite, |fam.P h (liftSite x_t) z| ≤ fam.C0 := by
    refine (hP_abs.tsum_le_tsum (fun z => ?_) hP_exp.1).trans hP_exp.2
    have hd : 0 ≤ siteDistToCoarse L (liftSite x_t) z := by unfold siteDistToCoarse; positivity
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le hd))
  exact ((Finset.sum_le_sum fun y_t _ => hterm y_t).trans_eq hsplit).trans hle

/-- Uniform covariance envelope constant `H := fam.C_cov * (1 + 4 / fam.m_C)^2`. -/
public noncomputable def covEnvConst {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  fam.C_cov * (1 + 4 / fam.m_C) ^ 2

public lemma covEnvConst_nonneg {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : 0 ≤ covEnvConst fam := by
  have := fam.hC_cov; have := fam.hm_C
  unfold covEnvConst; positivity

/-- Uniform lifted bounds with `H := covEnvConst fam`: for any `0 < λ ≤ fam.m_C / 2`,
1. `|fam.C_ker h x y| ≤ H`,
2. `|torusC fam h u x_t y_t| ≤ H`,
3. `Summable (fun y => |fam.C_ker h x y| * exp(λ * latDist x y))` and
   `∑' y, |fam.C_ker h x y| * exp(λ * latDist x y) ≤ H`. -/
public theorem fam_C_uniform_H_bounds {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ fam.m_C / 2) :
    (∀ x y : LatticeSite, |fam.C_ker h x y| ≤ covEnvConst fam) ∧
    (∀ x_t y_t : TorusSite (u * L), |torusC fam h u x_t y_t| ≤ covEnvConst fam) ∧
    (∀ x : LatticeSite,
      Summable (fun y : LatticeSite => |fam.C_ker h x y| * Real.exp (lam * latDist x y)) ∧
      ∑' y : LatticeSite, |fam.C_ker h x y| * Real.exp (lam * latDist x y) ≤ covEnvConst fam) := by
  have hα : 0 < fam.m_C / 2 := half_pos fam.hm_C
  have h1le : (1 : ℝ) ≤ (1 + 4 / fam.m_C) ^ 2 := by
    have hpos : 0 ≤ 4 / fam.m_C := div_nonneg (by norm_num) fam.hm_C.le
    nlinarith
  have h4 : 1 + 2 / (fam.m_C / 2) = 1 + 4 / fam.m_C := by field_simp [fam.hm_C.ne']; ring
  have h3 : ∀ x : LatticeSite,
      Summable (fun y : LatticeSite => |fam.C_ker h x y| * Real.exp (lam * latDist x y)) ∧
      ∑' y : LatticeSite, |fam.C_ker h x y| * Real.exp (lam * latDist x y) ≤ covEnvConst fam := by
    intro x
    obtain ⟨hs2D, hle2D⟩ := tsum_lattice_exp_neg_le_wcw hα x
    rw [h4] at hle2D
    have hpt : ∀ y : LatticeSite,
        |fam.C_ker h x y| * Real.exp (lam * latDist x y) ≤
          fam.C_cov * Real.exp (-(fam.m_C / 2) * latDist x y) := by
      intro y
      have hd : 0 ≤ latDist x y := by unfold latDist; positivity
      calc |fam.C_ker h x y| * Real.exp (lam * latDist x y)
          ≤ (fam.C_cov * Real.exp (-fam.m_C * latDist x y)) * Real.exp (lam * latDist x y) :=
            mul_le_mul_of_nonneg_right (fam.C_decay h x y) (Real.exp_pos _).le
        _ = fam.C_cov * Real.exp (-(fam.m_C - lam) * latDist x y) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ fam.C_cov * Real.exp (-(fam.m_C / 2) * latDist x y) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) fam.hC_cov
    have hs : Summable (fun y : LatticeSite => |fam.C_ker h x y| * Real.exp (lam * latDist x y)) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hpt
        (hs2D.mul_left fam.C_cov)
    refine ⟨hs, ?_⟩
    have hts := hs.tsum_le_tsum hpt (hs2D.mul_left fam.C_cov)
    rw [tsum_mul_left] at hts
    exact hts.trans (mul_le_mul_of_nonneg_left hle2D fam.hC_cov)
  refine ⟨fun x y => ?_, fun x_t y_t => ?_, h3⟩
  · have hd : 0 ≤ latDist x y := by unfold latDist; positivity
    calc |fam.C_ker h x y|
        ≤ fam.C_cov * Real.exp (-fam.m_C * latDist x y) := fam.C_decay h x y
      _ ≤ fam.C_cov * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [fam.hm_C, hd])) fam.hC_cov
      _ ≤ fam.C_cov * (1 + 4 / fam.m_C) ^ 2 := mul_le_mul_of_nonneg_left h1le fam.hC_cov
  · unfold torusC
    let yk : LatticeSite → LatticeSite := fun k => latAdd (liftSite y_t) (latScale ((u * L : ℕ) : ℤ) k)
    obtain ⟨hs_w, hle_w⟩ := h3 (liftSite x_t)
    have hs_abs : Summable (fun z : LatticeSite => |fam.C_ker h (liftSite x_t) z|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) hs_w
      have hd : 0 ≤ latDist (liftSite x_t) z := by unfold latDist; positivity
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hlam_pos.le hd))
    have hs_k : Summable (fun k : LatticeSite => |fam.C_ker h (liftSite x_t) (yk k)|) :=
      ((torusLatticeEquiv (u * L)).summable_iff.mpr hs_abs).prod_factor y_t
    have hnorm : |∑' k : LatticeSite, fam.C_ker h (liftSite x_t) (yk k)| ≤
        ∑' k : LatticeSite, |fam.C_ker h (liftSite x_t) (yk k)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun k : LatticeSite => fam.C_ker h (liftSite x_t) (yk k))
        (by simpa only [Real.norm_eq_abs] using hs_k)
    have hinj : Function.Injective yk := by
      intro k1 k2 heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [yk, latAdd, latScale] at h1 h2
      have hN : (0 : ℤ) < ((u * L : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos (NeZero.pos u) (NeZero.pos L)
      exact Prod.ext (by nlinarith) (by nlinarith)
    have hsub := hs_k.tsum_le_tsum_of_inj yk hinj (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hs_abs
    have hle_z := hs_abs.tsum_le_tsum (fun z => by
      have hd : 0 ≤ latDist (liftSite x_t) z := by unfold latDist; positivity
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hlam_pos.le hd))) hs_w
    exact hnorm.trans (hsub.trans (hle_z.trans hle_w))

/-- Helper: for ANY `x, y : LatticeSite` and `k ≠ (0, 0)`, `N ≤ latDist x y + latDist x (y + N k)`. -/
private lemma lattice_nonzero_image_dist_ge (N : ℕ) (x y k : LatticeSite) (hk : k ≠ (0, 0)) :
    (N : ℝ) ≤ latDist x y + latDist x (latAdd y (latScale (N : ℤ) k)) := by
  have hknz : 1 ≤ |k.1| + |k.2| := by
    have : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra hc; push Not at hc; exact hk (Prod.ext hc.1 hc.2)
    rcases abs_cases k.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases k.2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases this with hn | hn <;> omega
  have hbig : (N : ℝ) ≤ latDist y (latAdd y (latScale (N : ℤ) k)) := by
    unfold latDist latAdd latScale
    have hd1 : y.1 - (y.1 + (N : ℤ) * k.1) = -((N : ℤ) * k.1) := by ring
    have hd2 : y.2 - (y.2 + (N : ℤ) * k.2) = -((N : ℤ) * k.2) := by ring
    rw [hd1, hd2, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), ← mul_add]
    have hmul : (N : ℤ) ≤ (N : ℤ) * (|k.1| + |k.2|) :=
      le_mul_of_one_le_right (Nat.cast_nonneg N) hknz
    exact_mod_cast hmul
  have htri : latDist y (latAdd y (latScale (N : ℤ) k)) ≤
      latDist x y + latDist x (latAdd y (latScale (N : ℤ) k)) := by
    unfold latDist
    have h1 : |y.1 - (latAdd y (latScale (N : ℤ) k)).1| ≤
        |x.1 - y.1| + |x.1 - (latAdd y (latScale (N : ℤ) k)).1| := by
      rw [abs_sub_comm x.1 y.1]; exact abs_sub_le _ _ _
    have h2 : |y.2 - (latAdd y (latScale (N : ℤ) k)).2| ≤
        |x.2 - y.2| + |x.2 - (latAdd y (latScale (N : ℤ) k)).2| := by
      rw [abs_sub_comm x.2 y.2]; exact abs_sub_le _ _ _
    exact_mod_cast (by omega : _ ≤ _)
  linarith

/-- **Unrestricted-Lift Torus Covariance Discrepancy (NO `|x - y| ≤ N / 2` restriction!):**
for EVERY `L ≥ 6`, `fam`, `h`, `u`, `0 < λ ≤ fam.m_C / 2`, and ALL lifted sites `x, y : LatticeSite`:
`|torusC fam h u (projTorus (u * L) x) (projTorus (u * L) y) - fam.C_ker h x y| ≤ covEnvConst fam * exp(-λ * (u * L)) * exp(λ * latDist x y)`! -/
public theorem torusC_sub_inf_unrestricted_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ fam.m_C / 2)
    (x y : LatticeSite) :
    |torusC fam h u (projTorus (u * L) x) (projTorus (u * L) y) - fam.C_ker h x y| ≤
      covEnvConst fam * Real.exp (-lam * ((u * L : ℕ) : ℝ)) * Real.exp (lam * latDist x y) := by
  let N : ℕ := u * L
  let yk : LatticeSite → LatticeSite := fun k => latAdd y (latScale (N : ℤ) k)
  let hfun : LatticeSite → ℝ := fun z => Real.exp (-(fam.m_C / 2) * latDist x z)
  let cpre : ℝ := fam.C_cov * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * latDist x y)
  have hcpre_nn : 0 ≤ cpre := by have := fam.hC_cov; dsimp only [cpre]; positivity
  have hα : 0 < fam.m_C / 2 := half_pos fam.hm_C
  obtain ⟨h2D_summ, h2D_le'⟩ := tsum_lattice_exp_neg_le_wcw hα x
  have h4 : 1 + 2 / (fam.m_C / 2) = 1 + 4 / fam.m_C := by field_simp [fam.hm_C.ne']; ring
  have h2D_le : ∑' z : LatticeSite, hfun z ≤ (1 + 4 / fam.m_C) ^ 2 := h4 ▸ h2D_le'
  have hinj : Function.Injective yk := by
    intro k1 k2 heq
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    dsimp only [yk, latAdd, latScale] at h1 h2
    have hN : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.mul_pos (NeZero.pos u) (NeZero.pos L)
    exact Prod.ext (by nlinarith) (by nlinarith)
  have h2D_k : Summable (fun k : LatticeSite => hfun (yk k)) :=
    h2D_summ.comp_injective hinj
  have hC_abs_k : Summable (fun k : LatticeSite => |fam.C_ker h x (yk k)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (h2D_k.mul_left fam.C_cov)
    have hd : 0 ≤ latDist x (yk k) := by unfold latDist; positivity
    have hdec : |fam.C_ker h x (yk k)| ≤ fam.C_cov * Real.exp (-fam.m_C * latDist x (yk k)) :=
      fam.C_decay h x (yk k)
    exact hdec.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [fam.hm_C, hd])) fam.hC_cov)
  have hsplit : torusC fam h u (projTorus N x) (projTorus N y) - fam.C_ker h x y =
      ∑' k : LatticeSite, if k = (0, 0) then 0 else fam.C_ker h x (yk k) := by
    rw [torusC_projTorus_eq_tsum hL fam h u x y]
    have h0 : fam.C_ker h x y =
        ∑' k : LatticeSite, if k = (0, 0) then fam.C_ker h x (yk k) else 0 := by
      rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
      · simp [yk, latAdd, latScale]
      · intro k hk; simp [hk]
    have hs0 : Summable (fun k : LatticeSite =>
        if k = (0, 0) then fam.C_ker h x (yk k) else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by simp [by simpa using hk]
    change (∑' k : LatticeSite, fam.C_ker h x (yk k)) - _ = _
    rw [h0, ← (Summable.of_abs hC_abs_k).tsum_sub hs0]
    exact tsum_congr fun k => by split_ifs <;> ring
  rw [hsplit]
  have hterm_le : ∀ k : LatticeSite,
      |if k = (0, 0) then (0 : ℝ) else fam.C_ker h x (yk k)| ≤ cpre * hfun (yk k) := by
    intro k
    split_ifs with hk
    · rw [abs_zero]; exact mul_nonneg hcpre_nn (Real.exp_pos _).le
    · have hdist := lattice_nonzero_image_dist_ge N x y k hk
      have hd' : 0 ≤ latDist x (yk k) := by unfold latDist; positivity
      have hexp : -fam.m_C * latDist x (yk k) ≤
          (-lam * (N : ℝ) + lam * latDist x y) + -(fam.m_C / 2) * latDist x (yk k) := by
        nlinarith [hlam_pos, hlam_le, hdist, hd']
      calc |fam.C_ker h x (yk k)|
          ≤ fam.C_cov * Real.exp (-fam.m_C * latDist x (yk k)) := fam.C_decay h x (yk k)
        _ ≤ fam.C_cov * Real.exp ((-lam * (N : ℝ) + lam * latDist x y) + -(fam.m_C / 2) * latDist x (yk k)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) fam.hC_cov
        _ = cpre * hfun (yk k) := by
            dsimp only [cpre, hfun]
            rw [Real.exp_add, Real.exp_add]; ring
  have htail_abs : Summable (fun k : LatticeSite =>
      |if k = (0, 0) then (0 : ℝ) else fam.C_ker h x (yk k)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (h2D_k.mul_left cpre)
  have hnorm_le : |∑' k : LatticeSite, if k = (0, 0) then 0 else fam.C_ker h x (yk k)| ≤
      ∑' k : LatticeSite, |if k = (0, 0) then 0 else fam.C_ker h x (yk k)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun k : LatticeSite => if k = (0, 0) then 0 else fam.C_ker h x (yk k))
      (by simpa only [Real.norm_eq_abs] using htail_abs)
  have hts_le : ∑' k : LatticeSite, hfun (yk k) ≤ (1 + 4 / fam.m_C) ^ 2 :=
    (h2D_k.tsum_le_tsum_of_inj yk hinj (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) h2D_summ).trans h2D_le
  have hstep1 : (∑' k : LatticeSite, |if k = (0, 0) then (0 : ℝ) else fam.C_ker h x (yk k)|) ≤
      cpre * ∑' k : LatticeSite, hfun (yk k) := by
    rw [← tsum_mul_left]
    exact htail_abs.tsum_le_tsum hterm_le (h2D_k.mul_left cpre)
  have hstep2 := mul_le_mul_of_nonneg_left hts_le hcpre_nn
  have hstep3 : cpre * (1 + 4 / fam.m_C) ^ 2 =
      covEnvConst fam * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * latDist x y) := by
    dsimp only [cpre, covEnvConst]; ring
  exact (hnorm_le.trans (hstep1.trans hstep2)).trans hstep3.le

/-! ### 2. Exact One-Vertex & Two-Vertex Connected Wick Pairing Winding Discrepancy Bounds -/

private lemma prod_le_pow_fin {k : ℕ} (f : Fin k → ℝ) (M : ℝ)
    (hf0 : ∀ j, 0 ≤ f j) (hfM : ∀ j, f j ≤ M) :
    ∏ j : Fin k, f j ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hfM 0) (ih (fun j => f j.succ) (fun j => hf0 j.succ) (fun j => hfM j.succ))
      (Finset.prod_nonneg fun j _ => hf0 j.succ) (le_trans (hf0 0) (hfM 0))

/-- Elementary `p`-factor product telescoping bound: if `|a i| ≤ M`, `|b i| ≤ M`, and
`|a i - b i| ≤ M * δ` for all `i : Fin p`, then `|∏ i, a i - ∏ i, b i| ≤ p * M^p * δ`
(valid for ALL `p : ℕ`, including `p = 0`!). -/
private lemma abs_prod_sub_prod_le_mul {p : ℕ} (a b : Fin p → ℝ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M) (hd : ∀ i, |a i - b i| ≤ M * δ) :
    |∏ i : Fin p, a i - ∏ i : Fin p, b i| ≤ (p : ℝ) * M ^ p * δ := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : a 0 * (∏ j : Fin k, a j.succ) - b 0 * (∏ j : Fin k, b j.succ) =
        (a 0 - b 0) * (∏ j : Fin k, a j.succ) +
        b 0 * ((∏ j : Fin k, a j.succ) - ∏ j : Fin k, b j.succ) := by ring
    rw [hsplit]
    have hpa : |∏ j : Fin k, a j.succ| ≤ M ^ k := by
      rw [Finset.abs_prod]
      exact prod_le_pow_fin (fun j => |a j.succ|) M (fun _ => abs_nonneg _) (fun j => ha j.succ)
    have hih := ih (fun j => a j.succ) (fun j => b j.succ) (fun j => ha j.succ)
      (fun j => hb j.succ) (fun j => hd j.succ)
    have ht1 : |(a 0 - b 0) * ∏ j : Fin k, a j.succ| ≤ (M * δ) * M ^ k := by
      rw [abs_mul]
      exact mul_le_mul (hd 0) hpa (abs_nonneg _) (mul_nonneg hM hδ)
    have ht2 : |b 0 * ((∏ j : Fin k, a j.succ) - ∏ j : Fin k, b j.succ)| ≤ M * ((k : ℝ) * M ^ k * δ) := by
      rw [abs_mul]
      exact mul_le_mul (hb 0) hih (abs_nonneg _) hM
    calc |(a 0 - b 0) * (∏ j : Fin k, a j.succ) +
            b 0 * ((∏ j : Fin k, a j.succ) - ∏ j : Fin k, b j.succ)|
        ≤ |(a 0 - b 0) * ∏ j : Fin k, a j.succ| +
          |b 0 * ((∏ j : Fin k, a j.succ) - ∏ j : Fin k, b j.succ)| := abs_add_le _ _
      _ ≤ (M * δ) * M ^ k + M * ((k : ℝ) * M ^ k * δ) := add_le_add ht1 ht2
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * δ := by push_cast; rw [pow_succ]; ring

private lemma latDist_add_left_eq (x₀ u v : LatticeSite) :
    latDist (latAdd x₀ u) (latAdd x₀ v) = latDist u v := by
  unfold latDist latAdd
  have h1 : x₀.1 + u.1 - (x₀.1 + v.1) = u.1 - v.1 := by ring
  have h2 : x₀.2 + u.2 - (x₀.2 + v.2) = u.2 - v.2 := by ring
  rw [h1, h2]

private lemma latDist_le_add_origin (u v : LatticeSite) :
    latDist u v ≤ latDist (0, 0) u + latDist (0, 0) v := by
  unfold latDist
  have h1 : |u.1 - v.1| ≤ |0 - u.1| + |0 - v.1| := by
    have : u.1 - v.1 = -(0 - u.1) + (0 - v.1) := by ring
    calc |u.1 - v.1| = |-(0 - u.1) + (0 - v.1)| := by rw [this]
      _ ≤ |-(0 - u.1)| + |0 - v.1| := abs_add_le _ _
      _ = |0 - u.1| + |0 - v.1| := by rw [abs_neg]
  have h2 : |u.2 - v.2| ≤ |0 - u.2| + |0 - v.2| := by
    have : u.2 - v.2 = -(0 - u.2) + (0 - v.2) := by ring
    calc |u.2 - v.2| = |-(0 - u.2) + (0 - v.2)| := by rw [this]
      _ ≤ |-(0 - u.2)| + |0 - v.2| := abs_add_le _ _
      _ = |0 - u.2| + |0 - v.2| := by rw [abs_neg]
  dsimp only [Prod.fst, Prod.snd]
  exact_mod_cast (by omega : _ ≤ _)

private lemma latDist_triangle (a b c : LatticeSite) :
    latDist a c ≤ latDist a b + latDist b c := by
  unfold latDist
  have h1 : |a.1 - c.1| ≤ |a.1 - b.1| + |b.1 - c.1| := abs_sub_le a.1 b.1 c.1
  have h2 : |a.2 - c.2| ≤ |a.2 - b.2| + |b.2 - c.2| := abs_sub_le a.2 b.2 c.2
  exact_mod_cast (by omega : _ ≤ _)

private lemma latDist_symm (a b : LatticeSite) : latDist a b = latDist b a := by
  unfold latDist; rw [abs_sub_comm a.1 b.1, abs_sub_comm a.2 b.2]

private lemma latDist_nonneg (a b : LatticeSite) : 0 ≤ latDist a b := by
  unfold latDist; positivity

/-- Helper: finite-product sum of `|torusP|` over `y : Fin q → TorusSite u` is `≤ (max 1 fam.C0)^q`. -/
private lemma sum_prod_torusP_abs_le {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    {q : ℕ} (x_t : Fin q → TorusSite (u * L)) :
    (∑ y : Fin q → TorusSite u, ∏ j : Fin q, |torusP fam h u (x_t j) (y j)|) ≤
      (max 1 fam.C0) ^ q := by
  have hfact : (∑ y : Fin q → TorusSite u, ∏ j : Fin q, |torusP fam h u (x_t j) (y j)|) =
      ∏ j : Fin q, ∑ y_j : TorusSite u, |torusP fam h u (x_t j) y_j| :=
    (Fintype.prod_sum (fun j y_j => |torusP fam h u (x_t j) y_j|)).symm
  rw [hfact]
  exact prod_le_pow_fin (fun j => ∑ y_j : TorusSite u, |torusP fam h u (x_t j) y_j|) (max 1 fam.C0)
    (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun j => (torusP_row_abs_sum_le fam h u (x_t j)).trans (le_max_right 1 fam.C0))

/-- **Exact One-Vertex Wick Pairing Winding Discrepancy Bound:**
for a fixed one-vertex Wick pairing anchored at `x₀ : LatticeSite` with `p` covariance pairs
`(u₁ i, u₂ i)` and `q` unpaired `P`-slots `w j`, total fine offset sum
`S = ∑ i, (|u₁ i|₁ + |u₂ i|₁) + ∑ j, |w j|₁`, `H = covEnvConst fam`, `P₀ = max 1 fam.C0`,
and `0 < λ ≤ fam.m_C / 2`, the ordinary output `ℓ¹` discrepancy between the torus pairing and
the projected bulk pairing is bounded by
`p * H^p * P₀^q * exp(-λ * (u * L)) * exp(λ * S)`! -/
public theorem one_vertex_wick_pairing_winding_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ fam.m_C / 2)
    (x₀ : LatticeSite) {p q : ℕ}
    (u₁ u₂ : Fin p → LatticeSite) (w : Fin q → LatticeSite) :
    let N : ℕ := u * L
    let H : ℝ := covEnvConst fam
    let P₀ : ℝ := max 1 fam.C0
    let S : ℝ := (∑ i : Fin p, (latDist (0, 0) (u₁ i) + latDist (0, 0) (u₂ i))) +
      ∑ j : Fin q, latDist (0, 0) (w j)
    let W_torus : (Fin q → TorusSite u) → ℝ := fun y =>
      (∏ i : Fin p, torusC fam h u (projTorus N (latAdd x₀ (u₁ i))) (projTorus N (latAdd x₀ (u₂ i)))) *
      (∏ j : Fin q, torusP fam h u (projTorus N (latAdd x₀ (w j))) (y j))
    let W_bulk_proj : (Fin q → TorusSite u) → ℝ := fun y =>
      (∏ i : Fin p, fam.C_ker h (latAdd x₀ (u₁ i)) (latAdd x₀ (u₂ i))) *
      (∏ j : Fin q, ∑' k : LatticeSite, fam.P h (latAdd x₀ (w j)) (latAdd (liftSite (y j)) (latScale (u : ℤ) k)))
    (∑ y : Fin q → TorusSite u, |W_torus y - W_bulk_proj y|) ≤
      (p : ℝ) * H ^ p * P₀ ^ q * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) := by
  intro N H P₀ S W_torus W_bulk_proj
  have hP_eq : ∀ (y : Fin q → TorusSite u) (j : Fin q),
      (∑' k : LatticeSite, fam.P h (latAdd x₀ (w j)) (latAdd (liftSite (y j)) (latScale (u : ℤ) k))) =
      torusP fam h u (projTorus N (latAdd x₀ (w j))) (y j) := by
    intro y j
    have h1 := torusP_projTorus_eq_tsum hL fam h u (latAdd x₀ (w j)) (liftSite (y j))
    rw [projTorus_liftSite] at h1
    exact h1.symm
  have hC_unif := fam_C_uniform_H_bounds fam h u hlam_pos hlam_le
  have hH_nn : 0 ≤ H := covEnvConst_nonneg fam
  have hP₀_nn : 0 ≤ P₀ := le_trans zero_le_one (le_max_left 1 fam.C0)
  have hδ_nn : 0 ≤ Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) := by positivity
  have hC_diff : ∀ i : Fin p,
      |torusC fam h u (projTorus N (latAdd x₀ (u₁ i))) (projTorus N (latAdd x₀ (u₂ i))) -
        fam.C_ker h (latAdd x₀ (u₁ i)) (latAdd x₀ (u₂ i))| ≤
      H * (Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S)) := by
    intro i
    have hbd := torusC_sub_inf_unrestricted_le hL fam h u hlam_pos hlam_le
      (latAdd x₀ (u₁ i)) (latAdd x₀ (u₂ i))
    have hdist_le : latDist (latAdd x₀ (u₁ i)) (latAdd x₀ (u₂ i)) ≤ S := by
      rw [latDist_add_left_eq]
      have h1 : latDist (u₁ i) (u₂ i) ≤ latDist (0, 0) (u₁ i) + latDist (0, 0) (u₂ i) :=
        latDist_le_add_origin (u₁ i) (u₂ i)
      have h2 : latDist (0, 0) (u₁ i) + latDist (0, 0) (u₂ i) ≤
          ∑ i' : Fin p, (latDist (0, 0) (u₁ i') + latDist (0, 0) (u₂ i')) :=
        Finset.single_le_sum (fun i' _ => add_nonneg (latDist_nonneg _ _) (latDist_nonneg _ _))
          (Finset.mem_univ i)
      have h3 : 0 ≤ ∑ j : Fin q, latDist (0, 0) (w j) :=
        Finset.sum_nonneg fun _ _ => latDist_nonneg _ _
      dsimp only [S]; linarith
    have hexp : Real.exp (lam * latDist (latAdd x₀ (u₁ i)) (latAdd x₀ (u₂ i))) ≤ Real.exp (lam * S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist_le hlam_pos.le)
    calc _ ≤ H * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * latDist (latAdd x₀ (u₁ i)) (latAdd x₀ (u₂ i))) := hbd
      _ ≤ H * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hH_nn (Real.exp_pos _).le)
      _ = H * (Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S)) := by ring
  have hprod_C := abs_prod_sub_prod_le_mul
    (fun i : Fin p => torusC fam h u (projTorus N (latAdd x₀ (u₁ i))) (projTorus N (latAdd x₀ (u₂ i))))
    (fun i : Fin p => fam.C_ker h (latAdd x₀ (u₁ i)) (latAdd x₀ (u₂ i)))
    hH_nn hδ_nn (fun i => hC_unif.2.1 _ _) (fun i => hC_unif.1 _ _) hC_diff
  have hsum_eq : (∑ y : Fin q → TorusSite u, |W_torus y - W_bulk_proj y|) =
      |∏ i : Fin p, torusC fam h u (projTorus N (latAdd x₀ (u₁ i))) (projTorus N (latAdd x₀ (u₂ i))) -
        ∏ i : Fin p, fam.C_ker h (latAdd x₀ (u₁ i)) (latAdd x₀ (u₂ i))| *
      ∑ y : Fin q → TorusSite u, ∏ j : Fin q, |torusP fam h u (projTorus N (latAdd x₀ (w j))) (y j)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [W_torus, W_bulk_proj]
    simp_rw [hP_eq y]
    rw [← sub_mul, abs_mul, Finset.abs_prod]
  rw [hsum_eq]
  have hP_bd := sum_prod_torusP_abs_le fam h u (fun j : Fin q => projTorus N (latAdd x₀ (w j)))
  calc _ ≤ ((p : ℝ) * H ^ p * (Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S))) * P₀ ^ q :=
        mul_le_mul hprod_C hP_bd
          (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (by positivity)
    _ = (p : ℝ) * H ^ p * P₀ ^ q * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) := by ring

/-- Helper selecting an endpoint anchored at vertex 1 (`x₀`) or vertex 2 (`x₁`). -/
public def twoVertexSite (x₀ x₁ : LatticeSite) (onSecond : Bool) (off : LatticeSite) : LatticeSite :=
  latAdd (if onSecond then x₁ else x₀) off

/-- Distance bound for any remaining pair in a two-vertex connected pairing:
`latDist (twoVertexSite x₀ x₁ v₁ a₁) (twoVertexSite x₀ x₁ v₂ a₂) ≤ D₀ + |d₁|₁ + |d₂|₁ + |a₁|₁ + |a₂|₁`. -/
private lemma twoVertexSite_pair_dist_le (x₀ x₁ d₁ d₂ a₁ a₂ : LatticeSite) (v₁ v₂ : Bool) :
    latDist (twoVertexSite x₀ x₁ v₁ a₁) (twoVertexSite x₀ x₁ v₂ a₂) ≤
      latDist (latAdd x₀ d₁) (latAdd x₁ d₂) +
      latDist (0, 0) d₁ + latDist (0, 0) d₂ + latDist (0, 0) a₁ + latDist (0, 0) a₂ := by
  have hd1 := latDist_nonneg (0, 0) d₁
  have hd2 := latDist_nonneg (0, 0) d₂
  have hD0 := latDist_nonneg (latAdd x₀ d₁) (latAdd x₁ d₂)
  cases v₁ <;> cases v₂
  · -- both on vertex 1
    simp only [twoVertexSite, Bool.false_eq_true, ↓reduceIte]
    rw [latDist_add_left_eq]
    linarith [latDist_le_add_origin a₁ a₂]
  · -- vertex 1 to vertex 2
    simp only [twoVertexSite, Bool.false_eq_true, ↓reduceIte]
    have ht1 := latDist_triangle (latAdd x₀ a₁) (latAdd x₀ d₁) (latAdd x₁ a₂)
    have ht2 := latDist_triangle (latAdd x₀ d₁) (latAdd x₁ d₂) (latAdd x₁ a₂)
    rw [latDist_add_left_eq] at ht1
    rw [latDist_add_left_eq] at ht2
    linarith [latDist_le_add_origin a₁ d₁, latDist_le_add_origin d₂ a₂]
  · -- vertex 2 to vertex 1
    simp only [twoVertexSite, Bool.false_eq_true, ↓reduceIte]
    rw [latDist_symm (latAdd x₁ a₁) (latAdd x₀ a₂)]
    have ht1 := latDist_triangle (latAdd x₀ a₂) (latAdd x₀ d₁) (latAdd x₁ a₁)
    have ht2 := latDist_triangle (latAdd x₀ d₁) (latAdd x₁ d₂) (latAdd x₁ a₁)
    rw [latDist_add_left_eq] at ht1
    rw [latDist_add_left_eq] at ht2
    linarith [latDist_le_add_origin a₂ d₁, latDist_le_add_origin d₂ a₁]
  · -- both on vertex 2
    simp only [twoVertexSite, ↓reduceIte]
    rw [latDist_add_left_eq]
    linarith [latDist_le_add_origin a₁ a₂]

private lemma tsum_lattice_eq_torus_sum_wcw {N : ℕ} [NeZero N] (g : LatticeSite → ℝ)
    (hg : Summable g) :
    (∑' x : LatticeSite, g x) =
      ∑ z : TorusSite N, ∑' k : LatticeSite, g (latAdd (liftSite z) (latScale (N : ℤ) k)) := by
  have hcomp : Summable (fun p : TorusSite N × LatticeSite => g (torusLatticeEquiv N p)) :=
    (torusLatticeEquiv N).summable_iff.mpr hg
  rw [← (torusLatticeEquiv N).tsum_eq, Summable.tsum_prod' hcomp (fun z => hcomp.prod_factor z),
    tsum_fintype]
  rfl

/-- Helper: splitting a `Summable` restricted sum over `{x₁ | projTorus N x₁ ∈ A}` into
`∑ z₁ ∈ A, ∑' k : LatticeSite, f (liftSite z₁ + N • k)`. -/
private lemma tsum_indicator_projTorus_eq {N : ℕ} [NeZero N]
    (A : Finset (TorusSite N)) (f : LatticeSite → ℝ)
    (hf : Summable (fun x : LatticeSite => if projTorus N x ∈ A then f x else 0)) :
    (∑' x : LatticeSite, if projTorus N x ∈ A then f x else 0) =
      ∑ z₁ ∈ A, ∑' k : LatticeSite, f (latAdd (liftSite z₁) (latScale (N : ℤ) k)) := by
  rw [tsum_lattice_eq_torus_sum_wcw (N := N) (fun x => if projTorus N x ∈ A then f x else 0) hf]
  have hinner : ∀ z : TorusSite N,
      (∑' k : LatticeSite,
        if projTorus N (latAdd (liftSite z) (latScale (N : ℤ) k)) ∈ A
        then f (latAdd (liftSite z) (latScale (N : ℤ) k)) else 0) =
      if z ∈ A then ∑' k : LatticeSite, f (latAdd (liftSite z) (latScale (N : ℤ) k)) else 0 := by
    intro z
    have hfun : (fun k : LatticeSite =>
        if projTorus N (latAdd (liftSite z) (latScale (N : ℤ) k)) ∈ A
        then f (latAdd (liftSite z) (latScale (N : ℤ) k)) else 0) =
        fun k => if z ∈ A then f (latAdd (liftSite z) (latScale (N : ℤ) k)) else 0 := by
      ext k; rw [projTorus_add_scale, projTorus_liftSite]
    rw [hfun]
    split_ifs
    · rfl
    · exact tsum_zero
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Exact Two-Vertex Connected Wick Pairing Winding Discrepancy Bound:**
fix root anchor `x₀ : LatticeSite`, second-anchor residue set `A : Finset (TorusSite (u * L))`
(taking `A = Finset.univ` sums over all `x₁ : LatticeSite`, while taking a coarse-block residue
class sums over that residue class!), `1` distinguished crossing `(d₁, d₂)` connecting `x₀ + d₁`
to `x₁ + d₂`, `p` additional covariance pairs `(v₁ i, a₁ i; v₂ i, a₂ i)` (so total covariance
factors = `p + 1`), and `q` unpaired `P`-slots `(vP j, w j)`.
With total slot offset sum `S`, `H = covEnvConst fam`, `P₀ = max 1 fam.C0`, and `0 < λ ≤ fam.m_C / 2`:
the ordinary output `ℓ¹` discrepancy between the torus pairing summed over `z₁ ∈ A` and the
projected bulk pairing summed over lifted `{x₁ | projTorus (u * L) x₁ ∈ A}` is bounded by
`p * H^(p + 1) * P₀^q * exp(-λ * (u * L)) * exp(λ * S)`!
In particular, a single crossing (`p = 0`) has **EXACT ZERO** discrepancy! -/
public theorem two_vertex_connected_wick_pairing_winding_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ fam.m_C / 2)
    (x₀ : LatticeSite) (A : Finset (TorusSite (u * L)))
    (d₁ d₂ : LatticeSite) {p q : ℕ}
    (v₁ v₂ : Fin p → Bool) (a₁ a₂ : Fin p → LatticeSite)
    (vP : Fin q → Bool) (w : Fin q → LatticeSite) :
    let N : ℕ := u * L
    let H : ℝ := covEnvConst fam
    let P₀ : ℝ := max 1 fam.C0
    let S : ℝ := latDist (0, 0) d₁ + latDist (0, 0) d₂ +
      (∑ i : Fin p, (latDist (0, 0) (a₁ i) + latDist (0, 0) (a₂ i))) +
      ∑ j : Fin q, latDist (0, 0) (w j)
    let T_torus : (Fin q → TorusSite u) → ℝ := fun y =>
      ∑ z₁ ∈ A,
        torusC fam h u (projTorus N (latAdd x₀ d₁)) (projTorus N (latAdd (liftSite z₁) d₂)) *
        (∏ i : Fin p, torusC fam h u
          (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₁ i) (a₁ i)))
          (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₂ i) (a₂ i)))) *
        (∏ j : Fin q, torusP fam h u
          (projTorus N (twoVertexSite x₀ (liftSite z₁) (vP j) (w j))) (y j))
    let T_bulk : (Fin q → TorusSite u) → ℝ := fun y =>
      ∑' x₁ : LatticeSite,
        if projTorus N x₁ ∈ A then
          fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂) *
          (∏ i : Fin p, fam.C_ker h
            (twoVertexSite x₀ x₁ (v₁ i) (a₁ i))
            (twoVertexSite x₀ x₁ (v₂ i) (a₂ i))) *
          (∏ j : Fin q, torusP fam h u
            (projTorus N (twoVertexSite x₀ x₁ (vP j) (w j))) (y j))
        else 0
    (∑ y : Fin q → TorusSite u, |T_torus y - T_bulk y|) ≤
      (p : ℝ) * H ^ (p + 1) * P₀ ^ q * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) := by
  intro N H P₀ S T_torus T_bulk
  have hC_unif := fam_C_uniform_H_bounds fam h u hlam_pos hlam_le
  have hH_nn : 0 ≤ H := covEnvConst_nonneg fam
  have hP₀_nn : 0 ≤ P₀ := le_trans zero_le_one (le_max_left 1 fam.C0)
  -- Shorthand lifted second anchor `x₁(z₁, k) = liftSite z₁ + N • k`
  let x1Of : TorusSite N → LatticeSite → LatticeSite :=
    fun z₁ k => latAdd (liftSite z₁) (latScale (N : ℤ) k)
  -- Period invariance of `projTorus N (twoVertexSite x₀ (x1Of z₁ k) v off)`
  have hproj_site : ∀ (z₁ : TorusSite N) (k : LatticeSite) (v : Bool) (off : LatticeSite),
      projTorus N (twoVertexSite x₀ (x1Of z₁ k) v off) =
      projTorus N (twoVertexSite x₀ (liftSite z₁) v off) := by
    intro z₁ k v off
    cases v
    · rfl
    · simp only [twoVertexSite, x1Of, ↓reduceIte]
      have heq : latAdd (latAdd (liftSite z₁) (latScale (N : ℤ) k)) off =
          latAdd (latAdd (liftSite z₁) off) (latScale (N : ℤ) k) := by
        apply Prod.ext <;> dsimp only [latAdd, latScale] <;> ring
      rw [heq, projTorus_add_scale]
  -- Absolute summability of the crossing `fam.C_ker h (x₀ + d₁) (x₁ + d₂) * exp(λ D₀)` over `x₁ : LatticeSite`
  let eD2 : LatticeSite ≃ LatticeSite :=
    { toFun := fun x₁ => latAdd x₁ d₂
      invFun := fun z => (z.1 - d₂.1, z.2 - d₂.2)
      left_inv := fun ⟨a, b⟩ => by simp [latAdd]
      right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
  have hCross_w_summ : Summable (fun x₁ : LatticeSite =>
      |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)| * Real.exp (lam * latDist (latAdd x₀ d₁) (latAdd x₁ d₂))) :=
    eD2.summable_iff.mpr (hC_unif.2.2 (latAdd x₀ d₁)).1
  have hCross_w_le : (∑' x₁ : LatticeSite,
      |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)| * Real.exp (lam * latDist (latAdd x₀ d₁) (latAdd x₁ d₂))) ≤ H := by
    have heq := eD2.tsum_eq (fun z => |fam.C_ker h (latAdd x₀ d₁) z| * Real.exp (lam * latDist (latAdd x₀ d₁) z))
    change (∑' x₁ : LatticeSite, |fam.C_ker h (latAdd x₀ d₁) (eD2 x₁)| *
        Real.exp (lam * latDist (latAdd x₀ d₁) (eD2 x₁))) ≤ H
    rw [heq]
    exact (hC_unif.2.2 (latAdd x₀ d₁)).2
  have hCross_abs_summ : Summable (fun x₁ : LatticeSite => |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x₁ => ?_) hCross_w_summ
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hlam_pos.le (latDist_nonneg _ _)))
  -- Uniform bound on `|torusP|` entry `≤ P₀`
  have htorusP_abs_le : ∀ (x_t : TorusSite N) (y_t : TorusSite u), |torusP fam h u x_t y_t| ≤ P₀ := by
    intro x_t y_t
    calc |torusP fam h u x_t y_t|
        ≤ ∑ z : TorusSite u, |torusP fam h u x_t z| :=
          Finset.single_le_sum (f := fun z : TorusSite u => |torusP fam h u x_t z|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ y_t)
      _ ≤ fam.C0 := torusP_row_abs_sum_le fam h u x_t
      _ ≤ P₀ := le_max_right 1 fam.C0
  -- Express `T_torus y - T_bulk y` as a single `∑ z₁ ∈ A, ∑' k` difference!
  let cProdTorus : TorusSite N → ℝ := fun z₁ =>
    ∏ i : Fin p, torusC fam h u
      (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₁ i) (a₁ i)))
      (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₂ i) (a₂ i)))
  let cProdBulk : LatticeSite → ℝ := fun x₁ =>
    ∏ i : Fin p, fam.C_ker h
      (twoVertexSite x₀ x₁ (v₁ i) (a₁ i))
      (twoVertexSite x₀ x₁ (v₂ i) (a₂ i))
  let pProd : TorusSite N → (Fin q → TorusSite u) → ℝ := fun z₁ y =>
    ∏ j : Fin q, torusP fam h u (projTorus N (twoVertexSite x₀ (liftSite z₁) (vP j) (w j))) (y j)
  have hBulk_summ_y : ∀ y : Fin q → TorusSite u,
      Summable (fun x₁ : LatticeSite =>
        if projTorus N x₁ ∈ A then
          fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂) * cProdBulk x₁ *
            (∏ j : Fin q, torusP fam h u (projTorus N (twoVertexSite x₀ x₁ (vP j) (w j))) (y j))
        else 0) := by
    intro y
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x₁ => ?_)
      (hCross_abs_summ.mul_right (H ^ p * P₀ ^ q)))
    split_ifs
    · rw [abs_mul, abs_mul]
      have h1 : |cProdBulk x₁| ≤ H ^ p := by
        dsimp only [cProdBulk]; rw [Finset.abs_prod]
        exact prod_le_pow_fin (fun i => |fam.C_ker h _ _|) H (fun _ => abs_nonneg _) (fun _ => hC_unif.1 _ _)
      have h2 : |∏ j : Fin q, torusP fam h u (projTorus N (twoVertexSite x₀ x₁ (vP j) (w j))) (y j)| ≤ P₀ ^ q := by
        rw [Finset.abs_prod]
        exact prod_le_pow_fin (fun j => |torusP fam h u _ _|) P₀ (fun _ => abs_nonneg _) (fun _ => htorusP_abs_le _ _)
      calc |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)| * |cProdBulk x₁| *
              |∏ j : Fin q, torusP fam h u (projTorus N (twoVertexSite x₀ x₁ (vP j) (w j))) (y j)|
          ≤ |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)| * H ^ p * P₀ ^ q :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) (pow_nonneg hH_nn p))
        _ = |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)| * (H ^ p * P₀ ^ q) := by ring
    · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg hH_nn p) (pow_nonneg hP₀_nn q))
  have hDiff_eq : ∀ y : Fin q → TorusSite u,
      T_torus y - T_bulk y =
        ∑ z₁ ∈ A, ∑' k : LatticeSite,
          fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) *
            (cProdTorus z₁ - cProdBulk (x1Of z₁ k)) * pProd z₁ y := by
    intro y
    have hT : T_torus y = ∑ z₁ ∈ A, ∑' k : LatticeSite,
        fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) * cProdTorus z₁ * pProd z₁ y := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      have hC := torusC_projTorus_eq_tsum hL fam h u (latAdd x₀ d₁) (latAdd (liftSite z₁) d₂)
      change torusC fam h u (projTorus N (latAdd x₀ d₁)) (projTorus N (latAdd (liftSite z₁) d₂)) *
          cProdTorus z₁ * pProd z₁ y = _
      rw [hC, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      have hx_eq : latAdd (latAdd (liftSite z₁) d₂) (latScale (N : ℤ) k) = latAdd (x1Of z₁ k) d₂ := by
        apply Prod.ext <;> dsimp only [latAdd, latScale, x1Of] <;> ring
      rw [hx_eq]
    have hB : T_bulk y = ∑ z₁ ∈ A, ∑' k : LatticeSite,
        fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) * cProdBulk (x1Of z₁ k) * pProd z₁ y := by
      have hsp := tsum_indicator_projTorus_eq A
        (fun x₁ => fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂) * cProdBulk x₁ *
          (∏ j : Fin q, torusP fam h u (projTorus N (twoVertexSite x₀ x₁ (vP j) (w j))) (y j)))
        (hBulk_summ_y y)
      change (∑' x₁ : LatticeSite, if projTorus N x₁ ∈ A then _ else 0) = _
      rw [hsp]
      refine Finset.sum_congr rfl fun z₁ _ => tsum_congr fun k => ?_
      congr 1
      dsimp only [pProd]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hproj_site z₁ k (vP j) (w j)]
    rw [hT, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    have hs_k_abs : Summable (fun k : LatticeSite => |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)|) :=
      ((torusLatticeEquiv N).summable_iff.mpr hCross_abs_summ).prod_factor z₁
    have hs1 : Summable (fun k : LatticeSite =>
        fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) * cProdTorus z₁ * pProd z₁ y) :=
      ((Summable.of_abs hs_k_abs).mul_right (cProdTorus z₁)).mul_right (pProd z₁ y)
    have hs2 : Summable (fun k : LatticeSite =>
        fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) * cProdBulk (x1Of z₁ k) * pProd z₁ y) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
        (hs_k_abs.mul_right (H ^ p * |pProd z₁ y|)))
      rw [abs_mul, abs_mul]
      have h1 : |cProdBulk (x1Of z₁ k)| ≤ H ^ p := by
        dsimp only [cProdBulk]; rw [Finset.abs_prod]
        exact prod_le_pow_fin (fun i => |fam.C_ker h _ _|) H (fun _ => abs_nonneg _) (fun _ => hC_unif.1 _ _)
      calc |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| * |cProdBulk (x1Of z₁ k)| * |pProd z₁ y|
          ≤ |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| * H ^ p * |pProd z₁ y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)
        _ = |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| * (H ^ p * |pProd z₁ y|) := by ring
    rw [← hs1.tsum_sub hs2]
    exact tsum_congr fun k => by ring
  -- Pointwise telescoping bound for `|cProdTorus z₁ - cProdBulk (x1Of z₁ k)|`
  have hcProd_diff : ∀ (z₁ : TorusSite N) (k : LatticeSite),
      |cProdTorus z₁ - cProdBulk (x1Of z₁ k)| ≤
        (p : ℝ) * H ^ p * (Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) *
          Real.exp (lam * latDist (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂))) := by
    intro z₁ k
    let x₁ := x1Of z₁ k
    let D₀ := latDist (latAdd x₀ d₁) (latAdd x₁ d₂)
    let δ := Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) * Real.exp (lam * D₀)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have hd_i : ∀ i : Fin p,
        |torusC fam h u
            (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₁ i) (a₁ i)))
            (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₂ i) (a₂ i))) -
          fam.C_ker h (twoVertexSite x₀ x₁ (v₁ i) (a₁ i)) (twoVertexSite x₀ x₁ (v₂ i) (a₂ i))| ≤
        H * δ := by
      intro i
      rw [← hproj_site z₁ k (v₁ i) (a₁ i), ← hproj_site z₁ k (v₂ i) (a₂ i)]
      have hbd := torusC_sub_inf_unrestricted_le hL fam h u hlam_pos hlam_le
        (twoVertexSite x₀ x₁ (v₁ i) (a₁ i)) (twoVertexSite x₀ x₁ (v₂ i) (a₂ i))
      have hdist_le : latDist (twoVertexSite x₀ x₁ (v₁ i) (a₁ i)) (twoVertexSite x₀ x₁ (v₂ i) (a₂ i)) ≤
          D₀ + S := by
        have h1 := twoVertexSite_pair_dist_le x₀ x₁ d₁ d₂ (a₁ i) (a₂ i) (v₁ i) (v₂ i)
        have h2 : latDist (0, 0) (a₁ i) + latDist (0, 0) (a₂ i) ≤
            ∑ i' : Fin p, (latDist (0, 0) (a₁ i') + latDist (0, 0) (a₂ i')) :=
          Finset.single_le_sum (fun i' _ => add_nonneg (latDist_nonneg _ _) (latDist_nonneg _ _))
            (Finset.mem_univ i)
        have h3 : 0 ≤ ∑ j : Fin q, latDist (0, 0) (w j) :=
          Finset.sum_nonneg fun _ _ => latDist_nonneg _ _
        dsimp only [D₀, S]; linarith
      have hexp : Real.exp (lam * latDist (twoVertexSite x₀ x₁ (v₁ i) (a₁ i))
            (twoVertexSite x₀ x₁ (v₂ i) (a₂ i))) ≤ Real.exp (lam * S) * Real.exp (lam * D₀) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hlam_pos, hdist_le])
      calc _ ≤ H * Real.exp (-lam * (N : ℝ)) *
              Real.exp (lam * latDist (twoVertexSite x₀ x₁ (v₁ i) (a₁ i))
                (twoVertexSite x₀ x₁ (v₂ i) (a₂ i))) := hbd
        _ ≤ H * Real.exp (-lam * (N : ℝ)) * (Real.exp (lam * S) * Real.exp (lam * D₀)) :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hH_nn (Real.exp_pos _).le)
        _ = H * δ := by dsimp only [δ]; ring
    exact abs_prod_sub_prod_le_mul
      (fun i : Fin p => torusC fam h u
        (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₁ i) (a₁ i)))
        (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₂ i) (a₂ i))))
      (fun i : Fin p => fam.C_ker h (twoVertexSite x₀ x₁ (v₁ i) (a₁ i)) (twoVertexSite x₀ x₁ (v₂ i) (a₂ i)))
      hH_nn hδ_nn (fun _ => hC_unif.2.1 _ _) (fun _ => hC_unif.1 _ _) hd_i
  -- Bound `|T_torus y - T_bulk y|` and sum over `y : Fin q → TorusSite u`!
  let cFac : ℝ := (p : ℝ) * H ^ p * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S)
  have hcFac_nn : 0 ≤ cFac := by dsimp only [cFac]; positivity
  let wCross : TorusSite N → LatticeSite → ℝ := fun z₁ k =>
    |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| *
      Real.exp (lam * latDist (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂))
  have hwCross_summ : ∀ z₁ : TorusSite N, Summable (fun k : LatticeSite => wCross z₁ k) := fun z₁ =>
    ((torusLatticeEquiv N).summable_iff.mpr hCross_w_summ).prod_factor z₁
  have hterm_y : ∀ y : Fin q → TorusSite u,
      |T_torus y - T_bulk y| ≤
        cFac * ∑ z₁ ∈ A, (∑' k : LatticeSite, wCross z₁ k) * |pProd z₁ y| := by
    intro y
    rw [hDiff_eq y, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z₁ _ => ?_)
    have hpt_k : ∀ k : LatticeSite,
        |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) *
          (cProdTorus z₁ - cProdBulk (x1Of z₁ k)) * pProd z₁ y| ≤
        (cFac * |pProd z₁ y|) * wCross z₁ k := by
      intro k
      rw [abs_mul, abs_mul]
      have h1 := hcProd_diff z₁ k
      calc |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| *
              |cProdTorus z₁ - cProdBulk (x1Of z₁ k)| * |pProd z₁ y|
          ≤ |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| *
              ((p : ℝ) * H ^ p * (Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) *
                Real.exp (lam * latDist (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)))) * |pProd z₁ y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)
        _ = (cFac * |pProd z₁ y|) * wCross z₁ k := by dsimp only [cFac, wCross]; ring
    have hs_abs_k : Summable (fun k : LatticeSite =>
        |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) *
          (cProdTorus z₁ - cProdBulk (x1Of z₁ k)) * pProd z₁ y|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt_k
        ((hwCross_summ z₁).mul_left (cFac * |pProd z₁ y|))
    have hnorm : |∑' k : LatticeSite,
          fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) *
            (cProdTorus z₁ - cProdBulk (x1Of z₁ k)) * pProd z₁ y| ≤
        ∑' k : LatticeSite, |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) *
          (cProdTorus z₁ - cProdBulk (x1Of z₁ k)) * pProd z₁ y| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun k => fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) *
          (cProdTorus z₁ - cProdBulk (x1Of z₁ k)) * pProd z₁ y)
        (by simpa only [Real.norm_eq_abs] using hs_abs_k)
    have hts := hs_abs_k.tsum_le_tsum hpt_k ((hwCross_summ z₁).mul_left (cFac * |pProd z₁ y|))
    rw [tsum_mul_left] at hts
    calc _ ≤ (cFac * |pProd z₁ y|) * ∑' k : LatticeSite, wCross z₁ k := hnorm.trans hts
      _ = cFac * ((∑' k : LatticeSite, wCross z₁ k) * |pProd z₁ y|) := by ring
  -- Swap finite sums `∑ y` and `∑ z₁ ∈ A`, bound `∑ y |pProd z₁ y| ≤ P₀^q`, then `∑ z₁ ∈ A ∑' k wCross ≤ H`!
  have hsum_all : (∑ y : Fin q → TorusSite u, |T_torus y - T_bulk y|) ≤
      cFac * P₀ ^ q * ∑ z₁ ∈ A, ∑' k : LatticeSite, wCross z₁ k := by
    calc (∑ y : Fin q → TorusSite u, |T_torus y - T_bulk y|)
        ≤ ∑ y : Fin q → TorusSite u, cFac * ∑ z₁ ∈ A, (∑' k : LatticeSite, wCross z₁ k) * |pProd z₁ y| :=
          Finset.sum_le_sum fun y _ => hterm_y y
      _ = cFac * ∑ z₁ ∈ A, (∑' k : LatticeSite, wCross z₁ k) * ∑ y : Fin q → TorusSite u, |pProd z₁ y| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun z₁ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ cFac * ∑ z₁ ∈ A, (∑' k : LatticeSite, wCross z₁ k) * P₀ ^ q := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z₁ _ => ?_) hcFac_nn
          refine mul_le_mul_of_nonneg_left ?_ (tsum_nonneg fun _ => by dsimp only [wCross]; positivity)
          have hP_bd := sum_prod_torusP_abs_le fam h u
            (fun j : Fin q => projTorus N (twoVertexSite x₀ (liftSite z₁) (vP j) (w j)))
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) hP_bd
          dsimp only [pProd]; exact Finset.abs_prod _ _
      _ = cFac * P₀ ^ q * ∑ z₁ ∈ A, ∑' k : LatticeSite, wCross z₁ k := by
          rw [← Finset.sum_mul]; ring
  -- Bound `∑ z₁ ∈ A, ∑' k, wCross z₁ k ≤ ∑' x₁, |C(x₀ + d₁, x₁ + d₂)| * exp(λ D₀) ≤ H`!
  have hA_le_H : (∑ z₁ ∈ A, ∑' k : LatticeSite, wCross z₁ k) ≤ H := by
    have hcomp_w : Summable (fun p : TorusSite N × LatticeSite =>
        |fam.C_ker h (latAdd x₀ d₁) (latAdd (torusLatticeEquiv N p) d₂)| *
          Real.exp (lam * latDist (latAdd x₀ d₁) (latAdd (torusLatticeEquiv N p) d₂))) :=
      (torusLatticeEquiv N).summable_iff.mpr hCross_w_summ
    have hall_eq : (∑ z₁ : TorusSite N, ∑' k : LatticeSite, wCross z₁ k) =
        ∑' x₁ : LatticeSite, |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)| *
          Real.exp (lam * latDist (latAdd x₀ d₁) (latAdd x₁ d₂)) := by
      rw [← (torusLatticeEquiv N).tsum_eq,
        Summable.tsum_prod' hcomp_w (fun z => hcomp_w.prod_factor z), tsum_fintype]
      rfl
    have hsub : (∑ z₁ ∈ A, ∑' k : LatticeSite, wCross z₁ k) ≤
        ∑ z₁ : TorusSite N, ∑' k : LatticeSite, wCross z₁ k :=
      Finset.sum_le_univ_sum_of_nonneg fun z₁ => tsum_nonneg fun _ => by dsimp only [wCross]; positivity
    exact (hsub.trans_eq hall_eq).trans hCross_w_le
  calc (∑ y : Fin q → TorusSite u, |T_torus y - T_bulk y|)
      ≤ cFac * P₀ ^ q * H := hsum_all.trans (mul_le_mul_of_nonneg_left hA_le_H (by positivity))
    _ = (p : ℝ) * H ^ (p + 1) * P₀ ^ q * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) := by
        dsimp only [cFac]; rw [pow_succ]; ring

/-! ### 3. Pure-Lean All-Order Gaussian Stein Identity & 3rd / 6th Isserlis–Wick Moments -/

private lemma integrable_pow_mul_exp_neg_sq_wcw {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-a * t ^ 2)) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hdom : Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq ha2
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  let C : ℝ := 1 + (Nat.factorial k : ℝ) / (a / 2) ^ k
  have hcont : Continuous (fun t : ℝ => t ^ k * Real.exp (-a * t ^ 2)) :=
    (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine (hdom.const_mul C).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hsplit : Real.exp (-a * t ^ 2) = Real.exp (-(a / 2) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  by_cases ht1 : |t| ≤ 1
  · calc |t| ^ k * Real.exp (-(a / 2) * t ^ 2)
        ≤ 1 ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht1 k)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (Real.exp_pos _).le (by positivity)
      _ = 1 := by simp
      _ ≤ C := by dsimp only [C]; linarith [div_nonneg hfac_pos.le (pow_nonneg ha2.le k)]
  · push Not at ht1
    have hpow : |t| ^ k ≤ (t ^ 2) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (by nlinarith [sq_abs t]) k
    have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg ha2.le (sq_nonneg t)) (k + 1)
    have hterm : ((a / 2) * t ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((a / 2) * t ^ 2) :=
      (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hexp
    have hinv : Real.exp (-(a / 2) * t ^ 2) ≤ (Nat.factorial k : ℝ) / ((a / 2) * t ^ 2) ^ k := by
      have hpos_d : 0 < ((a / 2) * t ^ 2) ^ k := pow_pos (mul_pos ha2 (by nlinarith [sq_abs t])) k
      rw [show -(a / 2) * t ^ 2 = -((a / 2) * t ^ 2) by ring, Real.exp_neg, le_div_iff₀ hpos_d]
      have hmul : ((a / 2) * t ^ 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((a / 2) * t ^ 2) := by
        rw [mul_comm (Nat.factorial k : ℝ)]; exact (div_le_iff₀ hfac_pos).mp hterm
      have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (Real.exp_pos ((a / 2) * t ^ 2)).le)
      have hcan : (Real.exp ((a / 2) * t ^ 2))⁻¹ * ((Nat.factorial k : ℝ) * Real.exp ((a / 2) * t ^ 2)) =
          (Nat.factorial k : ℝ) := by field_simp [(Real.exp_pos _).ne']
      linarith
    have ht2_pos : 0 < (t ^ 2) ^ k := pow_pos (by nlinarith [sq_abs t]) k
    calc |t| ^ k * Real.exp (-(a / 2) * t ^ 2)
        ≤ (t ^ 2) ^ k * ((Nat.factorial k : ℝ) / ((a / 2) * t ^ 2) ^ k) :=
          mul_le_mul hpow hinv (Real.exp_pos _).le (by positivity)
      _ = (Nat.factorial k : ℝ) / (a / 2) ^ k := by
          rw [mul_pow]; field_simp [ht2_pos.ne', (pow_pos ha2 k).ne']
      _ ≤ C := by dsimp only [C]; linarith

private lemma tendsto_pow_mul_exp_neg_sq_atTop_wcw {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-a * t ^ 2)) atTop (nhds 0) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  refine squeeze_zero_norm' (a := fun t => ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)) * t⁻¹) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by linarith : 0 < t),
      abs_of_pos (Real.exp_pos _)]
    have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg ha.le (sq_nonneg t)) (k + 2)
    have hterm : (a * t ^ 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp (a * t ^ 2) :=
      (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).trans hexp
    have hinv : Real.exp (-a * t ^ 2) ≤ (Nat.factorial (k + 1) : ℝ) / (a * t ^ 2) ^ (k + 1) := by
      have hd : 0 < (a * t ^ 2) ^ (k + 1) := pow_pos (by positivity) _
      rw [show -a * t ^ 2 = -(a * t ^ 2) by ring, Real.exp_neg, le_div_iff₀ hd]
      have hmul : (a * t ^ 2) ^ (k + 1) ≤ (Nat.factorial (k + 1) : ℝ) * Real.exp (a * t ^ 2) := by
        rw [mul_comm (Nat.factorial (k + 1) : ℝ)]; exact (div_le_iff₀ hfac_pos).mp hterm
      have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (Real.exp_pos (a * t ^ 2)).le)
      have hcan : (Real.exp (a * t ^ 2))⁻¹ * ((Nat.factorial (k + 1) : ℝ) * Real.exp (a * t ^ 2)) =
          (Nat.factorial (k + 1) : ℝ) := by field_simp [(Real.exp_pos _).ne']
      linarith
    have hpow : t ^ (k + 1) ≤ (t ^ 2) ^ (k + 1) :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) (k + 1)
    have ht_pos : 0 < t := by linarith
    calc t ^ k * Real.exp (-a * t ^ 2)
        ≤ t ^ k * ((Nat.factorial (k + 1) : ℝ) / (a * t ^ 2) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ t ^ k * ((Nat.factorial (k + 1) : ℝ) / (a ^ (k + 1) * t ^ (k + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_pow]
          exact div_le_div_of_nonneg_left hfac_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hpow (pow_nonneg ha.le _))
      _ = ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)) * t⁻¹ := by
          rw [pow_succ t k]; field_simp [ht_pos.ne', (pow_pos ha (k + 1)).ne']
  · simpa using (tendsto_inv_atTop_zero.const_mul ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)))

private lemma integral_gauss_odd_wcw {a : ℝ} (k : ℕ) (hk : Odd k) :
    ∫ t : ℝ, t ^ k * Real.exp (-a * t ^ 2) = 0 := by
  have hneg : ∫ t : ℝ, (-t) ^ k * Real.exp (-a * (-t) ^ 2) =
      ∫ t : ℝ, t ^ k * Real.exp (-a * t ^ 2) :=
    integral_neg_eq_self (fun t : ℝ => t ^ k * Real.exp (-a * t ^ 2)) volume
  have hpt : (fun t : ℝ => (-t) ^ k * Real.exp (-a * (-t) ^ 2)) =
      fun t => -(t ^ k * Real.exp (-a * t ^ 2)) := by
    ext t; rw [hk.neg_pow, neg_sq]; ring
  rw [hpt, integral_neg] at hneg
  linarith

private lemma integral_gauss_pow_step_wcw {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫ t : ℝ, t ^ (k + 2) * Real.exp (-a * t ^ 2) =
      ((k + 1 : ℝ) / (2 * a)) * ∫ t : ℝ, t ^ k * Real.exp (-a * t ^ 2) := by
  let F : ℝ → ℝ := fun t => -(1 / (2 * a)) * (t ^ (k + 1) * Real.exp (-a * t ^ 2))
  let f : ℝ → ℝ := fun t => t ^ (k + 2) * Real.exp (-a * t ^ 2) -
    ((k + 1 : ℝ) / (2 * a)) * (t ^ k * Real.exp (-a * t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t :=
      hasDerivAt_pow (k + 1) t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-a * s ^ 2))
        (Real.exp (-a * t ^ 2) * (-2 * a * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-2 * a * t) t := by
        have := (hasDerivAt_pow 2 t).const_mul (-a)
        convert this using 1; ring
      exact hsq.exp
    have h3 := (h1.mul h2).const_mul (-(1 / (2 * a)))
    convert h3 using 1
    dsimp only [f]
    push_cast
    have ha_ne : a ≠ 0 := ha.ne'
    have hpow1 : t ^ (k + 2) = t ^ (k + 1) * t := by rw [pow_succ]
    rw [hpow1]
    field_simp [ha_ne]
    ring
  have hf_int : Integrable f :=
    (integrable_pow_mul_exp_neg_sq_wcw ha (k + 2)).sub
      ((integrable_pow_mul_exp_neg_sq_wcw ha k).const_mul _)
  have hF_top : Tendsto F atTop (nhds 0) := by
    simpa [F] using (tendsto_pow_mul_exp_neg_sq_atTop_wcw ha (k + 1)).const_mul (-(1 / (2 * a)))
  have hF_bot : Tendsto F atBot (nhds 0) := by
    have hcomp : Tendsto (fun t : ℝ => F (-t)) atTop (nhds 0) := by
      have hrew : (fun t : ℝ => F (-t)) =
          fun t => (-(1 / (2 * a)) * (-1 : ℝ) ^ (k + 1)) * (t ^ (k + 1) * Real.exp (-a * t ^ 2)) := by
        ext t; dsimp only [F]; rw [neg_sq, show (-t) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * t ^ (k + 1) by
          rw [← mul_pow]; simp]; ring
      rw [hrew]
      simpa using (tendsto_pow_mul_exp_neg_sq_atTop_wcw ha (k + 1)).const_mul (-(1 / (2 * a)) * (-1 : ℝ) ^ (k + 1))
    simpa only [Function.comp_def, neg_neg] using hcomp.comp tendsto_neg_atBot_atTop
  have hzero : ∫ t : ℝ, f t = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hf_int hF_bot hF_top
  have hsub : ∫ t : ℝ, f t =
      (∫ t : ℝ, t ^ (k + 2) * Real.exp (-a * t ^ 2)) -
      ((k + 1 : ℝ) / (2 * a)) * (∫ t : ℝ, t ^ k * Real.exp (-a * t ^ 2)) := by
    dsimp only [f]
    rw [integral_sub (integrable_pow_mul_exp_neg_sq_wcw ha (k + 2))
      ((integrable_pow_mul_exp_neg_sq_wcw ha k).const_mul _), integral_const_mul]
  linarith

/-- Normalized 1D Gaussian moment ratio `E_{N(0, lam⁻¹)}[t^m]`. -/
private noncomputable def gaussMom1D (lam : ℝ) (m : ℕ) : ℝ :=
  (∫ t : ℝ, t ^ m * Real.exp (-(lam / 2) * t ^ 2)) /
    (∫ t : ℝ, Real.exp (-(lam / 2) * t ^ 2))

/-- Exact 1D Gaussian Stein identity for ALL `m : ℕ` (including `m = 0`!). -/
private lemma gaussMom1D_stein {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    gaussMom1D lam (m + 1) = (m : ℝ) * lam⁻¹ * gaussMom1D lam (m - 1) := by
  cases m with
  | zero =>
    unfold gaussMom1D
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_one]
    have h1 := integral_gauss_odd_wcw (a := lam / 2) 1 odd_one
    simp only [pow_one] at h1
    rw [show (fun t : ℝ => t * Real.exp (-(lam / 2) * t ^ 2)) =
        fun t => t * Real.exp (-(lam / 2) * t ^ 2) from rfl]
    have h1' : ∫ t : ℝ, t * Real.exp (-(lam / 2) * t ^ 2) = 0 := by
      simpa [neg_mul] using h1
    rw [h1', zero_div]
  | succ n =>
    unfold gaussMom1D
    have hstep := integral_gauss_pow_step_wcw (half_pos hlam) n
    have hrew : (∫ t : ℝ, t ^ (n + 2) * Real.exp (-(lam / 2) * t ^ 2)) =
        (((n : ℝ) + 1) / (2 * (lam / 2))) * ∫ t : ℝ, t ^ n * Real.exp (-(lam / 2) * t ^ 2) := by
      simpa [neg_mul] using hstep
    simp only [Nat.add_sub_cancel]
    rw [hrew, mul_div_assoc]
    congr 1
    push_cast
    field_simp [hlam.ne']

private lemma integrable_fin_prod_wcw {N : ℕ} (f : Fin N → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : Fin N → ℝ => ∏ i : Fin N, f i (x i)) := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨by rw [hvol]; exact ENNReal.one_lt_top⟩
    exact integrable_const 1
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (hf 0).mul_prod (ih (fun j => f j.succ) (fun j => hf j.succ))
    exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod).congr
      (Filter.Eventually.of_forall fun x => by
        simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl)

private lemma integral_pi_prod_wcw {N : ℕ} (f : Fin N → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) :
    (∫ x : Fin N → ℝ, ∏ i : Fin N, f i (x i)) = ∏ i : Fin N, ∫ t : ℝ, f i t := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    simp [MeasureTheory.integral_const, measureReal_def, hvol]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have heq : ∀ x : Fin (m + 1) → ℝ, (∏ i : Fin (m + 1), f i (x i)) =
        (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) (e x) := fun x => by
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl
    simp_rw [heq]
    rw [hmp.integral_comp' (g := fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)),
      MeasureTheory.integral_prod_mul (f := f 0) (g := fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j)),
      ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

private lemma diag_gauss_monomial_ratio_wcw {N : ℕ} (lam : Fin N → ℝ) (hlam : ∀ a, 0 < lam a)
    (deg : Fin N → ℕ) :
    (∫ y : Fin N → ℝ, (∏ a : Fin N, y a ^ deg a) * (∏ a : Fin N, Real.exp (-(lam a / 2) * y a ^ 2))) /
      (∫ y : Fin N → ℝ, ∏ a : Fin N, Real.exp (-(lam a / 2) * y a ^ 2)) =
    ∏ a : Fin N, gaussMom1D (lam a) (deg a) := by
  have hnum_eq : (fun y : Fin N → ℝ => (∏ a : Fin N, y a ^ deg a) *
        (∏ a : Fin N, Real.exp (-(lam a / 2) * y a ^ 2))) =
      fun y => ∏ a : Fin N, (y a ^ deg a * Real.exp (-(lam a / 2) * y a ^ 2)) := by
    ext y; rw [← Finset.prod_mul_distrib]
  rw [hnum_eq]
  have hint_num : ∀ a : Fin N, Integrable (fun t : ℝ => t ^ deg a * Real.exp (-(lam a / 2) * t ^ 2)) :=
    fun a => integrable_pow_mul_exp_neg_sq_wcw (half_pos (hlam a)) (deg a)
  have hint_den : ∀ a : Fin N, Integrable (fun t : ℝ => Real.exp (-(lam a / 2) * t ^ 2)) :=
    fun a => integrable_exp_neg_mul_sq (half_pos (hlam a))
  rw [integral_pi_prod_wcw _ hint_num, integral_pi_prod_wcw _ hint_den, ← Finset.prod_div_distrib]
  rfl

/-- Rewriting a product over a finset `s : Finset (Fin k)` of coordinate evaluations `y (f r)`
as a coordinate-multiplicity monomial `∏ c : Fin N, y c ^ (∑ r ∈ s, if c = f r then 1 else 0)`. -/
private lemma prod_coord_eq_prod_pow {N k : ℕ} (s : Finset (Fin k)) (f : Fin k → Fin N)
    (y : Fin N → ℝ) :
    (∏ r ∈ s, y (f r)) = ∏ c : Fin N, y c ^ (∑ r ∈ s, if c = f r then 1 else 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, ih]
    have hsplit : ∀ c : Fin N,
        y c ^ (∑ r ∈ Finset.cons a s ha, if c = f r then 1 else 0) =
        y c ^ (if c = f a then 1 else 0) * y c ^ (∑ r ∈ s, if c = f r then 1 else 0) := fun c => by
      rw [Finset.sum_cons, pow_add]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single (f a)]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **All-Order Diagonal Gaussian Stein Recursion:**
for any `a₀ : Fin N` and `f : Fin k → Fin N`,
`E_diag[y a₀ * ∏ r, y (f r)] = ∑ j : Fin k, (if a₀ = f j then (lam a₀)⁻¹ else 0) * E_diag[∏_{r ≠ j} y (f r)]`! -/
private lemma diagRatio_stein {N k : ℕ} (lam : Fin N → ℝ) (hlam : ∀ c, 0 < lam c)
    (a₀ : Fin N) (f : Fin k → Fin N) :
    (∏ c : Fin N, gaussMom1D (lam c) ((∑ r : Fin k, if c = f r then 1 else 0) +
        if c = a₀ then 1 else 0)) =
      ∑ j : Fin k, (if a₀ = f j then (lam a₀)⁻¹ else 0) *
        ∏ c : Fin N, gaussMom1D (lam c) (∑ r ∈ Finset.univ.erase j, if c = f r then 1 else 0) := by
  let deg : Fin N → ℕ := fun c => ∑ r : Fin k, if c = f r then 1 else 0
  have hLHS : (∏ c : Fin N, gaussMom1D (lam c) (deg c + if c = a₀ then 1 else 0)) =
      (deg a₀ : ℝ) * (lam a₀)⁻¹ * gaussMom1D (lam a₀) (deg a₀ - 1) *
        ∏ c ∈ Finset.univ.erase a₀, gaussMom1D (lam c) (deg c) := by
    have hmul := Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
      (fun c : Fin N => gaussMom1D (lam c) (deg c + if c = a₀ then 1 else 0)) (Finset.mem_univ a₀)
    rw [← hmul]
    simp only [↓reduceIte]
    rw [gaussMom1D_stein (hlam a₀) (deg a₀)]
    congr 1
    refine Finset.prod_congr rfl fun c hc => ?_
    have hne : c ≠ a₀ := (Finset.mem_erase.mp hc).1
    simp [hne]
  have hRHS_term : ∀ j : Fin k,
      (if a₀ = f j then (lam a₀)⁻¹ else 0) *
        (∏ c : Fin N, gaussMom1D (lam c) (∑ r ∈ Finset.univ.erase j, if c = f r then 1 else 0)) =
      if a₀ = f j then
        (lam a₀)⁻¹ * gaussMom1D (lam a₀) (deg a₀ - 1) *
          ∏ c ∈ Finset.univ.erase a₀, gaussMom1D (lam c) (deg c)
      else 0 := by
    intro j
    by_cases hj : a₀ = f j
    · subst hj
      simp only [↓reduceIte]
      have hmul := Finset.mul_prod_erase (Finset.univ : Finset (Fin N))
        (fun c : Fin N => gaussMom1D (lam c) (∑ r ∈ Finset.univ.erase j, if c = f r then 1 else 0))
        (Finset.mem_univ (f j))
      rw [← hmul, ← mul_assoc]
      congr 1
      · congr 2
        have hsum_er : deg (f j) = (∑ r ∈ Finset.univ.erase j, if f j = f r then 1 else 0) + 1 := by
          dsimp only [deg]
          rw [← Finset.add_sum_erase Finset.univ (fun r : Fin k => if f j = f r then 1 else 0)
            (Finset.mem_univ j), ite_eq_left_iff.mpr (fun h => absurd rfl h), add_comm]
        omega
      · refine Finset.prod_congr rfl fun c hc => ?_
        have hne : c ≠ f j := (Finset.mem_erase.mp hc).1
        congr 1
        dsimp only [deg]
        rw [← Finset.add_sum_erase Finset.univ (fun r : Fin k => if c = f r then 1 else 0)
          (Finset.mem_univ j), ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add]
    · simp [hj]
  rw [hLHS]
  simp_rw [hRHS_term]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (fun j : Fin k => a₀ = f j)).card : ℝ) = (deg a₀ : ℝ) := by
    have hnat : (Finset.univ.filter (fun j : Fin k => a₀ = f j)).card = deg a₀ := by
      dsimp only [deg]; rw [Finset.sum_boole, Nat.cast_id]
    exact_mod_cast hnat
  rw [hcard]; ring

/-- **All-Order Pure-Lean Gaussian Stein Identity for `centeredGaussProb Q`:**
for ANY symmetric positive-definite `Q : Matrix (Fin N) (Fin N) ℝ` with `Q * Cov = 1`, ANY `k : ℕ`,
`i₀ : Fin N`, and `idx : Fin k → Fin N`:
`∫ z, z i₀ * ∏ r : Fin k, z (idx r) ∂(centeredGaussProb Q) = ∑ j : Fin k, Cov i₀ (idx j) * ∫ z, (∏ r ∈ Finset.univ.erase j, z (idx r)) ∂(centeredGaussProb Q)`!
Proved purely in Lean via orthogonal diagonalization (`ZERO` extra Gaussian axioms!). -/
public theorem centeredGaussProb_stein_prod {N : ℕ} (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1) :
    ∀ (k : ℕ) (i₀ : Fin N) (idx : Fin k → Fin N),
      Integrable (fun z : Fin N → ℝ => z i₀ * ∏ r : Fin k, z (idx r)) (centeredGaussProb Q) ∧
      (∫ z : Fin N → ℝ, z i₀ * ∏ r : Fin k, z (idx r) ∂(centeredGaussProb Q)) =
        ∑ j : Fin k, Cov i₀ (idx j) *
          ∫ z : Fin N → ℝ, (∏ r ∈ Finset.univ.erase j, z (idx r)) ∂(centeredGaussProb Q) := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hQ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let lamQ : Fin N → ℝ := hQ.eigenvalues
  have hstarU : star U = Uᵀ := rfl
  have hspec : Q = U * Matrix.diagonal lamQ * Uᵀ := by
    rw [← hstarU]
    simpa [U, lamQ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hQ.spectral_theorem
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, hstarU] using Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hUT_mul : Uᵀ * U = 1 := by
    simpa [U, hstarU] using Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have heig_pos : ∀ a : Fin N, 0 < lamQ a := by
    intro a
    let v : Fin N → ℝ := hQ.eigenvectorBasis a
    have hv_norm : ∑ x : Fin N, v x ^ 2 = 1 := by
      have h1 := hQ.eigenvectorBasis.orthonormal.1 a
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ x : Fin N, ‖v x‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have heq : lamQ a = dotProduct v (Q *ᵥ v) := by
      simpa [lamQ, RCLike.re_to_real, star_trivial] using hQ.eigenvalues_eq a
    have := hlo v; rw [hv_norm, mul_one] at this; linarith
  have hCov_entry : ∀ i j : Fin N, Cov i j = ∑ a : Fin N, U i a * U j a * (lamQ a)⁻¹ := by
    have hinv_left : (U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ) * Q = 1 := by
      rw [hspec]
      calc U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ * (U * Matrix.diagonal lamQ * Uᵀ)
          = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * (Uᵀ * U) * Matrix.diagonal lamQ * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun a => (lamQ a)⁻¹) * Matrix.diagonal lamQ) * Uᵀ := by
            rw [hUT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab; simp [(heig_pos a).ne']
            · simp [hab]
        _ = 1 := by rw [Matrix.mul_one, hU_mul]
    have hCov_eq : Cov = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ := by
      calc Cov = 1 * Cov := (Matrix.one_mul Cov).symm
        _ = (U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ * Q) * Cov := by rw [hinv_left]
        _ = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ * (Q * Cov) := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ := by rw [hCov, Matrix.mul_one]
    intro i j
    rw [hCov_eq, Matrix.mul_apply]
    have h1 : ∀ a : Fin N, (U * Matrix.diagonal (fun b => (lamQ b)⁻¹)) i a = U i a * (lamQ a)⁻¹ :=
      fun a => Matrix.mul_diagonal _ _ _ _
    simp_rw [h1, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun a _ => by ring
  let Llin : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun y => U *ᵥ y
      invFun := fun x => Uᵀ *ᵥ x
      map_add' := Matrix.mulVec_add U
      map_smul' := Matrix.mulVec_smul U
      left_inv := fun y => by dsimp only; rw [Matrix.mulVec_mulVec, hUT_mul, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec] }
  let eL : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
    Llin.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp_L : MeasurePreserving eL volume volume := by
    have hdet_U_abs : |LinearMap.det Llin.symm.toLinearMap| = 1 := by
      have hdetL : LinearMap.det Llin.symm.toLinearMap = Uᵀ.det := LinearMap.det_toLin' Uᵀ
      rw [hdetL, Matrix.det_transpose]
      have hsq : U.det ^ 2 = 1 := by
        have h1 : U.det * U.det = U.det * Uᵀ.det := by rw [Matrix.det_transpose]
        rw [sq, h1, ← Matrix.det_mul, hU_mul, Matrix.det_one]
      have habs_sq : |U.det| ^ 2 = 1 := by rw [sq_abs]; exact hsq
      nlinarith [abs_nonneg U.det]
    refine ⟨eL.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply eL.measurable hs]
    have hpre : (eL ⁻¹' s : Set (Fin N → ℝ)) = (Llin ⁻¹' s : Set (Fin N → ℝ)) := rfl
    rw [hpre, Measure.addHaar_preimage_linearEquiv volume Llin s, hdet_U_abs, ENNReal.ofReal_one, one_mul]
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ c_min hc_pos hlo).2.1
  have hquad_L : ∀ y : Fin N → ℝ,
      gaussDensity Q (eL y) = ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2) := by
    intro y
    unfold gaussDensity
    have heLy : eL y = U *ᵥ y := rfl
    have hdot : dotProduct (eL y) (Q *ᵥ eL y) = ∑ a : Fin N, lamQ a * y a ^ 2 := by
      rw [heLy, hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec y Uᵀ U, hUT_mul, Matrix.one_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUT_mul, Matrix.one_mulVec]
      unfold dotProduct
      exact Finset.sum_congr rfl fun a _ => by rw [Matrix.mulVec_diagonal]; ring
    rw [hdot, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun a _ => by congr 1; ring
  have hZ_diag : gaussZ Q = ∫ y : Fin N → ℝ, ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2) := by
    unfold gaussZ
    rw [← hmp_L.integral_comp' (g := gaussDensity Q)]
    simp_rw [hquad_L]
  have hmeas_d : Measurable (fun z : Fin N → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) := by
    have hcont : Continuous (gaussDensity Q) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.continuous_ofReal.measurable.comp (hcont.div_const _).measurable
  have hred : ∀ g : (Fin N → ℝ) → ℝ, Continuous g →
      Integrable (fun y : Fin N → ℝ => g (eL y) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) →
      Integrable g (centeredGaussProb Q) ∧
      (∫ z : Fin N → ℝ, g z ∂(centeredGaussProb Q)) =
        (∫ y : Fin N → ℝ, g (eL y) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) /
          (∫ y : Fin N → ℝ, ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
    intro g hg_cont hg_diag_int
    have hg_vol_int : Integrable (fun z : Fin N → ℝ => g z * (gaussDensity Q z / gaussZ Q)) := by
      have h1 : Integrable ((fun z : Fin N → ℝ => g z * (gaussDensity Q z / gaussZ Q)) ∘ eL) :=
        (hg_diag_int.div_const _).congr (Filter.Eventually.of_forall fun y => by
          dsimp only [Function.comp_apply]; rw [hquad_L y, mul_div_assoc])
      exact (hmp_L.integrable_comp_emb eL.measurableEmbedding).mp h1
    have hgd_nn : ∀ z : Fin N → ℝ, 0 ≤ gaussDensity Q z := fun _ => (Real.exp_pos _).le
    have hg_int : Integrable g (centeredGaussProb Q) := by
      rw [centeredGaussProb, integrable_withDensity_iff hmeas_d
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact hg_vol_int.congr (Filter.Eventually.of_forall fun z => by
        dsimp only []; rw [ENNReal.toReal_ofReal (div_nonneg (hgd_nn z) hZ_pos.le), mul_comm])
    have hval : (∫ z : Fin N → ℝ, g z ∂(centeredGaussProb Q)) =
        (∫ y : Fin N → ℝ, g (eL y) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) /
          (∫ y : Fin N → ℝ, ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
      rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeas_d
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (∫ z : Fin N → ℝ,
            (ENNReal.ofReal (gaussDensity Q z / gaussZ Q)).toReal • g z) =
          (∫ z : Fin N → ℝ, g z * gaussDensity Q z) / gaussZ Q := by
        rw [← integral_div]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only []; rw [ENNReal.toReal_ofReal (div_nonneg (hgd_nn z) hZ_pos.le), smul_eq_mul]; ring
      rw [hcongr, ← hZ_diag, ← hmp_L.integral_comp' (g := fun z => g z * gaussDensity Q z)]
      simp_rw [hquad_L]
    exact ⟨hg_int, hval⟩
  have hint_mono : ∀ deg : Fin N → ℕ,
      Integrable (fun y : Fin N → ℝ => (∏ a : Fin N, y a ^ deg a) *
        ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
    intro deg
    have heq : (fun y : Fin N → ℝ => (∏ a : Fin N, y a ^ deg a) *
          ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) =
        fun y => ∏ a : Fin N, (y a ^ deg a * Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
      ext y; rw [← Finset.prod_mul_distrib]
    rw [heq]
    exact integrable_fin_prod_wcw _ fun a => integrable_pow_mul_exp_neg_sq_wcw (half_pos (heig_pos a)) (deg a)
  have heL_apply : ∀ (y : Fin N → ℝ) (i : Fin N), eL y i = ∑ a : Fin N, U i a * y a :=
    fun _ _ => rfl
  -- Helper: exact diagonal expansion of `∫ z, (∏ r ∈ s, z (idx r)) ∂γ_Q` for any finset `s : Finset (Fin k)`
  have hprod_finset_exp : ∀ (k : ℕ) (s : Finset (Fin k)) (idx : Fin k → Fin N),
      Integrable (fun z : Fin N → ℝ => ∏ r ∈ s, z (idx r)) (centeredGaussProb Q) ∧
      (∫ z : Fin N → ℝ, (∏ r ∈ s, z (idx r)) ∂(centeredGaussProb Q)) =
        ∑ f : { r // r ∈ s } → Fin N,
          (∏ r : { r // r ∈ s }, U (idx r.1) (f r)) *
            ∏ c : Fin N, gaussMom1D (lamQ c) (∑ r : { r // r ∈ s }, if c = f r then 1 else 0) := by
    intro k s idx
    have hexp : ∀ y : Fin N → ℝ,
        (∏ r ∈ s, eL y (idx r)) * (∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) =
        ∑ f : { r // r ∈ s } → Fin N,
          (∏ r : { r // r ∈ s }, U (idx r.1) (f r)) *
            ((∏ c : Fin N, y c ^ (∑ r : { r // r ∈ s }, if c = f r then 1 else 0)) *
              ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
      intro y
      have h1 : (∏ r ∈ s, eL y (idx r)) = ∏ r : { r // r ∈ s }, ∑ a : Fin N, U (idx r.1) a * y a := by
        rw [← Finset.prod_attach s (fun r => eL y (idx r))]
        exact Finset.prod_congr rfl fun _ _ => heL_apply y _
      rw [h1, Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      have hpy : (∏ r : { r // r ∈ s }, y (f r)) =
          ∏ c : Fin N, y c ^ (∑ r : { r // r ∈ s }, if c = f r then 1 else 0) := by
        -- Use `Finset.prod_attach` via an equiv `{r // r ∈ s} ≃ Fin s.card`
        let eS := s.equivFin
        have hrew1 : (∏ r : { r // r ∈ s }, y (f r)) = ∏ t : Fin s.card, y (f (eS.symm t)) :=
          Fintype.prod_equiv eS _ _ fun r => by simp
        have hrew2 : ∀ c : Fin N, (∑ r : { r // r ∈ s }, if c = f r then 1 else 0) =
            ∑ t : Fin s.card, if c = f (eS.symm t) then 1 else 0 := fun c =>
          Fintype.sum_equiv eS _ _ fun r => by simp
        rw [hrew1]
        simp_rw [hrew2]
        exact prod_coord_eq_prod_pow Finset.univ (fun t => f (eS.symm t)) y
      rw [hpy]; ring
    have hdiag_int : Integrable (fun y : Fin N → ℝ =>
        (∏ r ∈ s, eL y (idx r)) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
      simp_rw [hexp]
      exact integrable_finsetSum _ fun f _ => (hint_mono _).const_mul _
    have hcont : Continuous (fun z : Fin N → ℝ => ∏ r ∈ s, z (idx r)) :=
      continuous_finsetProd s fun r _ => continuous_apply (idx r)
    obtain ⟨hint, hval⟩ := hred _ hcont hdiag_int
    refine ⟨hint, ?_⟩
    rw [hval]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun f _ => (hint_mono _).const_mul _, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [integral_const_mul, mul_div_assoc, diag_gauss_monomial_ratio_wcw lamQ heig_pos]
  -- Now prove the Stein identity for arbitrary `k, i₀, idx`!
  intro k i₀ idx
  have hexp : ∀ y : Fin N → ℝ,
      (eL y i₀ * ∏ r : Fin k, eL y (idx r)) * (∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) =
      ∑ a₀ : Fin N, ∑ f : Fin k → Fin N,
        (U i₀ a₀ * ∏ r : Fin k, U (idx r) (f r)) *
          ((∏ c : Fin N, y c ^ ((∑ r : Fin k, if c = f r then 1 else 0) + if c = a₀ then 1 else 0)) *
            ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
    intro y
    rw [heL_apply y i₀]
    have hprod : (∏ r : Fin k, eL y (idx r)) =
        ∑ f : Fin k → Fin N, (∏ r : Fin k, U (idx r) (f r)) * ∏ r : Fin k, y (f r) := by
      simp_rw [heL_apply y, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
    rw [hprod, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hpy : y a₀ * ∏ r : Fin k, y (f r) =
        ∏ c : Fin N, y c ^ ((∑ r : Fin k, if c = f r then 1 else 0) + if c = a₀ then 1 else 0) := by
      rw [prod_coord_eq_prod_pow Finset.univ f y]
      have hsplit : ∀ c : Fin N,
          y c ^ ((∑ r : Fin k, if c = f r then 1 else 0) + if c = a₀ then 1 else 0) =
          y c ^ (∑ r : Fin k, if c = f r then 1 else 0) * y c ^ (if c = a₀ then 1 else 0) :=
        fun c => pow_add _ _ _
      simp_rw [hsplit, Finset.prod_mul_distrib]
      have ha₀ : (∏ c : Fin N, y c ^ (if c = a₀ then 1 else 0)) = y a₀ := by
        rw [Finset.prod_eq_single a₀]
        · simp
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [ha₀, mul_comm]
    calc U i₀ a₀ * y a₀ * ((∏ r : Fin k, U (idx r) (f r)) * ∏ r : Fin k, y (f r)) *
            ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)
        = (U i₀ a₀ * ∏ r : Fin k, U (idx r) (f r)) *
            ((y a₀ * ∏ r : Fin k, y (f r)) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by ring
      _ = _ := by rw [hpy]
  have hdiag_int : Integrable (fun y : Fin N → ℝ =>
      (eL y i₀ * ∏ r : Fin k, eL y (idx r)) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun a₀ _ => integrable_finsetSum _ fun f _ => (hint_mono _).const_mul _
  have hcont : Continuous (fun z : Fin N → ℝ => z i₀ * ∏ r : Fin k, z (idx r)) :=
    (continuous_apply i₀).mul (continuous_finsetProd _ fun r _ => continuous_apply (idx r))
  obtain ⟨hint, hval⟩ := hred _ hcont hdiag_int
  refine ⟨hint, ?_⟩
  rw [hval]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun a₀ _ => integrable_finsetSum _ fun f _ => (hint_mono _).const_mul _,
    Finset.sum_div]
  have hstep1 : (∑ a₀ : Fin N,
        (∫ y : Fin N → ℝ, ∑ f : Fin k → Fin N,
          (U i₀ a₀ * ∏ r : Fin k, U (idx r) (f r)) *
            ((∏ c : Fin N, y c ^ ((∑ r : Fin k, if c = f r then 1 else 0) + if c = a₀ then 1 else 0)) *
              ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2))) /
        (∫ y : Fin N → ℝ, ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2))) =
      ∑ a₀ : Fin N, ∑ f : Fin k → Fin N,
        (U i₀ a₀ * ∏ r : Fin k, U (idx r) (f r)) *
          ∑ j : Fin k, (if a₀ = f j then (lamQ a₀)⁻¹ else 0) *
            ∏ c : Fin N, gaussMom1D (lamQ c) (∑ r ∈ Finset.univ.erase j, if c = f r then 1 else 0) := by
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    rw [integral_finsetSum _ fun f _ => (hint_mono _).const_mul _, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [integral_const_mul, mul_div_assoc, diag_gauss_monomial_ratio_wcw lamQ heig_pos,
      diagRatio_stein lamQ heig_pos a₀ f]
  rw [hstep1]
  -- Swap `∑ j : Fin k` to the outside!
  have hswap : (∑ a₀ : Fin N, ∑ f : Fin k → Fin N,
        (U i₀ a₀ * ∏ r : Fin k, U (idx r) (f r)) *
          ∑ j : Fin k, (if a₀ = f j then (lamQ a₀)⁻¹ else 0) *
            ∏ c : Fin N, gaussMom1D (lamQ c) (∑ r ∈ Finset.univ.erase j, if c = f r then 1 else 0)) =
      ∑ j : Fin k, ∑ a₀ : Fin N, ∑ f : Fin k → Fin N,
        (U i₀ a₀ * ∏ r : Fin k, U (idx r) (f r)) *
          ((if a₀ = f j then (lamQ a₀)⁻¹ else 0) *
            ∏ c : Fin N, gaussMom1D (lamQ c) (∑ r ∈ Finset.univ.erase j, if c = f r then 1 else 0)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext f
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hprod_finset_exp k (Finset.univ.erase j) idx).2, hCov_entry i₀ (idx j)]
  -- Split `f : Fin k → Fin N` into `(f j, f|_{univ.erase j})`!
  let eSplit : (Fin k → Fin N) ≃ Fin N × ({ r // r ∈ Finset.univ.erase j } → Fin N) :=
    { toFun := fun f => (f j, fun r => f r.1)
      invFun := fun p r => if hr : r = j then p.1 else p.2 ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
      left_inv := fun f => by ext r; by_cases hr : r = j <;> simp [hr]
      right_inv := fun ⟨b, g⟩ => by
        apply Prod.ext
        · simp
        · ext ⟨r, hr⟩
          have hne : r ≠ j := (Finset.mem_erase.mp hr).1
          simp [hne] }
  have hsplit_a : ∀ a₀ : Fin N,
      (∑ f : Fin k → Fin N,
        (U i₀ a₀ * ∏ r : Fin k, U (idx r) (f r)) *
          ((if a₀ = f j then (lamQ a₀)⁻¹ else 0) *
            ∏ c : Fin N, gaussMom1D (lamQ c) (∑ r ∈ Finset.univ.erase j, if c = f r then 1 else 0))) =
      (U i₀ a₀ * U (idx j) a₀ * (lamQ a₀)⁻¹) *
        ∑ g : { r // r ∈ Finset.univ.erase j } → Fin N,
          (∏ r : { r // r ∈ Finset.univ.erase j }, U (idx r.1) (g r)) *
            ∏ c : Fin N, gaussMom1D (lamQ c)
              (∑ r : { r // r ∈ Finset.univ.erase j }, if c = g r then 1 else 0) := by
    intro a₀
    rw [Fintype.sum_equiv eSplit _ (fun p =>
      (U i₀ a₀ * (U (idx j) p.1 * ∏ r : { r // r ∈ Finset.univ.erase j }, U (idx r.1) (p.2 r))) *
        ((if a₀ = p.1 then (lamQ a₀)⁻¹ else 0) *
          ∏ c : Fin N, gaussMom1D (lamQ c)
            (∑ r : { r // r ∈ Finset.univ.erase j }, if c = p.2 r then 1 else 0)))]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₀]
      · simp only [↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring
      · intro b _ hba
        refine Finset.sum_eq_zero fun g _ => ?_
        simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · intro f
      have hprod_f : (∏ r : Fin k, U (idx r) (f r)) =
          U (idx j) (f j) * ∏ r : { r // r ∈ Finset.univ.erase j }, U (idx r.1) (f r.1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.prod_attach (Finset.univ.erase j) (fun r => U (idx r) (f r))]
        rfl
      have hsum_f : ∀ c : Fin N,
          (∑ r ∈ Finset.univ.erase j, if c = f r then 1 else 0) =
          ∑ r : { r // r ∈ Finset.univ.erase j }, if c = f r.1 then 1 else 0 := fun c => by
        rw [← Finset.sum_attach (Finset.univ.erase j) (fun r => if c = f r then 1 else 0)]
        rfl
      dsimp only [eSplit, Equiv.coe_fn_mk]
      rw [hprod_f]
      simp_rw [hsum_f]
  simp_rw [hsplit_a]
  rw [← Finset.sum_mul]

/-- Exact vanishing of all 3rd moments under `centeredGaussProb Q`. -/
public theorem centeredGaussProb_third_moment {N : ℕ} (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1) (i₁ i₂ i₃ : Fin N) :
    Integrable (fun z : Fin N → ℝ => z i₁ * z i₂ * z i₃) (centeredGaussProb Q) ∧
    (∫ z : Fin N → ℝ, z i₁ * z i₂ * z i₃ ∂(centeredGaussProb Q)) = 0 := by
  have hm1 := (centeredGaussProb_wick_moments Q Cov hQ c_min hc_pos hlo hCov).1
  have hst := centeredGaussProb_stein_prod Q Cov hQ c_min hc_pos hlo hCov 2 i₁ ![i₂, i₃]
  have hfun : (fun z : Fin N → ℝ => z i₁ * z i₂ * z i₃) =
      fun z => z i₁ * ∏ r : Fin 2, z (![i₂, i₃] r) := by
    ext z; rw [Fin.prod_univ_two]; simp [mul_assoc]
  rw [hfun]
  refine ⟨hst.1, ?_⟩
  rw [hst.2, Fin.sum_univ_two]
  have he0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
  rw [he0, he1]
  simp_rw [Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(hm1 i₃).2, (hm1 i₂).2]
  ring

/-- 4th-order Isserlis–Wick pairing polynomial (3 perfect matchings). -/
public def wickFourth {N : ℕ} (Cov : Matrix (Fin N) (Fin N) ℝ) (a b c d : Fin N) : ℝ :=
  Cov a b * Cov c d + Cov a c * Cov b d + Cov a d * Cov b c

/-- 6th-order Isserlis–Wick pairing polynomial (15 perfect matchings). -/
public def wickSixth {N : ℕ} (Cov : Matrix (Fin N) (Fin N) ℝ) (i₁ i₂ i₃ i₄ i₅ i₆ : Fin N) : ℝ :=
  Cov i₁ i₂ * wickFourth Cov i₃ i₄ i₅ i₆ +
  Cov i₁ i₃ * wickFourth Cov i₂ i₄ i₅ i₆ +
  Cov i₁ i₄ * wickFourth Cov i₂ i₃ i₅ i₆ +
  Cov i₁ i₅ * wickFourth Cov i₂ i₃ i₄ i₆ +
  Cov i₁ i₆ * wickFourth Cov i₂ i₃ i₄ i₅

/-- **Pure-Lean 6th-Order Isserlis–Wick Moment Identity (`15` perfect matchings):**
for ANY symmetric positive-definite `Q : Matrix (Fin N) (Fin N) ℝ` with `Q * Cov = 1`,
`∫ z, z i₁ * z i₂ * z i₃ * z i₄ * z i₅ * z i₆ ∂(centeredGaussProb Q) = wickSixth Cov i₁ i₂ i₃ i₄ i₅ i₆`! -/
public theorem centeredGaussProb_wick_sixth {N : ℕ} (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1) (i₁ i₂ i₃ i₄ i₅ i₆ : Fin N) :
    Integrable (fun z : Fin N → ℝ => z i₁ * z i₂ * z i₃ * z i₄ * z i₅ * z i₆) (centeredGaussProb Q) ∧
    (∫ z : Fin N → ℝ, z i₁ * z i₂ * z i₃ * z i₄ * z i₅ * z i₆ ∂(centeredGaussProb Q)) =
      wickSixth Cov i₁ i₂ i₃ i₄ i₅ i₆ := by
  have hm4 := (centeredGaussProb_wick_moments Q Cov hQ c_min hc_pos hlo hCov).2.2
  let idx : Fin 5 → Fin N := ![i₂, i₃, i₄, i₅, i₆]
  have hst := centeredGaussProb_stein_prod Q Cov hQ c_min hc_pos hlo hCov 5 i₁ idx
  have hfun : (fun z : Fin N → ℝ => z i₁ * z i₂ * z i₃ * z i₄ * z i₅ * z i₆) =
      fun z => z i₁ * ∏ r : Fin 5, z (idx r) := by
    ext z
    rw [Fin.prod_univ_five]
    dsimp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hfun]
  refine ⟨hst.1, ?_⟩
  rw [hst.2, Fin.sum_univ_five]
  have h0 : (Finset.univ.erase (0 : Fin 5) : Finset (Fin 5)) = {1, 2, 3, 4} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 5) : Finset (Fin 5)) = {0, 2, 3, 4} := by decide
  have h2 : (Finset.univ.erase (2 : Fin 5) : Finset (Fin 5)) = {0, 1, 3, 4} := by decide
  have h3 : (Finset.univ.erase (3 : Fin 5) : Finset (Fin 5)) = {0, 1, 2, 4} := by decide
  have h4 : (Finset.univ.erase (4 : Fin 5) : Finset (Fin 5)) = {0, 1, 2, 3} := by decide
  have hprod4 : ∀ (a b c d : Fin 5), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (fun z : Fin N → ℝ => ∏ r ∈ ({a, b, c, d} : Finset (Fin 5)), z (idx r)) =
      fun z => z (idx a) * z (idx b) * z (idx c) * z (idx d) := by
    intro a b c d hab hac had hbc hbd hcd
    ext z
    rw [Finset.prod_insert (by simp [hab, hac, had]),
      Finset.prod_insert (by simp [hbc, hbd]),
      Finset.prod_insert (by simp [hcd]),
      Finset.prod_singleton]
    ring
  rw [h0, h1, h2, h3, h4]
  rw [hprod4 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hprod4 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hprod4 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hprod4 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hprod4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [(hm4 _ _ _ _).2, (hm4 _ _ _ _).2, (hm4 _ _ _ _).2, (hm4 _ _ _ _).2, (hm4 _ _ _ _).2]
  dsimp only [idx, wickSixth, wickFourth]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-! ### 4. Full-Space Kinetic-Compensation Limit `L^{-h}` History-Difference Bound -/

private lemma weightedL1_ext_wcw {ι : Type*} {w : ι → ℝ} {a b : WeightedL1 ι w}
    (h : ∀ r, a.coeff r = b.coeff r) : a = b := by
  cases a; cases b; congr 1; exact funext h

/-- **Uniform `L^{-h}` History-Difference Bound on the Complete `FullQuadCoeffSpace (fam.m_op / 2)`
Kinetic-Compensation Limits:**
for ANY `h ≤ hbar` and ANY `c_h, c_hbar : FullQuadCoeffSpace (fam.m_op / 2)` satisfying the
exponential truncation estimates of `kineticCompList_limit_in_FullQuadCoeffSpace`,
`weightedL1Norm (c_hbar - c_h) ≤ kineticCompConst fam.m_op * fam.C_hist * L^{-h}`
(retaining the exact same constant as `kineticCompList_hist_diff_le`)! -/
public theorem kineticCompLimit_hist_diff_le {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h hbar : ℕ) (hh : h ≤ hbar)
    (c_h c_hbar : FullQuadCoeffSpace (fam.m_op / 2))
    (hc_h : ∀ R : ℕ,
      weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
        c_h (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))) ≤
      kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ)))
    (hc_hbar : ∀ R : ℕ,
      weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
        c_hbar (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam hbar R))) ≤
      kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))) :
    weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
      c_hbar c_h) ≤
      kineticCompConst fam.m_op * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
  let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
    fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
  let seq : ℕ → ℕ → FullQuadCoeffSpace (fam.m_op / 2) :=
    fun h' R => quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h' R)
  have hnorm_eq : ∀ c : QuadCoeffList,
      weightedL1Norm (quadCoeffListToFull (fam.m_op / 2) c) = quadCoeffNorm (fam.m_op / 2) c := by
    intro c
    unfold weightedL1Norm quadCoeffListToFull quadCoeffNorm
    rw [tsum_eq_sum (s := c.support) (fun rs hrs => by
      have h0 : c rs = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hrs)
      simp [h0])]
  have hsub_symm : ∀ a b : FullQuadCoeffSpace (fam.m_op / 2),
      weightedL1Norm (weightedL1Sub hw_nn a b) = weightedL1Norm (weightedL1Sub hw_nn b a) := by
    intro a b
    have hneg : weightedL1Sub hw_nn a b = weightedL1Neg (weightedL1Sub hw_nn b a) :=
      weightedL1_ext_wcw fun rs => by simp [weightedL1Sub, weightedL1Add, weightedL1Neg]
    rw [hneg, weightedL1Norm_neg]
  have hC_nn : 0 ≤ kineticCompConst fam.m_op * famKExpConst fam := by
    have h1 : 0 ≤ kineticCompConst fam.m_op := by unfold kineticCompConst; positivity
    have h2 : 0 ≤ famKExpConst fam :=
      (tsum_nonneg fun _ => by positivity).trans (fam_K_exp_tsum fam h (0, 0)).2
    exact mul_nonneg h1 h2
  have htend : Tendsto (fun R : ℕ =>
      2 * (kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun R : ℕ => Real.exp (-(fam.m_op / 4) * (R : ℝ))) atTop (nhds 0) := by
      have heq : (fun R : ℕ => Real.exp (-(fam.m_op / 4) * (R : ℝ))) =
          fun R => Real.exp (-(fam.m_op / 4)) ^ R := by
        ext R; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [fam.hm_op]))
    simpa [mul_assoc] using (h1.const_mul (kineticCompConst fam.m_op * famKExpConst fam)).const_mul 2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  have hR_le : 2 * (kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))) ≤ ε := by
    have h1 := hR R le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1.le
  -- Triangle inequality through `seq hbar R` and `seq h R`!
  have hdecomp : weightedL1Sub hw_nn c_hbar c_h =
      weightedL1Add hw_nn
        (weightedL1Add hw_nn (weightedL1Sub hw_nn c_hbar (seq hbar R))
          (weightedL1Sub hw_nn (seq hbar R) (seq h R)))
        (weightedL1Sub hw_nn (seq h R) c_h) :=
    weightedL1_ext_wcw fun rs => by simp [weightedL1Sub, weightedL1Add, weightedL1Neg]
  have htri1 : weightedL1Norm (weightedL1Sub hw_nn c_hbar c_h) ≤
      weightedL1Norm (weightedL1Sub hw_nn c_hbar (seq hbar R)) +
      weightedL1Norm (weightedL1Sub hw_nn (seq hbar R) (seq h R)) +
      weightedL1Norm (weightedL1Sub hw_nn (seq h R) c_h) := by
    rw [hdecomp]
    exact (weightedL1Norm_add_le hw_nn _ _).trans
      (add_le_add (weightedL1Norm_add_le hw_nn _ _) le_rfl)
  have hmid : weightedL1Norm (weightedL1Sub hw_nn (seq hbar R) (seq h R)) ≤
      kineticCompConst fam.m_op * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
    have heq : weightedL1Sub hw_nn (seq hbar R) (seq h R) =
        quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam hbar R - kineticCompList fam h R) :=
      weightedL1_ext_wcw fun rs => by
        simp [weightedL1Sub, weightedL1Add, weightedL1Neg, quadCoeffListToFull, seq, sub_eq_add_neg]
    rw [heq, hnorm_eq]
    exact kineticCompList_hist_diff_le fam h hbar R hh
  have htail1 := hc_hbar R
  have htail2 : weightedL1Norm (weightedL1Sub hw_nn (seq h R) c_h) ≤
      kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ)) := by
    rw [hsub_symm]; exact hc_h R
  linarith

end PCMMassGap
