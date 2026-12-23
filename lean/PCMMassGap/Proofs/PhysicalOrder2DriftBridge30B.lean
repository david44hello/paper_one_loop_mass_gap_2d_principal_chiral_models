-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.PhysicalProjTaylorAndKernel30B
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.DihedralPacketAndSchurCov30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
public import PCMMassGap.Proofs.SubstRawTraceAndBulkOrder2_30B
public import PCMMassGap.Proofs.WickContractionWinding30B
public import PCMMassGap.Proofs.Order2BulkSourceAndCommonL30B
public import PCMMassGap.Proofs.CalibrationDrift30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-Anchor Two-Vertex Winding Bound, Ordinary-`ℓ¹` Propagation, Doubly-Exponential
Winding Series, Physical Quartic `D₄`-Invariance & Section 4 Drift Calibration Bridge

Pure-Lean formalization (standard axioms only) advancing Section 4 (`v1.tex:1436–1535`):

1. **Stronger Per-Anchor Two-Vertex Connected Winding Bound (`two_vertex_connected_wick_pairing_per_anchor_winding_le`):**
   - Retains the absolute value INSIDE the sum over the second anchor residue `z₁ ∈ A`, proving
     `∑ z₁ ∈ A, |wt z₁| * ∑ y, |T_torus_z z₁ y - T_bulk_z z₁ y| ≤ M_w * p * H^(p + 1) * P₀^q * exp(-λ N) * exp(λ S)`
     with **ZERO `N²` loss** (handling arbitrary bounded second-anchor weights `|wt z₁| ≤ M_w` and
     direct output legs tied to `z₁`, while still giving exact `0` discrepancy at `p = 0`!).
2. **Single-Step Ordinary-`ℓ¹` Discrepancy Propagation (`ordinary_coeff_step_propagation_le`):**
   - Proves that propagating an ordinary `ℓ¹` coefficient discrepancy through one step of
     `torusC` contraction (`p` pairs) and `torusP` substitution (`q` linear legs) summed over
     the `L²` fine anchors of a coarse block costs at most `L² * H^p * P₀^q` (independent of
     torus period `u` and running scale).
3. **Doubly-Exponential Winding Series Convergence & Vanishing (`double_exp_winding_series_summable_and_le`):**
   - Proves that for EVERY `L ≥ 2`, `m ≥ 1`, `C_w ≥ 1`, `c_wind > 0`, the exact Section 4 series
     `∑_{j ≥ 0} (1 + j)² * (m L^j)² * C_w^{j + 1} * exp(-c_wind * m * L^j)` is summable and
     bounded by `K * exp(-(c_wind / 4) * m)` uniformly in depth `s` (tending to `0` as `m → ∞`).
4. **Fixed-Period Winding Series → `PerEpsDoubledLayerExpansion` & `DriftExternalInputs` (`drift_of_fixed_period_winding_series`):**
   - Proves that a fixed-period (`m ≥ 4`) unnormalized doubled-layer expansion with the Section 4
     winding series automatically yields `PerEpsDoubledLayerExpansion M B`,
     `SublinearDoubledCalibration B PT`, `B.alpha_lim = -blockGamma M B.L`, and
     `DriftExternalInputs M B PT` (zero circularity, pure standard axioms!).
5. **Exact Multi-Layer Doubled `obsZ` Cancellation (`multilayer_doubled_obsZ_log_cancel`):**
   - Proves that the `s`-layer observation normalization factors `-(torusDim m' L r)² * log (obsZ M b_r)`
     cancel identically in the doubling combination `4 * (·)_m - (·)_{2m}` for EVERY layer `r : Fin s`
     and ANY coupling schedule `b : Fin s → ℝ`.
6. **Exact `D₄`-Invariance of Concrete Physical Quartic Vertices (`obsChordQuarticPoly_d4_invariant`, `torus_bondQuartic_sum_d4_invariant`):**
   - Proves that `obsChordQuarticPoly (smoothL5BumpWeight L)` is invariant under ALL 8 dihedral
     symmetries of `Fin L × Fin L` (horizontal/vertical reflections and transpose) and that the
     microscopic bond quartic sum on `TorusSite n` is invariant under coordinate swap and
     reflection (`v1.tex:1196–1228`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal
open MeasureTheory ProbabilityTheory Filter

/-! ### 1. Stronger Per-Anchor Two-Vertex Connected Winding Bound (ZERO `N²` Loss) -/

private lemma prod_le_pow_fin_pb {k : ℕ} (f : Fin k → ℝ) (M : ℝ)
    (hf0 : ∀ j, 0 ≤ f j) (hfM : ∀ j, f j ≤ M) :
    ∏ j : Fin k, f j ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hfM 0) (ih (fun j => f j.succ) (fun j => hf0 j.succ) (fun j => hfM j.succ))
      (Finset.prod_nonneg fun j _ => hf0 j.succ) (le_trans (hf0 0) (hfM 0))

private lemma abs_prod_sub_prod_le_pb {p : ℕ} (a b : Fin p → ℝ) {M δ : ℝ}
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
      exact prod_le_pow_fin_pb (fun j => |a j.succ|) M (fun _ => abs_nonneg _) (fun j => ha j.succ)
    have hih := ih (fun j => a j.succ) (fun j => b j.succ) (fun j => ha j.succ)
      (fun j => hb j.succ) (fun j => hd j.succ)
    have ht1 : |(a 0 - b 0) * ∏ j : Fin k, a j.succ| ≤ (M * δ) * M ^ k := by
      rw [abs_mul]; exact mul_le_mul (hd 0) hpa (abs_nonneg _) (mul_nonneg hM hδ)
    have ht2 : |b 0 * ((∏ j : Fin k, a j.succ) - ∏ j : Fin k, b j.succ)| ≤ M * ((k : ℝ) * M ^ k * δ) := by
      rw [abs_mul]; exact mul_le_mul (hb 0) hih (abs_nonneg _) hM
    calc |(a 0 - b 0) * (∏ j : Fin k, a j.succ) +
            b 0 * ((∏ j : Fin k, a j.succ) - ∏ j : Fin k, b j.succ)|
        ≤ |(a 0 - b 0) * ∏ j : Fin k, a j.succ| +
          |b 0 * ((∏ j : Fin k, a j.succ) - ∏ j : Fin k, b j.succ)| := abs_add_le _ _
      _ ≤ (M * δ) * M ^ k + M * ((k : ℝ) * M ^ k * δ) := add_le_add ht1 ht2
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * δ := by push_cast; rw [pow_succ]; ring

private lemma latDist_add_left_pb (x₀ u v : LatticeSite) :
    latDist (latAdd x₀ u) (latAdd x₀ v) = latDist u v := by
  unfold latDist latAdd
  have h1 : x₀.1 + u.1 - (x₀.1 + v.1) = u.1 - v.1 := by ring
  have h2 : x₀.2 + u.2 - (x₀.2 + v.2) = u.2 - v.2 := by ring
  rw [h1, h2]

private lemma latDist_le_add_origin_pb (u v : LatticeSite) :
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

private lemma latDist_tri_pb (a b c : LatticeSite) :
    latDist a c ≤ latDist a b + latDist b c := by
  unfold latDist
  have h1 : |a.1 - c.1| ≤ |a.1 - b.1| + |b.1 - c.1| := abs_sub_le a.1 b.1 c.1
  have h2 : |a.2 - c.2| ≤ |a.2 - b.2| + |b.2 - c.2| := abs_sub_le a.2 b.2 c.2
  exact_mod_cast (by omega : _ ≤ _)

private lemma latDist_symm_pb (a b : LatticeSite) : latDist a b = latDist b a := by
  unfold latDist; rw [abs_sub_comm a.1 b.1, abs_sub_comm a.2 b.2]

private lemma latDist_nn_pb (a b : LatticeSite) : 0 ≤ latDist a b := by
  unfold latDist; positivity

private lemma twoVertexSite_pair_dist_pb (x₀ x₁ d₁ d₂ a₁ a₂ : LatticeSite) (v₁ v₂ : Bool) :
    latDist (twoVertexSite x₀ x₁ v₁ a₁) (twoVertexSite x₀ x₁ v₂ a₂) ≤
      latDist (latAdd x₀ d₁) (latAdd x₁ d₂) +
      latDist (0, 0) d₁ + latDist (0, 0) d₂ + latDist (0, 0) a₁ + latDist (0, 0) a₂ := by
  have hd1 := latDist_nn_pb (0, 0) d₁
  have hd2 := latDist_nn_pb (0, 0) d₂
  have hD0 := latDist_nn_pb (latAdd x₀ d₁) (latAdd x₁ d₂)
  cases v₁ <;> cases v₂
  · simp only [twoVertexSite, Bool.false_eq_true, ↓reduceIte]
    rw [latDist_add_left_pb]; linarith [latDist_le_add_origin_pb a₁ a₂]
  · simp only [twoVertexSite, Bool.false_eq_true, ↓reduceIte]
    have ht1 := latDist_tri_pb (latAdd x₀ a₁) (latAdd x₀ d₁) (latAdd x₁ a₂)
    have ht2 := latDist_tri_pb (latAdd x₀ d₁) (latAdd x₁ d₂) (latAdd x₁ a₂)
    rw [latDist_add_left_pb] at ht1; rw [latDist_add_left_pb] at ht2
    linarith [latDist_le_add_origin_pb a₁ d₁, latDist_le_add_origin_pb d₂ a₂]
  · simp only [twoVertexSite, Bool.false_eq_true, ↓reduceIte]
    rw [latDist_symm_pb (latAdd x₁ a₁) (latAdd x₀ a₂)]
    have ht1 := latDist_tri_pb (latAdd x₀ a₂) (latAdd x₀ d₁) (latAdd x₁ a₁)
    have ht2 := latDist_tri_pb (latAdd x₀ d₁) (latAdd x₁ d₂) (latAdd x₁ a₁)
    rw [latDist_add_left_pb] at ht1; rw [latDist_add_left_pb] at ht2
    linarith [latDist_le_add_origin_pb a₂ d₁, latDist_le_add_origin_pb d₂ a₁]
  · simp only [twoVertexSite, ↓reduceIte]
    rw [latDist_add_left_pb]; linarith [latDist_le_add_origin_pb a₁ a₂]

private lemma projTorus_add_scale_pb (n : ℕ) (x k : LatticeSite) :
    projTorus n (latAdd x (latScale (n : ℤ) k)) = projTorus n x := by
  unfold projTorus latAdd latScale
  apply Prod.ext <;> simp

/-- **Stronger Per-Anchor Two-Vertex Connected Winding Bound (ZERO `N²` Loss!):**
keeps the absolute value INSIDE `∑ z₁ ∈ A`, allowing an arbitrary second-anchor weight
`wt : TorusSite (u * L) → ℝ` bounded by `|wt z₁| ≤ M_w` (and any direct output leg determined
by the second-anchor residue `z₁`) with **ZERO `N²` loss**:
`∑ z₁ ∈ A, |wt z₁| * ∑ y, |T_torus_z z₁ y - T_bulk_z z₁ y| ≤ M_w * p * H^(p + 1) * P₀^q * exp(-λ N) * exp(λ S)`!
In particular, when `p = 0` (single crossing), EVERY residue `z₁ ∈ A` has exact ZERO discrepancy! -/
public theorem two_vertex_connected_wick_pairing_per_anchor_winding_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ fam.m_C / 2)
    (x₀ : LatticeSite) (A : Finset (TorusSite (u * L)))
    (wt : TorusSite (u * L) → ℝ) {M_w : ℝ} (hMw : 0 ≤ M_w) (hwt : ∀ z₁ ∈ A, |wt z₁| ≤ M_w)
    (d₁ d₂ : LatticeSite) {p q : ℕ}
    (v₁ v₂ : Fin p → Bool) (a₁ a₂ : Fin p → LatticeSite)
    (vP : Fin q → Bool) (w : Fin q → LatticeSite) :
    let N : ℕ := u * L
    let H : ℝ := covEnvConst fam
    let P₀ : ℝ := max 1 fam.C0
    let S : ℝ := latDist (0, 0) d₁ + latDist (0, 0) d₂ +
      (∑ i : Fin p, (latDist (0, 0) (a₁ i) + latDist (0, 0) (a₂ i))) +
      ∑ j : Fin q, latDist (0, 0) (w j)
    let T_torus_z : TorusSite N → (Fin q → TorusSite u) → ℝ := fun z₁ y =>
      torusC fam h u (projTorus N (latAdd x₀ d₁)) (projTorus N (latAdd (liftSite z₁) d₂)) *
      (∏ i : Fin p, torusC fam h u
        (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₁ i) (a₁ i)))
        (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₂ i) (a₂ i)))) *
      (∏ j : Fin q, torusP fam h u
        (projTorus N (twoVertexSite x₀ (liftSite z₁) (vP j) (w j))) (y j))
    let T_bulk_z : TorusSite N → (Fin q → TorusSite u) → ℝ := fun z₁ y =>
      ∑' k : LatticeSite,
        let x₁ := latAdd (liftSite z₁) (latScale (N : ℤ) k)
        fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂) *
        (∏ i : Fin p, fam.C_ker h
          (twoVertexSite x₀ x₁ (v₁ i) (a₁ i))
          (twoVertexSite x₀ x₁ (v₂ i) (a₂ i))) *
        (∏ j : Fin q, torusP fam h u
          (projTorus N (twoVertexSite x₀ x₁ (vP j) (w j))) (y j))
    (∑ z₁ ∈ A, |wt z₁| * ∑ y : Fin q → TorusSite u, |T_torus_z z₁ y - T_bulk_z z₁ y|) ≤
      M_w * (p : ℝ) * H ^ (p + 1) * P₀ ^ q * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) := by
  intro N H P₀ S T_torus_z T_bulk_z
  have hC_unif := fam_C_uniform_H_bounds fam h u hlam_pos hlam_le
  have hH_nn : 0 ≤ H := covEnvConst_nonneg fam
  have hP₀_nn : 0 ≤ P₀ := le_trans zero_le_one (le_max_left 1 fam.C0)
  let x1Of : TorusSite N → LatticeSite → LatticeSite :=
    fun z₁ k => latAdd (liftSite z₁) (latScale (N : ℤ) k)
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
      rw [heq, projTorus_add_scale_pb]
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
    rw [heq]; exact (hC_unif.2.2 (latAdd x₀ d₁)).2
  have hCross_abs_summ : Summable (fun x₁ : LatticeSite => |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x₁ => ?_) hCross_w_summ
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hlam_pos.le (latDist_nn_pb _ _)))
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
  let cFac : ℝ := (p : ℝ) * H ^ p * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S)
  have hcFac_nn : 0 ≤ cFac := by dsimp only [cFac]; positivity
  let wCross : TorusSite N → LatticeSite → ℝ := fun z₁ k =>
    |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| *
      Real.exp (lam * latDist (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂))
  have hwCross_summ : ∀ z₁ : TorusSite N, Summable (fun k : LatticeSite => wCross z₁ k) := fun z₁ =>
    ((torusLatticeEquiv N).summable_iff.mpr hCross_w_summ).prod_factor z₁
  -- Pointwise per-residue, per-output bound: `|T_torus_z z₁ y - T_bulk_z z₁ y| ≤ cFac * (∑' k wCross z₁ k) * |pProd z₁ y|`
  have hper_z_y : ∀ (z₁ : TorusSite N) (y : Fin q → TorusSite u),
      |T_torus_z z₁ y - T_bulk_z z₁ y| ≤ cFac * (∑' k : LatticeSite, wCross z₁ k) * |pProd z₁ y| := by
    intro z₁ y
    have hT : T_torus_z z₁ y = ∑' k : LatticeSite,
        fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) * cProdTorus z₁ * pProd z₁ y := by
      have hC := torusC_projTorus_eq_tsum hL fam h u (latAdd x₀ d₁) (latAdd (liftSite z₁) d₂)
      change torusC fam h u (projTorus N (latAdd x₀ d₁)) (projTorus N (latAdd (liftSite z₁) d₂)) *
          cProdTorus z₁ * pProd z₁ y = _
      rw [hC, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      have hx_eq : latAdd (latAdd (liftSite z₁) d₂) (latScale (N : ℤ) k) = latAdd (x1Of z₁ k) d₂ := by
        apply Prod.ext <;> dsimp only [latAdd, latScale, x1Of] <;> ring
      rw [hx_eq]
    have hB : T_bulk_z z₁ y = ∑' k : LatticeSite,
        fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) * cProdBulk (x1Of z₁ k) * pProd z₁ y := by
      refine tsum_congr fun k => ?_
      dsimp only [cProdBulk, pProd, x1Of]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hproj_site z₁ k (vP j) (w j)]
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
        exact prod_le_pow_fin_pb (fun _ => |fam.C_ker h _ _|) H (fun _ => abs_nonneg _) (fun _ => hC_unif.1 _ _)
      calc |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| * |cProdBulk (x1Of z₁ k)| * |pProd z₁ y|
          ≤ |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| * H ^ p * |pProd z₁ y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)
        _ = |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂)| * (H ^ p * |pProd z₁ y|) := by ring
    have hdiff : T_torus_z z₁ y - T_bulk_z z₁ y = ∑' k : LatticeSite,
        fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) *
          (cProdTorus z₁ - cProdBulk (x1Of z₁ k)) * pProd z₁ y := by
      rw [hT, hB, ← hs1.tsum_sub hs2]
      exact tsum_congr fun k => by ring
    rw [hdiff]
    have hpt_k : ∀ k : LatticeSite,
        |fam.C_ker h (latAdd x₀ d₁) (latAdd (x1Of z₁ k) d₂) *
          (cProdTorus z₁ - cProdBulk (x1Of z₁ k)) * pProd z₁ y| ≤
        (cFac * |pProd z₁ y|) * wCross z₁ k := by
      intro k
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
          have h1 := twoVertexSite_pair_dist_pb x₀ x₁ d₁ d₂ (a₁ i) (a₂ i) (v₁ i) (v₂ i)
          have h2 : latDist (0, 0) (a₁ i) + latDist (0, 0) (a₂ i) ≤
              ∑ i' : Fin p, (latDist (0, 0) (a₁ i') + latDist (0, 0) (a₂ i')) :=
            Finset.single_le_sum (fun i' _ => add_nonneg (latDist_nn_pb _ _) (latDist_nn_pb _ _))
              (Finset.mem_univ i)
          have h3 : 0 ≤ ∑ j : Fin q, latDist (0, 0) (w j) :=
            Finset.sum_nonneg fun _ _ => latDist_nn_pb _ _
          dsimp only [D₀, S]; linarith
        have hexp : Real.exp (lam * latDist (twoVertexSite x₀ x₁ (v₁ i) (a₁ i))
              (twoVertexSite x₀ x₁ (v₂ i) (a₂ i))) ≤ Real.exp (lam * S) * Real.exp (lam * D₀) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hlam_pos, hdist_le])
        calc _ ≤ H * Real.exp (-lam * (N : ℝ)) *
                Real.exp (lam * latDist (twoVertexSite x₀ x₁ (v₁ i) (a₁ i))
                  (twoVertexSite x₀ x₁ (v₂ i) (a₂ i))) := hbd
          _ ≤ H * Real.exp (-lam * (N : ℝ)) * (Real.exp (lam * S) * Real.exp (lam * D₀)) :=
              mul_le_mul_of_nonneg_left hexp (mul_nonneg hH_nn (Real.exp_pos _).le)
          _ = H * δ := by dsimp only [δ]; ring
      have htel := abs_prod_sub_prod_le_pb
        (fun i : Fin p => torusC fam h u
          (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₁ i) (a₁ i)))
          (projTorus N (twoVertexSite x₀ (liftSite z₁) (v₂ i) (a₂ i))))
        (fun i : Fin p => fam.C_ker h (twoVertexSite x₀ x₁ (v₁ i) (a₁ i)) (twoVertexSite x₀ x₁ (v₂ i) (a₂ i)))
        hH_nn hδ_nn (fun _ => hC_unif.2.1 _ _) (fun _ => hC_unif.1 _ _) hd_i
      rw [abs_mul, abs_mul]
      calc |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)| * |cProdTorus z₁ - cProdBulk x₁| * |pProd z₁ y|
          ≤ |fam.C_ker h (latAdd x₀ d₁) (latAdd x₁ d₂)| * ((p : ℝ) * H ^ p * δ) * |pProd z₁ y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htel (abs_nonneg _)) (abs_nonneg _)
        _ = (cFac * |pProd z₁ y|) * wCross z₁ k := by dsimp only [cFac, wCross, δ, D₀, x₁]; ring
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
      _ = cFac * (∑' k : LatticeSite, wCross z₁ k) * |pProd z₁ y| := by ring
  -- Sum over `y` for each `z₁` (`∑ y |pProd z₁ y| ≤ P₀^q`), then sum over `z₁ ∈ A` (`∑ z₁ ∈ A ∑' k wCross ≤ H`)!
  have hsum_y_le : ∀ z₁ : TorusSite N,
      (∑ y : Fin q → TorusSite u, |T_torus_z z₁ y - T_bulk_z z₁ y|) ≤
        cFac * P₀ ^ q * ∑' k : LatticeSite, wCross z₁ k := by
    intro z₁
    have hP_sum : (∑ y : Fin q → TorusSite u, |pProd z₁ y|) ≤ P₀ ^ q := by
      have hfact : (∑ y : Fin q → TorusSite u, |pProd z₁ y|) =
          ∏ j : Fin q, ∑ y_j : TorusSite u,
            |torusP fam h u (projTorus N (twoVertexSite x₀ (liftSite z₁) (vP j) (w j))) y_j| := by
        have hrew : ∀ y : Fin q → TorusSite u, |pProd z₁ y| =
            ∏ j : Fin q, |torusP fam h u (projTorus N (twoVertexSite x₀ (liftSite z₁) (vP j) (w j))) (y j)| :=
          fun y => Finset.abs_prod _ _
        simp_rw [hrew]
        exact (Fintype.prod_sum (fun j y_j =>
          |torusP fam h u (projTorus N (twoVertexSite x₀ (liftSite z₁) (vP j) (w j))) y_j|)).symm
      rw [hfact]
      exact prod_le_pow_fin_pb _ P₀ (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (fun j => (torusP_row_abs_sum_le fam h u _).trans (le_max_right 1 fam.C0))
    calc (∑ y : Fin q → TorusSite u, |T_torus_z z₁ y - T_bulk_z z₁ y|)
        ≤ ∑ y : Fin q → TorusSite u, cFac * (∑' k : LatticeSite, wCross z₁ k) * |pProd z₁ y| :=
          Finset.sum_le_sum fun y _ => hper_z_y z₁ y
      _ = (cFac * ∑' k : LatticeSite, wCross z₁ k) * ∑ y : Fin q → TorusSite u, |pProd z₁ y| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (cFac * ∑' k : LatticeSite, wCross z₁ k) * P₀ ^ q :=
          mul_le_mul_of_nonneg_left hP_sum
            (mul_nonneg hcFac_nn (tsum_nonneg fun _ => by dsimp only [wCross]; positivity))
      _ = cFac * P₀ ^ q * ∑' k : LatticeSite, wCross z₁ k := by ring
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
    exact ((Finset.sum_le_univ_sum_of_nonneg fun _ => tsum_nonneg fun _ => by
      dsimp only [wCross]; positivity).trans_eq hall_eq).trans hCross_w_le
  calc (∑ z₁ ∈ A, |wt z₁| * ∑ y : Fin q → TorusSite u, |T_torus_z z₁ y - T_bulk_z z₁ y|)
      ≤ ∑ z₁ ∈ A, M_w * (cFac * P₀ ^ q * ∑' k : LatticeSite, wCross z₁ k) :=
        Finset.sum_le_sum fun z₁ hz₁ => mul_le_mul (hwt z₁ hz₁) (hsum_y_le z₁)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) hMw
    _ = M_w * cFac * P₀ ^ q * ∑ z₁ ∈ A, ∑' k : LatticeSite, wCross z₁ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₁ _ => by ring
    _ ≤ M_w * cFac * P₀ ^ q * H :=
        mul_le_mul_of_nonneg_left hA_le_H (by positivity)
    _ = M_w * (p : ℝ) * H ^ (p + 1) * P₀ ^ q * Real.exp (-lam * (N : ℝ)) * Real.exp (lam * S) := by
        dsimp only [cFac]; rw [pow_succ]; ring

/-! ### 2. Single-Step Ordinary-`ℓ¹` Discrepancy Propagation (`v1.tex:1512–1520`) -/

/-- **Single-Step Ordinary-`ℓ¹` Discrepancy Propagation Bound:**
propagating an ordinary `ℓ¹` coefficient discrepancy `err : (Fin L × Fin L) → ℝ` across a coarse
block's `L²` fine anchors through `p` `torusC` contractions and `q` `torusP` output projections
costs at most `L² * H^p * P₀^q * (max_r |err r|)` — completely independent of the torus period
`u` and running scale! -/
public theorem ordinary_coeff_step_propagation_le {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    {p q : ℕ} (x₁ x₂ : (Fin L × Fin L) → Fin p → TorusSite (u * L))
    (xP : (Fin L × Fin L) → Fin q → TorusSite (u * L))
    (err : (Fin L × Fin L) → ℝ) {E : ℝ} (hE : 0 ≤ E) (herr : ∀ r, |err r| ≤ E) :
    (∑ y : Fin q → TorusSite u,
      |∑ r : Fin L × Fin L, err r *
        (∏ i : Fin p, torusC fam h u (x₁ r i) (x₂ r i)) *
        (∏ j : Fin q, torusP fam h u (xP r j) (y j))|) ≤
      (L : ℝ) ^ 2 * (covEnvConst fam) ^ p * (max 1 fam.C0) ^ q * E := by
  have hC_unif := fam_C_uniform_H_bounds fam h u (half_pos fam.hm_C) le_rfl
  let H : ℝ := covEnvConst fam
  let P₀ : ℝ := max 1 fam.C0
  have hH_nn : 0 ≤ H := covEnvConst_nonneg fam
  have hP₀_nn : 0 ≤ P₀ := le_trans zero_le_one (le_max_left 1 fam.C0)
  have hstep : ∀ y : Fin q → TorusSite u,
      |∑ r : Fin L × Fin L, err r *
        (∏ i : Fin p, torusC fam h u (x₁ r i) (x₂ r i)) *
        (∏ j : Fin q, torusP fam h u (xP r j) (y j))| ≤
      ∑ r : Fin L × Fin L, (E * H ^ p) * ∏ j : Fin q, |torusP fam h u (xP r j) (y j)| := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    have hC_bd : ∏ i : Fin p, |torusC fam h u (x₁ r i) (x₂ r i)| ≤ H ^ p :=
      prod_le_pow_fin_pb _ H (fun _ => abs_nonneg _) (fun _ => hC_unif.2.1 _ _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (herr r) hC_bd (Finset.prod_nonneg fun _ _ => abs_nonneg _) hE)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  calc (∑ y : Fin q → TorusSite u,
        |∑ r : Fin L × Fin L, err r *
          (∏ i : Fin p, torusC fam h u (x₁ r i) (x₂ r i)) *
          (∏ j : Fin q, torusP fam h u (xP r j) (y j))|)
      ≤ ∑ y : Fin q → TorusSite u,
          ∑ r : Fin L × Fin L, (E * H ^ p) * ∏ j : Fin q, |torusP fam h u (xP r j) (y j)| :=
        Finset.sum_le_sum fun y _ => hstep y
    _ = ∑ r : Fin L × Fin L, (E * H ^ p) *
          ∑ y : Fin q → TorusSite u, ∏ j : Fin q, |torusP fam h u (xP r j) (y j)| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _r : Fin L × Fin L, (E * H ^ p) * P₀ ^ q := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg hE (pow_nonneg hH_nn p))
        have hfact : (∑ y : Fin q → TorusSite u, ∏ j : Fin q, |torusP fam h u (xP r j) (y j)|) =
            ∏ j : Fin q, ∑ y_j : TorusSite u, |torusP fam h u (xP r j) y_j| :=
          (Fintype.prod_sum (fun j y_j => |torusP fam h u (xP r j) y_j|)).symm
        rw [hfact]
        exact prod_le_pow_fin_pb _ P₀ (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (fun j => (torusP_row_abs_sum_le fam h u (xP r j)).trans (le_max_right 1 fam.C0))
    _ = (L : ℝ) ^ 2 * H ^ p * P₀ ^ q * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ### 3. Doubly-Exponential Winding Series Convergence & Fixed-Period Drift Bridge (`v1.tex:1522`) -/

private lemma sq_mul_exp_neg_half_pb {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(c / 2) * x) ≤ 8 / c ^ 2 := by
  have ht : 0 ≤ (c / 2) * x := mul_nonneg (half_pos hc).le hx
  have hexp := Real.sum_le_exp_of_nonneg ht 3
  have hsq : ((c / 2) * x) ^ 2 / 2 ≤ Real.exp ((c / 2) * x) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    norm_num at hexp
    linarith
  have hmul : x ^ 2 * (c ^ 2 / 8) ≤ Real.exp ((c / 2) * x) := by
    linarith [show ((c / 2) * x) ^ 2 / 2 = x ^ 2 * (c ^ 2 / 8) by ring]
  have hpos : 0 < Real.exp ((c / 2) * x) := Real.exp_pos _
  have hinv : Real.exp (-(c / 2) * x) = (Real.exp ((c / 2) * x))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv, ← div_eq_mul_inv, div_le_div_iff₀ hpos (sq_pos_of_pos hc)]
  linarith [show x ^ 2 * c ^ 2 = 8 * (x ^ 2 * (c ^ 2 / 8)) by ring]

/-- **Exact Summability & Exponential `m`-Decay of the Section 4 Doubly-Exponential Winding Series
(`v1.tex:1522`):**
for EVERY `L ≥ 2`, `C_w ≥ 1`, and `c_wind > 0`, there exists a constant `K_ser ≥ 0` (independent
of `m` and depth `s`) such that for EVERY `m ≥ 1`:
1. `Summable (fun j : ℕ => (1 + (j : ℝ))^2 * ((m : ℝ) * (L : ℝ)^j)^2 * C_w^(j + 1) * exp(-c_wind * m * L^j))`,
2. `∑' j : ℕ, (1 + (j : ℝ))^2 * ((m : ℝ) * (L : ℝ)^j)^2 * C_w^(j + 1) * exp(-c_wind * m * L^j) ≤ K_ser * exp(-(c_wind / 4) * m)`! -/
public theorem double_exp_winding_series_summable_and_le {L : ℕ} (hL : 2 ≤ L)
    {c_wind C_w : ℝ} (hc : 0 < c_wind) (hCw : 1 ≤ C_w) :
    ∃ K_ser : ℝ, 0 ≤ K_ser ∧
      ∀ m : ℕ, 1 ≤ m →
        Summable (fun j : ℕ =>
          (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
            Real.exp (-c_wind * (m : ℝ) * (L : ℝ) ^ j)) ∧
        (∑' j : ℕ,
          (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
            Real.exp (-c_wind * (m : ℝ) * (L : ℝ) ^ j)) ≤
          K_ser * Real.exp (-(c_wind / 4) * (m : ℝ)) := by
  let α : ℝ := c_wind / 4
  have hα : 0 < α := by dsimp only [α]; positivity
  let B : ℝ := Real.log C_w + 2
  have hlogCw_nn : 0 ≤ Real.log C_w := Real.log_nonneg hCw
  have hB_nn : 0 ≤ B := by dsimp only [B]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((B + 1) / α)
  have h2K_gt : (B + 1) / α ≤ (2 : ℝ) ^ K := by
    have hnat : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    linarith
  have hα2K : B + 1 ≤ α * (2 : ℝ) ^ K := by
    have := (div_le_iff₀ hα).mp h2K_gt; linarith
  have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_pos : 0 < 1 - Real.exp (-1) := by linarith
  let K_ser : ℝ := (8 / c_wind ^ 2) * C_w * Real.exp ((B + 1) * (K : ℝ)) * (1 - Real.exp (-1))⁻¹
  have hKser_nn : 0 ≤ K_ser := by dsimp only [K_ser]; positivity
  refine ⟨K_ser, hKser_nn, fun m hm => ?_⟩
  have hgeom : Summable (fun j : ℕ => Real.exp (-1) ^ j) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
  let pre : ℝ := (8 / c_wind ^ 2) * C_w * Real.exp ((B + 1) * (K : ℝ)) * Real.exp (-α * (m : ℝ))
  have hpre_nn : 0 ≤ pre := by dsimp only [pre]; positivity
  have hterm : ∀ j : ℕ,
      (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
        Real.exp (-c_wind * (m : ℝ) * (L : ℝ) ^ j) ≤ pre * Real.exp (-1) ^ j := by
    intro j
    let x : ℝ := (m : ℝ) * (L : ℝ) ^ j
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hLj_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hL1
    have hLj_ge2 : (2 : ℝ) ^ j ≤ (L : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) hL2 j
    have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have hx_split : (m : ℝ) / 2 + (2 : ℝ) ^ j / 2 ≤ x := by
      have h1 : (m : ℝ) ≤ x := by dsimp only [x]; nlinarith
      have h2 : (2 : ℝ) ^ j ≤ x := by
        dsimp only [x]
        calc (2 : ℝ) ^ j ≤ (L : ℝ) ^ j := hLj_ge2
          _ ≤ (m : ℝ) * (L : ℝ) ^ j := le_mul_of_one_le_left (by positivity) hm1
      linarith
    have hsq := sq_mul_exp_neg_half_pb hc hx_nn
    have h1j_sq : (1 + (j : ℝ)) ^ 2 ≤ Real.exp (2 * (j : ℝ)) := by
      have h1 : 1 + (j : ℝ) ≤ Real.exp (j : ℝ) := by linarith [Real.add_one_le_exp (j : ℝ)]
      have h2 : (1 + (j : ℝ)) ^ 2 ≤ (Real.exp (j : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [Real.exp_pos (j : ℝ)]) h1
      rw [← Real.exp_nat_mul] at h2; simpa [mul_comm] using h2
    have hCw_pow : C_w ^ (j + 1) = C_w * Real.exp (Real.log C_w * (j : ℝ)) := by
      have hpos : 0 < C_w := by linarith
      rw [pow_succ', ← Real.exp_log hpos]
      conv_lhs => arg 2; rw [← Real.exp_nat_mul]
      rw [Real.exp_log hpos]
      congr 2; ring
    -- Key exponent inequality for ALL `j : ℕ`: `B * j - α * 2^j ≤ (B + 1) * K - j`
    have hexp_key : B * (j : ℝ) - α * (2 : ℝ) ^ j ≤ (B + 1) * (K : ℝ) - (j : ℝ) := by
      by_cases hjK : j < K
      · have hjK_r : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK.le
        have hpos2 : 0 ≤ α * (2 : ℝ) ^ j := by positivity
        nlinarith [hB_nn]
      · push Not at hjK
        let r : ℕ := j - K
        have hj_eq : j = K + r := (Nat.add_sub_of_le hjK).symm
        have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ r := by
          exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
        have h2j : (2 : ℝ) ^ j = (2 : ℝ) ^ K * (2 : ℝ) ^ r := by rw [hj_eq, pow_add]
        have h1 : (B + 1) * (r : ℝ) ≤ α * (2 : ℝ) ^ j := by
          rw [h2j, ← mul_assoc]
          exact mul_le_mul hα2K hr_le (Nat.cast_nonneg r) (by positivity)
        have hr_cast : (r : ℝ) = (j : ℝ) - (K : ℝ) := by
          have : (K : ℝ) + (r : ℝ) = (j : ℝ) := by exact_mod_cast hj_eq.symm
          linarith
        rw [hr_cast] at h1
        linarith
    have hexp_all : Real.exp (2 * (j : ℝ)) * Real.exp (Real.log C_w * (j : ℝ)) *
          Real.exp (-(c_wind / 2) * x) ≤
        Real.exp ((B + 1) * (K : ℝ)) * Real.exp (-α * (m : ℝ)) * Real.exp (-1) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx_mul : -(c_wind / 2) * x ≤ -α * (m : ℝ) - α * (2 : ℝ) ^ j := by
        dsimp only [α]; nlinarith [hc, hx_split]
      have hBj : 2 * (j : ℝ) + Real.log C_w * (j : ℝ) = B * (j : ℝ) := by dsimp only [B]; ring
      linarith
    have hsplit_e : Real.exp (-c_wind * (m : ℝ) * (L : ℝ) ^ j) =
        Real.exp (-(c_wind / 2) * x) * Real.exp (-(c_wind / 2) * x) := by
      rw [← Real.exp_add]; congr 1; dsimp only [x]; ring
    calc (1 + (j : ℝ)) ^ 2 * x ^ 2 * C_w ^ (j + 1) * Real.exp (-c_wind * (m : ℝ) * (L : ℝ) ^ j)
        = (x ^ 2 * Real.exp (-(c_wind / 2) * x)) * C_w *
            ((1 + (j : ℝ)) ^ 2 * Real.exp (Real.log C_w * (j : ℝ)) * Real.exp (-(c_wind / 2) * x)) := by
          rw [hCw_pow, hsplit_e]; ring
      _ ≤ (8 / c_wind ^ 2) * C_w *
            (Real.exp (2 * (j : ℝ)) * Real.exp (Real.log C_w * (j : ℝ)) * Real.exp (-(c_wind / 2) * x)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hsq (by linarith)) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1j_sq (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ (8 / c_wind ^ 2) * C_w *
            (Real.exp ((B + 1) * (K : ℝ)) * Real.exp (-α * (m : ℝ)) * Real.exp (-1) ^ j) :=
          mul_le_mul_of_nonneg_left hexp_all (by positivity)
      _ = pre * Real.exp (-1) ^ j := by dsimp only [pre]; ring
  have hs : Summable (fun j : ℕ =>
      (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
        Real.exp (-c_wind * (m : ℝ) * (L : ℝ) ^ j)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hterm (hgeom.mul_left pre)
  refine ⟨hs, ?_⟩
  have hts := hs.tsum_le_tsum hterm (hgeom.mul_left pre)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1] at hts
  have hrew : pre * (1 - Real.exp (-1))⁻¹ = K_ser * Real.exp (-(c_wind / 4) * (m : ℝ)) := by
    dsimp only [pre, K_ser, α]; ring
  exact hts.trans hrew.le

/-- **Section 4 Master Calibration & Drift Bridge (Fixed-Period Winding Series → `DriftExternalInputs`):**
given ANY fixed period `m ≥ 4`, ANY constants `C_last ≥ 0`, `C_prop ≥ 0`, `C_w ≥ 1`, `c_wind > 0`,
and ANY `s`-layer unnormalized doubled expansion of `4 log Z(m L^s, β) - log Z(2 m L^s, β)`
whose `β⁻¹` remainder is bounded by
`C_last + C_prop * ∑_{j < s} (1 + j)² * (m L^j)² * C_w^{j+1} * exp(-c_wind * m * L^j)`:
AUTOMATICALLY constructs `PerEpsDoubledLayerExpansion M B`, `SublinearDoubledCalibration B PT`,
proves `B.alpha_lim = -blockGamma M B.L`, AND builds `DriftExternalInputs M B PT` (ZERO `ε`-choice
needed in the input hypothesis, pure standard axioms)! -/
public theorem drift_of_fixed_period_winding_series
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_lap : GeneralLaplaceWickGreenFacts)
    (B : BlockClosureExternalInputs M)
    (m : ℕ) (hm : 4 ≤ m)
    (C_last C_prop c_wind C_w : ℝ)
    (hClast : 0 ≤ C_last) (hCprop : 0 ≤ C_prop) (hc_wind : 0 < c_wind) (hCw : 1 ≤ C_w)
    (hlayer :
      ∀ s : ℕ, ∃ (c_doub : ℝ) (b_m b_2m r_doub : ℝ → ℝ),
        (∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
          |b_m β - (β + ∑ h ∈ Finset.range s, B.alpha h)| < δ) ∧
        (∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
          |b_2m β - (β + ∑ h ∈ Finset.range s, B.alpha h)| < δ) ∧
        (∀ δ > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
          |β * r_doub β| ≤
            C_last +
              C_prop * (∑ j ∈ Finset.range s,
                (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (B.L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
                  Real.exp (-c_wind * (m : ℝ) * (B.L : ℝ) ^ j)) + δ) ∧
        ∃ β₀ > 0, ∀ β ≥ β₀,
          haveI : NeZero (m * B.L ^ s) := ⟨by
            have hLpos : 0 < B.L ^ s := pow_pos (lt_of_lt_of_le (by decide) B.hL) s
            exact mul_ne_zero (by omega) hLpos.ne'⟩
          haveI : NeZero (2 * (m * B.L ^ s)) := ⟨by
            have hLpos : 0 < B.L ^ s := pow_pos (lt_of_lt_of_le (by decide) B.hL) s
            exact mul_ne_zero (by norm_num) (mul_ne_zero (by omega) hLpos.ne')⟩
          4 * Real.log (torusZ M (m * B.L ^ s) β) -
            Real.log (torusZ M (2 * (m * B.L ^ s)) β) =
          c_doub -
            ((M.dim : ℝ) * (4 * ((m * B.L ^ s : ℕ) : ℝ) ^ 2 - (2 * (m * B.L ^ s : ℕ) : ℝ) ^ 2 -
              4 * (m : ℝ) ^ 2 + (2 * (m : ℝ)) ^ 2) / 2) * Real.log β -
            (4 * ((M.dim : ℝ) * ((m : ℝ) ^ 2 - 1) / 2)) * Real.log (b_m β) +
            (((M.dim : ℝ) * ((2 * (m : ℝ)) ^ 2 - 1) / 2)) * Real.log (b_2m β) +
            r_doub β) :
    B.alpha_lim = -blockGamma M B.L ∧
    ∃ PT : PinnedTorusSystem M, Nonempty (DriftExternalInputs M B PT) := by
  obtain ⟨K_ser, hKser_nn, hser⟩ := double_exp_winding_series_summable_and_le B.hL hc_wind hCw
  obtain ⟨hser_summ, hser_le⟩ := hser m (by omega)
  let C_tot : ℝ := C_last + C_prop * (K_ser * Real.exp (-(c_wind / 4) * (m : ℝ))) +
    |(3 * (M.dim : ℝ) / 2) * blockGamma M m|
  have hCtot_nn : 0 ≤ C_tot := by dsimp only [C_tot]; positivity
  let W : PerEpsDoubledLayerExpansion M B :=
    { per_eps := fun ε hε => by
        refine ⟨C_tot, hCtot_nn, fun k => ?_⟩
        obtain ⟨c_doub, b_m, b_2m, r_doub, hbm, hb2m, hr, hβ₀, hβ₀_pos, hdec⟩ := hlayer k
        refine ⟨k, le_rfl, m, hm, c_doub, b_m, b_2m, r_doub, ?_, hbm, hb2m, ?_, hβ₀, hβ₀_pos, hdec⟩
        · dsimp only [C_tot]; linarith [mul_nonneg hCprop (mul_nonneg hKser_nn (Real.exp_pos (-(c_wind / 4) * (m : ℝ))).le)]
        · intro δ hδ
          obtain ⟨β₁, hβ₁_pos, hbd⟩ := hr δ hδ
          refine ⟨β₁, hβ₁_pos, fun β hβ => ?_⟩
          have h1 := hbd β hβ
          have hpart : (∑ j ∈ Finset.range k,
                (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (B.L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
                  Real.exp (-c_wind * (m : ℝ) * (B.L : ℝ) ^ j)) ≤
              K_ser * Real.exp (-(c_wind / 4) * (m : ℝ)) :=
            (hser_summ.sum_le_tsum (Finset.range k) (fun j _ => by positivity)).trans hser_le
          have h2 : C_prop * (∑ j ∈ Finset.range k,
                (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (B.L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
                  Real.exp (-c_wind * (m : ℝ) * (B.L : ℝ) ^ j)) ≤
              C_prop * (K_ser * Real.exp (-(c_wind / 4) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hpart hCprop
          have hεk : 0 ≤ ε * (k : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg k)
          dsimp only [C_tot]
          linarith [abs_nonneg ((3 * (M.dim : ℝ) / 2) * blockGamma M m)] }
  obtain ⟨PT, CG, hCG, hgreen⟩ := exists_pinnedTorusSystem_with_green_asymp M hM G_lap
  have hcal : SublinearDoubledCalibration B PT :=
    sublinearCalibration_of_per_eps_unnormalized_layers M B PT W
  exact ⟨(sublinearDoubledCalibration_implies_drift M B PT CG hCG hgreen hcal).1,
    PT, ⟨driftExternalInputs_of_sublinearCalibration M B PT CG hCG hgreen hcal⟩⟩

/-! ### 4. Exact Multi-Layer Doubled `obsZ` Cancellation (`v1.tex:1495–1505`) -/

private lemma torusDim_double_pb (m L k : ℕ) :
    torusDim (2 * m) L k = 2 * torusDim m L k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [torusDim, ih]; ring

/-- Exact cancellation of all `s` layer-wise observation normalizer logs
`-(torusDim m' L r)² * log (obsZ M (b r))` under doubling `4 * (·)_m - (·)_{2 m}` for ANY
coupling schedule `b : Fin s → ℝ`! -/
public theorem multilayer_doubled_obsZ_log_cancel (M : PCMGroupRep) (m L s : ℕ)
    (b : Fin s → ℝ) :
    4 * (∑ r : Fin s, -(((torusDim m L r.val : ℕ) : ℝ) ^ 2) * Real.log (obsZ M (b r))) -
      (∑ r : Fin s, -(((torusDim (2 * m) L r.val : ℕ) : ℝ) ^ 2) * Real.log (obsZ M (b r))) = 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [torusDim_double_pb]
  push_cast
  ring

/-! ### 5. Exact `D₄`-Invariance of Concrete Physical Quartic Vertices (`v1.tex:1196–1228`) -/

/-- The 8 dihedral symmetries of a finite `L × L` block `Fin L × Fin L`. -/
public def blockD4Equiv (L : ℕ) (g : Fin 8) : (Fin L × Fin L) ≃ (Fin L × Fin L) :=
  match g with
  | 0 => Equiv.refl _
  | 1 => ⟨fun p => (Fin.rev p.1, p.2), fun p => (Fin.rev p.1, p.2),
          fun ⟨a, b⟩ => by simp, fun ⟨a, b⟩ => by simp⟩
  | 2 => ⟨fun p => (p.1, Fin.rev p.2), fun p => (p.1, Fin.rev p.2),
          fun ⟨a, b⟩ => by simp, fun ⟨a, b⟩ => by simp⟩
  | 3 => ⟨fun p => (Fin.rev p.1, Fin.rev p.2), fun p => (Fin.rev p.1, Fin.rev p.2),
          fun ⟨a, b⟩ => by simp, fun ⟨a, b⟩ => by simp⟩
  | 4 => ⟨fun p => (p.2, p.1), fun p => (p.2, p.1), fun ⟨a, b⟩ => rfl, fun ⟨a, b⟩ => rfl⟩
  | 5 => ⟨fun p => (Fin.rev p.2, p.1), fun p => (p.2, Fin.rev p.1),
          fun ⟨a, b⟩ => by simp, fun ⟨a, b⟩ => by simp⟩
  | 6 => ⟨fun p => (p.2, Fin.rev p.1), fun p => (Fin.rev p.2, p.1),
          fun ⟨a, b⟩ => by simp, fun ⟨a, b⟩ => by simp⟩
  | 7 => ⟨fun p => (Fin.rev p.2, Fin.rev p.1), fun p => (Fin.rev p.2, Fin.rev p.1),
          fun ⟨a, b⟩ => by simp, fun ⟨a, b⟩ => by simp⟩

/-- Exact `D₄`-invariance of `smoothL5BumpWeight L` under all 8 symmetries `blockD4Equiv L g`! -/
public theorem smoothL5BumpWeight_d4_invariant (L : ℕ) (g : Fin 8) (p : Fin L × Fin L) :
    smoothL5BumpWeight L (blockD4Equiv L g p) = smoothL5BumpWeight L p := by
  have hswap : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (q.2, q.1) = smoothL5BumpWeight L q := by
    intro q; unfold smoothL5BumpWeight; ring
  have hr1 : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (Fin.rev q.1, q.2) = smoothL5BumpWeight L q :=
    fun q => (smoothL5BumpWeight_rev L q).1
  have hr2 : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (q.1, Fin.rev q.2) = smoothL5BumpWeight L q :=
    fun q => (smoothL5BumpWeight_rev L q).2
  fin_cases g
  · rfl
  · exact hr1 p
  · exact hr2 p
  · change smoothL5BumpWeight L (Fin.rev p.1, Fin.rev p.2) = smoothL5BumpWeight L p
    rw [hr1 (p.1, Fin.rev p.2), hr2 p]
  · exact hswap p
  · change smoothL5BumpWeight L (Fin.rev p.2, p.1) = smoothL5BumpWeight L p
    rw [hr1 (p.2, p.1), hswap p]
  · change smoothL5BumpWeight L (p.2, Fin.rev p.1) = smoothL5BumpWeight L p
    rw [hr2 (p.2, p.1), hswap p]
  · change smoothL5BumpWeight L (Fin.rev p.2, Fin.rev p.1) = smoothL5BumpWeight L p
    rw [hr1 (p.2, Fin.rev p.1), hr2 (p.2, p.1), hswap p]

/-- **Exact `D₄`-Invariance of the Physical Projected Observation Quartic `obsChordQuarticPoly`:**
for EVERY `g : Fin 8`, every output `V`, and every block tangent configuration `X`,
`obsChordQuarticPoly (smoothL5BumpWeight L) V (X ∘ blockD4Equiv L g) = obsChordQuarticPoly (smoothL5BumpWeight L) V X`! -/
public theorem obsChordQuarticPoly_d4_invariant {N L : ℕ} (g : Fin 8)
    (V : Matrix (Fin N) (Fin N) ℂ)
    (X : (Fin L × Fin L) → Matrix (Fin N) (Fin N) ℂ) :
    obsChordQuarticPoly (smoothL5BumpWeight L) V (fun p => X (blockD4Equiv L g p)) =
      obsChordQuarticPoly (smoothL5BumpWeight L) V X := by
  have hsum_eq : ∀ f : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ,
      (∑ p : Fin L × Fin L, (smoothL5BumpWeight L p : ℂ) • f (X (blockD4Equiv L g p))) =
      ∑ p : Fin L × Fin L, (smoothL5BumpWeight L p : ℂ) • f (X p) := by
    intro f
    have h1 : (∑ p : Fin L × Fin L, (smoothL5BumpWeight L p : ℂ) • f (X (blockD4Equiv L g p))) =
        ∑ p : Fin L × Fin L, (smoothL5BumpWeight L (blockD4Equiv L g p) : ℂ) • f (X (blockD4Equiv L g p)) :=
      Finset.sum_congr rfl fun p _ => by rw [smoothL5BumpWeight_d4_invariant L g p]
    rw [h1]
    exact Fintype.sum_equiv (blockD4Equiv L g) _ _ fun _ => rfl
  have hsum1 := hsum_eq (fun A => A)
  have hsum2 := hsum_eq (fun A => A ^ 2)
  have hsum3 := hsum_eq (fun A => A ^ 3)
  unfold obsChordQuarticPoly blockProjCubicRaw
  rw [hsum1, hsum2, hsum3]

/-- **Exact `D₄`-Invariance of the Microscopic Torus Bond Quartic Sum:**
for ANY `g : Fin 8`, the microscopic bond quartic sum
`∑_x (q(X_x, X_{x + e₁}) + q(X_x, X_{x + e₂}))` on `TorusSite n` is
invariant under `squareSymTorus n g`! -/
public theorem torus_bondQuartic_sum_d4_invariant {N n : ℕ} [NeZero n] (g : Fin 8)
    (X : TorusSite n → Matrix (Fin N) (Fin N) ℂ) :
    let bondQ : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ → ℝ := fun A B =>
      -(1 / 12 : ℝ) * (frobNormSq (matAd A B) + (((A - B) ^ 4).trace).re)
    (∑ x : TorusSite n,
      (bondQ (X (squareSymTorus n g x)) (X (squareSymTorus n g (x + stepX n))) +
       bondQ (X (squareSymTorus n g x)) (X (squareSymTorus n g (x + stepY n))))) =
    (∑ x : TorusSite n,
      (bondQ (X x) (X (x + stepX n)) + bondQ (X x) (X (x + stepY n)))) := by
  intro bondQ
  have hsymm : ∀ A B : Matrix (Fin N) (Fin N) ℂ, bondQ A B = bondQ B A := by
    intro A B
    dsimp only [bondQ]
    have hcomm : matAd A B = -matAd B A := by unfold matAd; abel
    have hfn : frobNormSq (matAd A B) = frobNormSq (matAd B A) := by
      rw [hcomm]; unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have h4 : (A - B) ^ 4 = (B - A) ^ 4 := by
      have hneg : A - B = -(B - A) := by abel
      rw [hneg, neg_pow]
      norm_num
    rw [hfn, h4]
  have hshift_neg : ∀ (st : TorusSite n),
      (∑ y : TorusSite n, bondQ (X y) (X (y + -st))) = ∑ y : TorusSite n, bondQ (X y) (X (y + st)) := by
    intro st
    let es : TorusSite n ≃ TorusSite n :=
      { toFun := fun y => y + -st, invFun := fun y => y + st,
        left_inv := fun y => by simp [add_assoc], right_inv := fun y => by simp [add_assoc] }
    rw [Fintype.sum_equiv es _ (fun z => bondQ (X z) (X (z + st)))]
    intro y
    change bondQ (X y) (X (y + -st)) = bondQ (X (y + -st)) (X (y + -st + st))
    rw [add_assoc, neg_add_cancel, add_zero, hsymm]
  let eG : TorusSite n ≃ TorusSite n :=
    { toFun := squareSymTorus n g
      invFun := squareSymTorus n (squareSymInv g)
      left_inv := fun p => by fin_cases g <;> rcases p with ⟨p1, p2⟩ <;> simp [squareSymTorus, squareSymInv]
      right_inv := fun p => by fin_cases g <;> rcases p with ⟨p1, p2⟩ <;> simp [squareSymTorus, squareSymInv] }
  have hadd : ∀ p q : TorusSite n,
      squareSymTorus n g (p + q) = squareSymTorus n g p + squareSymTorus n g q := by
    intro p q
    fin_cases g <;> rcases p with ⟨p1, p2⟩ <;> rcases q with ⟨q1, q2⟩ <;>
      exact Prod.ext (by simp [squareSymTorus]; try ring) (by simp [squareSymTorus]; try ring)
  simp_rw [hadd]
  change (∑ x : TorusSite n,
      (bondQ (X (eG x)) (X (eG x + squareSymTorus n g (stepX n))) +
       bondQ (X (eG x)) (X (eG x + squareSymTorus n g (stepY n))))) = _
  rw [Fintype.sum_equiv eG _ (fun y =>
    bondQ (X y) (X (y + squareSymTorus n g (stepX n))) +
    bondQ (X y) (X (y + squareSymTorus n g (stepY n)))) (fun _ => rfl)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  fin_cases g
  · simp [squareSymTorus, stepX, stepY]
  · have hX : squareSymTorus n ⟨1, by decide⟩ (stepX n) = stepY n := by
      simp [squareSymTorus, stepX, stepY]
    have hY : squareSymTorus n ⟨1, by decide⟩ (stepY n) = -stepX n := by
      simp [squareSymTorus, stepX, stepY]
    rw [hX, hY, hshift_neg (stepX n), add_comm]
  · have hX : squareSymTorus n ⟨2, by decide⟩ (stepX n) = -stepX n := by
      simp [squareSymTorus, stepX]
    have hY : squareSymTorus n ⟨2, by decide⟩ (stepY n) = -stepY n := by
      simp [squareSymTorus, stepY]
    rw [hX, hY, hshift_neg (stepX n), hshift_neg (stepY n)]
  · have hX : squareSymTorus n ⟨3, by decide⟩ (stepX n) = -stepY n := by
      simp [squareSymTorus, stepX, stepY]
    have hY : squareSymTorus n ⟨3, by decide⟩ (stepY n) = stepX n := by
      simp [squareSymTorus, stepX, stepY]
    rw [hX, hY, hshift_neg (stepY n), add_comm]
  · have hX : squareSymTorus n ⟨4, by decide⟩ (stepX n) = stepX n := by
      simp [squareSymTorus, stepX]
    have hY : squareSymTorus n ⟨4, by decide⟩ (stepY n) = -stepY n := by
      simp [squareSymTorus, stepY]
    rw [hX, hY, hshift_neg (stepY n)]
  · have hX : squareSymTorus n ⟨5, by decide⟩ (stepX n) = stepY n := by
      simp [squareSymTorus, stepX, stepY]
    have hY : squareSymTorus n ⟨5, by decide⟩ (stepY n) = stepX n := by
      simp [squareSymTorus, stepX, stepY]
    rw [hX, hY, add_comm]
  · have hX : squareSymTorus n ⟨6, by decide⟩ (stepX n) = -stepX n := by
      simp [squareSymTorus, stepX]
    have hY : squareSymTorus n ⟨6, by decide⟩ (stepY n) = stepY n := by
      simp [squareSymTorus, stepY]
    rw [hX, hY, hshift_neg (stepX n)]
  · have hX : squareSymTorus n ⟨7, by decide⟩ (stepX n) = -stepY n := by
      simp [squareSymTorus, stepX, stepY]
    have hY : squareSymTorus n ⟨7, by decide⟩ (stepY n) = -stepX n := by
      simp [squareSymTorus, stepX, stepY]
    rw [hX, hY, hshift_neg (stepY n), hshift_neg (stepX n), add_comm]

end PCMMassGap
