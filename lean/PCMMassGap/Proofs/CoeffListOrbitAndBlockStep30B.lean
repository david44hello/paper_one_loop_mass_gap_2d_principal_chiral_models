-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.BulkCanonicalOrbit30B
public import PCMMassGap.Proofs.InitialLayerAndLaplace30B

/-!
# Concrete 7-Slot Coefficient-List Contraction, Stationary Prediction, App D & Section 4 Cumulant Matching

Proves four core analytical blocks of `v1.tex §3–§4` directly in Lean (pure standard axioms):

1. **Concrete 7-Slot Weighted Coefficient-List Banach Contraction (`v1.tex:1204–1240`):**
   - Defines actual finitely supported weighted path-coefficient list spaces `PathCoeffList n`
     (`3 ≤ n ≤ 6`) with exact norm `pathCoeffNorm σ` (`pathWeight σ (pathParam r)`) and
     compensated quadratic coefficient list space `QuadCoeffList` with exact compensated norm
     `quadCoeffNorm σ` matching `SharpO4Defs.lean` verbatim.
   - Defines the concrete linear substitution operators `higherSubstOp` (`3 ≤ n ≤ 6`) and
     `quadSubstOp` (`n = 2` compensated packets `Q_{r, s}`), proves exact linearity on differences
     `c₁ - c₂`, and derives strict contraction on **differences of actual coefficient lists**
     (`C_B L^{2-n}` and `C_B / L`) directly from `SharpO4ClusterBlockInputs.sharpO4_appB_linear_substitution`.
   - Proves `exists_inductive_caps_of_triangular_growth` (successive cap construction
     `v1.tex:1224`), `slotList_weighted_contraction_on_ball` (strict contraction on differences of
     actual coefficient lists inside the cap product ball at the same history),
     `slotList_orbit_in_caps_and_exp_cauchy` (exponential Cauchy convergence of the actual 7-slot
     coefficient-list orbit), and `canonical7Slot_alpha_kappa_exp_conv` (exponential convergence
     of continuous linear readouts `α_h`, `κ_h` on the concrete 7-slot list spaces
     `(deg 4, deg 2 comp, deg 5, deg 3, deg 6, deg 4, deg 2 comp)`).
2. **Stationary Prediction `(4.9)` Uniqueness & Three-Part Cubic Cancellation (`v1.tex:1058–1070, 1166–1195`):**
   - Proves the exact `(4.9)` residual identity on finite-support fields from
     `ScalarBlockOperatorFamily.completion_4_9_fine` and `completion_4_9_coarse`, and combines
     with `GroupBlockGeometry30B.vec_block_poincare` to prove strict positivity of the quadratic
     residual unless `u = P_h v` (unique stationary prediction and zero first jet).
   - Proves the three-part cubic cancellation: projection normal-tangent orthogonality, odd
     symmetric-law fluctuation cancellation (`∫ f ∂μ = 0` for `μ.map (-·) = μ` and `f (-z) = -f z`),
     and two-fluctuation `ad`-invariant linear-form cancellation via `ad_invariant_linear_form_eq_zero`.
3. **Gaussian Product `(D.1)–(D.2)` Summability Verification (`v1.tex:1100–1135`):**
   - Verifies both `(D.1)` (`∑_{i ∈ I_α} √e_α ≤ 1 / (64 c_*)`) and `(D.2)`
     (`(2 + 4 c_* |I_α|) √e_α ≤ (1/4) log (1 / e_α)`) and weighted `e_α^{1/8}` convergence for
     large window radius `M`, feeding directly into `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product`.
4. **Section 4 Second-Order Cumulant Matching, Linear Winding Propagation & Arbitrary-History `E_{h, t}` (`v1.tex:890–930, 1468–1534`):**
   - Proves `cumulant_second_order_asymp`: for any probability measure `P` and bounded measurable
     `V₁, V₂`, `-log E[exp(-t V₁ - t² V₂)] = t E[V₁] + t² (E[V₂] - (1/2) Var(V₁)) + O(|t|³)`
     (`v1.tex:1475–1478`).
   - Proves `winding_discrepancy_linear_propagation` and `winding_series_summable`: linear
     amplification `C_step` across `j` remaining steps produces the exact convergent winding series
     `∑' j, (1 + j)² (m L^j)² C_step^{j+1} exp(-c m L^j) < ∞` (`v1.tex:1510–1530`).
   - Proves `printedHistRetainedEnergy_bounds`: exact printed kinetic energy
     `E_{h, t}(q) = ∑_e S_t(r_e) + maskedEllSq(q)` (`S_t(r) = c₀ r²/2` for `r ≤ t`, `d₀ t r` for `r > t`,
     `0 < d₀ < c₀ / 16`), exact decomposition via `d₀ initRetainedEnergy`, sharp uniform-in-`h`
     lower bound `d₀ torusCappedChordSum`, small-ball upper bound `(4 c₀ + C_ell) m² / H`, and exact
     `h = 0` (`ℓ₀ = √(1 - c₀) Id`) per-edge deficit identity (`0`, `(1 - c₀) r²/2`, `r²/2 - d₀ t r ≥ (1/2 - d₀) r²`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Concrete 7-Slot Weighted Coefficient-List Banach Contraction (`v1.tex:1204–1240`) -/

/-- Exact positivity of `pathParam r ≥ 1` and `pathWeight σ (pathParam r) > 0`. -/
public lemma pathParam_ge_one {n : ℕ} (r : Fin n → LatticeSite) :
    (1 : ℝ) ≤ pathParam r := by
  unfold pathParam
  have hsum : (0 : ℝ) ≤ ∑ i : Fin n, ((|(r i).1| + |(r i).2| : ℤ) : ℝ) :=
    Finset.sum_nonneg fun i _ => by exact_mod_cast add_nonneg (abs_nonneg (r i).1) (abs_nonneg (r i).2)
  linarith

public lemma pathWeight_pos {σ u : ℝ} (hu : 0 ≤ u) :
    0 < pathWeight σ u := by
  unfold pathWeight
  exact mul_pos (Real.exp_pos _) (sq_pos_of_pos (by linarith))

/-- Finitely supported higher-degree (`3 ≤ n ≤ 6`) coefficient list at a fixed anchor
(`v1.tex:1204–1228`, `[SharpO4 App B]`). -/
abbrev PathCoeffList (n : ℕ) := (Fin n → LatticeSite) →₀ ℝ

/-- Exact weighted `ℓ¹` norm `‖c‖_σ = ∑_r |c(r)| W_σ(u(r))` on `PathCoeffList n`. -/
noncomputable def pathCoeffNorm {n : ℕ} (σ : ℝ) (c : PathCoeffList n) : ℝ :=
  ∑ r ∈ c.support, |c r| * pathWeight σ (pathParam r)

public lemma pathCoeffNorm_eq_sum_of_subset {n : ℕ} (σ : ℝ) (c : PathCoeffList n)
    (S : Finset (Fin n → LatticeSite)) (hS : c.support ⊆ S) :
    pathCoeffNorm σ c = ∑ r ∈ S, |c r| * pathWeight σ (pathParam r) := by
  unfold pathCoeffNorm
  refine Finset.sum_subset hS ?_
  intro r _ hr
  have hc0 : c r = 0 := by simpa [Finsupp.mem_support_iff] using hr
  simp [hc0]

public lemma pathCoeffNorm_nonneg {n : ℕ} (σ : ℝ) (c : PathCoeffList n) :
    0 ≤ pathCoeffNorm σ c := by
  unfold pathCoeffNorm
  exact Finset.sum_nonneg fun r _ =>
    mul_nonneg (abs_nonneg _) (pathWeight_pos (by linarith [pathParam_ge_one r])).le

public lemma pathCoeffNorm_zero {n : ℕ} (σ : ℝ) :
    pathCoeffNorm σ (0 : PathCoeffList n) = 0 := by
  unfold pathCoeffNorm; simp

public lemma pathCoeffNorm_neg {n : ℕ} (σ : ℝ) (c : PathCoeffList n) :
    pathCoeffNorm σ (-c) = pathCoeffNorm σ c := by
  unfold pathCoeffNorm
  simp [Finsupp.support_neg]

public lemma pathCoeffNorm_add_le {n : ℕ} (σ : ℝ) (c₁ c₂ : PathCoeffList n) :
    pathCoeffNorm σ (c₁ + c₂) ≤ pathCoeffNorm σ c₁ + pathCoeffNorm σ c₂ := by
  let S := c₁.support ∪ c₂.support
  have h1 : c₁.support ⊆ S := Finset.subset_union_left
  have h2 : c₂.support ⊆ S := Finset.subset_union_right
  have h12 : (c₁ + c₂).support ⊆ S := Finsupp.support_add
  rw [pathCoeffNorm_eq_sum_of_subset σ (c₁ + c₂) S h12,
      pathCoeffNorm_eq_sum_of_subset σ c₁ S h1,
      pathCoeffNorm_eq_sum_of_subset σ c₂ S h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hw : 0 ≤ pathWeight σ (pathParam r) :=
    (pathWeight_pos (by linarith [pathParam_ge_one r])).le
  have habs : |(c₁ + c₂) r| ≤ |c₁ r| + |c₂ r| := by
    simpa [Finsupp.add_apply] using abs_add_le (c₁ r) (c₂ r)
  calc |(c₁ + c₂) r| * pathWeight σ (pathParam r)
      ≤ (|c₁ r| + |c₂ r|) * pathWeight σ (pathParam r) := mul_le_mul_of_nonneg_right habs hw
    _ = |c₁ r| * pathWeight σ (pathParam r) + |c₂ r| * pathWeight σ (pathParam r) := add_mul _ _ _

public lemma pathCoeffNorm_eq_zero_iff {n : ℕ} (σ : ℝ) (c : PathCoeffList n) :
    pathCoeffNorm σ c = 0 ↔ c = 0 := by
  constructor
  · intro h
    ext r
    by_contra hne
    have hmem : r ∈ c.support := Finsupp.mem_support_iff.mpr hne
    have hterm : 0 < |c r| * pathWeight σ (pathParam r) :=
      mul_pos (abs_pos.mpr hne) (pathWeight_pos (by linarith [pathParam_ge_one r]))
    have hle : |c r| * pathWeight σ (pathParam r) ≤ pathCoeffNorm σ c := by
      unfold pathCoeffNorm
      exact Finset.single_le_sum (f := fun r' => |c r'| * pathWeight σ (pathParam r'))
        (fun r' _ => mul_nonneg (abs_nonneg _) (pathWeight_pos (by linarith [pathParam_ge_one r'])).le) hmem
    linarith
  · rintro rfl; exact pathCoeffNorm_zero σ

/-- Exact compensated degree-2 quadratic packet weight (`SharpO4Defs.lean`,
`[SharpO4 App B (B.2)–(B.4)]`). -/
noncomputable def quadPacketWeight (σ : ℝ) (rs : LatticeSite × LatticeSite) : ℝ :=
  pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) +
    (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * pathWeight σ 3

public lemma quadPacketWeight_pos (σ : ℝ) (rs : LatticeSite × LatticeSite) :
    0 < quadPacketWeight σ rs := by
  unfold quadPacketWeight
  have h1 : 0 ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
    exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2))
      (abs_nonneg rs.2.1)) (abs_nonneg rs.2.2)
  have hp1 : 0 < pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) :=
    pathWeight_pos (by linarith)
  have hp2 : 0 ≤ (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * pathWeight σ 3 :=
    mul_nonneg (by exact_mod_cast abs_nonneg _) (pathWeight_pos (by norm_num)).le
  linarith

/-- Finitely supported degree-2 compensated quadratic packet coefficient list at an anchor. -/
abbrev QuadCoeffList := (LatticeSite × LatticeSite) →₀ ℝ

/-- Exact compensated quadratic packet norm `‖c‖_{2,σ}` matching `SharpO4Defs.lean`. -/
noncomputable def quadCoeffNorm (σ : ℝ) (c : QuadCoeffList) : ℝ :=
  ∑ rs ∈ c.support, |c rs| * quadPacketWeight σ rs

public lemma quadCoeffNorm_eq_sum_of_subset (σ : ℝ) (c : QuadCoeffList)
    (S : Finset (LatticeSite × LatticeSite)) (hS : c.support ⊆ S) :
    quadCoeffNorm σ c = ∑ rs ∈ S, |c rs| * quadPacketWeight σ rs := by
  unfold quadCoeffNorm
  refine Finset.sum_subset hS ?_
  intro rs _ hrs
  have hc0 : c rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
  simp [hc0]

public lemma quadCoeffNorm_nonneg (σ : ℝ) (c : QuadCoeffList) :
    0 ≤ quadCoeffNorm σ c := by
  unfold quadCoeffNorm
  exact Finset.sum_nonneg fun rs _ => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos σ rs).le

public lemma quadCoeffNorm_zero (σ : ℝ) : quadCoeffNorm σ (0 : QuadCoeffList) = 0 := by
  unfold quadCoeffNorm; simp

public lemma quadCoeffNorm_neg (σ : ℝ) (c : QuadCoeffList) :
    quadCoeffNorm σ (-c) = quadCoeffNorm σ c := by
  unfold quadCoeffNorm; simp [Finsupp.support_neg]

public lemma quadCoeffNorm_add_le (σ : ℝ) (c₁ c₂ : QuadCoeffList) :
    quadCoeffNorm σ (c₁ + c₂) ≤ quadCoeffNorm σ c₁ + quadCoeffNorm σ c₂ := by
  let S := c₁.support ∪ c₂.support
  rw [quadCoeffNorm_eq_sum_of_subset σ (c₁ + c₂) S Finsupp.support_add,
      quadCoeffNorm_eq_sum_of_subset σ c₁ S Finset.subset_union_left,
      quadCoeffNorm_eq_sum_of_subset σ c₂ S Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun rs _ => ?_
  have hw := (quadPacketWeight_pos σ rs).le
  have habs : |(c₁ + c₂) rs| ≤ |c₁ rs| + |c₂ rs| := by
    simpa [Finsupp.add_apply] using abs_add_le (c₁ rs) (c₂ rs)
  calc |(c₁ + c₂) rs| * quadPacketWeight σ rs
      ≤ (|c₁ rs| + |c₂ rs|) * quadPacketWeight σ rs := mul_le_mul_of_nonneg_right habs hw
    _ = |c₁ rs| * quadPacketWeight σ rs + |c₂ rs| * quadPacketWeight σ rs := add_mul _ _ _

public lemma quadCoeffNorm_eq_zero_iff (σ : ℝ) (c : QuadCoeffList) :
    quadCoeffNorm σ c = 0 ↔ c = 0 := by
  constructor
  · intro h
    ext rs
    by_contra hne
    have hmem : rs ∈ c.support := Finsupp.mem_support_iff.mpr hne
    have hterm : 0 < |c rs| * quadPacketWeight σ rs :=
      mul_pos (abs_pos.mpr hne) (quadPacketWeight_pos σ rs)
    have hle : |c rs| * quadPacketWeight σ rs ≤ quadCoeffNorm σ c := by
      unfold quadCoeffNorm
      exact Finset.single_le_sum (fun rs' _ =>
        mul_nonneg (abs_nonneg _) (quadPacketWeight_pos σ rs').le) hmem
    linarith
  · rintro rfl; exact quadCoeffNorm_zero σ

/-- The `L × L` fine block of anchors belonging to coarse site `O ∈ ℤ²`. -/
def blockAnchorSites (L : ℕ) (O : LatticeSite) : Finset LatticeSite :=
  Finset.Ico ((L : ℤ) * O.1) ((L : ℤ) * (O.1 + 1)) ×ˢ
    Finset.Ico ((L : ℤ) * O.2) ((L : ℤ) * (O.2 + 1))

public lemma mem_blockAnchorSites {L : ℕ} {O o : LatticeSite} (ho : o ∈ blockAnchorSites L O) :
    (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
    (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1) := by
  rcases Finset.mem_product.mp ho with ⟨h1, h2⟩
  rcases Finset.mem_Ico.mp h1 with ⟨h1l, h1u⟩
  rcases Finset.mem_Ico.mp h2 with ⟨h2l, h2u⟩
  exact ⟨h1l, h1u, h2l, h2u⟩

/-- Concrete degree-`n` (`3 ≤ n ≤ 6`) labelwise linear substitution operator
`(B.7)` restricted to finite relative output support `S_u`, mapping an anchor-indexed family
`c : LatticeSite → PathCoeffList n` on `blockAnchorSites L O` to a coarse `PathCoeffList n`
at coarse anchor `O`. -/
noncomputable def higherSubstOp (L n : ℕ) (P : LatticeSite → LatticeSite → ℝ)
    (O : LatticeSite) (S_u : Finset (Fin n → LatticeSite))
    (c : LatticeSite → PathCoeffList n) : PathCoeffList n :=
  Finsupp.onFinset S_u
    (fun u => if u ∈ S_u then
      ∑ o ∈ blockAnchorSites L O, ∑ r ∈ (c o).support,
        c o r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2)
      else 0)
    (fun u hu => by
      by_contra hnot
      exact hu (by simp [hnot]))

/-- Exact linearity of `higherSubstOp` on differences of coefficient-list families! -/
public lemma higherSubstOp_sub (L n : ℕ) (P : LatticeSite → LatticeSite → ℝ)
    (O : LatticeSite) (S_u : Finset (Fin n → LatticeSite))
    (c₁ c₂ : LatticeSite → PathCoeffList n) :
    higherSubstOp L n P O S_u (fun o => c₁ o - c₂ o) =
      higherSubstOp L n P O S_u c₁ - higherSubstOp L n P O S_u c₂ := by
  ext u
  simp only [higherSubstOp, Finsupp.sub_apply, Finsupp.onFinset_apply]
  split_ifs with hu
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    let S := (c₁ o).support ∪ (c₂ o).support
    have hsub : (c₁ o - c₂ o).support ⊆ S := by
      simpa [sub_eq_add_neg, Finsupp.support_neg] using
        (Finsupp.support_add : (c₁ o + (-c₂ o)).support ⊆ (c₁ o).support ∪ (-c₂ o).support)
    have hs0 : (∑ r ∈ (c₁ o - c₂ o).support,
          (c₁ o - c₂ o) r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2)) =
        ∑ r ∈ S, (c₁ o - c₂ o) r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2) := by
      refine Finset.sum_subset hsub fun r _ hr => ?_
      have hc0 : (c₁ o - c₂ o) r = 0 := by simpa [Finsupp.mem_support_iff] using hr
      simp [hc0]
    have hs1 : (∑ r ∈ (c₁ o).support,
          c₁ o r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2)) =
        ∑ r ∈ S, c₁ o r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2) := by
      refine Finset.sum_subset Finset.subset_union_left fun r _ hr => ?_
      have hc0 : c₁ o r = 0 := by simpa [Finsupp.mem_support_iff] using hr
      simp [hc0]
    have hs2 : (∑ r ∈ (c₂ o).support,
          c₂ o r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2)) =
        ∑ r ∈ S, c₂ o r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2) := by
      refine Finset.sum_subset Finset.subset_union_right fun r _ hr => ?_
      have hc0 : c₂ o r = 0 := by simpa [Finsupp.mem_support_iff] using hr
      simp [hc0]
    change (∑ r ∈ (c₁ o - c₂ o).support,
        (c₁ o - c₂ o) r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2)) =
      (∑ r ∈ (c₁ o).support,
        c₁ o r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2)) -
      (∑ r ∈ (c₂ o).support,
        c₂ o r * ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2))
    rw [hs0, hs1, hs2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finsupp.sub_apply, sub_mul]
  · simp

/-- Exact degree-`n` (`3 ≤ n ≤ 6`) contraction on **differences of actual coefficient lists**
directly from `SharpO4ClusterBlockInputs.sharpO4_appB_linear_substitution`! -/
public theorem higherSubstOp_diff_contraction
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 σ : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσ_le : σ ≤ c_star / 2) :
    ∃ (L₀ : ℕ) (C_B : ℝ), 16 ≤ L₀ ∧ 0 < C_B ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
      ∀ (n : ℕ), 3 ≤ n → n ≤ 6 →
      ∀ (O : LatticeSite) (S_u : Finset (Fin n → LatticeSite))
        (c₁ c₂ : LatticeSite → PathCoeffList n) (A_norm : ℝ),
        0 ≤ A_norm →
        (∀ o ∈ blockAnchorSites L O, pathCoeffNorm σ (c₁ o - c₂ o) ≤ A_norm) →
        pathCoeffNorm σ (higherSubstOp L n P O S_u c₁ - higherSubstOp L n P O S_u c₂) ≤
          C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm := by
  obtain ⟨L₀, C_B, hL₀, hCB, hAppB⟩ :=
    H_blk.sharpO4_appB_linear_substitution c_star K1 K2 σ hc hK1 hK2 hσ hσ_le
  refine ⟨L₀, C_B, hL₀, hCB, fun L hL P hB5 n hn3 hn6 O S_u c₁ c₂ A_norm hA_nn hdiff => ?_⟩
  rw [← higherSubstOp_sub]
  let d : LatticeSite → PathCoeffList n := fun o => c₁ o - c₂ o
  have hsupp : (higherSubstOp L n P O S_u d).support ⊆ S_u := by
    intro u hu
    by_contra hnot
    have h0 : higherSubstOp L n P O S_u d u = 0 := by
      simp [higherSubstOp, hnot]
    exact (Finsupp.mem_support_iff.mp hu) h0
  rw [pathCoeffNorm_eq_sum_of_subset σ (higherSubstOp L n P O S_u d) S_u hsupp]
  let shift : (Fin n → LatticeSite) → (Fin n → LatticeSite) :=
    fun u i => (O.1 + (u i).1, O.2 + (u i).2)
  have hshift_inj : Function.Injective shift := by
    intro u₁ u₂ heq
    ext i
    · have := congrArg (fun f => (f i).1) heq; dsimp only [shift] at this; omega
    · have := congrArg (fun f => (f i).2) heq; dsimp only [shift] at this; omega
  let S_z : Finset (Fin n → LatticeSite) := S_u.image shift
  have hsum_eq :
      (∑ u ∈ S_u, |higherSubstOp L n P O S_u d u| * pathWeight σ (pathParam u)) =
      ∑ z ∈ S_z,
        |∑ o ∈ blockAnchorSites L O, ∑ r ∈ (d o).support, d o r *
          ∏ i : Fin n, substKerDiff P o (r i) (z i)| *
          pathWeight σ (pathParam (fun i => ((z i).1 - O.1, (z i).2 - O.2))) := by
    refine Finset.sum_bij (fun u _ => shift u) ?_ ?_ ?_ ?_
    · intro u hu; exact Finset.mem_image_of_mem shift hu
    · intro u₁ _ u₂ _ h; exact hshift_inj h
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · intro u hu
      have hback : (fun i => ((shift u i).1 - O.1, (shift u i).2 - O.2)) = u := by
        ext i <;> dsimp only [shift] <;> omega
      rw [hback]
      simp [higherSubstOp, hu, shift]
  rw [hsum_eq]
  exact (hAppB L hL P hB5).1 n hn3 hn6 O (blockAnchorSites L O)
    (fun o => (d o).support) (fun o r => d o r) A_norm hA_nn
    (fun o ho => mem_blockAnchorSites ho)
    (fun o ho => hdiff o ho) S_z

/-- Concrete degree-2 compensated quadratic packet substitution operator `(B.2)–(B.4)`
restricted to finite relative output support `S_u`. -/
noncomputable def quadSubstOp (L : ℕ) (P : LatticeSite → LatticeSite → ℝ)
    (O : LatticeSite) (S_u : Finset (LatticeSite × LatticeSite))
    (c : LatticeSite → QuadCoeffList) : QuadCoeffList :=
  Finsupp.onFinset S_u
    (fun uu => if uu ∈ S_u then
      ∑ o ∈ blockAnchorSites L O, ∑ rs ∈ (c o).support, c o rs *
        ((1 / 8 : ℝ) * ∑ g : Fin 8,
            substKerDiff P o (squareSym g rs.1) (O.1 + uu.1.1, O.2 + uu.1.2) *
            substKerDiff P o (squareSym g rs.2) (O.1 + uu.2.1, O.2 + uu.2.2) -
          ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
            (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
              substKerDiff P o e (O.1 + uu.1.1, O.2 + uu.1.2) *
              substKerDiff P o e (O.1 + uu.2.1, O.2 + uu.2.2))
      else 0)
    (fun uu hu => by
      by_contra hnot
      exact hu (by simp [hnot]))

/-- Exact linearity of `quadSubstOp` on differences of compensated quadratic coefficient lists! -/
public lemma quadSubstOp_sub (L : ℕ) (P : LatticeSite → LatticeSite → ℝ)
    (O : LatticeSite) (S_u : Finset (LatticeSite × LatticeSite))
    (c₁ c₂ : LatticeSite → QuadCoeffList) :
    quadSubstOp L P O S_u (fun o => c₁ o - c₂ o) =
      quadSubstOp L P O S_u c₁ - quadSubstOp L P O S_u c₂ := by
  ext uu
  simp only [quadSubstOp, Finsupp.sub_apply, Finsupp.onFinset_apply]
  split_ifs with hu
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    let S := (c₁ o).support ∪ (c₂ o).support
    let ker : LatticeSite × LatticeSite → ℝ := fun rs =>
      (1 / 8 : ℝ) * ∑ g : Fin 8,
          substKerDiff P o (squareSym g rs.1) (O.1 + uu.1.1, O.2 + uu.1.2) *
          substKerDiff P o (squareSym g rs.2) (O.1 + uu.2.1, O.2 + uu.2.2) -
        ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
          (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
            substKerDiff P o e (O.1 + uu.1.1, O.2 + uu.1.2) *
            substKerDiff P o e (O.1 + uu.2.1, O.2 + uu.2.2)
    have hsub : (c₁ o - c₂ o).support ⊆ S := by
      simpa [sub_eq_add_neg, Finsupp.support_neg] using
        (Finsupp.support_add : (c₁ o + (-c₂ o)).support ⊆ (c₁ o).support ∪ (-c₂ o).support)
    have hs0 : (∑ rs ∈ (c₁ o - c₂ o).support, (c₁ o - c₂ o) rs * ker rs) =
        ∑ rs ∈ S, (c₁ o - c₂ o) rs * ker rs := by
      refine Finset.sum_subset hsub fun rs _ hrs => ?_
      have hc0 : (c₁ o - c₂ o) rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
      simp [hc0]
    have hs1 : (∑ rs ∈ (c₁ o).support, c₁ o rs * ker rs) = ∑ rs ∈ S, c₁ o rs * ker rs := by
      refine Finset.sum_subset Finset.subset_union_left fun rs _ hrs => ?_
      have hc0 : c₁ o rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
      simp [hc0]
    have hs2 : (∑ rs ∈ (c₂ o).support, c₂ o rs * ker rs) = ∑ rs ∈ S, c₂ o rs * ker rs := by
      refine Finset.sum_subset Finset.subset_union_right fun rs _ hrs => ?_
      have hc0 : c₂ o rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
      simp [hc0]
    change (∑ rs ∈ (c₁ o - c₂ o).support, (c₁ o - c₂ o) rs * ker rs) =
      (∑ rs ∈ (c₁ o).support, c₁ o rs * ker rs) - (∑ rs ∈ (c₂ o).support, c₂ o rs * ker rs)
    rw [hs0, hs1, hs2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun rs _ => ?_
    simp [Finsupp.sub_apply, sub_mul]
  · simp

/-- Exact degree-2 compensated quadratic contraction on **differences of actual coefficient lists**
directly from `SharpO4ClusterBlockInputs.sharpO4_appB_linear_substitution`! -/
public theorem quadSubstOp_diff_contraction
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 σ : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσ_le : σ ≤ c_star / 2) :
    ∃ (L₀ : ℕ) (C_B : ℝ), 16 ≤ L₀ ∧ 0 < C_B ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
      ∀ (O : LatticeSite) (S_u : Finset (LatticeSite × LatticeSite))
        (c₁ c₂ : LatticeSite → QuadCoeffList) (A2_norm : ℝ),
        0 ≤ A2_norm →
        (∀ o ∈ blockAnchorSites L O, quadCoeffNorm σ (c₁ o - c₂ o) ≤ A2_norm) →
        quadCoeffNorm σ (quadSubstOp L P O S_u c₁ - quadSubstOp L P O S_u c₂) ≤
          (C_B / (L : ℝ)) * A2_norm := by
  obtain ⟨L₀, C_B, hL₀, hCB, hAppB⟩ :=
    H_blk.sharpO4_appB_linear_substitution c_star K1 K2 σ hc hK1 hK2 hσ hσ_le
  refine ⟨L₀, C_B, hL₀, hCB, fun L hL P hB5 O S_u c₁ c₂ A2_norm hA_nn hdiff => ?_⟩
  rw [← quadSubstOp_sub]
  let d : LatticeSite → QuadCoeffList := fun o => c₁ o - c₂ o
  have hsupp : (quadSubstOp L P O S_u d).support ⊆ S_u := by
    intro uu hu
    by_contra hnot
    have h0 : quadSubstOp L P O S_u d uu = 0 := by simp [quadSubstOp, hnot]
    exact (Finsupp.mem_support_iff.mp hu) h0
  rw [quadCoeffNorm_eq_sum_of_subset σ (quadSubstOp L P O S_u d) S_u hsupp]
  let shift : (LatticeSite × LatticeSite) → (LatticeSite × LatticeSite) :=
    fun uu => ((O.1 + uu.1.1, O.2 + uu.1.2), (O.1 + uu.2.1, O.2 + uu.2.2))
  have hshift_inj : Function.Injective shift := by
    intro u₁ u₂ heq
    rcases u₁ with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rcases u₂ with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
    simp only [shift, Prod.mk.injEq] at heq
    rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  let S_z : Finset (LatticeSite × LatticeSite) := S_u.image shift
  have hsum_eq :
      (∑ uu ∈ S_u, |quadSubstOp L P O S_u d uu| * quadPacketWeight σ uu) =
      ∑ zz ∈ S_z,
        |∑ o ∈ blockAnchorSites L O, ∑ rs ∈ (d o).support, d o rs *
          ((1 / 8 : ℝ) * ∑ g : Fin 8,
              substKerDiff P o (squareSym g rs.1) zz.1 *
              substKerDiff P o (squareSym g rs.2) zz.2 -
            ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
              (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
                substKerDiff P o e zz.1 * substKerDiff P o e zz.2)| *
          (pathWeight σ (1 + ((|zz.1.1 - O.1| + |zz.1.2 - O.2| +
              |zz.2.1 - O.1| + |zz.2.2 - O.2| : ℤ) : ℝ)) +
           (|((zz.1.1 - O.1) * (zz.2.1 - O.1) +
              (zz.1.2 - O.2) * (zz.2.2 - O.2) : ℤ)| : ℝ) * pathWeight σ 3) := by
    refine Finset.sum_bij (fun uu _ => shift uu) ?_ ?_ ?_ ?_
    · intro uu hu; exact Finset.mem_image_of_mem shift hu
    · intro u₁ _ u₂ _ h; exact hshift_inj h
    · intro zz hzz
      rcases Finset.mem_image.mp hzz with ⟨uu, hu, rfl⟩
      exact ⟨uu, hu, rfl⟩
    · intro uu hu
      have h1 : (shift uu).1.1 - O.1 = uu.1.1 := by dsimp only [shift]; omega
      have h2 : (shift uu).1.2 - O.2 = uu.1.2 := by dsimp only [shift]; omega
      have h3 : (shift uu).2.1 - O.1 = uu.2.1 := by dsimp only [shift]; omega
      have h4 : (shift uu).2.2 - O.2 = uu.2.2 := by dsimp only [shift]; omega
      rw [h1, h2, h3, h4]
      simp [quadSubstOp, quadPacketWeight, hu, shift]
  rw [hsum_eq]
  exact (hAppB L hL P hB5).2 O (blockAnchorSites L O)
    (fun o => (d o).support) (fun o rs => d o rs) A2_norm hA_nn
    (fun o ho => mem_blockAnchorSites ho)
    (fun o ho => hdiff o ho) S_z

/-- Raw pre-compensation affine Hessian coefficient `∑_{(r,s)} c(r, s) (r · s)` read directly
from the raw quadratic coefficient list `QuadCoeffList` before subtracting `(r · s) S_o`
(`v1.tex:1204–1228`, `[SharpO4 App B (B.2)–(B.4)]`). Retaining the raw list coefficients
preserves this affine readout, which is strictly Lipschitz in `quadCoeffNorm σ`! -/
noncomputable def quadRawAffineCoeff (c : QuadCoeffList) : ℝ :=
  ∑ rs ∈ c.support, c rs * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)

public theorem quadRawAffineCoeff_lip (σ : ℝ) (c₁ c₂ : QuadCoeffList) :
    |quadRawAffineCoeff c₁ - quadRawAffineCoeff c₂| ≤
      (pathWeight σ 3)⁻¹ * quadCoeffNorm σ (c₁ - c₂) := by
  have hw3_pos : 0 < pathWeight σ 3 := pathWeight_pos (by norm_num)
  let S := c₁.support ∪ c₂.support
  have hsub : (c₁ - c₂).support ⊆ S := by
    simpa [sub_eq_add_neg, Finsupp.support_neg] using
      (Finsupp.support_add : (c₁ + (-c₂)).support ⊆ c₁.support ∪ (-c₂).support)
  have h1 : quadRawAffineCoeff c₁ =
      ∑ rs ∈ S, c₁ rs * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) := by
    unfold quadRawAffineCoeff
    refine Finset.sum_subset Finset.subset_union_left fun rs _ hrs => ?_
    have h0 : c₁ rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
    simp [h0]
  have h2 : quadRawAffineCoeff c₂ =
      ∑ rs ∈ S, c₂ rs * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) := by
    unfold quadRawAffineCoeff
    refine Finset.sum_subset Finset.subset_union_right fun rs _ hrs => ?_
    have h0 : c₂ rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
    simp [h0]
  rw [h1, h2, ← Finset.sum_sub_distrib, quadCoeffNorm_eq_sum_of_subset σ (c₁ - c₂) S hsub,
      Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun rs _ => ?_)
  rw [← sub_mul, abs_mul]
  have hdot_le : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| ≤
      (pathWeight σ 3)⁻¹ * quadPacketWeight σ rs := by
    rw [le_inv_mul_iff₀ hw3_pos]
    unfold quadPacketWeight
    have hp1 : 0 ≤ pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) := by
      refine (pathWeight_pos ?_).le
      have hnn : (0 : ℝ) ≤ ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ) := by
        exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg rs.1.1) (abs_nonneg rs.1.2))
          (abs_nonneg rs.2.1)) (abs_nonneg rs.2.2)
      linarith
    have hcast : |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)| =
        (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) := by simp
    rw [hcast]; linarith
  calc |c₁ rs - c₂ rs| * |((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)|
      ≤ |(c₁ - c₂) rs| * ((pathWeight σ 3)⁻¹ * quadPacketWeight σ rs) := by
        simpa [Finsupp.sub_apply] using mul_le_mul_of_nonneg_left hdot_le (abs_nonneg _)
    _ = (pathWeight σ 3)⁻¹ * (|(c₁ - c₂) rs| * quadPacketWeight σ rs) := by ring

/-- Abstract `K`-slot lower-triangular step on **actual coefficient-list additive groups**
`E : Fin K → Type*` equipped with seminorms `slotNorm i : E i → ℝ` (NOT scalar norms alone!),
with Lipschitz contraction on **differences** `x - y` inside the inductively chosen cap product
ball `∀ i, slotNorm i (x i) ≤ cap i` at the same history (`v1.tex:1204–1240`). -/
structure LowerTriangularSlotListStep (K : ℕ) (E : Fin K → Type*)
    [∀ i, AddCommGroup (E i)] where
  slotNorm : ∀ i : Fin K, E i → ℝ
  hnorm_nn : ∀ i x, 0 ≤ slotNorm i x
  hnorm_zero : ∀ i, slotNorm i 0 = 0
  hnorm_neg : ∀ i x, slotNorm i (-x) = slotNorm i x
  hnorm_add_le : ∀ i x y, slotNorm i (x + y) ≤ slotNorm i x + slotNorm i y
  F : ℕ → ((i : Fin K) → E i) → ((i : Fin K) → E i)
  cap : Fin K → ℝ
  hcap_nn : ∀ i, 0 ≤ cap i
  ρ_diag : ℝ
  hρ_nn : 0 ≤ ρ_diag
  hρ_lt1 : ρ_diag < 1
  M_tri : ℝ
  hM_tri : 0 ≤ M_tri
  C_hist : ℝ
  hC_hist : 0 ≤ C_hist
  r_hist : ℝ
  hr_nn : 0 ≤ r_hist
  hr_lt1 : r_hist < 1
  /-- The step map preserves the cap product ball at every history `h`. -/
  hCap_maps : ∀ h (x : (i : Fin K) → E i),
    (∀ i, slotNorm i (x i) ≤ cap i) → (∀ i, slotNorm i (F h x i) ≤ cap i)
  /-- Strict diagonal contraction + lower-triangular Lipschitz bound on **differences**
  of actual coefficient lists inside the cap product ball at the same history `h`. -/
  hLip_on_ball : ∀ h (x y : (i : Fin K) → E i),
    (∀ i, slotNorm i (x i) ≤ cap i) → (∀ i, slotNorm i (y i) ≤ cap i) →
    ∀ i : Fin K,
      slotNorm i (F h x i - F h y i) ≤
        ρ_diag * slotNorm i (x i - y i) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
            M_tri * slotNorm j (x j - y j)
  /-- Exponential `r_hist ^ h` history drift on the cap product ball (`fam.history_diff_bounds`). -/
  hHist_on_ball : ∀ h h' (x : (i : Fin K) → E i),
    h ≤ h' → (∀ i, slotNorm i (x i) ≤ cap i) →
    ∀ i : Fin K, slotNorm i (F h' x i - F h x i) ≤ C_hist * r_hist ^ h

/-- Successive inductive construction of slot caps `R_0, ..., R_{K-1}` (`v1.tex:1224`):
if slot `i` satisfies `‖F h x i‖ ≤ ρ_diag ‖x i‖ + B_i (∑_{j < i} ‖x j‖)` with a monotone
nonnegative growth function `B_i : ℝ → ℝ` and `0 ≤ ρ_diag < 1`, then there exist nonnegative
caps `cap : Fin K → ℝ` such that `F h` maps the cap product ball into itself at EVERY `h`! -/
public theorem exists_inductive_caps_of_triangular_growth
    {K : ℕ} {E : Fin K → Type*} (slotNorm : ∀ i : Fin K, E i → ℝ)
    (F : ℕ → ((i : Fin K) → E i) → ((i : Fin K) → E i))
    (ρ_diag : ℝ) (hρ_nn : 0 ≤ ρ_diag) (hρ_lt1 : ρ_diag < 1)
    (B_growth : Fin K → ℝ → ℝ)
    (hB_nn : ∀ i s, 0 ≤ s → 0 ≤ B_growth i s)
    (hB_mono : ∀ i s₁ s₂, 0 ≤ s₁ → s₁ ≤ s₂ → B_growth i s₁ ≤ B_growth i s₂)
    (hnorm_nn : ∀ i x, 0 ≤ slotNorm i x)
    (hstep : ∀ h x (i : Fin K),
      slotNorm i (F h x i) ≤
        ρ_diag * slotNorm i (x i) +
          B_growth i (∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val), slotNorm j (x j))) :
    ∃ cap : Fin K → ℝ, (∀ i, 0 ≤ cap i) ∧
      ∀ h x, (∀ i, slotNorm i (x i) ≤ cap i) → (∀ i, slotNorm i (F h x i) ≤ cap i) := by
  -- Build `cap : Fin m → ℝ` by induction on `m ≤ K`
  have h1m_pos : 0 < 1 - ρ_diag := by linarith
  have hbuild : ∀ (m : ℕ) (hm : m ≤ K), ∃ cap : Fin m → ℝ, (∀ i, 0 ≤ cap i) ∧
      ∀ (i : Fin m),
        B_growth ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < i.val), cap j) ≤
          (1 - ρ_diag) * cap i := by
    intro m hm
    induction m with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨cap_prev, hnn_prev, hcond_prev⟩ := ih (Nat.le_of_succ_le hm)
      let prevSum : ℝ := ∑ j : Fin m, cap_prev j
      have hprev_nn : 0 ≤ prevSum := Finset.sum_nonneg fun j _ => hnn_prev j
      let lastCap : ℝ := B_growth ⟨m, hm⟩ prevSum / (1 - ρ_diag)
      have hlast_nn : 0 ≤ lastCap := div_nonneg (hB_nn ⟨m, hm⟩ prevSum hprev_nn) h1m_pos.le
      let cap_new : Fin (m + 1) → ℝ := fun i =>
        if h : i.val < m then cap_prev ⟨i.val, h⟩ else lastCap
      refine ⟨cap_new, fun i => ?_, fun i => ?_⟩
      · dsimp only [cap_new]; split_ifs; exact hnn_prev _; exact hlast_nn
      · by_cases hi : i.val < m
        · have hcap_i : cap_new i = cap_prev ⟨i.val, hi⟩ := by simp [cap_new, hi]
          rw [hcap_i]
          have hsum_eq :
              (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val), cap_new j) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < (⟨i.val, hi⟩ : Fin m).val),
                cap_prev j := by
            refine Finset.sum_bij (fun j hj => ⟨j.val, lt_trans (Finset.mem_filter.mp hj).2 hi⟩)
              ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
            · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro j hj
              refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
            · intro j hj
              have hjm : j.val < m := lt_trans (Finset.mem_filter.mp hj).2 hi
              simp [cap_new, hjm]
          rw [hsum_eq]
          exact hcond_prev ⟨i.val, hi⟩
        · have him : i.val = m := by omega
          have hcap_i : cap_new i = lastCap := by simp [cap_new, hi]
          rw [hcap_i]
          have hsum_eq :
              (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val), cap_new j) =
              prevSum := by
            dsimp only [prevSum]
            refine Finset.sum_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
            · intro j _
              refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.isLt; omega⟩, rfl⟩
            · intro j hj
              have hjm : j.val < m := by have := (Finset.mem_filter.mp hj).2; omega
              simp [cap_new, hjm]
          rw [hsum_eq]
          have heq_fin : (⟨i.val, lt_of_lt_of_le i.isLt hm⟩ : Fin K) = ⟨m, hm⟩ := Fin.ext him
          rw [heq_fin]
          dsimp only [lastCap]
          have : (1 - ρ_diag) * (B_growth ⟨m, hm⟩ prevSum / (1 - ρ_diag)) =
              B_growth ⟨m, hm⟩ prevSum := by field_simp [h1m_pos.ne']
          linarith
  obtain ⟨cap, hcap_nn, hcap_cond⟩ := hbuild K le_rfl
  refine ⟨cap, hcap_nn, fun h x hx i => ?_⟩
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val), slotNorm j (x j) :=
    Finset.sum_nonneg fun j _ => hnorm_nn j (x j)
  have hsum_le : (∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val), slotNorm j (x j)) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val), cap j :=
    Finset.sum_le_sum fun j _ => hx j
  have hB_le := hB_mono i _ _ hsum_nn hsum_le
  have h1 := hstep h x i
  have h2 : ρ_diag * slotNorm i (x i) ≤ ρ_diag * cap i := mul_le_mul_of_nonneg_left (hx i) hρ_nn
  have h3 := hcap_cond i
  linarith

/-- Weighted product-space norm `∑_i w^i ‖x i‖_i` on the `K`-slot coefficient-list space. -/
def LowerTriangularSlotListStep.triNorm {K : ℕ} {E : Fin K → Type*} [∀ i, AddCommGroup (E i)]
    (D : LowerTriangularSlotListStep K E) (w : ℝ) (x : (i : Fin K) → E i) : ℝ :=
  ∑ i : Fin K, w ^ i.val * D.slotNorm i (x i)

/-- Canonical rescaling weight `w ∈ (0, 1]` making `D.F h` a strict contraction on **differences**
inside the cap product ball. -/
noncomputable def LowerTriangularSlotListStep.weight {K : ℕ} {E : Fin K → Type*}
    [∀ i, AddCommGroup (E i)] (D : LowerTriangularSlotListStep K E) : ℝ :=
  min 1 ((1 - D.ρ_diag) / (2 * (D.M_tri + 1) * ((K : ℝ) + 1)))

public lemma LowerTriangularSlotListStep.weight_bounds {K : ℕ} {E : Fin K → Type*}
    [∀ i, AddCommGroup (E i)] (D : LowerTriangularSlotListStep K E) :
    0 < D.weight ∧ D.weight ≤ 1 ∧ D.M_tri * (K : ℝ) * D.weight ≤ (1 - D.ρ_diag) / 2 := by
  have h1m : 0 < 1 - D.ρ_diag := by linarith [D.hρ_lt1]
  have hden : 0 < 2 * (D.M_tri + 1) * ((K : ℝ) + 1) := by have := D.hM_tri; positivity
  refine ⟨lt_min zero_lt_one (div_pos h1m hden), min_le_left _ _, ?_⟩
  have hw_le : D.weight ≤ (1 - D.ρ_diag) / (2 * (D.M_tri + 1) * ((K : ℝ) + 1)) := min_le_right _ _
  have hMK_nn : 0 ≤ D.M_tri * (K : ℝ) := mul_nonneg D.hM_tri (Nat.cast_nonneg K)
  have hMK_lt : D.M_tri * (K : ℝ) ≤ (D.M_tri + 1) * ((K : ℝ) + 1) := by
    have := D.hM_tri; have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K; nlinarith
  calc D.M_tri * (K : ℝ) * D.weight
      ≤ D.M_tri * (K : ℝ) * ((1 - D.ρ_diag) / (2 * (D.M_tri + 1) * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hw_le hMK_nn
    _ ≤ ((D.M_tri + 1) * ((K : ℝ) + 1)) *
          ((1 - D.ρ_diag) / (2 * (D.M_tri + 1) * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hMK_lt (div_nonneg h1m.le hden.le)
    _ = (1 - D.ρ_diag) / 2 := by
        have h1 : (D.M_tri + 1) ≠ 0 := by linarith [D.hM_tri]
        have h2 : ((K : ℝ) + 1) ≠ 0 := by positivity
        field_simp [h1, h2]

/-- Canonical coefficient-list orbit starting at `0`. -/
def LowerTriangularSlotListStep.orbit {K : ℕ} {E : Fin K → Type*} [∀ i, AddCommGroup (E i)]
    (D : LowerTriangularSlotListStep K E) : ℕ → ((i : Fin K) → E i)
  | 0 => 0
  | h + 1 => D.F h (D.orbit h)

/-- Strict contraction on **differences of actual coefficient lists** inside the cap product ball
at the same history `h`, with rate `(1 + D.ρ_diag) / 2 < 1`! -/
public theorem slotList_weighted_contraction_on_ball {K : ℕ} {E : Fin K → Type*}
    [∀ i, AddCommGroup (E i)] (D : LowerTriangularSlotListStep K E)
    (h : ℕ) (x y : (i : Fin K) → E i)
    (hx : ∀ i, D.slotNorm i (x i) ≤ D.cap i) (hy : ∀ i, D.slotNorm i (y i) ≤ D.cap i) :
    D.triNorm D.weight (D.F h x - D.F h y) ≤
      ((1 + D.ρ_diag) / 2) * D.triNorm D.weight (x - y) := by
  obtain ⟨hw_pos, hw_le1, hMKw⟩ := D.weight_bounds
  unfold LowerTriangularSlotListStep.triNorm
  have hstep1 :
      (∑ i : Fin K, D.weight ^ i.val * D.slotNorm i ((D.F h x - D.F h y) i)) ≤
      ∑ i : Fin K, (D.ρ_diag * (D.weight ^ i.val * D.slotNorm i ((x - y) i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
          D.M_tri * D.weight ^ i.val * D.slotNorm j ((x - y) j)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hli := D.hLip_on_ball h x y hx hy i
    have hmul := mul_le_mul_of_nonneg_left hli (pow_nonneg hw_pos.le i.val)
    calc D.weight ^ i.val * D.slotNorm i (D.F h x i - D.F h y i)
        ≤ D.weight ^ i.val * (D.ρ_diag * D.slotNorm i (x i - y i) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
              D.M_tri * D.slotNorm j (x j - y j)) := hmul
      _ = D.ρ_diag * (D.weight ^ i.val * D.slotNorm i (x i - y i)) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
              D.M_tri * D.weight ^ i.val * D.slotNorm j (x j - y j) := by
            rw [mul_add, Finset.mul_sum]; congr 1; ring
            refine Finset.sum_congr rfl fun j _ => by ring
  have hswap :
      (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
        D.M_tri * D.weight ^ i.val * D.slotNorm j ((x - y) j)) ≤
      (D.M_tri * (K : ℝ) * D.weight) *
        ∑ j : Fin K, D.weight ^ j.val * D.slotNorm j ((x - y) j) := by
    calc (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
            D.M_tri * D.weight ^ i.val * D.slotNorm j ((x - y) j))
        ≤ ∑ _i : Fin K, ∑ j : Fin K,
            (D.M_tri * D.weight) * (D.weight ^ j.val * D.slotNorm j ((x - y) j)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc (∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
                  D.M_tri * D.weight ^ i.val * D.slotNorm j ((x - y) j))
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < i.val),
                  (D.M_tri * D.weight) * (D.weight ^ j.val * D.slotNorm j ((x - y) j)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hlt : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hj).2
                have hpow : D.weight ^ i.val ≤ D.weight ^ (j.val + 1) :=
                  pow_le_pow_of_le_one hw_pos.le hw_le1 hlt
                rw [pow_succ'] at hpow
                have hnn : 0 ≤ D.M_tri * D.slotNorm j ((x - y) j) :=
                  mul_nonneg D.hM_tri (D.hnorm_nn j _)
                have h1 := mul_le_mul_of_nonneg_left hpow hnn
                linarith
            _ ≤ ∑ j : Fin K,
                  (D.M_tri * D.weight) * (D.weight ^ j.val * D.slotNorm j ((x - y) j)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
                intro j _ _
                exact mul_nonneg (mul_nonneg D.hM_tri hw_pos.le)
                  (mul_nonneg (pow_nonneg hw_pos.le j.val) (D.hnorm_nn j _))
      _ = (D.M_tri * (K : ℝ) * D.weight) *
            ∑ j : Fin K, D.weight ^ j.val * D.slotNorm j ((x - y) j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep1
  have hnorm_nn : 0 ≤ ∑ j : Fin K, D.weight ^ j.val * D.slotNorm j ((x - y) j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hw_pos.le j.val) (D.hnorm_nn j _)
  have hcomb := mul_le_mul_of_nonneg_right hMKw hnorm_nn
  linarith

/-- The actual `K`-slot coefficient-list orbit remains inside the cap product ball for ALL `h`,
and is **exponentially Cauchy in every slot's coefficient-list norm** (`‖A_{h'} i - A_h i‖_i ≤ C ρ^h`),
yielding exponential convergence of EVERY Lipschitz linear readout functional (`α_h`, `κ_h`)! -/
public theorem slotList_orbit_in_caps_and_exp_cauchy {K : ℕ} {E : Fin K → Type*}
    [∀ i, AddCommGroup (E i)] (D : LowerTriangularSlotListStep K E) :
    (∀ h i, D.slotNorm i (D.orbit h i) ≤ D.cap i) ∧
    ∃ (C_cauchy ρ_conv : ℝ), 0 ≤ C_cauchy ∧ 0 ≤ ρ_conv ∧ ρ_conv < 1 ∧
      ∀ h h', h ≤ h' → ∀ i : Fin K,
        D.slotNorm i (D.orbit h' i - D.orbit h i) ≤ C_cauchy * ρ_conv ^ h := by
  have horb_cap : ∀ h i, D.slotNorm i (D.orbit h i) ≤ D.cap i := by
    intro h
    induction h with
    | zero =>
      intro i; change D.slotNorm i 0 ≤ D.cap i; rw [D.hnorm_zero]; exact D.hcap_nn i
    | succ h ih =>
      exact D.hCap_maps h (D.orbit h) ih
  obtain ⟨hw_pos, hw_le1, _⟩ := D.weight_bounds
  let ρ : ℝ := (1 + D.ρ_diag) / 2
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; linarith [D.hρ_nn]
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith [D.hρ_lt1]
  have htri_add : ∀ a b : (i : Fin K) → E i,
      D.triNorm D.weight (a + b) ≤ D.triNorm D.weight a + D.triNorm D.weight b := by
    intro a b; unfold LowerTriangularSlotListStep.triNorm; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := D.hnorm_add_le i (a i) (b i)
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hw_pos.le i.val)
    simpa [mul_add] using h2
  let q₀ : ℝ := max ρ D.r_hist
  have hq₀_lt1 : q₀ < 1 := max_lt hρ_lt1 D.hr_lt1
  let ρ_conv : ℝ := (1 + q₀) / 2
  have hρc_nn : 0 ≤ ρ_conv := by
    have : 0 ≤ q₀ := le_trans hρ_nn (le_max_left _ _)
    dsimp only [ρ_conv]; linarith
  have hρc_lt1 : ρ_conv < 1 := by dsimp only [ρ_conv]; linarith
  have hρ_lt_ρc : ρ < ρ_conv := by
    have : ρ ≤ q₀ := le_max_left _ _; dsimp only [ρ_conv]; linarith
  have hr_le_ρc : D.r_hist ≤ ρ_conv := by
    have : D.r_hist ≤ q₀ := le_max_right _ _; dsimp only [ρ_conv]; linarith
  let D_hist : ℝ := (K : ℝ) * D.C_hist
  have hDhist_nn : 0 ≤ D_hist := mul_nonneg (Nat.cast_nonneg K) D.hC_hist
  let A_step : ℝ := max (D.triNorm D.weight (D.orbit 1 - D.orbit 0)) (D_hist / (ρ_conv - ρ))
  have hA_nn : 0 ≤ A_step := le_trans (div_nonneg hDhist_nn (by linarith)) (le_max_right _ _)
  have hstep_dec : ∀ h : ℕ, D.triNorm D.weight (D.orbit (h + 1) - D.orbit h) ≤ A_step * ρ_conv ^ h := by
    intro h
    induction h with
    | zero => rw [pow_zero, mul_one]; exact le_max_left _ _
    | succ h ih =>
      change D.triNorm D.weight (D.F (h + 1) (D.orbit (h + 1)) - D.F h (D.orbit h)) ≤
        A_step * ρ_conv ^ (h + 1)
      have hsplit : D.F (h + 1) (D.orbit (h + 1)) - D.F h (D.orbit h) =
          (D.F (h + 1) (D.orbit (h + 1)) - D.F (h + 1) (D.orbit h)) +
          (D.F (h + 1) (D.orbit h) - D.F h (D.orbit h)) := by abel
      rw [hsplit]
      have h1 := htri_add (D.F (h + 1) (D.orbit (h + 1)) - D.F (h + 1) (D.orbit h))
        (D.F (h + 1) (D.orbit h) - D.F h (D.orbit h))
      have h2 : D.triNorm D.weight (D.F (h + 1) (D.orbit (h + 1)) - D.F (h + 1) (D.orbit h)) ≤
          ρ * D.triNorm D.weight (D.orbit (h + 1) - D.orbit h) :=
        slotList_weighted_contraction_on_ball D (h + 1) (D.orbit (h + 1)) (D.orbit h)
          (horb_cap (h + 1)) (horb_cap h)
      have h3 : D.triNorm D.weight (D.F (h + 1) (D.orbit h) - D.F h (D.orbit h)) ≤
          D_hist * D.r_hist ^ h := by
        unfold LowerTriangularSlotListStep.triNorm
        calc (∑ i : Fin K, D.weight ^ i.val * D.slotNorm i (D.F (h + 1) (D.orbit h) i - D.F h (D.orbit h) i))
            ≤ ∑ _i : Fin K, D.C_hist * D.r_hist ^ h := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hp1 : D.weight ^ i.val ≤ 1 := pow_le_one₀ hw_pos.le hw_le1
              have hhi := D.hHist_on_ball h (h + 1) (D.orbit h) (Nat.le_succ h) (horb_cap h) i
              calc D.weight ^ i.val * D.slotNorm i (D.F (h + 1) (D.orbit h) i - D.F h (D.orbit h) i)
                  ≤ 1 * (D.C_hist * D.r_hist ^ h) :=
                    mul_le_mul hp1 hhi (D.hnorm_nn i _) zero_le_one
                _ = D.C_hist * D.r_hist ^ h := one_mul _
          _ = D_hist * D.r_hist ^ h := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [D_hist]; ring
      have hr_pow_le : D.r_hist ^ h ≤ ρ_conv ^ h := pow_le_pow_left₀ D.hr_nn hr_le_ρc h
      have h3' : D.triNorm D.weight (D.F (h + 1) (D.orbit h) - D.F h (D.orbit h)) ≤
          D_hist * ρ_conv ^ h := h3.trans (mul_le_mul_of_nonneg_left hr_pow_le hDhist_nn)
      have hD_le : D_hist ≤ A_step * (ρ_conv - ρ) :=
        (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
      have h2' : ρ * D.triNorm D.weight (D.orbit (h + 1) - D.orbit h) ≤ ρ * (A_step * ρ_conv ^ h) :=
        mul_le_mul_of_nonneg_left ih hρ_nn
      have hcomb : ρ * (A_step * ρ_conv ^ h) + D_hist * ρ_conv ^ h ≤ A_step * ρ_conv ^ (h + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg hρc_nn h]
      linarith
  -- Geometric telescoping in `triNorm`
  have htelesc : ∀ h d : ℕ,
      D.triNorm D.weight (D.orbit (h + d) - D.orbit h) ≤ (A_step / (1 - ρ_conv)) * ρ_conv ^ h := by
    intro h d
    have hsum_le : D.triNorm D.weight (D.orbit (h + d) - D.orbit h) ≤
        ∑ m ∈ Finset.range d, A_step * ρ_conv ^ (h + m) := by
      induction d with
      | zero =>
        simp only [Nat.add_zero, sub_self, Finset.range_zero, Finset.sum_empty]
        unfold LowerTriangularSlotListStep.triNorm
        simp [D.hnorm_zero]
      | succ d ih =>
        rw [Finset.sum_range_succ]
        have hsp : D.orbit (h + (d + 1)) - D.orbit h =
            (D.orbit (h + d) - D.orbit h) + (D.orbit (h + d + 1) - D.orbit (h + d)) := by
          rw [add_comm (D.orbit (h + d) - D.orbit h), sub_add_sub_cancel]; rfl
        rw [hsp]
        have h1 := htri_add (D.orbit (h + d) - D.orbit h) (D.orbit (h + d + 1) - D.orbit (h + d))
        have h2 := hstep_dec (h + d)
        linarith
    have hgeom : (∑ m ∈ Finset.range d, A_step * ρ_conv ^ (h + m)) ≤
        (A_step / (1 - ρ_conv)) * ρ_conv ^ h := by
      have hrew : (∑ m ∈ Finset.range d, A_step * ρ_conv ^ (h + m)) =
          A_step * ρ_conv ^ h * ∑ m ∈ Finset.range d, ρ_conv ^ m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [pow_add]; ring
      rw [hrew]
      have hg : ∑ m ∈ Finset.range d, ρ_conv ^ m ≤ (1 - ρ_conv)⁻¹ := by
        rw [geom_sum_eq (ne_of_lt hρc_lt1)]
        have h1m : 0 < 1 - ρ_conv := by linarith
        have hpow_nn : 0 ≤ ρ_conv ^ d := pow_nonneg hρc_nn d
        rw [div_eq_mul_inv, show (ρ_conv ^ d - 1) * (ρ_conv - 1)⁻¹ = (1 - ρ_conv ^ d) * (1 - ρ_conv)⁻¹ by
          have hne : 1 - ρ_conv ≠ 0 := h1m.ne'
          have hne' : ρ_conv - 1 ≠ 0 := by linarith
          field_simp [hne, hne']; ring]
        nlinarith [inv_pos.mpr h1m]
      have hmul := mul_le_mul_of_nonneg_left hg (mul_nonneg hA_nn (pow_nonneg hρc_nn h))
      calc A_step * ρ_conv ^ h * ∑ m ∈ Finset.range d, ρ_conv ^ m
          ≤ A_step * ρ_conv ^ h * (1 - ρ_conv)⁻¹ := hmul
        _ = (A_step / (1 - ρ_conv)) * ρ_conv ^ h := by ring
    exact hsum_le.trans hgeom
  -- Extract per-slot bound via `D.weight ^ K ≤ D.weight ^ i.val`
  have hwk_pos : 0 < D.weight ^ K := pow_pos hw_pos K
  let C_cauchy : ℝ := (D.weight ^ K)⁻¹ * (A_step / (1 - ρ_conv))
  refine ⟨horb_cap, C_cauchy, ρ_conv,
    mul_nonneg (inv_nonneg.mpr hwk_pos.le) (div_nonneg hA_nn (by linarith)), hρc_nn, hρc_lt1, ?_⟩
  intro h h' hh' i
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh'
  have hi_le : D.weight ^ K * D.slotNorm i (D.orbit (h + d) i - D.orbit h i) ≤
      D.triNorm D.weight (D.orbit (h + d) - D.orbit h) := by
    have hp : D.weight ^ K ≤ D.weight ^ i.val := pow_le_pow_of_le_one hw_pos.le hw_le1 i.isLt.le
    calc D.weight ^ K * D.slotNorm i (D.orbit (h + d) i - D.orbit h i)
        ≤ D.weight ^ i.val * D.slotNorm i (D.orbit (h + d) i - D.orbit h i) :=
          mul_le_mul_of_nonneg_right hp (D.hnorm_nn i _)
      _ ≤ D.triNorm D.weight (D.orbit (h + d) - D.orbit h) := by
          unfold LowerTriangularSlotListStep.triNorm
          exact Finset.single_le_sum
            (f := fun j : Fin K => D.weight ^ j.val * D.slotNorm j ((D.orbit (h + d) - D.orbit h) j))
            (fun j _ => mul_nonneg (pow_nonneg hw_pos.le j.val) (D.hnorm_nn j _)) (Finset.mem_univ i)
  have hle : D.weight ^ K * D.slotNorm i (D.orbit (h + d) i - D.orbit h i) ≤
      (A_step / (1 - ρ_conv)) * ρ_conv ^ h := hi_le.trans (htelesc h d)
  rw [show C_cauchy * ρ_conv ^ h = (D.weight ^ K)⁻¹ * ((A_step / (1 - ρ_conv)) * ρ_conv ^ h) by
    dsimp only [C_cauchy]; ring]
  exact (le_inv_mul_iff₀ hwk_pos).mpr hle

/-- Exponential convergence of any Lipschitz real readout functional (e.g. `α_h` from slot 1
and `κ_h` from slot 6) along the actual `K`-slot coefficient-list orbit! -/
public theorem slotList_readout_exp_conv {K : ℕ} {E : Fin K → Type*} [∀ i, AddCommGroup (E i)]
    (D : LowerTriangularSlotListStep K E)
    (i₀ : Fin K) (L_out : E i₀ → ℝ) (M_out : ℝ) (hM_nn : 0 ≤ M_out)
    (hL_lip : ∀ u v : E i₀, |L_out u - L_out v| ≤ M_out * D.slotNorm i₀ (u - v)) :
    ∃ (val_lim C_conv ρ_conv : ℝ), 0 ≤ C_conv ∧ 0 ≤ ρ_conv ∧ ρ_conv < 1 ∧
      ∀ h : ℕ, |L_out (D.orbit h i₀) - val_lim| ≤ C_conv * ρ_conv ^ h := by
  obtain ⟨_, C_c, ρ_conv, hCc_nn, hρ_nn, hρ_lt1, hcauchy⟩ :=
    slotList_orbit_in_caps_and_exp_cauchy D
  let a : ℕ → ℝ := fun h => L_out (D.orbit h i₀)
  have ha_cauchy : ∀ h h', h ≤ h' → |a h' - a h| ≤ (M_out * C_c) * ρ_conv ^ h := by
    intro h h' hh'
    calc |a h' - a h| ≤ M_out * D.slotNorm i₀ (D.orbit h' i₀ - D.orbit h i₀) :=
          hL_lip (D.orbit h' i₀) (D.orbit h i₀)
      _ ≤ M_out * (C_c * ρ_conv ^ h) := mul_le_mul_of_nonneg_left (hcauchy h h' hh' i₀) hM_nn
      _ = (M_out * C_c) * ρ_conv ^ h := by ring
  have hCS : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hMC_nn : 0 ≤ M_out * C_c := mul_nonneg hM_nn hCc_nn
    have hpow_lim : Filter.Tendsto (fun n : ℕ => (M_out * C_c) * ρ_conv ^ n)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul (M_out * C_c)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_lim) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hsmall : (M_out * C_c) * ρ_conv ^ N < ε := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hMC_nn (pow_nonneg hρ_nn N))] at h1
      exact h1
    rcases le_total m n with hmn | hnm
    · have h1 := ha_cauchy m n hmn
      have h2 : ρ_conv ^ m ≤ ρ_conv ^ N := pow_le_pow_of_le_one hρ_nn hρ_lt1.le hm
      rw [abs_sub_comm]
      calc |a n - a m| ≤ (M_out * C_c) * ρ_conv ^ m := h1
        _ ≤ (M_out * C_c) * ρ_conv ^ N := mul_le_mul_of_nonneg_left h2 hMC_nn
        _ < ε := hsmall
    · have h1 := ha_cauchy n m hnm
      have h2 : ρ_conv ^ n ≤ ρ_conv ^ N := pow_le_pow_of_le_one hρ_nn hρ_lt1.le hn
      calc |a m - a n| ≤ (M_out * C_c) * ρ_conv ^ n := h1
        _ ≤ (M_out * C_c) * ρ_conv ^ N := mul_le_mul_of_nonneg_left h2 hMC_nn
        _ < ε := hsmall
  obtain ⟨val_lim, hlim⟩ := cauchySeq_tendsto_of_complete hCS
  refine ⟨val_lim, M_out * C_c, ρ_conv, mul_nonneg hM_nn hCc_nn, hρ_nn, hρ_lt1, fun h => ?_⟩
  have hcont : Filter.Tendsto (fun k : ℕ => |a k - a h|) Filter.atTop (nhds |val_lim - a h|) :=
    ((hlim.sub_const (a h)).abs)
  have hev : ∀ᶠ k in Filter.atTop, |a k - a h| ≤ (M_out * C_c) * ρ_conv ^ h :=
    Filter.eventually_atTop.mpr ⟨h, fun k hk => ha_cauchy h k hk⟩
  have hle : |val_lim - a h| ≤ (M_out * C_c) * ρ_conv ^ h := le_of_tendsto hcont hev
  rwa [abs_sub_comm] at hle

/-- Exponential convergence of a pre-compensation readout `L_pre : ℕ → ((i : Fin K) → E i) → ℝ`
evaluated on the FULL pre-step `K`-slot input and history `h` (`v1.tex:1211–1228`):
if `L_pre h` is Lipschitz on the cap ball and has `r_hist ^ h` history drift on the cap ball,
then `h ↦ L_pre h (D.orbit h)` converges exponentially in `h`! This covers extracting `α_h`
and `κ_h` before compensation (and feeding `α_h` into the order-4 update). -/
public theorem slotList_precomp_readout_exp_conv {K : ℕ} {E : Fin K → Type*}
    [∀ i, AddCommGroup (E i)] (D : LowerTriangularSlotListStep K E)
    (L_pre : ℕ → ((i : Fin K) → E i) → ℝ)
    (M_pre C_pre : ℝ) (hM_nn : 0 ≤ M_pre) (hC_nn : 0 ≤ C_pre)
    (hL_lip : ∀ h x y, (∀ i, D.slotNorm i (x i) ≤ D.cap i) →
      (∀ i, D.slotNorm i (y i) ≤ D.cap i) →
      |L_pre h x - L_pre h y| ≤ M_pre * ∑ i : Fin K, D.slotNorm i (x i - y i))
    (hL_hist : ∀ h h' x, h ≤ h' → (∀ i, D.slotNorm i (x i) ≤ D.cap i) →
      |L_pre h' x - L_pre h x| ≤ C_pre * D.r_hist ^ h) :
    ∃ (val_lim C_conv ρ_conv : ℝ), 0 ≤ C_conv ∧ 0 ≤ ρ_conv ∧ ρ_conv < 1 ∧
      ∀ h : ℕ, |L_pre h (D.orbit h) - val_lim| ≤ C_conv * ρ_conv ^ h := by
  obtain ⟨horb_cap, C_c, ρ_c, hCc_nn, hρc_nn, hρc_lt1, hcauchy⟩ :=
    slotList_orbit_in_caps_and_exp_cauchy D
  let ρ : ℝ := max ρ_c D.r_hist
  have hρ_nn : 0 ≤ ρ := le_trans hρc_nn (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt hρc_lt1 D.hr_lt1
  let C_tot : ℝ := M_pre * (K : ℝ) * C_c + C_pre
  have hCtot_nn : 0 ≤ C_tot := by
    dsimp only [C_tot]; positivity
  let a : ℕ → ℝ := fun h => L_pre h (D.orbit h)
  have ha_cauchy : ∀ h h', h ≤ h' → |a h' - a h| ≤ C_tot * ρ ^ h := by
    intro h h' hh'
    have htri := abs_sub_le (L_pre h' (D.orbit h')) (L_pre h' (D.orbit h)) (L_pre h (D.orbit h))
    have h1 : |L_pre h' (D.orbit h') - L_pre h' (D.orbit h)| ≤ M_pre * (K : ℝ) * C_c * ρ_c ^ h := by
      have hlip := hL_lip h' (D.orbit h') (D.orbit h) (horb_cap h') (horb_cap h)
      have hsum : (∑ i : Fin K, D.slotNorm i (D.orbit h' i - D.orbit h i)) ≤
          (K : ℝ) * (C_c * ρ_c ^ h) := by
        calc (∑ i : Fin K, D.slotNorm i (D.orbit h' i - D.orbit h i))
            ≤ ∑ _i : Fin K, C_c * ρ_c ^ h := Finset.sum_le_sum fun i _ => hcauchy h h' hh' i
          _ = (K : ℝ) * (C_c * ρ_c ^ h) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc |L_pre h' (D.orbit h') - L_pre h' (D.orbit h)|
          ≤ M_pre * ∑ i : Fin K, D.slotNorm i (D.orbit h' i - D.orbit h i) := hlip
        _ ≤ M_pre * ((K : ℝ) * (C_c * ρ_c ^ h)) := mul_le_mul_of_nonneg_left hsum hM_nn
        _ = M_pre * (K : ℝ) * C_c * ρ_c ^ h := by ring
    have h2 : |L_pre h' (D.orbit h) - L_pre h (D.orbit h)| ≤ C_pre * D.r_hist ^ h :=
      hL_hist h h' (D.orbit h) hh' (horb_cap h)
    have hp1 : ρ_c ^ h ≤ ρ ^ h := pow_le_pow_left₀ hρc_nn (le_max_left _ _) h
    have hp2 : D.r_hist ^ h ≤ ρ ^ h := pow_le_pow_left₀ D.hr_nn (le_max_right _ _) h
    have h1' : |L_pre h' (D.orbit h') - L_pre h' (D.orbit h)| ≤ M_pre * (K : ℝ) * C_c * ρ ^ h :=
      h1.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
    have h2' : |L_pre h' (D.orbit h) - L_pre h (D.orbit h)| ≤ C_pre * ρ ^ h :=
      h2.trans (mul_le_mul_of_nonneg_left hp2 hC_nn)
    dsimp only [a, C_tot]; linarith
  have hCS : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpow_lim : Filter.Tendsto (fun n : ℕ => C_tot * ρ ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul C_tot
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_lim) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hsmall : C_tot * ρ ^ N < ε := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCtot_nn (pow_nonneg hρ_nn N))] at h1
      exact h1
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact (ha_cauchy m n hmn).trans_lt ((mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ_nn hρ_lt1.le hm) hCtot_nn).trans_lt hsmall)
    · exact (ha_cauchy n m hnm).trans_lt ((mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ_nn hρ_lt1.le hn) hCtot_nn).trans_lt hsmall)
  obtain ⟨val_lim, hlim⟩ := cauchySeq_tendsto_of_complete hCS
  refine ⟨val_lim, C_tot, ρ, hCtot_nn, hρ_nn, hρ_lt1, fun h => ?_⟩
  have hcont : Filter.Tendsto (fun k : ℕ => |a k - a h|) Filter.atTop (nhds |val_lim - a h|) :=
    (hlim.sub_const (a h)).abs
  have hev : ∀ᶠ k in Filter.atTop, |a k - a h| ≤ C_tot * ρ ^ h :=
    Filter.eventually_atTop.mpr ⟨h, fun k hk => ha_cauchy h k hk⟩
  have hle : |val_lim - a h| ≤ C_tot * ρ ^ h := le_of_tendsto hcont hev
  rwa [abs_sub_comm] at hle

/-- The exact 7 concrete coefficient-list spaces of `v1.tex:1204–1228`:
order 2 `(deg 4, deg 2 comp)`, order 3 `(deg 5, deg 3)`, order 4 `(deg 6, deg 4, deg 2 comp)`. -/
def Canonical7SlotType : Fin 7 → Type
  | ⟨0, _⟩ => PathCoeffList 4
  | ⟨1, _⟩ => QuadCoeffList
  | ⟨2, _⟩ => PathCoeffList 5
  | ⟨3, _⟩ => PathCoeffList 3
  | ⟨4, _⟩ => PathCoeffList 6
  | ⟨5, _⟩ => PathCoeffList 4
  | ⟨6, _⟩ => QuadCoeffList

noncomputable instance canonical7Slot_addCommGroup : ∀ i : Fin 7, AddCommGroup (Canonical7SlotType i)
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (PathCoeffList 4))
  | ⟨1, _⟩ => inferInstanceAs (AddCommGroup QuadCoeffList)
  | ⟨2, _⟩ => inferInstanceAs (AddCommGroup (PathCoeffList 5))
  | ⟨3, _⟩ => inferInstanceAs (AddCommGroup (PathCoeffList 3))
  | ⟨4, _⟩ => inferInstanceAs (AddCommGroup (PathCoeffList 6))
  | ⟨5, _⟩ => inferInstanceAs (AddCommGroup (PathCoeffList 4))
  | ⟨6, _⟩ => inferInstanceAs (AddCommGroup QuadCoeffList)

/-- Exact per-slot weighted coefficient-list norm on `Canonical7SlotType` (`pathCoeffNorm σ` on
higher-degree slots, `quadCoeffNorm σ` on compensated quadratic slots `1` and `6`). -/
noncomputable def canonical7SlotNorm (σ : ℝ) : ∀ i : Fin 7, Canonical7SlotType i → ℝ
  | ⟨0, _⟩, c => pathCoeffNorm σ c
  | ⟨1, _⟩, c => quadCoeffNorm σ c
  | ⟨2, _⟩, c => pathCoeffNorm σ c
  | ⟨3, _⟩, c => pathCoeffNorm σ c
  | ⟨4, _⟩, c => pathCoeffNorm σ c
  | ⟨5, _⟩, c => pathCoeffNorm σ c
  | ⟨6, _⟩, c => quadCoeffNorm σ c

/-- Simultaneous exponential convergence of BOTH `α_h` (read out from compensated quadratic slot `1`)
and `κ_h` (read out from compensated quadratic slot `6`) on the concrete 7-slot coefficient-list
space `Canonical7SlotType`, with common rate `ρ_conv < 1` and uniform cap bound! -/
public theorem canonical7Slot_alpha_kappa_exp_conv
    (D : LowerTriangularSlotListStep 7 Canonical7SlotType)
    (L_alpha : Canonical7SlotType ⟨1, by decide⟩ → ℝ)
    (L_kappa : Canonical7SlotType ⟨6, by decide⟩ → ℝ)
    (M_read : ℝ) (hM_nn : 0 ≤ M_read)
    (hα_lip : ∀ u v, |L_alpha u - L_alpha v| ≤ M_read * D.slotNorm ⟨1, by decide⟩ (u - v))
    (hκ_lip : ∀ u v, |L_kappa u - L_kappa v| ≤ M_read * D.slotNorm ⟨6, by decide⟩ (u - v)) :
    ∃ (α_lim κ_lim C_conv ρ_conv : ℝ),
      0 ≤ C_conv ∧ 0 ≤ ρ_conv ∧ ρ_conv < 1 ∧
      (∀ h : ℕ, |L_alpha (D.orbit h ⟨1, by decide⟩) - α_lim| ≤ C_conv * ρ_conv ^ h) ∧
      (∀ h : ℕ, |L_kappa (D.orbit h ⟨6, by decide⟩) - κ_lim| ≤ C_conv * ρ_conv ^ h) := by
  obtain ⟨α_lim, C₁, ρ₁, hC₁, hρ₁_nn, hρ₁_lt, hα⟩ :=
    slotList_readout_exp_conv D ⟨1, by decide⟩ L_alpha M_read hM_nn hα_lip
  obtain ⟨κ_lim, C₂, ρ₂, hC₂, hρ₂_nn, hρ₂_lt, hκ⟩ :=
    slotList_readout_exp_conv D ⟨6, by decide⟩ L_kappa M_read hM_nn hκ_lip
  let ρ := max ρ₁ ρ₂
  let C := max C₁ C₂
  refine ⟨α_lim, κ_lim, C, ρ, le_trans hC₁ (le_max_left _ _),
    le_trans hρ₁_nn (le_max_left _ _), max_lt hρ₁_lt hρ₂_lt, ?_, ?_⟩
  · intro h
    calc |L_alpha (D.orbit h ⟨1, by decide⟩) - α_lim|
        ≤ C₁ * ρ₁ ^ h := hα h
      _ ≤ C * ρ ^ h := mul_le_mul (le_max_left _ _)
          (pow_le_pow_left₀ hρ₁_nn (le_max_left _ _) h) (pow_nonneg hρ₁_nn h)
          (le_trans hC₁ (le_max_left _ _))
  · intro h
    calc |L_kappa (D.orbit h ⟨6, by decide⟩) - κ_lim|
        ≤ C₂ * ρ₂ ^ h := hκ h
      _ ≤ C * ρ ^ h := mul_le_mul (le_max_right _ _)
          (pow_le_pow_left₀ hρ₂_nn (le_max_right _ _) h) (pow_nonneg hρ₂_nn h)
          (le_trans hC₂ (le_max_right _ _))

/-! ### 2. Stationary Prediction `(4.9)` Uniqueness & Three-Part Cubic Cancellation (`v1.tex:1058–1070, 1166–1195`) -/

/-- Exact `(4.9)` first-variation residual identity (`v1.tex:1058–1065`): for any finite-support
coarse field `v` and fine field `u` (at fixed history `h`), using `fam.completion_4_9_fine` and
`fam.completion_4_9_coarse`, the coarse-block residual
`((X_h u)_f, v_w - (Q u)_w) - (M_h X_{h+1} v)` equals `((X_h (u - P_h v))_f, -(Q (u - P_h v))_w)`
componentwise (assuming `Summable` of the single-site kernel rows). -/
public theorem stationary_prediction_residual_4_9
    {prof : SmoothL5Profile1D} {L : ℕ} (fam : ScalarBlockOperatorFamily prof L) (h : ℕ)
    (u : LatticeSite → ℝ) (v : LatticeSite →₀ ℝ)
    (f : Fin 4 × LatticeSite) (w : LatticeSite)
    (hsum_Xu : Summable (fun x => fam.X_ker h f x * u x))
    (hsum_XP : ∀ y ∈ v.support, Summable (fun x => fam.X_ker h f x * (fam.P h x y * v y)))
    (hsum_Qu : Summable (fun x => blockAvgKernel prof L w x * u x))
    (hsum_QP : ∀ y ∈ v.support, Summable (fun x => blockAvgKernel prof L w x * (fam.P h x y * v y))) :
    let Pv : LatticeSite → ℝ := fun x => ∑ y ∈ v.support, fam.P h x y * v y
    ((∑' x, fam.X_ker h f x * u x) -
        ∑ y ∈ v.support, (∑' e, fam.M_fine h f e * fam.X_ker (h + 1) e y) * v y =
      ∑' x, fam.X_ker h f x * (u x - Pv x)) ∧
    ((v w - ∑' x, blockAvgKernel prof L w x * u x) -
        ∑ y ∈ v.support, (∑' e, fam.M_coarse h w e * fam.X_ker (h + 1) e y) * v y =
      -(∑' x, blockAvgKernel prof L w x * (u x - Pv x))) := by
  intro Pv
  constructor
  · have hstep : (∑ y ∈ v.support, (∑' e, fam.M_fine h f e * fam.X_ker (h + 1) e y) * v y) =
        ∑' x, fam.X_ker h f x * Pv x := by
      have h1 : (∑ y ∈ v.support, (∑' e, fam.M_fine h f e * fam.X_ker (h + 1) e y) * v y) =
          ∑ y ∈ v.support, ∑' x, fam.X_ker h f x * (fam.P h x y * v y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [fam.completion_4_9_fine h f y, ← tsum_mul_right]
        refine tsum_congr fun x => by ring
      rw [h1, ← Summable.tsum_finsetSum hsum_XP]
      refine tsum_congr fun x => ?_
      dsimp only [Pv]; rw [Finset.mul_sum]
    have hsum_XPv : Summable (fun x => fam.X_ker h f x * Pv x) := by
      have hEq : (fun x => fam.X_ker h f x * Pv x) =
          fun x => ∑ y ∈ v.support, fam.X_ker h f x * (fam.P h x y * v y) := by
        ext x; dsimp only [Pv]; rw [Finset.mul_sum]
      rw [hEq]; exact summable_sum hsum_XP
    rw [hstep, ← hsum_Xu.tsum_sub hsum_XPv]
    refine tsum_congr fun x => by ring
  · have hstep : (∑ y ∈ v.support, (∑' e, fam.M_coarse h w e * fam.X_ker (h + 1) e y) * v y) =
        v w - ∑' x, blockAvgKernel prof L w x * Pv x := by
      have h1 : (∑ y ∈ v.support, (∑' e, fam.M_coarse h w e * fam.X_ker (h + 1) e y) * v y) =
          (∑ y ∈ v.support, (if w = y then (1 : ℝ) else 0) * v y) -
          ∑ y ∈ v.support, (∑' x, blockAvgKernel prof L w x * fam.P h x y) * v y := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [fam.completion_4_9_coarse h w y, sub_mul]
      have hvw : (∑ y ∈ v.support, (if w = y then (1 : ℝ) else 0) * v y) = v w := by
        by_cases hw : w ∈ v.support
        · rw [Finset.sum_eq_single w]
          · simp
          · intro y _ hne; simp [hne.symm]
          · intro hnot; exact absurd hw hnot
        · have h0 : v w = 0 := by simpa [Finsupp.mem_support_iff] using hw
          rw [h0]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hne : w ≠ y := fun heq => hw (heq ▸ hy)
          simp [hne]
      have h2 : (∑ y ∈ v.support, (∑' x, blockAvgKernel prof L w x * fam.P h x y) * v y) =
          ∑' x, blockAvgKernel prof L w x * Pv x := by
        have h2a : (∑ y ∈ v.support, (∑' x, blockAvgKernel prof L w x * fam.P h x y) * v y) =
            ∑ y ∈ v.support, ∑' x, blockAvgKernel prof L w x * (fam.P h x y * v y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← tsum_mul_right]
          refine tsum_congr fun x => by ring
        rw [h2a, ← Summable.tsum_finsetSum hsum_QP]
        refine tsum_congr fun x => ?_
        dsimp only [Pv]; rw [Finset.mul_sum]
      rw [h1, hvw, h2]
    have hsum_QPv : Summable (fun x => blockAvgKernel prof L w x * Pv x) := by
      have hEq : (fun x => blockAvgKernel prof L w x * Pv x) =
          fun x => ∑ y ∈ v.support, blockAvgKernel prof L w x * (fam.P h x y * v y) := by
        ext x; dsimp only [Pv]; rw [Finset.mul_sum]
      rw [hEq]; exact summable_sum hsum_QP
    rw [hstep]
    have hsub : (∑' x, blockAvgKernel prof L w x * u x) - (∑' x, blockAvgKernel prof L w x * Pv x) =
        ∑' x, blockAvgKernel prof L w x * (u x - Pv x) := by
      rw [← hsum_Qu.tsum_sub hsum_QPv]
      refine tsum_congr fun x => by ring
    linarith

/-- Uniqueness of the stationary prediction `u = P_h v` on any `L × L` block (`v1.tex:1061–1065`):
by `GroupBlockGeometry30B.vec_block_poincare`, the residual quadratic energy of `δ = u - P_h v`
with `a > 0` vanishes if and only if `u = P_h v` identically on the block! -/
public theorem stationary_prediction_unique_on_block {L d : ℕ} (hL : 1 ≤ L)
    (b_wt : Fin L × Fin L → ℝ) (hb_nn : ∀ r, 0 ≤ b_wt r) (hb_sum : ∑ r, b_wt r = 1)
    {a : ℝ} (ha : 0 < a) (u Pv : Fin L × Fin L → Fin d → ℝ) :
    ((∑ c : Fin d, blockScalarSqGrad (fun r => u r c - Pv r c)) +
      a * ∑ c : Fin d, (∑ r : Fin L × Fin L, b_wt r * (u r c - Pv r c)) ^ 2 = 0) ↔
    u = Pv := by
  let δ : Fin L × Fin L → Fin d → ℝ := fun r c => u r c - Pv r c
  constructor
  · intro hzero
    have hgrad_nn : 0 ≤ ∑ c : Fin d, blockScalarSqGrad (fun r => δ r c) := by
      refine Finset.sum_nonneg fun c _ => ?_
      unfold blockScalarSqGrad
      exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have havg_nn : 0 ≤ ∑ c : Fin d, (∑ r : Fin L × Fin L, b_wt r * δ r c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hgrad0 : (∑ c : Fin d, blockScalarSqGrad (fun r => δ r c)) = 0 := by
      have : 0 ≤ a * ∑ c : Fin d, (∑ r : Fin L × Fin L, b_wt r * δ r c) ^ 2 :=
        mul_nonneg ha.le havg_nn
      linarith
    have havg0 : (∑ c : Fin d, (∑ r : Fin L × Fin L, b_wt r * δ r c) ^ 2) = 0 := by
      have : a * ∑ c : Fin d, (∑ r : Fin L × Fin L, b_wt r * δ r c) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left ha.ne'
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
    have hCwt_pos : 0 < (L : ℝ) ^ 2 := sq_pos_of_pos hL_pos
    have hb_upper : ∀ p, b_wt p ≤ (L : ℝ) ^ 2 / (L : ℝ) ^ 2 := fun p => by
      rw [div_self hCwt_pos.ne']
      calc b_wt p ≤ ∑ r : Fin L × Fin L, b_wt r :=
            Finset.single_le_sum (fun r _ => hb_nn r) (Finset.mem_univ p)
        _ = 1 := hb_sum
    have hP := vec_block_poincare hL b_wt hb_nn hb_sum ((L : ℝ) ^ 2) hCwt_pos hb_upper δ
    rw [hgrad0, havg0] at hP
    have hδ_le : (∑ r : Fin L × Fin L, ∑ c : Fin d, (δ r c) ^ 2) ≤ 0 := by linarith
    have hδ_nn : 0 ≤ ∑ r : Fin L × Fin L, ∑ c : Fin d, (δ r c) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hδ_zero : (∑ r : Fin L × Fin L, ∑ c : Fin d, (δ r c) ^ 2) = 0 := le_antisymm hδ_le hδ_nn
    ext r c
    have hr0 : (∑ c' : Fin d, (δ r c') ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hδ_zero r (Finset.mem_univ r)
    have hc0 : (δ r c) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hr0 c (Finset.mem_univ c)
    have hsub0 : u r c - Pv r c = 0 := sq_eq_zero_iff.mp hc0
    linarith
  · rintro rfl
    simp [blockScalarSqGrad]

/-- Part (b) of cubic cancellation (`v1.tex:1174–1176`): for ANY symmetric measure `μ`
(`μ.map Neg.neg = μ`) on an additive group `E`, every odd measurable function `f (-z) = -f z`
has zero integral `∫ z, f z ∂μ = 0`! -/
public theorem integral_odd_eq_zero_of_symm_measure {E : Type*} [MeasurableSpace E]
    [AddCommGroup E] [MeasurableNeg E]
    (μ : Measure E) (hμ : μ.map Neg.neg = μ)
    (f : E → ℝ) (hf_meas : AEStronglyMeasurable f μ) (hf_odd : ∀ z, f (-z) = -f z) :
    ∫ z, f z ∂μ = 0 := by
  have h1 : (∫ z, f z ∂μ) = ∫ z, f (-z) ∂μ := by
    conv_lhs => rw [← hμ]
    exact integral_map measurable_neg.aemeasurable (by simpa [hμ] using hf_meas)
  have h2 : (∫ z, f (-z) ∂μ) = -(∫ z, f z ∂μ) := by
    simp_rw [hf_odd]
    exact integral_neg f
  linarith

/-- Three-part cubic cancellation summary (`v1.tex:1166–1186`):
(a) projection degree-2 normal jet paired with tangent output vanishes;
(b) odd fluctuation integrals vanish under symmetric Gaussian law;
(c) any `ad`-invariant linear form on the simple Lie algebra vanishes (`ad_invariant_linear_form_eq_zero`). -/
public theorem cubic_cancellation_three_parts (M : PCMGroupRep)
    (_hM : IsSimpleNonAbelianModel M)
    {E : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableNeg E]
    (μ : Measure E) (hμ : μ.map Neg.neg = μ) :
    -- (a) Normal-tangent orthogonality
    (∀ (N₂ v : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      IsInLieAlg M v → (∀ X, IsInLieAlg M X → frobInner N₂ X = 0) → frobInner N₂ v = 0) ∧
    -- (b) Odd symmetric-law cancellation (1 or 3 fluctuations)
    (∀ (f : E → ℝ), AEStronglyMeasurable f μ → (∀ z, f (-z) = -f z) → ∫ z, f z ∂μ = 0) ∧
    -- (c) Two-fluctuation `ad`-invariant linear form cancellation
    (∀ (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ a, (T a)ᴴ = -T a) →
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) →
      (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) →
      (∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        I ≤ Submodule.span ℝ (Set.range T) →
        (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
        I = ⊥ ∨ I = Submodule.span ℝ (Set.range T)) →
      (∀ b, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG) →
      ∀ (Λ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ),
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ Submodule.span ℝ (Set.range T),
        Λ (matAd X Y) = 0) →
      ∀ X ∈ Submodule.span ℝ (Set.range T), Λ X = 0) := by
  refine ⟨fun N₂ v hv hnorm => hnorm v hv,
    fun f hf hodd => integral_odd_eq_zero_of_symm_measure μ hμ f hf hodd, ?_⟩
  intro T hT_skew hT_orth hT_ad hT_simple hT_cas Λ hΛ X hX
  exact ad_invariant_linear_form_eq_zero M T hT_skew hT_orth hT_ad hT_simple hT_cas Λ hΛ X hX

/-! ### 3. Gaussian Product `(D.1)–(D.2)` Summability Verification (`v1.tex:1100–1135`) -/

/-- Auxiliary elementary bound: for `x ≥ 0` and `k : ℕ`, `x^k / k! ≤ exp x`, hence
`x^k ≤ k! * exp x`. -/
private lemma pow_le_factorial_mul_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k ≤ (Nat.factorial k : ℝ) * Real.exp x := by
  have h1 := Real.sum_le_exp_of_nonneg hx (k + 1)
  have h2 : x ^ k / (Nat.factorial k : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [mul_comm]
  exact (div_le_iff₀ hfac).mp (h2.trans h1)

/-- Elementary threshold: for any `c > 0`, `C ≥ 0`, `D : ℕ`, there exists `M₀ ≥ 2` such that for
all `M ≥ M₀` and `r ≥ 1`, `C * (1 + r) * M^D * exp(-c * M * r) ≤ 1` (and in fact `≤ ε`). -/
public lemma poly_exp_decay_small_for_large_M {c C ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε)
    (D : ℕ) :
    ∃ M₀ : ℝ, 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ r : ℕ, 1 ≤ r →
      C * (1 + (r : ℝ)) * M ^ D * Real.exp (-c * M * (r : ℝ)) ≤ ε := by
  -- Use `exp(c M r) ≥ ((c M r)^(D+1) / (D+1)!)` and `r^D ≥ 1`, `1 + r ≤ 2 r`
  have hfac_pos : (0 : ℝ) < (Nat.factorial (D + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (D + 2)
  let K : ℝ := 2 * C * (Nat.factorial (D + 2) : ℝ) / (c ^ (D + 2) * ε)
  let M₀ : ℝ := max 2 (K + 1)
  refine ⟨M₀, le_max_left _ _, fun M hM r hr => ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hM)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1r : 1 + (r : ℝ) ≤ 2 * (r : ℝ) := by linarith
  have harg_nn : 0 ≤ c * M * (r : ℝ) := by positivity
  have hexp_ge : (c * M * (r : ℝ)) ^ (D + 2) ≤ (Nat.factorial (D + 2) : ℝ) * Real.exp (c * M * (r : ℝ)) :=
    pow_le_factorial_mul_exp (D + 2) harg_nn
  have hexp_inv : Real.exp (-c * M * (r : ℝ)) ≤
      (Nat.factorial (D + 2) : ℝ) / (c * M * (r : ℝ)) ^ (D + 2) := by
    rw [show -c * M * (r : ℝ) = -(c * M * (r : ℝ)) by ring, Real.exp_neg,
        le_div_iff₀ (pow_pos (by positivity) (D + 2))]
    have hcancel : (Real.exp (c * M * (r : ℝ)))⁻¹ * ((Nat.factorial (D + 2) : ℝ) * Real.exp (c * M * (r : ℝ))) =
        (Nat.factorial (D + 2) : ℝ) := by
      have hne := (Real.exp_pos (c * M * (r : ℝ))).ne'
      field_simp [hne]
    have hle := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr (Real.exp_pos (c * M * (r : ℝ))).le)
    rw [hcancel] at hle
    linarith
  have hr_pow : (1 : ℝ) ≤ (r : ℝ) ^ (D + 1) := one_le_pow₀ hr_ge1
  have hM_ge1 : 1 ≤ M := by linarith [le_max_left 2 (K + 1)]
  have hM_geK : K ≤ M := by linarith [le_max_right 2 (K + 1)]
  calc C * (1 + (r : ℝ)) * M ^ D * Real.exp (-c * M * (r : ℝ))
      ≤ C * (2 * (r : ℝ)) * M ^ D *
          ((Nat.factorial (D + 2) : ℝ) / (c * M * (r : ℝ)) ^ (D + 2)) := by
        have h1 : C * (1 + (r : ℝ)) * M ^ D ≤ C * (2 * (r : ℝ)) * M ^ D := by
          have : 0 ≤ C * M ^ D := mul_nonneg hC (pow_nonneg hM_pos.le D)
          nlinarith
        exact mul_le_mul h1 hexp_inv (Real.exp_nonneg _) (by positivity)
    _ = (2 * C * (Nat.factorial (D + 2) : ℝ) / c ^ (D + 2)) / (M ^ 2 * (r : ℝ) ^ (D + 1)) := by
        have hcne : c ≠ 0 := hc.ne'
        have hMne : M ≠ 0 := hM_pos.ne'
        have hrne : (r : ℝ) ≠ 0 := (lt_of_lt_of_le zero_lt_one hr_ge1).ne'
        rw [mul_pow, mul_pow, pow_succ (r : ℝ) (D + 1), pow_add M D 2]
        field_simp [hcne, hMne, hrne]
    _ ≤ (2 * C * (Nat.factorial (D + 2) : ℝ) / c ^ (D + 2)) / M := by
        have hden : M ≤ M ^ 2 * (r : ℝ) ^ (D + 1) := by
          have hM2 : M ≤ M ^ 2 := by nlinarith
          calc M ≤ M ^ 2 := hM2
            _ = M ^ 2 * 1 := (mul_one _).symm
            _ ≤ M ^ 2 * (r : ℝ) ^ (D + 1) := mul_le_mul_of_nonneg_left hr_pow (sq_nonneg M)
        exact div_le_div_of_nonneg_left (by positivity) hM_pos hden
    _ ≤ ε := by
        rw [div_le_iff₀ hM_pos]
        have hKeq : 2 * C * (Nat.factorial (D + 2) : ℝ) / c ^ (D + 2) = K * ε := by
          dsimp only [K]; field_simp [hε.ne']
        rw [hKeq, mul_comm ε M]
        exact mul_le_mul_of_nonneg_right hM_geK hε.le

/-- Exact verification of `(D.2)` (`(2 + 4 c_* |I_α|) √e_α ≤ (1/4) log(1 / e_α)`) for large
window radius `M` (`v1.tex:1120–1125`)! -/
public theorem appD_cond_D2_of_large_M {c_star C_I C_e c_L : ℝ}
    (hc_star : 0 < c_star) (hCI : 0 ≤ C_I) (hCe : 0 < C_e) (hcL : 0 < c_L) (D : ℕ) :
    ∃ M₀ : ℝ, 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ r : ℕ, 1 ≤ r →
      ∀ (I_card : ℕ) (e_α : ℝ),
        (I_card : ℝ) ≤ C_I * (1 + (r : ℝ)) * M ^ D →
        0 < e_α → e_α ≤ C_e * Real.exp (-c_L * M * (r : ℝ)) →
        e_α ≤ 1 ∧ (2 + 4 * c_star * (I_card : ℝ)) * Real.sqrt e_α ≤ (1 / 4 : ℝ) * Real.log (1 / e_α) := by
  -- Ensure `e_α ≤ exp(-4)` so `(1/4) log(1/e_α) ≥ 1`, and `(2 + 4 c_* C_I (1+r) M^D) √(C_e) exp(-c_L M r / 2) ≤ 1`
  obtain ⟨M₁, hM₁, h1⟩ := poly_exp_decay_small_for_large_M hcL hCe.le (Real.exp_pos (-4)) 0
  obtain ⟨M₂, hM₂, h2⟩ := poly_exp_decay_small_for_large_M (half_pos hcL)
    (mul_nonneg (by positivity : 0 ≤ 2 + 4 * c_star * C_I) (Real.sqrt_nonneg C_e)) zero_lt_one D
  refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun M hM r hr I_card e_α hI he_pos he_le => ?_⟩
  have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) hM
  have hM_ge1 : 1 ≤ M := by linarith
  have he_small : e_α ≤ Real.exp (-4) := by
    have hb := h1 M hM1 r hr
    simp only [pow_zero, mul_one] at hb
    have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
    have hle1 : C_e * Real.exp (-c_L * M * (r : ℝ)) ≤ C_e * (1 + (r : ℝ)) * Real.exp (-c_L * M * (r : ℝ)) := by
      have : 0 ≤ C_e * Real.exp (-c_L * M * (r : ℝ)) := mul_nonneg hCe.le (Real.exp_nonneg _)
      nlinarith
    exact he_le.trans (hle1.trans hb)
  have he_le1 : e_α ≤ 1 := he_small.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog_ge : (1 : ℝ) ≤ (1 / 4 : ℝ) * Real.log (1 / e_α) := by
    have hinv : Real.exp 4 ≤ 1 / e_α := by
      rw [le_div_iff₀ he_pos]
      have hmul := mul_le_mul_of_nonneg_left he_small (Real.exp_pos 4).le
      rwa [← Real.exp_add, show (4 : ℝ) + -4 = 0 by norm_num, Real.exp_zero] at hmul
    have hlog4 : (4 : ℝ) ≤ Real.log (1 / e_α) := by
      have := Real.log_le_log (Real.exp_pos 4) hinv
      rwa [Real.log_exp] at this
    linarith
  have hsqrt_le : Real.sqrt e_α ≤ Real.sqrt C_e * Real.exp (-(c_L / 2) * M * (r : ℝ)) := by
    calc Real.sqrt e_α
        ≤ Real.sqrt (C_e * Real.exp (-c_L * M * (r : ℝ))) := Real.sqrt_le_sqrt he_le
      _ = Real.sqrt C_e * Real.sqrt (Real.exp (-c_L * M * (r : ℝ))) := Real.sqrt_mul hCe.le _
      _ = Real.sqrt C_e * Real.exp (-(c_L / 2) * M * (r : ℝ)) := by
          rw [← Real.exp_half]; congr 2; ring
  have hpref_le : 2 + 4 * c_star * (I_card : ℝ) ≤ (2 + 4 * c_star * C_I) * (1 + (r : ℝ)) * M ^ D := by
    have h1r : (1 : ℝ) ≤ (1 + (r : ℝ)) * M ^ D :=
      one_le_mul_of_one_le_of_one_le (by linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r])
        (one_le_pow₀ hM_ge1)
    have h2 : 4 * c_star * (I_card : ℝ) ≤ 4 * c_star * (C_I * (1 + (r : ℝ)) * M ^ D) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    nlinarith
  have hprod_le : (2 + 4 * c_star * (I_card : ℝ)) * Real.sqrt e_α ≤ 1 := by
    calc (2 + 4 * c_star * (I_card : ℝ)) * Real.sqrt e_α
        ≤ ((2 + 4 * c_star * C_I) * (1 + (r : ℝ)) * M ^ D) *
            (Real.sqrt C_e * Real.exp (-(c_L / 2) * M * (r : ℝ))) :=
          mul_le_mul hpref_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = ((2 + 4 * c_star * C_I) * Real.sqrt C_e) * (1 + (r : ℝ)) * M ^ D *
            Real.exp (-(c_L / 2) * M * (r : ℝ)) := by ring
      _ ≤ 1 := h2 M hM2 r hr
  exact ⟨he_le1, hprod_le.trans hlog_ge⟩

/-- Exact verification of `(D.1)` and the weighted `e_α^{1/8}` path sum tending to `0` for large
window radius `M` (`v1.tex:1110–1122`): for any `C_p ≥ 1`, `C_e > 0`, `c_L > 0`, `B' ≥ 0`,
`D : ℕ`, and target tolerance `ε > 0` (e.g. `ε = 1 / (64 c_*)`), there exists `M₀ ≥ 2` such
that for all `M ≥ M₀`, the hop-indexed series
`∑' r : ℕ, (C_p M^D)^(r+2) (2+r)^D exp(B'(r+1)) (C_e exp(-c_L M (r+1)))^{1/8}` is `Summable`
and strictly `≤ ε`! -/
public theorem appD_weighted_eighth_path_sum_small
    {C_p C_e c_L B' ε : ℝ} (hCp : 1 ≤ C_p) (hCe : 0 < C_e) (hcL : 0 < c_L)
    (_hB' : 0 ≤ B') (hε : 0 < ε) (D : ℕ) :
    ∃ M₀ : ℝ, 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      let term : ℕ → ℝ := fun r =>
        (C_p * M ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
          (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)
      Summable term ∧ ∑' r : ℕ, term r ≤ ε := by
  -- Bound `(2 + r)^D ≤ (2 (r+1))^D ≤ 2^D * D! * exp(r+1)` and absorb everything into a single
  -- geometric ratio `q(M) = (C_p M^D) * exp(B' + 1 - c_L M / 8)` with `q(M) ≤ min (1/2) (ε / (2 C_0))`!
  let c8 : ℝ := c_L / 8
  have hc8 : 0 < c8 := by positivity
  let C_fac : ℝ := (2 : ℝ) ^ D * (Nat.factorial D : ℝ) * (C_e ^ (1 / 8 : ℝ)) * C_p * Real.exp (B' + 1)
  have hCfac_pos : 0 < C_fac := by
    have : (0 : ℝ) < (Nat.factorial D : ℝ) := by exact_mod_cast Nat.factorial_pos D
    have : 0 < C_e ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hCe _
    positivity
  -- Want `(C_p M^D) * exp(B' + 1 - c8 * M) ≤ 1/2` AND
  -- `2 * (2^D * D! * C_e^{1/8}) * (C_p M^D)^2 * exp(B' + 1 - c8 * M) ≤ ε`.
  obtain ⟨M₁, hM₁, h1⟩ := poly_exp_decay_small_for_large_M hc8
    (mul_nonneg (by positivity : 0 ≤ C_p) (Real.exp_pos (B' + 1)).le) (by norm_num : (0 : ℝ) < 1 / 2) D
  obtain ⟨M₂, hM₂, h2⟩ := poly_exp_decay_small_for_large_M hc8
    (by positivity : 0 ≤ 2 * C_fac * C_p) hε (2 * D)
  refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun M hM => ?_⟩
  intro term
  have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) hM
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_trans hM₁ hM1)
  let q : ℝ := C_p * M ^ D * Real.exp (B' + 1 - c8 * M)
  have hq_nn : 0 ≤ q := by positivity
  have hq_le_half : q ≤ 1 / 2 := by
    have hb := h1 M hM1 1 le_rfl
    have hrew : q = C_p * Real.exp (B' + 1) * (1 : ℝ) * M ^ D * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) := by
      dsimp only [q]
      rw [show B' + 1 - c8 * M = (B' + 1) + (-c8 * M * ((1 : ℕ) : ℝ)) by push_cast; ring, Real.exp_add]
      ring
    have hle : C_p * Real.exp (B' + 1) * (1 : ℝ) * M ^ D * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) ≤
        C_p * Real.exp (B' + 1) * (1 + ((1 : ℕ) : ℝ)) * M ^ D * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) := by
      have hpos : 0 ≤ C_p * Real.exp (B' + 1) * M ^ D * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) := by positivity
      calc C_p * Real.exp (B' + 1) * (1 : ℝ) * M ^ D * Real.exp (-c8 * M * ((1 : ℕ) : ℝ))
          = 1 * (C_p * Real.exp (B' + 1) * M ^ D * Real.exp (-c8 * M * ((1 : ℕ) : ℝ))) := by ring
        _ ≤ 2 * (C_p * Real.exp (B' + 1) * M ^ D * Real.exp (-c8 * M * ((1 : ℕ) : ℝ))) := by linarith
        _ = C_p * Real.exp (B' + 1) * (1 + ((1 : ℕ) : ℝ)) * M ^ D * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) := by
            push_cast; ring
    rw [hrew]; exact hle.trans hb
  let A₀ : ℝ := (2 : ℝ) ^ D * (Nat.factorial D : ℝ) * (C_e ^ (1 / 8 : ℝ)) * (C_p * M ^ D) * q
  have hA₀_le : 2 * A₀ ≤ ε := by
    have hb := h2 M hM2 1 le_rfl
    have hrew : 2 * A₀ =
        (2 * C_fac * C_p) * (1 : ℝ) * M ^ (2 * D) * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) := by
      dsimp only [A₀, q, C_fac]
      rw [show B' + 1 - c8 * M = (B' + 1) + (-c8 * M * ((1 : ℕ) : ℝ)) by push_cast; ring, Real.exp_add,
          show M ^ (2 * D) = M ^ D * M ^ D by rw [two_mul, pow_add]]
      ring
    have hle : (2 * C_fac * C_p) * (1 : ℝ) * M ^ (2 * D) * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) ≤
        (2 * C_fac * C_p) * (1 + ((1 : ℕ) : ℝ)) * M ^ (2 * D) * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) := by
      have hpos : 0 ≤ (2 * C_fac * C_p) * M ^ (2 * D) * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) := by positivity
      calc (2 * C_fac * C_p) * (1 : ℝ) * M ^ (2 * D) * Real.exp (-c8 * M * ((1 : ℕ) : ℝ))
          = 1 * ((2 * C_fac * C_p) * M ^ (2 * D) * Real.exp (-c8 * M * ((1 : ℕ) : ℝ))) := by ring
        _ ≤ 2 * ((2 * C_fac * C_p) * M ^ (2 * D) * Real.exp (-c8 * M * ((1 : ℕ) : ℝ))) := by linarith
        _ = (2 * C_fac * C_p) * (1 + ((1 : ℕ) : ℝ)) * M ^ (2 * D) * Real.exp (-c8 * M * ((1 : ℕ) : ℝ)) := by
            push_cast; ring
    rw [hrew]; exact hle.trans hb
  have hterm_le : ∀ r : ℕ, term r ≤ A₀ * (1 / 2 : ℝ) ^ r := by
    intro r
    dsimp only [term]
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have h2r : (2 + (r : ℝ)) ^ D ≤ (2 : ℝ) ^ D * (Nat.factorial D : ℝ) * Real.exp ((r + 1 : ℕ) : ℝ) := by
      have h1 : 2 + (r : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : (2 + (r : ℝ)) ^ D ≤ (2 * ((r + 1 : ℕ) : ℝ)) ^ D :=
        pow_le_pow_left₀ (by positivity) h1 D
      rw [mul_pow] at h2
      have h3 := pow_le_factorial_mul_exp D hr1_pos.le
      calc (2 + (r : ℝ)) ^ D
          ≤ (2 : ℝ) ^ D * ((r + 1 : ℕ) : ℝ) ^ D := h2
        _ ≤ (2 : ℝ) ^ D * ((Nat.factorial D : ℝ) * Real.exp ((r + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (2 : ℝ) ^ D * (Nat.factorial D : ℝ) * Real.exp ((r + 1 : ℕ) : ℝ) := by ring
    have hrpow : (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) =
        C_e ^ (1 / 8 : ℝ) * Real.exp (-c8 * M * ((r + 1 : ℕ) : ℝ)) := by
      rw [Real.mul_rpow hCe.le (Real.exp_nonneg _), ← Real.exp_mul]
      congr 2; dsimp only [c8]; ring
    rw [hrpow]
    have hbound1 :
        (C_p * M ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
          (C_e ^ (1 / 8 : ℝ) * Real.exp (-c8 * M * ((r + 1 : ℕ) : ℝ))) ≤
        A₀ * q ^ r := by
      have hexp_comb :
          Real.exp ((r + 1 : ℕ) : ℝ) * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
            Real.exp (-c8 * M * ((r + 1 : ℕ) : ℝ)) =
          Real.exp (B' + 1 - c8 * M) ^ (r + 1) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have hmul := mul_le_mul_of_nonneg_left h2r (pow_nonneg (by positivity : 0 ≤ C_p * M ^ D) (r + 2))
      have hmul2 := mul_le_mul_of_nonneg_right hmul
        (mul_nonneg (Real.exp_nonneg (B' * ((r + 1 : ℕ) : ℝ)))
          (mul_nonneg (Real.rpow_nonneg hCe.le (1 / 8 : ℝ))
            (Real.exp_nonneg (-c8 * M * ((r + 1 : ℕ) : ℝ)))))
      have hrhs :
          (C_p * M ^ D) ^ (r + 2) * ((2 : ℝ) ^ D * (Nat.factorial D : ℝ) * Real.exp ((r + 1 : ℕ) : ℝ)) *
            (Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
              (C_e ^ (1 / 8 : ℝ) * Real.exp (-c8 * M * ((r + 1 : ℕ) : ℝ)))) =
          A₀ * q ^ r := by
        have hfac1 : (C_p * M ^ D) ^ (r + 2) = (C_p * M ^ D) * (C_p * M ^ D) ^ (r + 1) := by
          rw [pow_succ']
        have hqpow : q ^ (r + 1) = (C_p * M ^ D) ^ (r + 1) * Real.exp (B' + 1 - c8 * M) ^ (r + 1) := by
          dsimp only [q]; rw [mul_pow]
        calc (C_p * M ^ D) ^ (r + 2) *
              ((2 : ℝ) ^ D * (Nat.factorial D : ℝ) * Real.exp ((r + 1 : ℕ) : ℝ)) *
              (Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
                (C_e ^ (1 / 8 : ℝ) * Real.exp (-c8 * M * ((r + 1 : ℕ) : ℝ))))
            = ((2 : ℝ) ^ D * (Nat.factorial D : ℝ) * C_e ^ (1 / 8 : ℝ) * (C_p * M ^ D)) *
                ((C_p * M ^ D) ^ (r + 1) *
                  (Real.exp ((r + 1 : ℕ) : ℝ) * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
                    Real.exp (-c8 * M * ((r + 1 : ℕ) : ℝ)))) := by rw [hfac1]; ring
          _ = ((2 : ℝ) ^ D * (Nat.factorial D : ℝ) * C_e ^ (1 / 8 : ℝ) * (C_p * M ^ D)) *
                q ^ (r + 1) := by rw [hexp_comb, ← hqpow]
          _ = A₀ * q ^ r := by dsimp only [A₀]; rw [pow_succ']; ring
      linarith
    have hqpow_le : q ^ r ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ hq_nn hq_le_half r
    have hA₀_nn : 0 ≤ A₀ := by
      dsimp only [A₀]
      have : 0 ≤ C_e ^ (1 / 8 : ℝ) := Real.rpow_nonneg hCe.le _
      positivity
    exact hbound1.trans (mul_le_mul_of_nonneg_left hqpow_le hA₀_nn)
  have hterm_nn : ∀ r : ℕ, 0 ≤ term r := fun r => by
    dsimp only [term]
    have : 0 ≤ (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) :=
      Real.rpow_nonneg (mul_nonneg hCe.le (Real.exp_nonneg _)) _
    positivity
  have hgeom_sum : Summable (fun r : ℕ => A₀ * (1 / 2 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A₀
  have hterm_sum : Summable term :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hgeom_sum
  refine ⟨hterm_sum, ?_⟩
  have htsum_le : ∑' r : ℕ, term r ≤ ∑' r : ℕ, A₀ * (1 / 2 : ℝ) ^ r :=
    hterm_sum.tsum_le_tsum hterm_le hgeom_sum
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_le
  have hval : A₀ * (1 - (1 / 2 : ℝ))⁻¹ = 2 * A₀ := by ring
  linarith

/-! ### 4. Section 4 Second-Order Cumulant Matching, Linear Winding Propagation & Arbitrary-History `E_{h, t}` -/

/-- Elementary exponential second-order Taylor remainder on `[-1/2, 1/2]`:
`|exp u - (1 + u + u² / 2)| ≤ |u|³` for all `|u| ≤ 1 / 2`. -/
private lemma abs_exp_sub_quad_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have h1 := Real.exp_bound (x := u) (n := 3) (by linarith) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, u ^ m / (Nat.factorial m : ℝ)) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h1
  have hcoef : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) ≤ 1 := by
    norm_num [Nat.factorial]
  have hle : |u| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ))) ≤ |u| ^ 3 := by
    have : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
    nlinarith
  exact h1.trans hle

/-- Elementary logarithm second-order Taylor remainder on `[-1/2, 1/2]`:
`|log (1 + w) - (w - w² / 2)| ≤ |w|³` for all `|w| ≤ 1 / 2`.
Proved directly from `f(t) = log (1 + t) - (t - t² / 2)` having `0 ≤ f'(t) = t² / (1 + t) ≤ 2 t²`
on `[-1/2, 1/2]`, so `f` is monotone and `f(t) - (2/3) t³` is antitone on `[-1/2, 1/2]`! -/
private lemma abs_log_one_add_sub_quad_le {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.log (1 + w) - (w - w ^ 2 / 2)| ≤ |w| ^ 3 := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  let g : ℝ → ℝ := fun t => f t - (2 / 3 : ℝ) * t ^ 3
  have hf_deriv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have h1t : (1 + t) ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa [one_div] using hlin.log h1t
    have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        convert h using 1; ring
      exact (hasDerivAt_id t).sub hsq
    convert hd1.sub hd2 using 1
    field_simp [h1t]; ring
  have hg_deriv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (t ^ 2 / (1 + t) - 2 * t ^ 2) t := by
    intro t ht
    have hd3 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
      have h := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      convert h using 1; ring
    exact (hf_deriv t ht).sub hd3
  have hf_mono : MonotoneOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := interior_subset ht
      rw [(hf_deriv t hmem).deriv]
      have hpos : 0 < 1 + t := by linarith [hmem.1]
      exact div_nonneg (sq_nonneg t) hpos.le
  have hg_anti : AntitoneOn g (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := interior_subset ht
      rw [(hg_deriv t hmem).deriv]
      have hge : (1 / 2 : ℝ) ≤ 1 + t := by linarith [hmem.1]
      have hpos : 0 < 1 + t := by linarith
      have hle : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
        rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg t]
      linarith
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g, f]
  have hw_mem : w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    rcases abs_le.mp hw with ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  change |f w| ≤ |w| ^ 3
  rcases le_total 0 w with hw0 | hw0
  · have hlo : 0 ≤ f w := by rw [← hf0]; exact hf_mono h0_mem hw_mem hw0
    have hhi : g w ≤ 0 := by rw [← hg0]; exact hg_anti h0_mem hw_mem hw0
    have hf_le : f w ≤ (2 / 3 : ℝ) * w ^ 3 := by dsimp only [g] at hhi; linarith
    rw [abs_of_nonneg hlo, abs_of_nonneg hw0]
    nlinarith [pow_nonneg hw0 3]
  · have hhi : f w ≤ 0 := by rw [← hf0]; exact hf_mono hw_mem h0_mem hw0
    have hlo : 0 ≤ g w := by rw [← hg0]; exact hg_anti hw_mem h0_mem hw0
    have hf_ge : (2 / 3 : ℝ) * w ^ 3 ≤ f w := by dsimp only [g] at hlo; linarith
    rw [abs_of_nonpos hhi, abs_of_nonpos hw0]
    have hw_neg : 0 ≤ -w := by linarith
    have hpow : (-w) ^ 3 = -(w ^ 3) := by ring
    rw [hpow]
    nlinarith [pow_nonneg hw_neg 3]

/-- Purely real-algebraic second-order cumulant combination lemma (split out of
`cumulant_second_order_asymp` to keep elaboration fast and clean). -/
private lemma cumulant_algebra_combine {K₁ K₂ K t m₁ m₂ s₁ E_val : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK_def : K = K₁ + K₂ + 1)
    (ht : |t| ≤ 1 / (8 * K ^ 2))
    (hm₁_bdd : |m₁| ≤ K₁) (hm₂_bdd : |m₂| ≤ K₂) (hs₁_bdd : |s₁| ≤ K₁ ^ 2)
    (hw_sub : |(E_val - 1) - (-t * m₁ + t ^ 2 * (-m₂ + s₁ / 2))| ≤ 3 * K ^ 3 * |t| ^ 3) :
    |(-Real.log E_val) - (t * m₁ + t ^ 2 * (m₂ - (1 / 2 : ℝ) * (s₁ - m₁ ^ 2)))| ≤
      40 * K ^ 6 * |t| ^ 3 := by
  have hK_ge1 : 1 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  have htK2_le : |t| * K ^ 2 ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_right ht (sq_nonneg K)
    have h2 : (1 / (8 * K ^ 2)) * K ^ 2 = 1 / 8 := by field_simp [hK_pos.ne']
    linarith
  have htK_le : |t| * K ≤ 1 / 8 := by
    have h1 : |t| * K ≤ |t| * K ^ 2 := by
      have : K ≤ K ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (abs_nonneg t)
    linarith
  have ht_le1 : |t| ≤ 1 := by
    have : |t| ≤ |t| * K := le_mul_of_one_le_right (abs_nonneg t) hK_ge1
    linarith
  let w : ℝ := E_val - 1
  let w₀ : ℝ := -t * m₁ + t ^ 2 * (-m₂ + s₁ / 2)
  have hms_K2 : |-m₂ + s₁ / 2| ≤ K ^ 2 := by
    have ha := abs_add_le (-m₂) (s₁ / 2)
    rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
    have hK1_le : K₁ ≤ K := by linarith
    have h1 : K₂ ≤ K ^ 2 / 2 := by nlinarith
    have h2 : K₁ ^ 2 / 2 ≤ K ^ 2 / 2 := by
      have := pow_le_pow_left₀ hK₁ hK1_le 2; linarith
    linarith
  have hw₀_bdd : |w₀| ≤ 2 * K ^ 2 * |t| := by
    have h1 := abs_add_le (-t * m₁) (t ^ 2 * (-m₂ + s₁ / 2))
    rw [abs_mul, abs_neg, abs_mul, abs_pow] at h1
    have h2 : |m₁| ≤ K ^ 2 :=
      (hm₁_bdd.trans (by linarith : K₁ ≤ K)).trans (by nlinarith : K ≤ K ^ 2)
    have ht2 : |t| ^ 2 ≤ |t| := by rw [sq]; exact mul_le_of_le_one_right (abs_nonneg t) ht_le1
    have hA : |t| * |m₁| ≤ |t| * K ^ 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
    have hB : |t| ^ 2 * |-m₂ + s₁ / 2| ≤ |t| * K ^ 2 :=
      mul_le_mul ht2 hms_K2 (abs_nonneg _) (abs_nonneg t)
    dsimp only [w₀]; linarith
  have hw_bdd : |w| ≤ 3 * K ^ 2 * |t| := by
    have htri : |w| ≤ |w₀| + |w - w₀| := by simpa [sub_add_cancel] using abs_add_le w₀ (w - w₀)
    have hrem : 3 * K ^ 3 * |t| ^ 3 ≤ K ^ 2 * |t| := by
      have hrew : 3 * K ^ 3 * |t| ^ 3 = (K ^ 2 * |t|) * (3 * (|t| * K) * |t|) := by ring
      have hsmall : 3 * (|t| * K) * |t| ≤ 1 := by
        have h1 : 3 * (|t| * K) ≤ 3 / 8 := by linarith
        have h2 : 3 * (|t| * K) * |t| ≤ (3 / 8) * 1 :=
          mul_le_mul h1 ht_le1 (abs_nonneg t) (by norm_num)
        linarith
      rw [hrew]; exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg K) (abs_nonneg t)) hsmall
    have : |w - w₀| ≤ 3 * K ^ 3 * |t| ^ 3 := hw_sub
    linarith
  have hw_half : |w| ≤ 1 / 2 := by
    calc |w| ≤ 3 * K ^ 2 * |t| := hw_bdd
      _ = 3 * (|t| * K ^ 2) := by ring
      _ ≤ 3 * (1 / 8) := by linarith
      _ ≤ 1 / 2 := by norm_num
  have h1w_eq : 1 + w = E_val := by dsimp only [w]; ring
  have hlog := abs_log_one_add_sub_quad_le hw_half
  rw [h1w_eq] at hlog
  have hw2_diff : |w ^ 2 - w₀ ^ 2| ≤ 15 * K ^ 5 * |t| ^ 4 := by
    rw [show w ^ 2 - w₀ ^ 2 = (w - w₀) * (w + w₀) by ring, abs_mul]
    have hsum : |w + w₀| ≤ 5 * K ^ 2 * |t| := (abs_add_le w w₀).trans (by linarith)
    have hsub : |w - w₀| ≤ 3 * K ^ 3 * |t| ^ 3 := hw_sub
    calc |w - w₀| * |w + w₀|
        ≤ (3 * K ^ 3 * |t| ^ 3) * (5 * K ^ 2 * |t|) :=
          mul_le_mul hsub hsum (abs_nonneg _) (by positivity)
      _ = 15 * K ^ 5 * |t| ^ 4 := by ring
  have hw₀2_diff : |w₀ ^ 2 - t ^ 2 * m₁ ^ 2| ≤ 3 * K ^ 4 * |t| ^ 3 := by
    have hrew : w₀ ^ 2 - t ^ 2 * m₁ ^ 2 =
        t ^ 3 * (-2 * m₁ * (-m₂ + s₁ / 2)) + t ^ 4 * (-m₂ + s₁ / 2) ^ 2 := by
      dsimp only [w₀]; ring
    rw [hrew]
    have ha : |t ^ 3 * (-2 * m₁ * (-m₂ + s₁ / 2)) + t ^ 4 * (-m₂ + s₁ / 2) ^ 2| ≤
        |t| ^ 3 * |-2 * m₁ * (-m₂ + s₁ / 2)| + |t| ^ 4 * |(-m₂ + s₁ / 2) ^ 2| := by
      calc |t ^ 3 * (-2 * m₁ * (-m₂ + s₁ / 2)) + t ^ 4 * (-m₂ + s₁ / 2) ^ 2|
          ≤ |t ^ 3 * (-2 * m₁ * (-m₂ + s₁ / 2))| + |t ^ 4 * (-m₂ + s₁ / 2) ^ 2| := abs_add_le _ _
        _ = |t| ^ 3 * |-2 * m₁ * (-m₂ + s₁ / 2)| + |t| ^ 4 * |(-m₂ + s₁ / 2) ^ 2| := by
            rw [abs_mul (t ^ 3), abs_pow, abs_mul (t ^ 4), abs_pow]
    have hm1_K : |m₁| ≤ K := hm₁_bdd.trans (by linarith)
    have ht4 : |t| ^ 4 ≤ |t| ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 3) ht_le1
    have hA : |-2 * m₁ * (-m₂ + s₁ / 2)| ≤ 2 * K ^ 3 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |m₁| * |-m₂ + s₁ / 2|
          ≤ 2 * K * K ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_left hm1_K (by norm_num))
              hms_K2 (abs_nonneg _) (by positivity)
        _ = 2 * K ^ 3 := by ring
    have hB : |(-m₂ + s₁ / 2) ^ 2| ≤ K ^ 4 := by
      rw [abs_pow]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hms_K2 2
      have hK4 : (K ^ 2) ^ 2 = K ^ 4 := by ring
      linarith
    have hK34 : 2 * K ^ 3 ≤ 2 * K ^ 4 := by
      have : K ^ 3 ≤ K ^ 4 := by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hK_pos.le 3) hK_ge1
      linarith
    have ht3_nn : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
    have h1 := mul_le_mul_of_nonneg_left hA ht3_nn
    have h2 := mul_le_mul ht4 hB (abs_nonneg _) ht3_nn
    have h3 := mul_le_mul_of_nonneg_left hK34 ht3_nn
    linarith
  have htarget_eq :
      (-Real.log E_val) - (t * m₁ + t ^ 2 * (m₂ - (1 / 2 : ℝ) * (s₁ - m₁ ^ 2))) =
      -(Real.log E_val - (w - w ^ 2 / 2)) - (w - w₀) + (w ^ 2 - w₀ ^ 2) / 2 +
        (w₀ ^ 2 - t ^ 2 * m₁ ^ 2) / 2 := by
    dsimp only [w₀]; ring
  rw [htarget_eq]
  have hw3_le : |w| ^ 3 ≤ 27 * K ^ 6 * |t| ^ 3 := by
    have := pow_le_pow_left₀ (abs_nonneg w) hw_bdd 3
    calc |w| ^ 3 ≤ (3 * K ^ 2 * |t|) ^ 3 := this
      _ = 27 * K ^ 6 * |t| ^ 3 := by ring
  have hK36 : K ^ 3 ≤ K ^ 6 := pow_le_pow_right₀ hK_ge1 (by decide)
  have hK46 : K ^ 4 ≤ K ^ 6 := pow_le_pow_right₀ hK_ge1 (by decide)
  have ht3_nn : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
  have hw2_tight : |w ^ 2 - w₀ ^ 2| / 2 ≤ K ^ 6 * |t| ^ 3 := by
    have h1 : 15 * K ^ 5 * |t| ^ 4 = (15 * (|t| * K ^ 2)) * (K ^ 3 * |t| ^ 3) := by ring
    have h2 : 15 * (|t| * K ^ 2) ≤ 2 := by linarith
    have h3 : 15 * K ^ 5 * |t| ^ 4 ≤ 2 * (K ^ 3 * |t| ^ 3) := by
      rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : K ^ 3 * |t| ^ 3 ≤ K ^ 6 * |t| ^ 3 := mul_le_mul_of_nonneg_right hK36 ht3_nn
    linarith
  have hfour : ∀ (a b c d M : ℝ), |a| + |b| + |c| + |d| ≤ M → |-a - b + c + d| ≤ M := by
    intro a b c d M hM
    have h1 := abs_add_le (-a - b + c) d
    have h2 := abs_add_le (-a - b) c
    have h3 := abs_sub (-a) b
    rw [abs_neg] at h3
    linarith
  have hterm1 : |Real.log E_val - (w - w ^ 2 / 2)| ≤ 27 * K ^ 6 * |t| ^ 3 := hlog.trans hw3_le
  have hterm2 : |w - w₀| ≤ 3 * K ^ 6 * |t| ^ 3 := by
    have hsub : |w - w₀| ≤ 3 * K ^ 3 * |t| ^ 3 := hw_sub
    have := mul_le_mul_of_nonneg_right hK36 ht3_nn
    linarith
  have hterm3 : |(w ^ 2 - w₀ ^ 2) / 2| ≤ K ^ 6 * |t| ^ 3 := by
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hterm4 : |(w₀ ^ 2 - t ^ 2 * m₁ ^ 2) / 2| ≤ 2 * K ^ 6 * |t| ^ 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := mul_le_mul_of_nonneg_right hK46 ht3_nn
    have h2 : 0 ≤ K ^ 6 * |t| ^ 3 := mul_nonneg (pow_nonneg hK_pos.le 6) ht3_nn
    linarith
  refine hfour _ _ _ _ _ ?_
  have hK6_nn : 0 ≤ K ^ 6 * |t| ^ 3 := mul_nonneg (pow_nonneg hK_pos.le 6) ht3_nn
  linarith

/-- Exact second-order cumulant expansion (`v1.tex:1475–1478`): for ANY probability measure `P`
and bounded measurable perturbation vertices `V₁, V₂ : Ω → ℝ` (`|V₁| ≤ K₁`, `|V₂| ≤ K₂`),
there exist `t₀ > 0` and `C_cum ≥ 0` such that for all `|t| ≤ t₀`,
`|-log E[exp(-t V₁ - t² V₂)] - (t E[V₁] + t² (E[V₂] - (1/2) Var(V₁)))| ≤ C_cum |t|³`! -/
public theorem cumulant_second_order_asymp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (V₁ V₂ : Ω → ℝ) (hV₁_meas : Measurable V₁) (hV₂_meas : Measurable V₂)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hV₁_bdd : ∀ ω, |V₁ ω| ≤ K₁) (hV₂_bdd : ∀ ω, |V₂ ω| ≤ K₂) :
    ∃ (t₀ C_cum : ℝ), 0 < t₀ ∧ 0 ≤ C_cum ∧
      ∀ t : ℝ, |t| ≤ t₀ →
        |(-Real.log (∫ ω, Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) ∂P)) -
          (t * (∫ ω, V₁ ω ∂P) +
            t ^ 2 * ((∫ ω, V₂ ω ∂P) -
              (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2)))| ≤
          C_cum * |t| ^ 3 := by
  let K : ℝ := K₁ + K₂ + 1
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  let t₀ : ℝ := 1 / (8 * K ^ 2)
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_le1 : t₀ ≤ 1 / 8 := by
    dsimp only [t₀]
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let C_cum : ℝ := 40 * K ^ 6
  refine ⟨t₀, C_cum, ht₀_pos, by positivity, fun t ht => ?_⟩
  have ht_le1 : |t| ≤ 1 := ht.trans (ht₀_le1.trans (by norm_num))
  have htK_le : |t| * K ≤ 1 / 8 := by
    have h1 : |t| ≤ 1 / (8 * K ^ 2) := ht
    have h2 : |t| * K ≤ (1 / (8 * K ^ 2)) * K := mul_le_mul_of_nonneg_right h1 hK_pos.le
    have h3 : (1 / (8 * K ^ 2)) * K = 1 / (8 * K) := by field_simp [hK_pos.ne']
    have h4 : 1 / (8 * K) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let u : Ω → ℝ := fun ω => -t * V₁ ω - t ^ 2 * V₂ ω
  have hu_bdd : ∀ ω, |u ω| ≤ |t| * K := fun ω => by
    have h1 := abs_sub (-t * V₁ ω) (t ^ 2 * V₂ ω)
    rw [abs_mul, abs_neg, abs_mul, abs_pow] at h1
    have h2 : |t| * |V₁ ω| ≤ |t| * K₁ := mul_le_mul_of_nonneg_left (hV₁_bdd ω) (abs_nonneg t)
    have h3 : |t| ^ 2 * |V₂ ω| ≤ |t| * K₂ := by
      have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
      calc |t| ^ 2 * |V₂ ω| ≤ |t| * |V₂ ω| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
        _ ≤ |t| * K₂ := mul_le_mul_of_nonneg_left (hV₂_bdd ω) (abs_nonneg t)
    dsimp only [u, K]; linarith [abs_nonneg t]
  have hu_half : ∀ ω, |u ω| ≤ 1 / 2 := fun ω => (hu_bdd ω).trans (htK_le.trans (by norm_num))
  have hint_V1 : Integrable V₁ P :=
    Integrable.of_bound hV₁_meas.aestronglyMeasurable K₁ (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hV₁_bdd ω)
  have hint_V2 : Integrable V₂ P :=
    Integrable.of_bound hV₂_meas.aestronglyMeasurable K₂ (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hV₂_bdd ω)
  have hint_V1sq : Integrable (fun ω => (V₁ ω) ^ 2) P :=
    Integrable.of_bound (hV₁_meas.pow_const 2).aestronglyMeasurable (K₁ ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hV₁_bdd ω) 2)
  have hu_meas : Measurable u := (hV₁_meas.const_mul (-t)).sub (hV₂_meas.const_mul (t ^ 2))
  have hint_exp : Integrable (fun ω => Real.exp (u ω)) P :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hu_meas).aestronglyMeasurable
      (Real.exp (1 / 2)) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((abs_le.mp (hu_half ω)).2))
  let Q : Ω → ℝ := fun ω => 1 - t * V₁ ω + t ^ 2 * (-V₂ ω + (V₁ ω) ^ 2 / 2)
  have hint_Q : Integrable Q P :=
    ((integrable_const (1 : ℝ)).sub (hint_V1.const_mul t)).add
      (((hint_V2.neg).add (hint_V1sq.div_const 2)).const_mul (t ^ 2))
  have hpt_err : ∀ ω, |Real.exp (u ω) - Q ω| ≤ 3 * K ^ 3 * |t| ^ 3 := fun ω => by
    have h1 := abs_exp_sub_quad_le (hu_half ω)
    have hdiff : (1 + u ω + (u ω) ^ 2 / 2) - Q ω =
        t ^ 3 * (V₁ ω * V₂ ω) + t ^ 4 * ((V₂ ω) ^ 2 / 2) := by
      dsimp only [u, Q]; ring
    have h2 : |(1 + u ω + (u ω) ^ 2 / 2) - Q ω| ≤ 2 * K ^ 2 * |t| ^ 3 := by
      rw [hdiff]
      have ht_a := abs_add_le (t ^ 3 * (V₁ ω * V₂ ω)) (t ^ 4 * ((V₂ ω) ^ 2 / 2))
      rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_pow, abs_div, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht_a
      have hv12 : |V₁ ω| * |V₂ ω| ≤ K ^ 2 := by
        have h1' : |V₁ ω| ≤ K := (hV₁_bdd ω).trans (by dsimp only [K]; linarith)
        have h2' : |V₂ ω| ≤ K := (hV₂_bdd ω).trans (by dsimp only [K]; linarith)
        nlinarith [abs_nonneg (V₁ ω), abs_nonneg (V₂ ω)]
      have hv22 : |V₂ ω| ^ 2 / 2 ≤ K ^ 2 := by
        have h2' : |V₂ ω| ≤ K := (hV₂_bdd ω).trans (by dsimp only [K]; linarith)
        nlinarith [abs_nonneg (V₂ ω)]
      have ht4 : |t| ^ 4 ≤ |t| ^ 3 := by
        rw [pow_succ]; nlinarith [pow_nonneg (abs_nonneg t) 3]
      calc |t ^ 3 * (V₁ ω * V₂ ω) + t ^ 4 * ((V₂ ω) ^ 2 / 2)|
          ≤ |t| ^ 3 * (|V₁ ω| * |V₂ ω|) + |t| ^ 4 * (|V₂ ω| ^ 2 / 2) := ht_a
        _ ≤ |t| ^ 3 * K ^ 2 + |t| ^ 3 * K ^ 2 := by
            have hA := mul_le_mul_of_nonneg_left hv12 (pow_nonneg (abs_nonneg t) 3)
            have hB : |t| ^ 4 * (|V₂ ω| ^ 2 / 2) ≤ |t| ^ 3 * K ^ 2 :=
              mul_le_mul ht4 hv22 (by positivity) (pow_nonneg (abs_nonneg t) 3)
            linarith
        _ = 2 * K ^ 2 * |t| ^ 3 := by ring
    have hu3 : |u ω| ^ 3 ≤ K ^ 3 * |t| ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hu_bdd ω) 3
      rw [mul_pow] at this; linarith
    have hK23 : 2 * K ^ 2 ≤ 2 * K ^ 3 := by nlinarith [sq_nonneg K]
    have htri := abs_sub_le (Real.exp (u ω)) (1 + u ω + (u ω) ^ 2 / 2) (Q ω)
    have hmul : 2 * K ^ 2 * |t| ^ 3 ≤ 2 * K ^ 3 * |t| ^ 3 :=
      mul_le_mul_of_nonneg_right hK23 (pow_nonneg (abs_nonneg t) 3)
    linarith
  let m₁ : ℝ := ∫ ω, V₁ ω ∂P
  let m₂ : ℝ := ∫ ω, V₂ ω ∂P
  let s₁ : ℝ := ∫ ω, (V₁ ω) ^ 2 ∂P
  have hm₁_bdd : |m₁| ≤ K₁ := by
    calc |∫ ω, V₁ ω ∂P| ≤ ∫ ω, |V₁ ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, K₁ ∂P := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const K₁) (Filter.Eventually.of_forall hV₁_bdd)
      _ = K₁ := by simp [MeasureTheory.integral_const]
  have hm₂_bdd : |m₂| ≤ K₂ := by
    calc |∫ ω, V₂ ω ∂P| ≤ ∫ ω, |V₂ ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, K₂ ∂P := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const K₂) (Filter.Eventually.of_forall hV₂_bdd)
      _ = K₂ := by simp [MeasureTheory.integral_const]
  have hs₁_bdd : |s₁| ≤ K₁ ^ 2 := by
    have hs_nn : 0 ≤ s₁ := integral_nonneg fun ω => sq_nonneg (V₁ ω)
    rw [abs_of_nonneg hs_nn]
    calc ∫ ω, (V₁ ω) ^ 2 ∂P ≤ ∫ _ω, K₁ ^ 2 ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
            (integrable_const (K₁ ^ 2)) (Filter.Eventually.of_forall fun ω => by
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (hV₁_bdd ω) 2; rwa [sq_abs] at h1)
      _ = K₁ ^ 2 := by simp [MeasureTheory.integral_const]
  have hEQ : (∫ ω, Q ω ∂P) = 1 - t * m₁ + t ^ 2 * (-m₂ + s₁ / 2) := by
    dsimp only [Q, m₁, m₂, s₁]
    have h1 : (∫ ω, (1 - t * V₁ ω) + t ^ 2 * (-V₂ ω + (V₁ ω) ^ 2 / 2) ∂P) =
        (∫ ω, (1 - t * V₁ ω) ∂P) + ∫ ω, t ^ 2 * (-V₂ ω + (V₁ ω) ^ 2 / 2) ∂P :=
      integral_add ((integrable_const (1 : ℝ)).sub (hint_V1.const_mul t))
        (((hint_V2.neg).add (hint_V1sq.div_const 2)).const_mul (t ^ 2))
    have h2 : (∫ ω, (1 - t * V₁ ω) ∂P) = 1 - t * ∫ ω, V₁ ω ∂P := by
      rw [integral_sub (integrable_const (1 : ℝ)) (hint_V1.const_mul t), integral_const_mul]
      simp [MeasureTheory.integral_const]
    have h3 : (∫ ω, t ^ 2 * (-V₂ ω + (V₁ ω) ^ 2 / 2) ∂P) =
        t ^ 2 * (-(∫ ω, V₂ ω ∂P) + (∫ ω, (V₁ ω) ^ 2 ∂P) / 2) := by
      rw [integral_const_mul,
          integral_add (f := fun ω => -V₂ ω) (g := fun ω => (V₁ ω) ^ 2 / 2)
            hint_V2.neg (hint_V1sq.div_const 2),
          integral_neg, integral_div]
    rw [h1, h2, h3]
  have hw_sub : |((∫ ω, Real.exp (u ω) ∂P) - 1) - (-t * m₁ + t ^ 2 * (-m₂ + s₁ / 2))| ≤
      3 * K ^ 3 * |t| ^ 3 := by
    have heq : ((∫ ω, Real.exp (u ω) ∂P) - 1) - (-t * m₁ + t ^ 2 * (-m₂ + s₁ / 2)) =
        ∫ ω, (Real.exp (u ω) - Q ω) ∂P := by
      rw [integral_sub hint_exp hint_Q, hEQ]; ring
    rw [heq]
    calc |∫ ω, (Real.exp (u ω) - Q ω) ∂P|
        ≤ ∫ ω, |Real.exp (u ω) - Q ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, (3 * K ^ 3 * |t| ^ 3) ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hpt_err)
      _ = 3 * K ^ 3 * |t| ^ 3 := by simp [MeasureTheory.integral_const]
  exact cumulant_algebra_combine hK₁ hK₂ rfl ht hm₁_bdd hm₂_bdd hs₁_bdd hw_sub

/-- Exact Section 4 linear winding-discrepancy propagation across `s` layers (`v1.tex:1510–1530`):
if step `k < s` (at output period `u = m L^(s - 1 - k)`) adds a period discrepancy
`≤ C₀ * (1 + j)^2 * (m L^j)^2 * C_step * exp(-c_wind * m L^j)` (with `j = s - 1 - k`) and each
subsequent step amplifies an ordinary discrepancy linearly by at most `C_step ≥ 1`, then the
accumulated discrepancy `δ s` after `s` steps is bounded UNIFORMLY IN `s` by the partial sum
`C₀ * ∑ j ∈ Finset.range s, (1 + j)^2 * (m L^j)^2 * C_step^(j + 1) * exp(-c_wind * m L^j)`! -/
public theorem winding_discrepancy_linear_propagation
    (L m s : ℕ) (C_step C₀ c_wind : ℝ) (hCs : 1 ≤ C_step) (_hC₀ : 0 ≤ C₀)
    (δ : ℕ → ℝ) (hδ0 : δ 0 = 0)
    (hstep : ∀ k < s,
      let j := s - 1 - k
      δ (k + 1) ≤ C_step * δ k +
        C₀ * (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step *
          Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ j))) :
    δ s ≤ C₀ * ∑ j ∈ Finset.range s,
      (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step ^ (j + 1) *
        Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ j)) := by
  have hCstep_nn : 0 ≤ C_step := by linarith
  -- Prove by induction on `k ≤ s` that
  -- `δ k ≤ C₀ * ∑ r ∈ Finset.range k, (1 + (s - 1 - r))^2 (m L^(s-1-r))^2 C_step^(k - r) exp(...)`
  have hind : ∀ k ≤ s,
      δ k ≤ C₀ * ∑ r ∈ Finset.range k,
        (1 + ((s - 1 - r : ℕ) : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ (s - 1 - r)) ^ 2 *
          C_step ^ (k - r) * Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ (s - 1 - r))) := by
    intro k hk
    induction k with
    | zero => simp [hδ0]
    | succ k ih =>
      have hk_lt : k < s := hk
      have h1 := hstep k hk_lt
      have h2 := ih (Nat.le_of_succ_le hk)
      have hmul := mul_le_mul_of_nonneg_left h2 hCstep_nn
      rw [Finset.sum_range_succ]
      have hprev :
          C_step * (C₀ * ∑ r ∈ Finset.range k,
            (1 + ((s - 1 - r : ℕ) : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ (s - 1 - r)) ^ 2 *
              C_step ^ (k - r) * Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ (s - 1 - r)))) =
          C₀ * ∑ r ∈ Finset.range k,
            (1 + ((s - 1 - r : ℕ) : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ (s - 1 - r)) ^ 2 *
              C_step ^ (k + 1 - r) * Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ (s - 1 - r))) := by
        rw [show C_step * (C₀ * ∑ r ∈ Finset.range k, _) = C₀ * (C_step * ∑ r ∈ Finset.range k, _) by ring,
            Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r < k := Finset.mem_range.mp hr
        have hexp : k + 1 - r = (k - r) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hlast : k + 1 - k = 1 := by omega
      rw [hlast, pow_one, mul_add]
      linarith
  have hfinal := hind s le_rfl
  -- Reindex `r ↦ j = s - 1 - r` on `Finset.range s`
  have hbij :
      (∑ r ∈ Finset.range s,
        (1 + ((s - 1 - r : ℕ) : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ (s - 1 - r)) ^ 2 *
          C_step ^ (s - r) * Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ (s - 1 - r)))) =
      ∑ j ∈ Finset.range s,
        (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step ^ (j + 1) *
          Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ j)) := by
    refine Finset.sum_bij (fun r hr => s - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_range] at hr₁ hr₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨s - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      have hpow : s - r = (s - 1 - r) + 1 := by omega
      rw [hpow]
  rwa [hbij] at hfinal

/-- Summability of the Section 4 winding series
`∑' j : ℕ, (1 + j)^2 * (m L^j)^2 * C_step^(j+1) * exp(-c_wind * m L^j)` for ALL `L ≥ 2`,
`m ≥ 1`, `c_wind > 0`, `C_step ≥ 1` (`v1.tex:1525`), and uniform bound over all depths `s`! -/
public theorem winding_series_summable {L m : ℕ} (hL : 2 ≤ L) (hm : 1 ≤ m)
    {C_step c_wind : ℝ} (hCs : 1 ≤ C_step) (hc : 0 < c_wind) :
    Summable (fun j : ℕ =>
      (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step ^ (j + 1) *
        Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ j))) := by
  -- Use `L^j ≥ 2^j ≥ j + 1` and `m L^j ≥ 2^j` so `exp(-c_wind m L^j) ≤ exp(-c_wind 2^j)`,
  -- which beats any `(1 + j)^2 * (m L^j)^2 * C_step^(j+1)`!
  -- Actually even simpler: compare for large `j` against `(1/2)^j` using `L^j ≥ 2^j` and
  -- `Real.exp x ≥ x^3 / 6`? Wait: `C_step^(j+1)` is exponential in `j`, whereas `c_wind m L^j`
  -- is DOUBLY exponential (`≥ c_wind 2^j`), so for `j ≥ J₀`, `c_wind * m * L^j ≥ (log(2 * C_step * L^2) + 4) * (j + 1)`!
  let K_rate : ℝ := Real.log (2 * C_step * ((L : ℝ) ^ 2) * (m : ℝ) ^ 2 + 1) + 4
  have hK_pos : 0 < K_rate := by
    have hnn : (0 : ℝ) ≤ 2 * C_step * ((L : ℝ) ^ 2) * (m : ℝ) ^ 2 := by
      have : 0 ≤ C_step := by linarith
      positivity
    have hlog := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * C_step * ((L : ℝ) ^ 2) * (m : ℝ) ^ 2 + 1)
    dsimp only [K_rate]; linarith
  have hsq_le_two_pow : ∀ j : ℕ, 6 ≤ j → (j + 1) ^ 2 ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ' 2 k]
      have h1 : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
      exact h1.trans (Nat.mul_le_mul_left 2 ih)
  let J₀ : ℕ := max 6 (Nat.ceil (K_rate / c_wind) + 1)
  have hterm_nn : ∀ j : ℕ, 0 ≤ (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step ^ (j + 1) *
      Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ j)) := fun j => by
    have : 0 ≤ C_step := by linarith
    positivity
  rw [← summable_nat_add_iff J₀]
  refine Summable.of_nonneg_of_le (fun j => hterm_nn (j + J₀)) ?_
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  intro k
  let j : ℕ := k + J₀
  have hj6 : 6 ≤ j := le_trans (le_max_left _ _) (Nat.le_add_left J₀ k)
  have hj_ceil : K_rate / c_wind ≤ (j : ℝ) + 1 := by
    have h1 : Nat.ceil (K_rate / c_wind) ≤ j :=
      le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) (Nat.le_add_left J₀ k)
    have h2 : K_rate / c_wind ≤ (Nat.ceil (K_rate / c_wind) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (K_rate / c_wind) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h1
    linarith
  have h2j : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := by exact_mod_cast hsq_le_two_pow j hj6
  have hLj : (2 : ℝ) ^ j ≤ (L : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hL) j
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmLj : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) * (L : ℝ) ^ j := by
    calc ((j + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := h2j
      _ ≤ (L : ℝ) ^ j := hLj
      _ = 1 * (L : ℝ) ^ j := (one_mul _).symm
      _ ≤ (m : ℝ) * (L : ℝ) ^ j := mul_le_mul_of_nonneg_right hm_ge1 (pow_nonneg (Nat.cast_nonneg L) j)
  have hexp_arg : K_rate * ((j + 1 : ℕ) : ℝ) ≤ c_wind * ((m : ℝ) * (L : ℝ) ^ j) := by
    have h1 : K_rate ≤ c_wind * ((j + 1 : ℕ) : ℝ) := by
      rw [mul_comm, ← div_le_iff₀ hc]; simpa [Nat.cast_add, Nat.cast_one] using hj_ceil
    calc K_rate * ((j + 1 : ℕ) : ℝ)
        ≤ (c_wind * ((j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c_wind * ((j + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ c_wind * ((m : ℝ) * (L : ℝ) ^ j) := mul_le_mul_of_nonneg_left hmLj hc.le
  let B_base : ℝ := 2 * C_step * ((L : ℝ) ^ 2) * (m : ℝ) ^ 2 + 1
  have hB_ge1 : 1 ≤ B_base := by
    have hnn : (0 : ℝ) ≤ 2 * C_step * ((L : ℝ) ^ 2) * (m : ℝ) ^ 2 := by
      have : 0 ≤ C_step := by linarith
      positivity
    dsimp only [B_base]; linarith
  have hB_pos : 0 < B_base := by linarith
  have hpoly_le : (1 + (j : ℝ)) ^ 2 ≤ Real.exp (2 * ((j + 1 : ℕ) : ℝ)) := by
    have h1 : 1 + (j : ℝ) ≤ Real.exp ((j + 1 : ℕ) : ℝ) := by
      have h0 := Real.add_one_le_exp ((j + 1 : ℕ) : ℝ)
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
      linarith
    calc (1 + (j : ℝ)) ^ 2 ≤ (Real.exp ((j + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * ((j + 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; simp
  have hbase_le : ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step ^ (j + 1) ≤ (B_base / 2) ^ (j + 1) := by
    have hL2 : ((L : ℝ) ^ j) ^ 2 = ((L : ℝ) ^ 2) ^ j := by rw [← pow_mul, mul_comm, pow_mul]
    have hm2_le : (m : ℝ) ^ 2 ≤ ((m : ℝ) ^ 2) ^ (j + 1) :=
      le_self_pow₀ (by nlinarith) (Nat.succ_ne_zero j)
    have hL2_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have hLr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hL2_le : ((L : ℝ) ^ 2) ^ j ≤ ((L : ℝ) ^ 2) ^ (j + 1) :=
      pow_le_pow_right₀ hL2_ge1 (Nat.le_succ j)
    have hBhalf : C_step * ((L : ℝ) ^ 2) * (m : ℝ) ^ 2 ≤ B_base / 2 := by
      dsimp only [B_base]; linarith
    calc ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step ^ (j + 1)
        = (m : ℝ) ^ 2 * ((L : ℝ) ^ 2) ^ j * C_step ^ (j + 1) := by rw [mul_pow, hL2]
      _ ≤ ((m : ℝ) ^ 2) ^ (j + 1) * ((L : ℝ) ^ 2) ^ (j + 1) * C_step ^ (j + 1) := by
          gcongr
      _ = (C_step * ((L : ℝ) ^ 2) * (m : ℝ) ^ 2) ^ (j + 1) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (B_base / 2) ^ (j + 1) := pow_le_pow_left₀ (by positivity) hBhalf (j + 1)
  have hBpow : B_base ^ (j + 1) = Real.exp (Real.log B_base * ((j + 1 : ℕ) : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hB_pos]
  have h2pow : (B_base / 2) ^ (j + 1) = (1 / 2 : ℝ) ^ (j + 1) * B_base ^ (j + 1) := by
    rw [div_eq_mul_inv, mul_pow]; ring
  have hexp_le : Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ j)) ≤
      Real.exp (-K_rate * ((j + 1 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr; linarith
  have hcomb :
      (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step ^ (j + 1) *
        Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ j)) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    calc (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step ^ (j + 1) *
          Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ j))
        = (1 + (j : ℝ)) ^ 2 * (((m : ℝ) * (L : ℝ) ^ j) ^ 2 * C_step ^ (j + 1)) *
            Real.exp (-c_wind * ((m : ℝ) * (L : ℝ) ^ j)) := by ring
      _ ≤ Real.exp (2 * ((j + 1 : ℕ) : ℝ)) * (B_base / 2) ^ (j + 1) *
            Real.exp (-K_rate * ((j + 1 : ℕ) : ℝ)) := by
          gcongr
      _ = (1 / 2 : ℝ) ^ (j + 1) *
            Real.exp ((2 + Real.log B_base - K_rate) * ((j + 1 : ℕ) : ℝ)) := by
          rw [h2pow, hBpow]
          have : Real.exp (2 * ((j + 1 : ℕ) : ℝ)) *
              ((1 / 2 : ℝ) ^ (j + 1) * Real.exp (Real.log B_base * ((j + 1 : ℕ) : ℝ))) *
              Real.exp (-K_rate * ((j + 1 : ℕ) : ℝ)) =
            (1 / 2 : ℝ) ^ (j + 1) *
              (Real.exp (2 * ((j + 1 : ℕ) : ℝ)) * Real.exp (Real.log B_base * ((j + 1 : ℕ) : ℝ)) *
                Real.exp (-K_rate * ((j + 1 : ℕ) : ℝ))) := by ring
          rw [this, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ (1 / 2 : ℝ) ^ (j + 1) * 1 := by
          have hexp1 : Real.exp ((2 + Real.log B_base - K_rate) * ((j + 1 : ℕ) : ℝ)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hneg : 2 + Real.log B_base - K_rate ≤ 0 := by dsimp only [K_rate, B_base]; linarith
            exact mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
          exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = (1 / 2 : ℝ) ^ (j + 1) := mul_one _
  have hjk : k ≤ j + 1 := by dsimp only [j]; omega
  exact hcomb.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk)

/-- Exact printed single-edge retained kinetic energy `S_t(r)` (`v1.tex:874–882`):
`c₀ r² / 2` for good edges `r ≤ t`, and `d₀ t r` for bad edges `r > t` (`0 < d₀ < c₀ / 16`). -/
noncomputable def printedEdgeS (c0 d0 t r : ℝ) : ℝ :=
  if r ≤ t then c0 * r ^ 2 / 2 else d0 * t * r

/-- Nonnegative edge correction between `printedEdgeS c0 d0 t r` and `d0 * (initEdgeEnergy t r / 2)`:
`(c₀ - d₀) r² / 2` on good edges (`r ≤ t`) and `d₀ t² / 2` on bad edges (`r > t`). -/
noncomputable def printedEdgeCorr (c0 d0 t r : ℝ) : ℝ :=
  if r ≤ t then (c0 - d0) * r ^ 2 / 2 else d0 * t ^ 2 / 2

public lemma printedEdgeS_eq_d0_core_add_corr (c0 d0 t r : ℝ) :
    printedEdgeS c0 d0 t r = d0 * (initEdgeEnergy t r / 2) + printedEdgeCorr c0 d0 t r := by
  unfold printedEdgeS initEdgeEnergy printedEdgeCorr
  split_ifs <;> ring

public lemma printedEdgeCorr_bounds {c0 d0 t r : ℝ} (hd0 : 0 ≤ d0) (hd0_le : d0 ≤ c0)
    (ht : 0 ≤ t) :
    0 ≤ printedEdgeCorr c0 d0 t r ∧ printedEdgeCorr c0 d0 t r ≤ c0 * r ^ 2 / 2 := by
  unfold printedEdgeCorr
  split_ifs with hrt
  · constructor
    · have : 0 ≤ c0 - d0 := by linarith
      positivity
    · nlinarith [sq_nonneg r]
  · push Not at hrt
    constructor
    · positivity
    · have ht2 : t ^ 2 ≤ r ^ 2 := by nlinarith
      nlinarith

/-- Sharp printed single-edge lower bound: for `0 < d0 ≤ c0 / 2` and `0 ≤ t`,
`d0 * min (r^2) (t * r) ≤ printedEdgeS c0 d0 t r` (achieving the exact printed constant `d0`,
strictly sharper than `d0 / 2`!). -/
public lemma printedEdgeS_ge_d0_min {c0 d0 t r : ℝ} (hd0 : 0 ≤ d0) (hd0_half : d0 ≤ c0 / 2)
    (_ht : 0 ≤ t) :
    d0 * min (r ^ 2) (t * r) ≤ printedEdgeS c0 d0 t r := by
  unfold printedEdgeS
  split_ifs with hrt
  · calc d0 * min (r ^ 2) (t * r) ≤ d0 * r ^ 2 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hd0
      _ ≤ (c0 / 2) * r ^ 2 := mul_le_mul_of_nonneg_right hd0_half (sq_nonneg r)
      _ = c0 * r ^ 2 / 2 := by ring
  · calc d0 * min (r ^ 2) (t * r) ≤ d0 * (t * r) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hd0
      _ = d0 * t * r := by ring

/-- Exact `h = 0` (`ℓ₀ = √(1 - c₀) Id`) single-edge deficit between the bare chord energy `r² / 2`
and the printed kinetic energy `printedEdgeS c0 d0 t r + ((1 - c0) / 2) * (if maskOn then r² else 0)`
(`v1.tex:874–882, 1280–1286`):
- `0` on a good edge with mask on;
- `(1 - c₀) r² / 2` on a good edge with mask off;
- `r² / 2 - d₀ t r ≥ (1/2 - d₀) r²` on a bad edge (whose own mask is necessarily off)! -/
public theorem printed_h0_edge_deficit_exact {c0 d0 t r : ℝ}
    (hc0_le : c0 ≤ 1) (hd0 : 0 ≤ d0) (hd0_lt : d0 ≤ 1 / 2) (ht : 0 ≤ t)
    (maskOn : Bool) (hmask_bad : t < r → maskOn = false) :
    let E_h0 := printedEdgeS c0 d0 t r + if maskOn then (1 - c0) * r ^ 2 / 2 else 0
    (r ≤ t → maskOn = true → r ^ 2 / 2 - E_h0 = 0) ∧
    (r ≤ t → maskOn = false → r ^ 2 / 2 - E_h0 = (1 - c0) * r ^ 2 / 2) ∧
    (t < r → r ^ 2 / 2 - E_h0 = r ^ 2 / 2 - d0 * t * r) ∧
    (0 ≤ r ^ 2 / 2 - E_h0) ∧
    (t < r → (1 / 2 - d0) * r ^ 2 ≤ r ^ 2 / 2 - E_h0) := by
  intro E_h0
  have h1 : r ≤ t → maskOn = true → r ^ 2 / 2 - E_h0 = 0 := by
    intro hrt hm; dsimp only [E_h0, printedEdgeS]; simp [hrt, hm]; ring
  have h2 : r ≤ t → maskOn = false → r ^ 2 / 2 - E_h0 = (1 - c0) * r ^ 2 / 2 := by
    intro hrt hm; dsimp only [E_h0, printedEdgeS]; simp [hrt, hm]; ring
  have h3 : t < r → r ^ 2 / 2 - E_h0 = r ^ 2 / 2 - d0 * t * r := by
    intro htr
    have hnot : ¬r ≤ t := not_le.mpr htr
    have hm : maskOn = false := hmask_bad htr
    dsimp only [E_h0, printedEdgeS]; simp [hnot, hm]
  have h5 : t < r → (1 / 2 - d0) * r ^ 2 ≤ r ^ 2 / 2 - E_h0 := by
    intro htr
    rw [h3 htr]
    have htr_mul : t * r ≤ r ^ 2 := by nlinarith
    nlinarith
  have h4 : 0 ≤ r ^ 2 / 2 - E_h0 := by
    by_cases hrt : r ≤ t
    · cases hm : maskOn
      · rw [h2 hrt hm]
        have hc1 : 0 ≤ 1 - c0 := by linarith
        positivity
      · rw [h1 hrt hm]
    · have htr : t < r := lt_of_not_ge hrt
      have hge := h5 htr
      have : 0 ≤ (1 / 2 - d0) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
      linarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Exact printed arbitrary-history (`h ≥ 0`) retained kinetic energy `E_{h, t}(V)` (`v1.tex:874–882`):
`∑_e S_t(r_e) + maskedEllSq(V)` with `S_t(r) = c₀ r²/2` (`r ≤ t`) and `d₀ t r` (`r > t`). -/
noncomputable def printedHistRetainedEnergy (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (c0 d0 t : ℝ) (maskedEllSq : TorusConfig M m → ℝ) (V : TorusConfig M m) : ℝ :=
  (∑ x : TorusSite m,
    (printedEdgeS c0 d0 t (torusEdgeChord M V x (stepX m)) +
     printedEdgeS c0 d0 t (torusEdgeChord M V x (stepY m)))) + maskedEllSq V

private lemma measurable_torusEdgeChord_30b (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (x st : TorusSite m) :
    Measurable (fun V : TorusConfig M m => torusEdgeChord M V x st) := by
  unfold torusEdgeChord PCMGroupRep.chordDist
  have hfrob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
  exact (Real.continuous_sqrt.comp (hfrob.comp
    ((M.ρ_continuous.comp (continuous_apply x)).sub
      (M.ρ_continuous.comp (continuous_apply (x + st)))))).measurable

/-- Complete verification of `printedHistRetainedEnergy` (`v1.tex:874–882, 1280–1315`):
1. Measurable at every `t`;
2. Exact decomposition `d₀ * initRetainedEnergy + ∑_e printedEdgeCorr + maskedEllSq` (with the edge
   correction nonnegative and `≤ c₀ r² / 2`, costing `≤ 4 c₀ m² / H` on the small ball);
3. Exact printed uniform-in-`h` lower bound `d₀ * torusCappedChordSum M t V ≤ E_{h, t}(V)` for ALL
   `0 < d₀ ≤ c₀ / 2` (covering `0 < d₀ < c₀ / 16` verbatim!);
4. Small-ball upper bound `E_{h, t_H}(V) ≤ (4 c₀ + C_ell) * m² / H` for `H ≥ 8, P ≥ 2`. -/
public theorem printedHistRetainedEnergy_bounds (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {c0 d0 C_ell : ℝ} (hc0 : 0 < c0) (hd0 : 0 < d0) (hd0_half : d0 ≤ c0 / 2) (_hCell : 0 ≤ C_ell)
    (maskedEllSq : TorusConfig M m → ℝ) (hell_meas : Measurable maskedEllSq)
    (hell_nn : ∀ V, 0 ≤ maskedEllSq V)
    (hell_small : ∀ H > 0, ∀ V, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      maskedEllSq V ≤ C_ell * (m : ℝ) ^ 2 / H) :
    (∀ t, Measurable (printedHistRetainedEnergy M m c0 d0 t maskedEllSq)) ∧
    (∀ t V, printedHistRetainedEnergy M m c0 d0 t maskedEllSq V =
      d0 * initRetainedEnergy M m t V +
        (∑ x : TorusSite m,
          (printedEdgeCorr c0 d0 t (torusEdgeChord M V x (stepX m)) +
           printedEdgeCorr c0 d0 t (torusEdgeChord M V x (stepY m)))) + maskedEllSq V) ∧
    (∀ t ≥ 0, ∀ V, d0 * torusCappedChordSum M t V ≤
      printedHistRetainedEnergy M m c0 d0 t maskedEllSq V) ∧
    (∀ P H : ℝ, 2 ≤ P → 8 ≤ H → ∀ V, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      printedHistRetainedEnergy M m c0 d0 (terminalCutoff P H) maskedEllSq V ≤
        (4 * c0 + C_ell) * (m : ℝ) ^ 2 / H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have hm_S : Measurable (printedEdgeS c0 d0 t) := by
      unfold printedEdgeS
      exact Measurable.ite (measurableSet_Iic : MeasurableSet {r : ℝ | r ≤ t})
        ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)
        ((measurable_const.mul measurable_const).mul measurable_id)
    unfold printedHistRetainedEnergy
    exact (Finset.measurable_sum Finset.univ fun x _ =>
      (hm_S.comp (measurable_torusEdgeChord_30b M m x (stepX m))).add
        (hm_S.comp (measurable_torusEdgeChord_30b M m x (stepY m)))).add hell_meas
  · intro t V
    unfold printedHistRetainedEnergy initRetainedEnergy
    have hsum :
        (∑ x : TorusSite m,
          (printedEdgeS c0 d0 t (torusEdgeChord M V x (stepX m)) +
           printedEdgeS c0 d0 t (torusEdgeChord M V x (stepY m)))) =
        d0 * ((1 / 2 : ℝ) * ∑ x : TorusSite m,
          (initEdgeEnergy t (torusEdgeChord M V x (stepX m)) +
           initEdgeEnergy t (torusEdgeChord M V x (stepY m)))) +
        ∑ x : TorusSite m,
          (printedEdgeCorr c0 d0 t (torusEdgeChord M V x (stepX m)) +
           printedEdgeCorr c0 d0 t (torusEdgeChord M V x (stepY m))) := by
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [printedEdgeS_eq_d0_core_add_corr c0 d0 t (torusEdgeChord M V x (stepX m)),
          printedEdgeS_eq_d0_core_add_corr c0 d0 t (torusEdgeChord M V x (stepY m))]
      ring
    linarith
  · intro t ht V
    unfold printedHistRetainedEnergy torusCappedChordSum
    have hsum : d0 * ∑ x : TorusSite m,
        (min (torusEdgeChord M V x (stepX m) ^ 2) (t * torusEdgeChord M V x (stepX m)) +
         min (torusEdgeChord M V x (stepY m) ^ 2) (t * torusEdgeChord M V x (stepY m))) ≤
      ∑ x : TorusSite m,
        (printedEdgeS c0 d0 t (torusEdgeChord M V x (stepX m)) +
         printedEdgeS c0 d0 t (torusEdgeChord M V x (stepY m))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mul_add]
      exact add_le_add (printedEdgeS_ge_d0_min hd0.le hd0_half ht)
        (printedEdgeS_ge_d0_min hd0.le hd0_half ht)
    linarith [hell_nn V]
  · intro P H hP hH V hsmall
    have hH_pos : 0 < H := by linarith
    -- On the small ball, `initRetainedCover = 1` implies `initEdgeExcess = 0` on every edge,
    -- hence `printedEdgeS c0 d0 t r ≤ c0 * (initEdgeEnergy t r / 2)`! Even simpler:
    -- `printedEdgeS c0 d0 t r ≤ c0 * r² / 2` ALWAYS holds for `0 < d0 ≤ c0 / 2` and `0 ≤ t`!
    -- Wait: if `r > t`, `d0 t r < d0 r² ≤ c0 r² / 2`! So `printedEdgeS c0 d0 t r ≤ c0 * r² / 2` ALWAYS!
    -- And `init_small_ball_cover_one_and_energy_le` gives `∑ (r_x² + r_y²) / 2 = initRetainedEnergy ≤ 4 m² / H`!
    have hinit := init_small_ball_cover_one_and_energy_le M m P H 0 hP hH V hsmall
    have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
    have ht_nn : 0 ≤ terminalCutoff P H := by
      unfold terminalCutoff
      exact mul_nonneg (Real.rpow_nonneg hH_pos.le _) (Real.rpow_nonneg hlogH _)
    -- Note `initEdgeEnergy t r ≤ r²`? Even better: `printedEdgeS c0 d0 t r ≤ c0 * (initEdgeEnergy t r / 2)`?
    -- Check: if `r ≤ t`, `c0 r²/2 = c0 (r²/2)`. If `r > t`, `d0 t r ≤ (c0 / 2) t r ≤ c0 (2 t r - t²) / 2` since `t r ≤ 2 t r - t²`!
    have hS_le : ∀ r : ℝ, printedEdgeS c0 d0 (terminalCutoff P H) r ≤
        c0 * (initEdgeEnergy (terminalCutoff P H) r / 2) := fun r => by
      unfold printedEdgeS initEdgeEnergy
      split_ifs with hrt
      · linarith
      · push Not at hrt
        have h1 : terminalCutoff P H * r ≤ 2 * terminalCutoff P H * r - terminalCutoff P H ^ 2 := by
          nlinarith
        have h2 : d0 * (terminalCutoff P H * r) ≤ (c0 / 2) * (terminalCutoff P H * r) :=
          mul_le_mul_of_nonneg_right hd0_half (by nlinarith)
        have h3 : (c0 / 2) * (terminalCutoff P H * r) ≤
            (c0 / 2) * (2 * terminalCutoff P H * r - terminalCutoff P H ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        linarith
    have hsum_le :
        (∑ x : TorusSite m,
          (printedEdgeS c0 d0 (terminalCutoff P H) (torusEdgeChord M V x (stepX m)) +
           printedEdgeS c0 d0 (terminalCutoff P H) (torusEdgeChord M V x (stepY m)))) ≤
        c0 * initRetainedEnergy M m (terminalCutoff P H) V := by
      unfold initRetainedEnergy
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hx := hS_le (torusEdgeChord M V x (stepX m))
      have hy := hS_le (torusEdgeChord M V x (stepY m))
      linarith
    have h3 := hell_small H hH_pos V hsmall
    have h4 : c0 * initRetainedEnergy M m (terminalCutoff P H) V ≤ c0 * (4 * (m : ℝ) ^ 2 / H) :=
      mul_le_mul_of_nonneg_left hinit.2 hc0.le
    unfold printedHistRetainedEnergy
    have hrew : c0 * (4 * (m : ℝ) ^ 2 / H) + C_ell * (m : ℝ) ^ 2 / H =
        (4 * c0 + C_ell) * (m : ℝ) ^ 2 / H := by ring
    linarith

end PCMMassGap
