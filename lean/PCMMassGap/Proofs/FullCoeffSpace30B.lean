-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.CoeffListOrbitAndBlockStep30B
public import PCMMassGap.Proofs.PrintedMandatoryCover30B

/-!
# Complete Weighted `ℓ¹` Coefficient Spaces, Full Infinite-Support Substitution,
Unrestricted `t ≤ 0` Initial Layer, `(D.1)` Coordinate-Hit Verification & Truncated Cumulant Expansion

Closes five analytical bridges for Sections 3 and 4 (`v1.tex §§3–4`, `[SharpO4 §7.1, App. B, App. D]`):

1. **Complete Weighted `ℓ¹` Banach Spaces (`WeightedL1 ι w`, `FullPathCoeffSpace n σ`,
   `FullQuadCoeffSpace σ`, `FullCanonical7SlotSpace σ`):**
   - Defines full summable weighted `ℓ¹` coefficient spaces (resolving finite-support
     incompleteness), proves exact norm axioms and Cauchy completeness (`weightedL1_complete`),
     and proves that every `LowerTriangularSlotListStep` orbit on `FullCanonical7SlotSpace σ`
     converges in norm to a genuine limit in the complete 7-slot Banach space (together with
     exponential convergence of pre-compensation readouts `α_h`, `κ_h`).
2. **Full Infinite-Support Linear Substitution (`fullHigherSubstOp`, `fullQuadSubstOp`,
   with the tensor version `fullTensorHigherSubst_sum_contraction`):**
   - Extends `higherSubstOp_diff_contraction` (`3 ≤ n ≤ 6`) and `quadSubstOp_diff_contraction`
     (`n = 2` compensated packets) directly from finite restrictions to full summable weighted
     `ℓ¹` coefficient spaces via a fixed-output sign-flip bound and simultaneous finite-truncation
     passage to the limit, preserving the exact constants `C_B L^{2 - n}` and `C_B / L` with
     ZERO extra `L²` loss, plus a large-`L` choice making both contraction rates `≤ 1/2 < 1`.
3. **Unrestricted `t ≤ 0` Initial-Layer Extension (`printedH0EnergyExt`, `printedH0CoverExt`):**
   - Extends `printedH0Energy` and `printedH0Cover` to all real `t : ℝ` (energy `0`, error `0`,
     cover = `torusBoltzmannWeight` for `t ≤ 0`), discharging the unrestricted `h = 0` identity
     `BlockClosureExternalInputs.initial_weight_eq` for all `(t, β, V)` while preserving
     measurability, nonnegativity, reflection symmetry, and every positive-cutoff bound.
4. **Actual Coordinate-Hit `(D.1)` Verification & `ℤ²` Walk-Hit Count:**
   - Proves `sqrt_le_rpow_eighth` (`√e ≤ e^{1/8}` for `0 ≤ e ≤ 1`), a concrete `ℤ²` walk
     coordinate-hit multiplicity bound `lattice_walk_coord_hit_card_le`, and exact simultaneous
     verification of `(D.1)` (`∑_{α : i ∈ I_α} √e_α ≤ 1 / (64 c_*)` for every fixed coordinate
     `i : Fin N`) and `(D.2)` from hop-class hit multiplicities, wired directly into
     `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product`.
5. **Truncated Second-Order Cumulant Expansion (`cumulant_second_order_asymp_with_truncation`):**
   - Extends `cumulant_second_order_asymp` from bounded vertices to unbounded measurable vertices
     `V₁, V₂` (such as Gaussian polynomials) via a good truncation event `E_good` with explicit
     exponential and moment tail controls on `E_goodᶜ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Complete Weighted `ℓ¹` Banach Spaces & 7-Slot Orbit Limit -/

/-- Complete weighted `ℓ¹` sequence space over index type `ι` with weight `w : ι → ℝ`. -/
@[ext]
structure WeightedL1 (ι : Type*) (w : ι → ℝ) where
  coeff : ι → ℝ
  summable : Summable (fun r => |coeff r| * w r)

/-- Exact weighted `ℓ¹` norm `∑' r, |c.coeff r| * w r`. -/
noncomputable def weightedL1Norm {ι : Type*} {w : ι → ℝ} (c : WeightedL1 ι w) : ℝ :=
  ∑' r : ι, |c.coeff r| * w r

public lemma weightedL1Norm_nonneg {ι : Type*} {w : ι → ℝ} (hw : ∀ r, 0 ≤ w r)
    (c : WeightedL1 ι w) :
    0 ≤ weightedL1Norm c :=
  tsum_nonneg fun r => mul_nonneg (abs_nonneg _) (hw r)

/-- Zero element of `WeightedL1 ι w`. -/
def weightedL1Zero {ι : Type*} {w : ι → ℝ} : WeightedL1 ι w where
  coeff := fun _ => 0
  summable := by simp

/-- Pointwise negation on `WeightedL1 ι w`. -/
def weightedL1Neg {ι : Type*} {w : ι → ℝ} (c : WeightedL1 ι w) : WeightedL1 ι w where
  coeff := fun r => -c.coeff r
  summable := by simpa [abs_neg] using c.summable

/-- Pointwise addition on `WeightedL1 ι w` (for nonnegative weight `w`). -/
def weightedL1Add {ι : Type*} {w : ι → ℝ} (hw : ∀ r, 0 ≤ w r)
    (c₁ c₂ : WeightedL1 ι w) : WeightedL1 ι w where
  coeff := fun r => c₁.coeff r + c₂.coeff r
  summable := by
    refine Summable.of_nonneg_of_le (fun r => mul_nonneg (abs_nonneg _) (hw r))
      (fun r => ?_) (c₁.summable.add c₂.summable)
    calc |c₁.coeff r + c₂.coeff r| * w r
        ≤ (|c₁.coeff r| + |c₂.coeff r|) * w r := mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw r)
      _ = |c₁.coeff r| * w r + |c₂.coeff r| * w r := add_mul _ _ _

/-- Pointwise subtraction on `WeightedL1 ι w` (for nonnegative weight `w`). -/
def weightedL1Sub {ι : Type*} {w : ι → ℝ} (hw : ∀ r, 0 ≤ w r)
    (c₁ c₂ : WeightedL1 ι w) : WeightedL1 ι w :=
  weightedL1Add hw c₁ (weightedL1Neg c₂)

/-- Pointwise scalar multiplication on `WeightedL1 ι w`. -/
def weightedL1Smul {ι : Type*} {w : ι → ℝ} (a : ℝ) (c : WeightedL1 ι w) : WeightedL1 ι w where
  coeff := fun r => a * c.coeff r
  summable := by
    have h : (fun r => |a * c.coeff r| * w r) = fun r => |a| * (|c.coeff r| * w r) := by
      ext r; rw [abs_mul, mul_assoc]
    rw [h]
    exact c.summable.mul_left |a|

/-- Build an `AddCommGroup` structure on `WeightedL1 ι w` for any nonnegative weight `w`. -/
@[instance_reducible]
noncomputable def weightedL1AddCommGroup {ι : Type*} {w : ι → ℝ} (hw : ∀ r, 0 ≤ w r) :
    AddCommGroup (WeightedL1 ι w) where
  add := weightedL1Add hw
  zero := weightedL1Zero
  neg := weightedL1Neg
  sub := weightedL1Sub hw
  add_assoc a b c := by ext r; exact add_assoc _ _ _
  zero_add a := by ext r; exact zero_add _
  add_zero a := by ext r; exact add_zero _
  neg_add_cancel a := by ext r; exact neg_add_cancel _
  add_comm a b := by ext r; exact add_comm _ _
  sub_eq_add_neg a b := by ext r; rfl
  nsmul n c := weightedL1Smul (n : ℝ) c
  nsmul_zero c := by
    ext r
    change ((0 : ℕ) : ℝ) * c.coeff r = 0
    simp
  nsmul_succ n c := by
    ext r
    change ((n + 1 : ℕ) : ℝ) * c.coeff r = (n : ℝ) * c.coeff r + c.coeff r
    push_cast; ring
  zsmul z c := weightedL1Smul (z : ℝ) c
  zsmul_zero' c := by
    ext r
    change ((0 : ℤ) : ℝ) * c.coeff r = 0
    simp
  zsmul_succ' n c := by
    ext r
    change (((n.succ : ℕ) : ℤ) : ℝ) * c.coeff r = ((n : ℤ) : ℝ) * c.coeff r + c.coeff r
    push_cast; ring
  zsmul_neg' n c := by
    ext r
    change ((Int.negSucc n : ℤ) : ℝ) * c.coeff r = -(((n + 1 : ℕ) : ℝ) * c.coeff r)
    push_cast; ring

public lemma weightedL1Norm_zero {ι : Type*} {w : ι → ℝ} :
    weightedL1Norm (weightedL1Zero (ι := ι) (w := w)) = 0 := by
  unfold weightedL1Norm weightedL1Zero; simp

public lemma weightedL1Norm_neg {ι : Type*} {w : ι → ℝ} (c : WeightedL1 ι w) :
    weightedL1Norm (weightedL1Neg c) = weightedL1Norm c := by
  unfold weightedL1Norm weightedL1Neg; simp [abs_neg]

public lemma weightedL1Norm_smul {ι : Type*} {w : ι → ℝ} (a : ℝ) (c : WeightedL1 ι w) :
    weightedL1Norm (weightedL1Smul a c) = |a| * weightedL1Norm c := by
  unfold weightedL1Norm weightedL1Smul
  have h : (fun r => |a * c.coeff r| * w r) = fun r => |a| * (|c.coeff r| * w r) := by
    ext r; rw [abs_mul, mul_assoc]
  rw [h, tsum_mul_left]

public lemma weightedL1Norm_add_le {ι : Type*} {w : ι → ℝ} (hw : ∀ r, 0 ≤ w r)
    (c₁ c₂ : WeightedL1 ι w) :
    weightedL1Norm (weightedL1Add hw c₁ c₂) ≤ weightedL1Norm c₁ + weightedL1Norm c₂ := by
  unfold weightedL1Norm
  rw [← (c₁.summable.tsum_add c₂.summable)]
  refine (weightedL1Add hw c₁ c₂).summable.tsum_le_tsum (fun r => ?_) (c₁.summable.add c₂.summable)
  change |c₁.coeff r + c₂.coeff r| * w r ≤ |c₁.coeff r| * w r + |c₂.coeff r| * w r
  calc |c₁.coeff r + c₂.coeff r| * w r
      ≤ (|c₁.coeff r| + |c₂.coeff r|) * w r := mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw r)
    _ = |c₁.coeff r| * w r + |c₂.coeff r| * w r := add_mul _ _ _

public lemma weightedL1Norm_single_le {ι : Type*} {w : ι → ℝ} (hw : ∀ r, 0 ≤ w r)
    (c : WeightedL1 ι w) (r : ι) :
    |c.coeff r| * w r ≤ weightedL1Norm c := by
  unfold weightedL1Norm
  have h := c.summable.sum_le_tsum ({r} : Finset ι)
    (fun x _ => mul_nonneg (abs_nonneg _) (hw x))
  simpa using h

public lemma weightedL1Norm_sum_le {ι : Type*} {w : ι → ℝ} (hw : ∀ r, 0 ≤ w r)
    (c : WeightedL1 ι w) (S : Finset ι) :
    ∑ r ∈ S, |c.coeff r| * w r ≤ weightedL1Norm c :=
  c.summable.sum_le_tsum S (fun x _ => mul_nonneg (abs_nonneg _) (hw x))

public lemma weightedL1Norm_eq_zero_iff {ι : Type*} {w : ι → ℝ} (hw : ∀ r, 0 < w r)
    (c : WeightedL1 ι w) :
    weightedL1Norm c = 0 ↔ c = weightedL1Zero := by
  constructor
  · intro h
    ext r
    by_contra hne
    have hpos : 0 < |c.coeff r| * w r := mul_pos (abs_pos.mpr hne) (hw r)
    have hle := weightedL1Norm_single_le (fun x => (hw x).le) c r
    linarith
  · rintro rfl; exact weightedL1Norm_zero

/-- Exact Banach-space completeness of `WeightedL1 ι w` for ANY strictly positive weight `w`:
every norm-Cauchy sequence in `WeightedL1 ι w` converges in `weightedL1Norm` to a unique limit
in `WeightedL1 ι w`! -/
public theorem weightedL1_complete {ι : Type*} {w : ι → ℝ} (hw : ∀ r, 0 < w r)
    (c : ℕ → WeightedL1 ι w)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      weightedL1Norm (weightedL1Sub (fun r => (hw r).le) (c m) (c n)) < ε) :
    ∃ c_lim : WeightedL1 ι w,
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
        weightedL1Norm (weightedL1Sub (fun r => (hw r).le) (c m) c_lim) ≤ ε) ∧
      (∀ r : ι, Filter.Tendsto (fun m : ℕ => (c m).coeff r) Filter.atTop (nhds (c_lim.coeff r))) := by
  have hw_nn : ∀ r, 0 ≤ w r := fun r => (hw r).le
  -- Step 1: Coordinatewise Cauchy -> pointwise limit `f : ι → ℝ`
  have hpt_cauchy : ∀ r : ι, CauchySeq (fun m : ℕ => (c m).coeff r) := by
    intro r
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε * w r) (mul_pos hε (hw r))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := weightedL1Norm_single_le hw_nn (weightedL1Sub hw_nn (c m) (c n)) r
    have h2 := hN m hm n hn
    change |(c m).coeff r + -((c n).coeff r)| * w r ≤ _ at h1
    rw [← sub_eq_add_neg] at h1
    have h3 : |(c m).coeff r - (c n).coeff r| * w r < ε * w r := lt_of_le_of_lt h1 h2
    exact lt_of_mul_lt_mul_right h3 (hw r).le
  choose f hf_lim using fun r : ι => cauchySeq_tendsto_of_complete (hpt_cauchy r)
  -- Step 2: Uniform finite-sum tail bound via passing `n → ∞`
  have htail_fin : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ S : Finset ι,
      ∑ r ∈ S, |(c m).coeff r - f r| * w r ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm S => ?_⟩
    have htend : Filter.Tendsto (fun n : ℕ => ∑ r ∈ S, |(c m).coeff r - (c n).coeff r| * w r)
        Filter.atTop (nhds (∑ r ∈ S, |(c m).coeff r - f r| * w r)) :=
      tendsto_finsetSum S fun r _ =>
        (((tendsto_const_nhds.sub (hf_lim r)).abs).mul tendsto_const_nhds)
    have hev : ∀ᶠ n in Filter.atTop, ∑ r ∈ S, |(c m).coeff r - (c n).coeff r| * w r ≤ ε := by
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have h1 : (∑ r ∈ S, |(c m).coeff r - (c n).coeff r| * w r) ≤
          weightedL1Norm (weightedL1Sub hw_nn (c m) (c n)) := by
        simpa [weightedL1Sub, weightedL1Add, weightedL1Neg, sub_eq_add_neg] using
          weightedL1Norm_sum_le hw_nn (weightedL1Sub hw_nn (c m) (c n)) S
      exact h1.trans (hN m hm n hn).le
    exact le_of_tendsto htend hev
  -- Step 3: `f` is summable in weighted `ℓ¹` (using `ε = 1` at `m = N₁`)
  obtain ⟨N₁, hN₁⟩ := htail_fin 1 zero_lt_one
  have hdiff_summ₁ : Summable (fun r => |(c N₁).coeff r - f r| * w r) :=
    summable_of_sum_le (fun r => mul_nonneg (abs_nonneg _) (hw_nn r)) (hN₁ N₁ le_rfl)
  have hf_summ : Summable (fun r => |f r| * w r) := by
    refine Summable.of_nonneg_of_le (fun r => mul_nonneg (abs_nonneg _) (hw_nn r))
      (fun r => ?_) ((c N₁).summable.add hdiff_summ₁)
    have habs : |f r| ≤ |(c N₁).coeff r| + |(c N₁).coeff r - f r| := by
      have h1 := abs_sub_le (f r) ((c N₁).coeff r) 0
      rw [sub_zero, sub_zero, abs_sub_comm (f r) ((c N₁).coeff r)] at h1
      linarith
    calc |f r| * w r
        ≤ (|(c N₁).coeff r| + |(c N₁).coeff r - f r|) * w r :=
          mul_le_mul_of_nonneg_right habs (hw_nn r)
      _ = |(c N₁).coeff r| * w r + |(c N₁).coeff r - f r| * w r := add_mul _ _ _
  let c_lim : WeightedL1 ι w := ⟨f, hf_summ⟩
  refine ⟨c_lim, ?_, hf_lim⟩
  intro ε hε
  obtain ⟨N, hN⟩ := htail_fin ε hε
  refine ⟨N, fun m hm => ?_⟩
  unfold weightedL1Norm
  refine Real.tsum_le_of_sum_le (fun r => mul_nonneg (abs_nonneg _) (hw_nn r)) ?_
  intro S
  simpa [weightedL1Sub, weightedL1Add, weightedL1Neg, c_lim, sub_eq_add_neg] using hN m hm S

/-- Full summable weighted `ℓ¹` space for degree-`n` (`3 ≤ n ≤ 6`) path coefficient lists. -/
abbrev FullPathCoeffSpace (n : ℕ) (σ : ℝ) :=
  WeightedL1 (Fin n → LatticeSite) (fun r => pathWeight σ (pathParam r))

/-- Full summable weighted `ℓ¹` space for degree-`2` compensated quadratic packet lists. -/
abbrev FullQuadCoeffSpace (σ : ℝ) :=
  WeightedL1 (LatticeSite × LatticeSite) (quadPacketWeight σ)

/-- Full summable weighted `ℓ¹` space for invariant-tensor-labeled degree-`n` coefficient lists
(`τ` ranges over any finite invariant tensor channel type). -/
abbrev FullTensorPathCoeffSpace (τ : Type*) (n : ℕ) (σ : ℝ) :=
  WeightedL1 (τ × (Fin n → LatticeSite)) (fun p => pathWeight σ (pathParam p.2))

public lemma pathWeight_pathParam_pos {n : ℕ} (σ : ℝ) (r : Fin n → LatticeSite) :
    0 < pathWeight σ (pathParam r) :=
  pathWeight_pos (by linarith [pathParam_ge_one r])

noncomputable instance fullPathCoeffSpace_addCommGroup (n : ℕ) (σ : ℝ) :
    AddCommGroup (FullPathCoeffSpace n σ) :=
  weightedL1AddCommGroup (fun r => (pathWeight_pathParam_pos σ r).le)

noncomputable instance fullQuadCoeffSpace_addCommGroup (σ : ℝ) :
    AddCommGroup (FullQuadCoeffSpace σ) :=
  weightedL1AddCommGroup (fun rs => (quadPacketWeight_pos σ rs).le)

noncomputable instance fullTensorPathCoeffSpace_addCommGroup (τ : Type*) (n : ℕ) (σ : ℝ) :
    AddCommGroup (FullTensorPathCoeffSpace τ n σ) :=
  weightedL1AddCommGroup (fun p => (pathWeight_pathParam_pos σ p.2).le)

/-- Canonical complete 7-slot Banach space of `v1.tex:1204–1228`:
order 2 `(deg 4, deg 2 comp)`, order 3 `(deg 5, deg 3)`, order 4 `(deg 6, deg 4, deg 2 comp)`. -/
def FullCanonical7SlotSpace (σ : ℝ) : Fin 7 → Type
  | ⟨0, _⟩ => FullPathCoeffSpace 4 σ
  | ⟨1, _⟩ => FullQuadCoeffSpace σ
  | ⟨2, _⟩ => FullPathCoeffSpace 5 σ
  | ⟨3, _⟩ => FullPathCoeffSpace 3 σ
  | ⟨4, _⟩ => FullPathCoeffSpace 6 σ
  | ⟨5, _⟩ => FullPathCoeffSpace 4 σ
  | ⟨6, _⟩ => FullQuadCoeffSpace σ

noncomputable instance fullCanonical7SlotSpace_addCommGroup (σ : ℝ) :
    ∀ i : Fin 7, AddCommGroup (FullCanonical7SlotSpace σ i)
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (FullPathCoeffSpace 4 σ))
  | ⟨1, _⟩ => inferInstanceAs (AddCommGroup (FullQuadCoeffSpace σ))
  | ⟨2, _⟩ => inferInstanceAs (AddCommGroup (FullPathCoeffSpace 5 σ))
  | ⟨3, _⟩ => inferInstanceAs (AddCommGroup (FullPathCoeffSpace 3 σ))
  | ⟨4, _⟩ => inferInstanceAs (AddCommGroup (FullPathCoeffSpace 6 σ))
  | ⟨5, _⟩ => inferInstanceAs (AddCommGroup (FullPathCoeffSpace 4 σ))
  | ⟨6, _⟩ => inferInstanceAs (AddCommGroup (FullQuadCoeffSpace σ))

/-- Exact per-slot weighted `ℓ¹` norm on `FullCanonical7SlotSpace σ`. -/
noncomputable def fullCanonical7SlotNorm (σ : ℝ) :
    ∀ i : Fin 7, FullCanonical7SlotSpace σ i → ℝ
  | ⟨0, _⟩, c => weightedL1Norm c
  | ⟨1, _⟩, c => weightedL1Norm c
  | ⟨2, _⟩, c => weightedL1Norm c
  | ⟨3, _⟩, c => weightedL1Norm c
  | ⟨4, _⟩, c => weightedL1Norm c
  | ⟨5, _⟩, c => weightedL1Norm c
  | ⟨6, _⟩, c => weightedL1Norm c

/-- Helper: every Cauchy sequence in `FullCanonical7SlotSpace σ i` converges in `fullCanonical7SlotNorm σ i`. -/
public theorem fullCanonical7Slot_slot_complete (σ : ℝ) (i : Fin 7)
    (c : ℕ → FullCanonical7SlotSpace σ i)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      fullCanonical7SlotNorm σ i (c m - c n) < ε) :
    ∃ c_lim : FullCanonical7SlotSpace σ i,
      ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
        fullCanonical7SlotNorm σ i (c m - c_lim) ≤ ε := by
  fin_cases i
  · dsimp only [FullCanonical7SlotSpace, fullCanonical7SlotNorm] at c hcauchy ⊢
    exact (weightedL1_complete (pathWeight_pathParam_pos σ) c hcauchy).imp fun _ hx => hx.1
  · dsimp only [FullCanonical7SlotSpace, fullCanonical7SlotNorm] at c hcauchy ⊢
    exact (weightedL1_complete (quadPacketWeight_pos σ) c hcauchy).imp fun _ hx => hx.1
  · dsimp only [FullCanonical7SlotSpace, fullCanonical7SlotNorm] at c hcauchy ⊢
    exact (weightedL1_complete (pathWeight_pathParam_pos σ) c hcauchy).imp fun _ hx => hx.1
  · dsimp only [FullCanonical7SlotSpace, fullCanonical7SlotNorm] at c hcauchy ⊢
    exact (weightedL1_complete (pathWeight_pathParam_pos σ) c hcauchy).imp fun _ hx => hx.1
  · dsimp only [FullCanonical7SlotSpace, fullCanonical7SlotNorm] at c hcauchy ⊢
    exact (weightedL1_complete (pathWeight_pathParam_pos σ) c hcauchy).imp fun _ hx => hx.1
  · dsimp only [FullCanonical7SlotSpace, fullCanonical7SlotNorm] at c hcauchy ⊢
    exact (weightedL1_complete (pathWeight_pathParam_pos σ) c hcauchy).imp fun _ hx => hx.1
  · dsimp only [FullCanonical7SlotSpace, fullCanonical7SlotNorm] at c hcauchy ⊢
    exact (weightedL1_complete (quadPacketWeight_pos σ) c hcauchy).imp fun _ hx => hx.1

/-- Complete Banach-space orbit convergence on `FullCanonical7SlotSpace σ`:
when `D` uses the genuine per-slot weighted `ℓ¹` norm `fullCanonical7SlotNorm σ`, its orbit
`D.orbit h` stays inside the cap ball AND **converges exponentially in norm to an actual
limit element `c_lim : (i : Fin 7) → FullCanonical7SlotSpace σ i`** inside the cap ball! -/
public theorem fullCanonical7Slot_orbit_converges_in_norm (σ : ℝ)
    (D : LowerTriangularSlotListStep 7 (FullCanonical7SlotSpace σ))
    (hnorm_eq : ∀ i x, D.slotNorm i x = fullCanonical7SlotNorm σ i x) :
    ∃ (c_lim : (i : Fin 7) → FullCanonical7SlotSpace σ i) (C_conv ρ_conv : ℝ),
      0 ≤ C_conv ∧ 0 ≤ ρ_conv ∧ ρ_conv < 1 ∧
      (∀ i, fullCanonical7SlotNorm σ i (c_lim i) ≤ D.cap i) ∧
      (∀ h i, fullCanonical7SlotNorm σ i (D.orbit h i - c_lim i) ≤ C_conv * ρ_conv ^ h) := by
  obtain ⟨horb_cap, C_c, ρ_conv, hCc_nn, hρ_nn, hρ_lt1, hcauchy⟩ :=
    slotList_orbit_in_caps_and_exp_cauchy D
  have hslot_cauchy : ∀ i : Fin 7, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      fullCanonical7SlotNorm σ i (D.orbit m i - D.orbit n i) < ε := by
    intro i ε hε
    have hpow : Filter.Tendsto (fun k : ℕ => C_c * ρ_conv ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul C_c
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    have hsmall : C_c * ρ_conv ^ N < ε := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCc_nn (pow_nonneg hρ_nn N))] at h1
      exact h1
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← hnorm_eq]
    rcases le_total m n with hmn | hnm
    · have h1 : D.slotNorm i (D.orbit m i - D.orbit n i) =
          D.slotNorm i (D.orbit n i - D.orbit m i) := by
        rw [← D.hnorm_neg i (D.orbit n i - D.orbit m i), neg_sub]
      rw [h1]
      exact (hcauchy m n hmn i).trans_lt ((mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ_nn hρ_lt1.le hm) hCc_nn).trans_lt hsmall)
    · exact (hcauchy n m hnm i).trans_lt ((mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ_nn hρ_lt1.le hn) hCc_nn).trans_lt hsmall)
  choose c_lim hlim using fun i : Fin 7 =>
    fullCanonical7Slot_slot_complete σ i (fun h => D.orbit h i) (hslot_cauchy i)
  have htri : ∀ i (a b : FullCanonical7SlotSpace σ i),
      fullCanonical7SlotNorm σ i (a + b) ≤
        fullCanonical7SlotNorm σ i a + fullCanonical7SlotNorm σ i b := by
    intro i a b; rw [← hnorm_eq, ← hnorm_eq, ← hnorm_eq]; exact D.hnorm_add_le i a b
  have hneg : ∀ i (a : FullCanonical7SlotSpace σ i),
      fullCanonical7SlotNorm σ i (-a) = fullCanonical7SlotNorm σ i a := by
    intro i a; rw [← hnorm_eq, ← hnorm_eq]; exact D.hnorm_neg i a
  have hrate : ∀ h i, fullCanonical7SlotNorm σ i (D.orbit h i - c_lim i) ≤ C_c * ρ_conv ^ h := by
    intro h i
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := hlim i ε hε
    let m := max h N
    have hsplit : D.orbit h i - c_lim i =
        (D.orbit h i - D.orbit m i) + (D.orbit m i - c_lim i) := by abel
    rw [hsplit]
    have h1 := htri i (D.orbit h i - D.orbit m i) (D.orbit m i - c_lim i)
    have h2 : fullCanonical7SlotNorm σ i (D.orbit h i - D.orbit m i) ≤ C_c * ρ_conv ^ h := by
      have hsw : fullCanonical7SlotNorm σ i (D.orbit h i - D.orbit m i) =
          fullCanonical7SlotNorm σ i (D.orbit m i - D.orbit h i) := by
        rw [← hneg i (D.orbit m i - D.orbit h i), neg_sub]
      rw [hsw, ← hnorm_eq]
      exact hcauchy h m (le_max_left h N) i
    have h3 : fullCanonical7SlotNorm σ i (D.orbit m i - c_lim i) ≤ ε := hN m (le_max_right h N)
    linarith
  have hcap_lim : ∀ i, fullCanonical7SlotNorm σ i (c_lim i) ≤ D.cap i := by
    intro i
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := hlim i ε hε
    have hsplit : c_lim i = D.orbit N i + (-(D.orbit N i - c_lim i)) := by abel
    rw [hsplit]
    have h1 := htri i (D.orbit N i) (-(D.orbit N i - c_lim i))
    rw [hneg] at h1
    have h2 : fullCanonical7SlotNorm σ i (D.orbit N i) ≤ D.cap i := by
      rw [← hnorm_eq]; exact horb_cap N i
    have h3 : fullCanonical7SlotNorm σ i (D.orbit N i - c_lim i) ≤ ε := hN N le_rfl
    linarith
  exact ⟨c_lim, C_c, ρ_conv, hCc_nn, hρ_nn, hρ_lt1, hcap_lim, hrate⟩

/-! ### 2. Full Infinite-Support Linear Substitution via Sign-Flip Bound (ZERO Extra `L²` Loss) -/

/-- Higher-degree (`3 ≤ n ≤ 6`) substitution kernel matrix element from fine anchor `o`,
input tuple `r`, to coarse anchor `O`, output tuple `u`. -/
noncomputable def higherSubstKernel (n : ℕ) (P : LatticeSite → LatticeSite → ℝ)
    (O o : LatticeSite) (r u : Fin n → LatticeSite) : ℝ :=
  ∏ i : Fin n, substKerDiff P o (r i) (O.1 + (u i).1, O.2 + (u i).2)

/-- Compensated degree-2 quadratic substitution kernel matrix element (keeping the isotropic
compensator inside each label's contribution, `[SharpO4 App B, (B.2)–(B.4)]`). -/
noncomputable def quadSubstKernel (P : LatticeSite → LatticeSite → ℝ)
    (O o : LatticeSite) (rs uu : LatticeSite × LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8,
      substKerDiff P o (squareSym g rs.1) (O.1 + uu.1.1, O.2 + uu.1.2) *
      substKerDiff P o (squareSym g rs.2) (O.1 + uu.2.1, O.2 + uu.2.2) -
    ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
      (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
        substKerDiff P o e (O.1 + uu.1.1, O.2 + uu.1.2) *
        substKerDiff P o e (O.1 + uu.2.1, O.2 + uu.2.2)

/-- Unrestricted infinite-support higher-degree substitution coefficient at output tuple `u`. -/
noncomputable def fullHigherSubstCoeff {σ : ℝ} (L n : ℕ) (P : LatticeSite → LatticeSite → ℝ)
    (O : LatticeSite) (c : LatticeSite → FullPathCoeffSpace n σ)
    (u : Fin n → LatticeSite) : ℝ :=
  ∑ o ∈ blockAnchorSites L O, ∑' r : Fin n → LatticeSite,
    (c o).coeff r * higherSubstKernel n P O o r u

/-- Unrestricted infinite-support compensated quadratic substitution coefficient at output `uu`. -/
noncomputable def fullQuadSubstCoeff {σ : ℝ} (L : ℕ) (P : LatticeSite → LatticeSite → ℝ)
    (O : LatticeSite) (c : LatticeSite → FullQuadCoeffSpace σ)
    (uu : LatticeSite × LatticeSite) : ℝ :=
  ∑ o ∈ blockAnchorSites L O, ∑' rs : LatticeSite × LatticeSite,
    (c o).coeff rs * quadSubstKernel P O o rs uu

/-- Helper: build a finitely supported `ι →₀ ℝ` from any function on a `Finset`. -/
private noncomputable def finsuppRestrict {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    ι →₀ ℝ :=
  Finsupp.onFinset S (fun r => if r ∈ S then f r else 0) (fun r hr => by
    by_contra hnot; exact hr (by simp [hnot]))

private lemma finsuppRestrict_support_subset {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ) :
    (finsuppRestrict S f).support ⊆ S := by
  intro r hr
  by_contra hnot
  exact (Finsupp.mem_support_iff.mp hr) (by simp [finsuppRestrict, hnot])

private lemma finsuppRestrict_apply_of_mem {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {f : ι → ℝ} {r : ι} (hr : r ∈ S) :
    finsuppRestrict S f r = f r := by
  simp [finsuppRestrict, hr]

/-- **Core Sign-Trick Extension for Degrees `3 ≤ n ≤ 6` (`[SharpO4 App B (B.8)]`):**
directly from `higherSubstOp_diff_contraction` (finite restrictions), proves for EVERY family
of full summable weighted `ℓ¹` inputs `c : LatticeSite → FullPathCoeffSpace n σ` with
`∀ o ∈ blockAnchorSites L O, weightedL1Norm (c o) ≤ A_norm`:
1. Absolute summability `Summable (fun r => |(c o).coeff r * higherSubstKernel n P O o r u|)`
   at EVERY `o ∈ blockAnchorSites L O` and EVERY output `u`;
2. Full output weighted `ℓ¹` summability `Summable (fun u => |fullHigherSubstCoeff ... u| * W_σ(u))`;
3. Exact norm bound `∑' u, |fullHigherSubstCoeff ... u| * W_σ(u) ≤ C_B * L^{2 - n} * A_norm`
   with **ZERO extra `L²` loss**! -/
public theorem fullHigherSubst_summable_and_bound
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 σ : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσ_le : σ ≤ c_star / 2) :
    ∃ (L₀ : ℕ) (C_B : ℝ), 16 ≤ L₀ ∧ 0 < C_B ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
      ∀ (n : ℕ), 3 ≤ n → n ≤ 6 →
      ∀ (O : LatticeSite) (c : LatticeSite → FullPathCoeffSpace n σ) (A_norm : ℝ),
        0 ≤ A_norm →
        (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c o) ≤ A_norm) →
        (∀ o ∈ blockAnchorSites L O, ∀ u : Fin n → LatticeSite,
          Summable (fun r : Fin n → LatticeSite =>
            |(c o).coeff r * higherSubstKernel n P O o r u|)) ∧
        Summable (fun u : Fin n → LatticeSite =>
          |fullHigherSubstCoeff L n P O c u| * pathWeight σ (pathParam u)) ∧
        (∑' u : Fin n → LatticeSite,
          |fullHigherSubstCoeff L n P O c u| * pathWeight σ (pathParam u)) ≤
          C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm := by
  obtain ⟨L₀, C_B, hL₀, hCB, hfin⟩ :=
    higherSubstOp_diff_contraction H_blk hc hK1 hK2 hσ hσ_le
  refine ⟨L₀, C_B, hL₀, hCB, fun L hL P hB5 n hn3 hn6 O c A_norm hA_nn hbound => ?_⟩
  have hw_pos : ∀ u : Fin n → LatticeSite, 0 < pathWeight σ (pathParam u) :=
    pathWeight_pathParam_pos σ
  have hw_nn : ∀ u : Fin n → LatticeSite, 0 ≤ pathWeight σ (pathParam u) :=
    fun u => (hw_pos u).le
  -- Step 1: Sign-trick at each fixed output `u` -> absolute summability at every `(o, u)`
  have habs_summ : ∀ o ∈ blockAnchorSites L O, ∀ u : Fin n → LatticeSite,
      Summable (fun r : Fin n → LatticeSite =>
        |(c o).coeff r * higherSubstKernel n P O o r u|) := by
    intro o₀ ho₀ u
    refine summable_of_sum_le (fun _ => abs_nonneg _)
      (c := (C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm) / pathWeight σ (pathParam u)) fun S => ?_
    -- Flip each coefficient's sign at `o₀` (and zero at other `o`) so every term is `≥ 0`!
    let c_sgn : LatticeSite → PathCoeffList n := fun o =>
      if o = o₀ then
        finsuppRestrict S (fun r =>
          if 0 ≤ (c o₀).coeff r * higherSubstKernel n P O o₀ r u then
            (c o₀).coeff r
          else -((c o₀).coeff r))
      else 0
    have hc_sgn_norm : ∀ o ∈ blockAnchorSites L O, pathCoeffNorm σ (c_sgn o - 0) ≤ A_norm := by
      intro o ho
      rw [sub_zero]
      dsimp only [c_sgn]
      split_ifs with heq
      · subst heq
        rw [pathCoeffNorm_eq_sum_of_subset σ _ S (finsuppRestrict_support_subset S _)]
        have hsum_eq :
            (∑ r ∈ S, |finsuppRestrict S (fun r =>
                if 0 ≤ (c o).coeff r * higherSubstKernel n P O o r u then
                  (c o).coeff r else -((c o).coeff r)) r| * pathWeight σ (pathParam r)) =
            ∑ r ∈ S, |(c o).coeff r| * pathWeight σ (pathParam r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [finsuppRestrict_apply_of_mem hr]
          split_ifs <;> simp [abs_neg]
        rw [hsum_eq]
        exact (weightedL1Norm_sum_le hw_nn (c o) S).trans (hbound o ho)
      · rw [pathCoeffNorm_zero]; exact hA_nn
    have hstep := hfin L hL P hB5 n hn3 hn6 O ({u} : Finset (Fin n → LatticeSite)) c_sgn 0
      A_norm hA_nn hc_sgn_norm
    have hzero_out : higherSubstOp L n P O ({u} : Finset (Fin n → LatticeSite)) 0 = 0 := by
      ext v; simp [higherSubstOp]
    rw [hzero_out, sub_zero] at hstep
    have hsupp_sub : (higherSubstOp L n P O ({u} : Finset (Fin n → LatticeSite)) c_sgn).support ⊆ {u} := by
      intro v hv
      by_contra hnot
      have h0 : higherSubstOp L n P O ({u} : Finset (Fin n → LatticeSite)) c_sgn v = 0 := by
        simp only [higherSubstOp, Finsupp.onFinset_apply, hnot, ↓reduceIte]
      exact (Finsupp.mem_support_iff.mp hv) h0
    rw [pathCoeffNorm_eq_sum_of_subset σ _ ({u} : Finset (Fin n → LatticeSite)) hsupp_sub,
        Finset.sum_singleton] at hstep
    have heval : higherSubstOp L n P O ({u} : Finset (Fin n → LatticeSite)) c_sgn u =
        ∑ r ∈ S, |(c o₀).coeff r * higherSubstKernel n P O o₀ r u| := by
      simp only [higherSubstOp, Finsupp.onFinset_apply, Finset.mem_singleton, ↓reduceIte]
      rw [Finset.sum_eq_single o₀]
      · simp only [c_sgn, ↓reduceIte]
        have hsub : (finsuppRestrict S (fun r =>
            if 0 ≤ (c o₀).coeff r * higherSubstKernel n P O o₀ r u then
              (c o₀).coeff r else -((c o₀).coeff r))).support ⊆ S :=
          finsuppRestrict_support_subset S _
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr => ?_
          rw [finsuppRestrict_apply_of_mem hr]
          change (if 0 ≤ (c o₀).coeff r * higherSubstKernel n P O o₀ r u then
            (c o₀).coeff r else -((c o₀).coeff r)) * higherSubstKernel n P O o₀ r u = _
          split_ifs with hpos
          · exact (abs_of_nonneg hpos).symm
          · rw [neg_mul, abs_of_neg (lt_of_not_ge hpos)]
        · intro r _ hr
          have h0 : finsuppRestrict S (fun r =>
              if 0 ≤ (c o₀).coeff r * higherSubstKernel n P O o₀ r u then
                (c o₀).coeff r else -((c o₀).coeff r)) r = 0 := by
            simpa [Finsupp.mem_support_iff] using hr
          simp [h0]
      · intro o _ hne; simp [c_sgn, hne]
      · intro hnot; exact absurd ho₀ hnot
    rw [heval, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hstep
    exact (le_div_iff₀ (hw_pos u)).mpr hstep
  -- Step 2: Uniform bound on EVERY finite output set `S_u` via simultaneous finite truncation `S_big`
  have hfin_out_le : ∀ S_u : Finset (Fin n → LatticeSite),
      ∑ u ∈ S_u, |fullHigherSubstCoeff L n P O c u| * pathWeight σ (pathParam u) ≤
        C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm := by
    intro S_u
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let W_tot : ℝ := ∑ u ∈ S_u, pathWeight σ (pathParam u)
    have hW_nn : 0 ≤ W_tot := Finset.sum_nonneg fun u _ => hw_nn u
    let N_blk : ℝ := ((blockAnchorSites L O).card : ℝ)
    let δ : ℝ := ε / ((N_blk + 1) * (W_tot + 1))
    have hδ_pos : 0 < δ := by positivity
    -- For each `(o, u) ∈ blockAnchorSites L O ×ˢ S_u`, pick a Finset `F_{o, u}` within `δ` of the tsum
    have hex_fin : ∀ p ∈ blockAnchorSites L O ×ˢ S_u,
        ∃ F : Finset (Fin n → LatticeSite), ∀ S : Finset (Fin n → LatticeSite), F ⊆ S →
          |(∑ r ∈ S, (c p.1).coeff r * higherSubstKernel n P O p.1 r p.2) -
            ∑' r : Fin n → LatticeSite, (c p.1).coeff r * higherSubstKernel n P O p.1 r p.2| ≤ δ := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨ho, _⟩
      have hsumm : Summable (fun r => (c p.1).coeff r * higherSubstKernel n P O p.1 r p.2) :=
        Summable.of_abs (habs_summ p.1 ho p.2)
      have hhas : Filter.Tendsto
          (fun S : Finset (Fin n → LatticeSite) =>
            ∑ r ∈ S, (c p.1).coeff r * higherSubstKernel n P O p.1 r p.2)
          Filter.atTop
          (nhds (∑' r : Fin n → LatticeSite,
            (c p.1).coeff r * higherSubstKernel n P O p.1 r p.2)) := hsumm.hasSum
      obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hhas δ hδ_pos
      exact ⟨F, fun S hS => by
        have h1 := hF S hS
        rw [Real.dist_eq] at h1
        exact h1.le⟩
    classical
    choose F_of hF_of using fun p : {p // p ∈ blockAnchorSites L O ×ˢ S_u} => hex_fin p.1 p.2
    let S_big : Finset (Fin n → LatticeSite) :=
      (blockAnchorSites L O ×ˢ S_u).attach.biUnion F_of
    let c_tr : LatticeSite → PathCoeffList n := fun o => finsuppRestrict S_big (c o).coeff
    have hctr_norm : ∀ o ∈ blockAnchorSites L O, pathCoeffNorm σ (c_tr o - 0) ≤ A_norm := by
      intro o ho
      rw [sub_zero]
      rw [pathCoeffNorm_eq_sum_of_subset σ (c_tr o) S_big (finsuppRestrict_support_subset S_big _)]
      have hsum_eq : (∑ r ∈ S_big, |c_tr o r| * pathWeight σ (pathParam r)) =
          ∑ r ∈ S_big, |(c o).coeff r| * pathWeight σ (pathParam r) :=
        Finset.sum_congr rfl fun r hr => by simp [c_tr, finsuppRestrict_apply_of_mem hr]
      rw [hsum_eq]
      exact (weightedL1Norm_sum_le hw_nn (c o) S_big).trans (hbound o ho)
    have htr_bound := hfin L hL P hB5 n hn3 hn6 O S_u c_tr 0 A_norm hA_nn hctr_norm
    have hzero_out : higherSubstOp L n P O S_u 0 = 0 := by ext v; simp [higherSubstOp]
    rw [hzero_out, sub_zero] at htr_bound
    have hsupp_sub : (higherSubstOp L n P O S_u c_tr).support ⊆ S_u := by
      intro v hv
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hv) (by simp [higherSubstOp, hnot])
    rw [pathCoeffNorm_eq_sum_of_subset σ _ S_u hsupp_sub] at htr_bound
    -- Compare `fullHigherSubstCoeff` against `higherSubstOp ... c_tr` at every `u ∈ S_u`
    have hdiff_u : ∀ u ∈ S_u,
        |fullHigherSubstCoeff L n P O c u - higherSubstOp L n P O S_u c_tr u| ≤ N_blk * δ := by
      intro u hu
      have heval_tr : higherSubstOp L n P O S_u c_tr u =
          ∑ o ∈ blockAnchorSites L O, ∑ r ∈ S_big,
            (c o).coeff r * higherSubstKernel n P O o r u := by
        simp only [higherSubstOp, Finsupp.onFinset_apply, hu, ↓reduceIte]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_subset (finsuppRestrict_support_subset S_big _)]
        · refine Finset.sum_congr rfl fun r hr => ?_
          rw [finsuppRestrict_apply_of_mem hr]; rfl
        · intro r _ hr
          have h0 : c_tr o r = 0 := by simpa [Finsupp.mem_support_iff] using hr
          simp [h0]
      rw [heval_tr]
      unfold fullHigherSubstCoeff
      rw [← Finset.sum_sub_distrib]
      calc |∑ o ∈ blockAnchorSites L O,
              ((∑' r, (c o).coeff r * higherSubstKernel n P O o r u) -
                ∑ r ∈ S_big, (c o).coeff r * higherSubstKernel n P O o r u)|
          ≤ ∑ o ∈ blockAnchorSites L O,
              |(∑' r, (c o).coeff r * higherSubstKernel n P O o r u) -
                ∑ r ∈ S_big, (c o).coeff r * higherSubstKernel n P O o r u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _o ∈ blockAnchorSites L O, δ := by
            refine Finset.sum_le_sum fun o ho => ?_
            have hp : (o, u) ∈ blockAnchorSites L O ×ˢ S_u := Finset.mem_product.mpr ⟨ho, hu⟩
            have hsub : F_of ⟨(o, u), hp⟩ ⊆ S_big :=
              Finset.subset_biUnion_of_mem F_of (Finset.mem_attach _ ⟨(o, u), hp⟩)
            rw [abs_sub_comm]
            exact hF_of ⟨(o, u), hp⟩ S_big hsub
        _ = N_blk * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_diff :
        (∑ u ∈ S_u, |fullHigherSubstCoeff L n P O c u| * pathWeight σ (pathParam u)) ≤
        (∑ u ∈ S_u, |higherSubstOp L n P O S_u c_tr u| * pathWeight σ (pathParam u)) + ε := by
      have h1 : (∑ u ∈ S_u, |fullHigherSubstCoeff L n P O c u| * pathWeight σ (pathParam u)) ≤
          ∑ u ∈ S_u, (|higherSubstOp L n P O S_u c_tr u| + N_blk * δ) * pathWeight σ (pathParam u) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have habs : |fullHigherSubstCoeff L n P O c u| ≤
            |higherSubstOp L n P O S_u c_tr u| + N_blk * δ := by
          have := abs_sub_abs_le_abs_sub (fullHigherSubstCoeff L n P O c u)
            (higherSubstOp L n P O S_u c_tr u)
          linarith [hdiff_u u hu]
        exact mul_le_mul_of_nonneg_right habs (hw_nn u)
      have h2 : (∑ u ∈ S_u, (|higherSubstOp L n P O S_u c_tr u| + N_blk * δ) *
            pathWeight σ (pathParam u)) =
          (∑ u ∈ S_u, |higherSubstOp L n P O S_u c_tr u| * pathWeight σ (pathParam u)) +
            (N_blk * δ) * W_tot := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      have h3 : (N_blk * δ) * W_tot ≤ ε := by
        have hle : N_blk * W_tot ≤ (N_blk + 1) * (W_tot + 1) := by
          have : 0 ≤ N_blk := Nat.cast_nonneg _
          nlinarith
        have hden : 0 < (N_blk + 1) * (W_tot + 1) := by positivity
        calc (N_blk * δ) * W_tot
            = (N_blk * W_tot) * (ε / ((N_blk + 1) * (W_tot + 1))) := by dsimp only [δ]; ring
          _ ≤ ((N_blk + 1) * (W_tot + 1)) * (ε / ((N_blk + 1) * (W_tot + 1))) :=
              mul_le_mul_of_nonneg_right hle (div_nonneg hε.le hden.le)
          _ = ε := mul_div_cancel₀ ε hden.ne'
      linarith
    linarith
  have hout_summ : Summable (fun u : Fin n → LatticeSite =>
      |fullHigherSubstCoeff L n P O c u| * pathWeight σ (pathParam u)) :=
    summable_of_sum_le (fun u => mul_nonneg (abs_nonneg _) (hw_nn u)) hfin_out_le
  have hout_tsum : (∑' u : Fin n → LatticeSite,
      |fullHigherSubstCoeff L n P O c u| * pathWeight σ (pathParam u)) ≤
      C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm :=
    Real.tsum_le_of_sum_le (fun u => mul_nonneg (abs_nonneg _) (hw_nn u)) hfin_out_le
  exact ⟨habs_summ, hout_summ, hout_tsum⟩

/-- Full infinite-support higher-degree (`3 ≤ n ≤ 6`) substitution operator returning an actual
element of `FullPathCoeffSpace n σ` (with `0` fallback only if outside summability, never
triggered under `(B.5)`). -/
noncomputable def fullHigherSubstOp {σ : ℝ} (L n : ℕ) (P : LatticeSite → LatticeSite → ℝ)
    (O : LatticeSite) (c : LatticeSite → FullPathCoeffSpace n σ) : FullPathCoeffSpace n σ := by
  classical
  exact if h : Summable (fun u : Fin n → LatticeSite =>
      |fullHigherSubstCoeff L n P O c u| * pathWeight σ (pathParam u)) then
    ⟨fullHigherSubstCoeff L n P O c, h⟩
  else weightedL1Zero

/-- **Full Infinite-Support Higher-Degree (`3 ≤ n ≤ 6`) Contraction on Differences**
with ZERO extra `L²` loss (exact constant `C_B * L^{2 - n}`)! -/
public theorem fullHigherSubstOp_diff_contraction
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 σ : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσ_le : σ ≤ c_star / 2) :
    ∃ (L₀ : ℕ) (C_B : ℝ), 16 ≤ L₀ ∧ 0 < C_B ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
      ∀ (n : ℕ), 3 ≤ n → n ≤ 6 →
      ∀ (O : LatticeSite) (c₁ c₂ : LatticeSite → FullPathCoeffSpace n σ) (A_norm : ℝ),
        0 ≤ A_norm →
        (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A_norm) →
        (∀ u, (fullHigherSubstOp L n P O c₁).coeff u = fullHigherSubstCoeff L n P O c₁ u) ∧
        (∀ u, (fullHigherSubstOp L n P O c₂).coeff u = fullHigherSubstCoeff L n P O c₂ u) ∧
        fullHigherSubstOp L n P O (fun o => c₁ o - c₂ o) =
          fullHigherSubstOp L n P O c₁ - fullHigherSubstOp L n P O c₂ ∧
        weightedL1Norm (fullHigherSubstOp L n P O c₁ - fullHigherSubstOp L n P O c₂) ≤
          C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm := by
  obtain ⟨L₀, C_B, hL₀, hCB, hfull⟩ :=
    fullHigherSubst_summable_and_bound H_blk hc hK1 hK2 hσ hσ_le
  refine ⟨L₀, C_B, hL₀, hCB, fun L hL P hB5 n hn3 hn6 O c₁ c₂ A_norm hA_nn hdiff => ?_⟩
  let A₁ : ℝ := ∑ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o)
  let A₂ : ℝ := ∑ o ∈ blockAnchorSites L O, weightedL1Norm (c₂ o)
  have hA1_nn : 0 ≤ A₁ := Finset.sum_nonneg fun o _ =>
    weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos σ r).le) (c₁ o)
  have hA2_nn : 0 ≤ A₂ := Finset.sum_nonneg fun o _ =>
    weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos σ r).le) (c₂ o)
  have hb1 : ∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o) ≤ A₁ := fun o ho =>
    Finset.single_le_sum (fun o' _ => weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos σ r).le) (c₁ o')) ho
  have hb2 : ∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₂ o) ≤ A₂ := fun o ho =>
    Finset.single_le_sum (fun o' _ => weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos σ r).le) (c₂ o')) ho
  obtain ⟨hs1_abs, hs1_out, _⟩ := hfull L hL P hB5 n hn3 hn6 O c₁ A₁ hA1_nn hb1
  obtain ⟨hs2_abs, hs2_out, _⟩ := hfull L hL P hB5 n hn3 hn6 O c₂ A₂ hA2_nn hb2
  obtain ⟨_, hs_diff_out, hdiff_bound⟩ :=
    hfull L hL P hB5 n hn3 hn6 O (fun o => c₁ o - c₂ o) A_norm hA_nn hdiff
  have heq1 : ∀ u, (fullHigherSubstOp L n P O c₁).coeff u = fullHigherSubstCoeff L n P O c₁ u := by
    intro u; simp [fullHigherSubstOp, hs1_out]
  have heq2 : ∀ u, (fullHigherSubstOp L n P O c₂).coeff u = fullHigherSubstCoeff L n P O c₂ u := by
    intro u; simp [fullHigherSubstOp, hs2_out]
  have hsub_eq : fullHigherSubstOp L n P O (fun o => c₁ o - c₂ o) =
      fullHigherSubstOp L n P O c₁ - fullHigherSubstOp L n P O c₂ := by
    ext u
    simp only [fullHigherSubstOp, hs_diff_out, hs1_out, hs2_out, ↓reduceDIte]
    change fullHigherSubstCoeff L n P O (fun o => c₁ o - c₂ o) u =
      fullHigherSubstCoeff L n P O c₁ u + -(fullHigherSubstCoeff L n P O c₂ u)
    rw [← sub_eq_add_neg]
    unfold fullHigherSubstCoeff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o ho => ?_
    have h1 := Summable.of_abs (hs1_abs o ho u)
    have h2 := Summable.of_abs (hs2_abs o ho u)
    have hfun : (fun r => (c₁ o - c₂ o).coeff r * higherSubstKernel n P O o r u) =
        fun r => (c₁ o).coeff r * higherSubstKernel n P O o r u -
          (c₂ o).coeff r * higherSubstKernel n P O o r u := by
      ext r
      change ((c₁ o).coeff r + -((c₂ o).coeff r)) * higherSubstKernel n P O o r u = _
      ring
    rw [hfun, h1.tsum_sub h2]
  refine ⟨heq1, heq2, hsub_eq, ?_⟩
  rw [← hsub_eq]
  simpa [fullHigherSubstOp, hs_diff_out, weightedL1Norm] using hdiff_bound

/-- **Core Sign-Trick Extension for Compensated Degree-2 Quadratic Packets (`[SharpO4 App B (B.8)]`):**
directly from `quadSubstOp_diff_contraction`, proves absolute summability at every `(o, uu)`,
full weighted `ℓ¹` summability of the output, and the exact `(C_B / L) * A2_norm` bound with
ZERO extra `L²` loss! -/
public theorem fullQuadSubst_summable_and_bound
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 σ : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσ_le : σ ≤ c_star / 2) :
    ∃ (L₀ : ℕ) (C_B : ℝ), 16 ≤ L₀ ∧ 0 < C_B ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
      ∀ (O : LatticeSite) (c : LatticeSite → FullQuadCoeffSpace σ) (A2_norm : ℝ),
        0 ≤ A2_norm →
        (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c o) ≤ A2_norm) →
        (∀ o ∈ blockAnchorSites L O, ∀ uu : LatticeSite × LatticeSite,
          Summable (fun rs : LatticeSite × LatticeSite =>
            |(c o).coeff rs * quadSubstKernel P O o rs uu|)) ∧
        Summable (fun uu : LatticeSite × LatticeSite =>
          |fullQuadSubstCoeff L P O c uu| * quadPacketWeight σ uu) ∧
        (∑' uu : LatticeSite × LatticeSite,
          |fullQuadSubstCoeff L P O c uu| * quadPacketWeight σ uu) ≤
          (C_B / (L : ℝ)) * A2_norm := by
  obtain ⟨L₀, C_B, hL₀, hCB, hfin⟩ :=
    quadSubstOp_diff_contraction H_blk hc hK1 hK2 hσ hσ_le
  refine ⟨L₀, C_B, hL₀, hCB, fun L hL P hB5 O c A2_norm hA_nn hbound => ?_⟩
  have hw_pos : ∀ uu : LatticeSite × LatticeSite, 0 < quadPacketWeight σ uu :=
    quadPacketWeight_pos σ
  have hw_nn : ∀ uu : LatticeSite × LatticeSite, 0 ≤ quadPacketWeight σ uu :=
    fun uu => (hw_pos uu).le
  -- Step 1: Sign-trick keeping the compensator inside `quadSubstKernel`!
  have habs_summ : ∀ o ∈ blockAnchorSites L O, ∀ uu : LatticeSite × LatticeSite,
      Summable (fun rs : LatticeSite × LatticeSite =>
        |(c o).coeff rs * quadSubstKernel P O o rs uu|) := by
    intro o₀ ho₀ uu
    refine summable_of_sum_le (fun _ => abs_nonneg _)
      (c := ((C_B / (L : ℝ)) * A2_norm) / quadPacketWeight σ uu) fun S => ?_
    let c_sgn : LatticeSite → QuadCoeffList := fun o =>
      if o = o₀ then
        finsuppRestrict S (fun rs =>
          if 0 ≤ (c o₀).coeff rs * quadSubstKernel P O o₀ rs uu then
            (c o₀).coeff rs
          else -((c o₀).coeff rs))
      else 0
    have hc_sgn_norm : ∀ o ∈ blockAnchorSites L O, quadCoeffNorm σ (c_sgn o - 0) ≤ A2_norm := by
      intro o ho
      rw [sub_zero]
      dsimp only [c_sgn]
      split_ifs with heq
      · subst heq
        rw [quadCoeffNorm_eq_sum_of_subset σ _ S (finsuppRestrict_support_subset S _)]
        have hsum_eq :
            (∑ rs ∈ S, |finsuppRestrict S (fun rs =>
                if 0 ≤ (c o).coeff rs * quadSubstKernel P O o rs uu then
                  (c o).coeff rs else -((c o).coeff rs)) rs| * quadPacketWeight σ rs) =
            ∑ rs ∈ S, |(c o).coeff rs| * quadPacketWeight σ rs := by
          refine Finset.sum_congr rfl fun rs hrs => ?_
          rw [finsuppRestrict_apply_of_mem hrs]
          split_ifs <;> simp [abs_neg]
        rw [hsum_eq]
        exact (weightedL1Norm_sum_le hw_nn (c o) S).trans (hbound o ho)
      · rw [quadCoeffNorm_zero]; exact hA_nn
    have hstep := hfin L hL P hB5 O ({uu} : Finset (LatticeSite × LatticeSite)) c_sgn 0
      A2_norm hA_nn hc_sgn_norm
    have hzero_out : quadSubstOp L P O ({uu} : Finset (LatticeSite × LatticeSite)) 0 = 0 := by
      ext v; simp [quadSubstOp]
    rw [hzero_out, sub_zero] at hstep
    have hsupp_sub : (quadSubstOp L P O ({uu} : Finset (LatticeSite × LatticeSite)) c_sgn).support ⊆ {uu} := by
      intro v hv
      by_contra hnot
      have h0 : quadSubstOp L P O ({uu} : Finset (LatticeSite × LatticeSite)) c_sgn v = 0 := by
        simp only [quadSubstOp, Finsupp.onFinset_apply, hnot, ↓reduceIte]
      exact (Finsupp.mem_support_iff.mp hv) h0
    rw [quadCoeffNorm_eq_sum_of_subset σ _ ({uu} : Finset (LatticeSite × LatticeSite)) hsupp_sub,
        Finset.sum_singleton] at hstep
    have heval : quadSubstOp L P O ({uu} : Finset (LatticeSite × LatticeSite)) c_sgn uu =
        ∑ rs ∈ S, |(c o₀).coeff rs * quadSubstKernel P O o₀ rs uu| := by
      simp only [quadSubstOp, Finsupp.onFinset_apply, Finset.mem_singleton, ↓reduceIte]
      rw [Finset.sum_eq_single o₀]
      · simp only [c_sgn, ↓reduceIte]
        have hsub := finsuppRestrict_support_subset S (fun rs =>
          if 0 ≤ (c o₀).coeff rs * quadSubstKernel P O o₀ rs uu then
            (c o₀).coeff rs else -((c o₀).coeff rs))
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun rs hrs => ?_
          rw [finsuppRestrict_apply_of_mem hrs]
          change (if 0 ≤ (c o₀).coeff rs * quadSubstKernel P O o₀ rs uu then
            (c o₀).coeff rs else -((c o₀).coeff rs)) * quadSubstKernel P O o₀ rs uu = _
          split_ifs with hpos
          · exact (abs_of_nonneg hpos).symm
          · rw [neg_mul, abs_of_neg (lt_of_not_ge hpos)]
        · intro rs _ hrs
          have h0 : finsuppRestrict S (fun rs =>
              if 0 ≤ (c o₀).coeff rs * quadSubstKernel P O o₀ rs uu then
                (c o₀).coeff rs else -((c o₀).coeff rs)) rs = 0 := by
            simpa [Finsupp.mem_support_iff] using hrs
          simp [h0]
      · intro o _ hne; simp [c_sgn, hne]
      · intro hnot; exact absurd ho₀ hnot
    rw [heval, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hstep
    exact (le_div_iff₀ (hw_pos uu)).mpr hstep
  -- Step 2: Simultaneous finite truncation on every finite output set `S_u`
  have hfin_out_le : ∀ S_u : Finset (LatticeSite × LatticeSite),
      ∑ uu ∈ S_u, |fullQuadSubstCoeff L P O c uu| * quadPacketWeight σ uu ≤
        (C_B / (L : ℝ)) * A2_norm := by
    intro S_u
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let W_tot : ℝ := ∑ uu ∈ S_u, quadPacketWeight σ uu
    have hW_nn : 0 ≤ W_tot := Finset.sum_nonneg fun uu _ => hw_nn uu
    let N_blk : ℝ := ((blockAnchorSites L O).card : ℝ)
    let δ : ℝ := ε / ((N_blk + 1) * (W_tot + 1))
    have hδ_pos : 0 < δ := by positivity
    have hex_fin : ∀ p ∈ blockAnchorSites L O ×ˢ S_u,
        ∃ F : Finset (LatticeSite × LatticeSite), ∀ S : Finset (LatticeSite × LatticeSite), F ⊆ S →
          |(∑ rs ∈ S, (c p.1).coeff rs * quadSubstKernel P O p.1 rs p.2) -
            ∑' rs : LatticeSite × LatticeSite, (c p.1).coeff rs * quadSubstKernel P O p.1 rs p.2| ≤ δ := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨ho, _⟩
      have hsumm : Summable (fun rs => (c p.1).coeff rs * quadSubstKernel P O p.1 rs p.2) :=
        Summable.of_abs (habs_summ p.1 ho p.2)
      have hhas : Filter.Tendsto
          (fun S : Finset (LatticeSite × LatticeSite) =>
            ∑ rs ∈ S, (c p.1).coeff rs * quadSubstKernel P O p.1 rs p.2)
          Filter.atTop
          (nhds (∑' rs : LatticeSite × LatticeSite,
            (c p.1).coeff rs * quadSubstKernel P O p.1 rs p.2)) := hsumm.hasSum
      obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hhas δ hδ_pos
      exact ⟨F, fun S hS => by
        have h1 := hF S hS
        rw [Real.dist_eq] at h1
        exact h1.le⟩
    classical
    choose F_of hF_of using fun p : {p // p ∈ blockAnchorSites L O ×ˢ S_u} => hex_fin p.1 p.2
    let S_big : Finset (LatticeSite × LatticeSite) :=
      (blockAnchorSites L O ×ˢ S_u).attach.biUnion F_of
    let c_tr : LatticeSite → QuadCoeffList := fun o => finsuppRestrict S_big (c o).coeff
    have hctr_norm : ∀ o ∈ blockAnchorSites L O, quadCoeffNorm σ (c_tr o - 0) ≤ A2_norm := by
      intro o ho
      rw [sub_zero]
      rw [quadCoeffNorm_eq_sum_of_subset σ (c_tr o) S_big (finsuppRestrict_support_subset S_big _)]
      have hsum_eq : (∑ rs ∈ S_big, |c_tr o rs| * quadPacketWeight σ rs) =
          ∑ rs ∈ S_big, |(c o).coeff rs| * quadPacketWeight σ rs :=
        Finset.sum_congr rfl fun rs hrs => by simp [c_tr, finsuppRestrict_apply_of_mem hrs]
      rw [hsum_eq]
      exact (weightedL1Norm_sum_le hw_nn (c o) S_big).trans (hbound o ho)
    have htr_bound := hfin L hL P hB5 O S_u c_tr 0 A2_norm hA_nn hctr_norm
    have hzero_out : quadSubstOp L P O S_u 0 = 0 := by ext v; simp [quadSubstOp]
    rw [hzero_out, sub_zero] at htr_bound
    have hsupp_sub : (quadSubstOp L P O S_u c_tr).support ⊆ S_u := by
      intro v hv
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hv) (by simp [quadSubstOp, hnot])
    rw [quadCoeffNorm_eq_sum_of_subset σ _ S_u hsupp_sub] at htr_bound
    have hdiff_u : ∀ uu ∈ S_u,
        |fullQuadSubstCoeff L P O c uu - quadSubstOp L P O S_u c_tr uu| ≤ N_blk * δ := by
      intro uu hu
      have heval_tr : quadSubstOp L P O S_u c_tr uu =
          ∑ o ∈ blockAnchorSites L O, ∑ rs ∈ S_big,
            (c o).coeff rs * quadSubstKernel P O o rs uu := by
        simp only [quadSubstOp, Finsupp.onFinset_apply, hu, ↓reduceIte]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_subset (finsuppRestrict_support_subset S_big _)]
        · refine Finset.sum_congr rfl fun rs hrs => ?_
          rw [finsuppRestrict_apply_of_mem hrs]; rfl
        · intro rs _ hrs
          have h0 : c_tr o rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
          simp [h0]
      rw [heval_tr]
      unfold fullQuadSubstCoeff
      rw [← Finset.sum_sub_distrib]
      calc |∑ o ∈ blockAnchorSites L O,
              ((∑' rs, (c o).coeff rs * quadSubstKernel P O o rs uu) -
                ∑ rs ∈ S_big, (c o).coeff rs * quadSubstKernel P O o rs uu)|
          ≤ ∑ o ∈ blockAnchorSites L O,
              |(∑' rs, (c o).coeff rs * quadSubstKernel P O o rs uu) -
                ∑ rs ∈ S_big, (c o).coeff rs * quadSubstKernel P O o rs uu| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _o ∈ blockAnchorSites L O, δ := by
            refine Finset.sum_le_sum fun o ho => ?_
            have hp : (o, uu) ∈ blockAnchorSites L O ×ˢ S_u := Finset.mem_product.mpr ⟨ho, hu⟩
            have hsub : F_of ⟨(o, uu), hp⟩ ⊆ S_big :=
              Finset.subset_biUnion_of_mem F_of (Finset.mem_attach _ ⟨(o, uu), hp⟩)
            rw [abs_sub_comm]
            exact hF_of ⟨(o, uu), hp⟩ S_big hsub
        _ = N_blk * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_diff :
        (∑ uu ∈ S_u, |fullQuadSubstCoeff L P O c uu| * quadPacketWeight σ uu) ≤
        (∑ uu ∈ S_u, |quadSubstOp L P O S_u c_tr uu| * quadPacketWeight σ uu) + ε := by
      have h1 : (∑ uu ∈ S_u, |fullQuadSubstCoeff L P O c uu| * quadPacketWeight σ uu) ≤
          ∑ uu ∈ S_u, (|quadSubstOp L P O S_u c_tr uu| + N_blk * δ) * quadPacketWeight σ uu := by
        refine Finset.sum_le_sum fun uu hu => ?_
        have habs : |fullQuadSubstCoeff L P O c uu| ≤
            |quadSubstOp L P O S_u c_tr uu| + N_blk * δ := by
          have := abs_sub_abs_le_abs_sub (fullQuadSubstCoeff L P O c uu)
            (quadSubstOp L P O S_u c_tr uu)
          linarith [hdiff_u uu hu]
        exact mul_le_mul_of_nonneg_right habs (hw_nn uu)
      have h2 : (∑ uu ∈ S_u, (|quadSubstOp L P O S_u c_tr uu| + N_blk * δ) *
            quadPacketWeight σ uu) =
          (∑ uu ∈ S_u, |quadSubstOp L P O S_u c_tr uu| * quadPacketWeight σ uu) +
            (N_blk * δ) * W_tot := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      have h3 : (N_blk * δ) * W_tot ≤ ε := by
        have hle : N_blk * W_tot ≤ (N_blk + 1) * (W_tot + 1) := by
          have : 0 ≤ N_blk := Nat.cast_nonneg _
          nlinarith
        have hden : 0 < (N_blk + 1) * (W_tot + 1) := by positivity
        calc (N_blk * δ) * W_tot
            = (N_blk * W_tot) * (ε / ((N_blk + 1) * (W_tot + 1))) := by dsimp only [δ]; ring
          _ ≤ ((N_blk + 1) * (W_tot + 1)) * (ε / ((N_blk + 1) * (W_tot + 1))) :=
              mul_le_mul_of_nonneg_right hle (div_nonneg hε.le hden.le)
          _ = ε := mul_div_cancel₀ ε hden.ne'
      linarith
    linarith
  have hout_summ : Summable (fun uu : LatticeSite × LatticeSite =>
      |fullQuadSubstCoeff L P O c uu| * quadPacketWeight σ uu) :=
    summable_of_sum_le (fun uu => mul_nonneg (abs_nonneg _) (hw_nn uu)) hfin_out_le
  have hout_tsum : (∑' uu : LatticeSite × LatticeSite,
      |fullQuadSubstCoeff L P O c uu| * quadPacketWeight σ uu) ≤
      (C_B / (L : ℝ)) * A2_norm :=
    Real.tsum_le_of_sum_le (fun uu => mul_nonneg (abs_nonneg _) (hw_nn uu)) hfin_out_le
  exact ⟨habs_summ, hout_summ, hout_tsum⟩

/-- Full infinite-support compensated quadratic substitution operator returning an actual element
of `FullQuadCoeffSpace σ`. -/
noncomputable def fullQuadSubstOp {σ : ℝ} (L : ℕ) (P : LatticeSite → LatticeSite → ℝ)
    (O : LatticeSite) (c : LatticeSite → FullQuadCoeffSpace σ) : FullQuadCoeffSpace σ := by
  classical
  exact if h : Summable (fun uu : LatticeSite × LatticeSite =>
      |fullQuadSubstCoeff L P O c uu| * quadPacketWeight σ uu) then
    ⟨fullQuadSubstCoeff L P O c, h⟩
  else weightedL1Zero

/-- **Full Infinite-Support Compensated Quadratic Contraction on Differences**
with ZERO extra `L²` loss (exact constant `C_B / L`)! -/
public theorem fullQuadSubstOp_diff_contraction
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 σ : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσ_le : σ ≤ c_star / 2) :
    ∃ (L₀ : ℕ) (C_B : ℝ), 16 ≤ L₀ ∧ 0 < C_B ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
      ∀ (O : LatticeSite) (c₁ c₂ : LatticeSite → FullQuadCoeffSpace σ) (A2_norm : ℝ),
        0 ≤ A2_norm →
        (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A2_norm) →
        (∀ uu, (fullQuadSubstOp L P O c₁).coeff uu = fullQuadSubstCoeff L P O c₁ uu) ∧
        (∀ uu, (fullQuadSubstOp L P O c₂).coeff uu = fullQuadSubstCoeff L P O c₂ uu) ∧
        fullQuadSubstOp L P O (fun o => c₁ o - c₂ o) =
          fullQuadSubstOp L P O c₁ - fullQuadSubstOp L P O c₂ ∧
        weightedL1Norm (fullQuadSubstOp L P O c₁ - fullQuadSubstOp L P O c₂) ≤
          (C_B / (L : ℝ)) * A2_norm := by
  obtain ⟨L₀, C_B, hL₀, hCB, hfull⟩ :=
    fullQuadSubst_summable_and_bound H_blk hc hK1 hK2 hσ hσ_le
  refine ⟨L₀, C_B, hL₀, hCB, fun L hL P hB5 O c₁ c₂ A2_norm hA_nn hdiff => ?_⟩
  let A₁ : ℝ := ∑ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o)
  let A₂ : ℝ := ∑ o ∈ blockAnchorSites L O, weightedL1Norm (c₂ o)
  have hA1_nn : 0 ≤ A₁ := Finset.sum_nonneg fun o _ =>
    weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos σ rs).le) (c₁ o)
  have hA2_nn : 0 ≤ A₂ := Finset.sum_nonneg fun o _ =>
    weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos σ rs).le) (c₂ o)
  have hb1 : ∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o) ≤ A₁ := fun o ho =>
    Finset.single_le_sum (fun o' _ => weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos σ rs).le) (c₁ o')) ho
  have hb2 : ∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₂ o) ≤ A₂ := fun o ho =>
    Finset.single_le_sum (fun o' _ => weightedL1Norm_nonneg (fun rs => (quadPacketWeight_pos σ rs).le) (c₂ o')) ho
  obtain ⟨hs1_abs, hs1_out, _⟩ := hfull L hL P hB5 O c₁ A₁ hA1_nn hb1
  obtain ⟨hs2_abs, hs2_out, _⟩ := hfull L hL P hB5 O c₂ A₂ hA2_nn hb2
  obtain ⟨_, hs_diff_out, hdiff_bound⟩ :=
    hfull L hL P hB5 O (fun o => c₁ o - c₂ o) A2_norm hA_nn hdiff
  have heq1 : ∀ uu, (fullQuadSubstOp L P O c₁).coeff uu = fullQuadSubstCoeff L P O c₁ uu := by
    intro uu; simp [fullQuadSubstOp, hs1_out]
  have heq2 : ∀ uu, (fullQuadSubstOp L P O c₂).coeff uu = fullQuadSubstCoeff L P O c₂ uu := by
    intro uu; simp [fullQuadSubstOp, hs2_out]
  have hsub_eq : fullQuadSubstOp L P O (fun o => c₁ o - c₂ o) =
      fullQuadSubstOp L P O c₁ - fullQuadSubstOp L P O c₂ := by
    ext uu
    simp only [fullQuadSubstOp, hs_diff_out, hs1_out, hs2_out, ↓reduceDIte]
    change fullQuadSubstCoeff L P O (fun o => c₁ o - c₂ o) uu =
      fullQuadSubstCoeff L P O c₁ uu + -(fullQuadSubstCoeff L P O c₂ uu)
    rw [← sub_eq_add_neg]
    unfold fullQuadSubstCoeff
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o ho => ?_
    have h1 := Summable.of_abs (hs1_abs o ho uu)
    have h2 := Summable.of_abs (hs2_abs o ho uu)
    have hfun : (fun rs => (c₁ o - c₂ o).coeff rs * quadSubstKernel P O o rs uu) =
        fun rs => (c₁ o).coeff rs * quadSubstKernel P O o rs uu -
          (c₂ o).coeff rs * quadSubstKernel P O o rs uu := by
      ext rs
      change ((c₁ o).coeff rs + -((c₂ o).coeff rs)) * quadSubstKernel P O o rs uu = _
      ring
    rw [hfun, h1.tsum_sub h2]
  refine ⟨heq1, heq2, hsub_eq, ?_⟩
  rw [← hsub_eq]
  simpa [fullQuadSubstOp, hs_diff_out, weightedL1Norm] using hdiff_bound

/-- Simultaneous large-`L` strict contraction (`≤ 1/2 < 1`) for BOTH full infinite-support
higher-degree substitution (`3 ≤ n ≤ 6`, including invariant tensor channel families `τ`) AND
full infinite-support compensated quadratic substitution (`n = 2`), choosing a single `L₁ ≥ 16`! -/
public theorem fullSubstOp_strict_contraction_large_L
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 σ : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσ_le : σ ≤ c_star / 2) :
    ∃ L₁ : ℕ, 16 ≤ L₁ ∧
      ∀ (L : ℕ), L₁ ≤ L →
      ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
        (∀ (n : ℕ), 3 ≤ n → n ≤ 6 →
          ∀ (O : LatticeSite) (c₁ c₂ : LatticeSite → FullPathCoeffSpace n σ) (A_norm : ℝ),
            0 ≤ A_norm →
            (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A_norm) →
            weightedL1Norm (fullHigherSubstOp L n P O c₁ - fullHigherSubstOp L n P O c₂) ≤
              (1 / 2 : ℝ) * A_norm) ∧
        (∀ (O : LatticeSite) (c₁ c₂ : LatticeSite → FullQuadCoeffSpace σ) (A2_norm : ℝ),
          0 ≤ A2_norm →
          (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A2_norm) →
          weightedL1Norm (fullQuadSubstOp L P O c₁ - fullQuadSubstOp L P O c₂) ≤
            (1 / 2 : ℝ) * A2_norm) := by
  obtain ⟨L_hi, C_hi, hLhi, hChi, hhi⟩ :=
    fullHigherSubstOp_diff_contraction H_blk hc hK1 hK2 hσ hσ_le
  obtain ⟨L_q, C_q, hLq, hCq, hq⟩ :=
    fullQuadSubstOp_diff_contraction H_blk hc hK1 hK2 hσ hσ_le
  let C_max : ℝ := max C_hi C_q
  let L₁ : ℕ := max (max L_hi L_q) (Nat.ceil (2 * C_max) + 1)
  refine ⟨L₁, le_trans hLhi (le_trans (le_max_left _ _) (le_max_left _ _)), fun L hL P hB5 => ?_⟩
  have hL_hi : L_hi ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_q : L_q ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 16 ≤ L := le_trans hLhi hL_hi
    exact_mod_cast (by omega : 0 < L)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by
    have : 16 ≤ L := le_trans hLhi hL_hi
    exact_mod_cast (by omega : 1 ≤ L)
  have h2C_le_L : 2 * C_max ≤ (L : ℝ) := by
    have hceil : 2 * C_max ≤ (Nat.ceil (2 * C_max) : ℝ) := Nat.le_ceil _
    have hL2 : Nat.ceil (2 * C_max) ≤ L :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hL)
    have hL2r : (Nat.ceil (2 * C_max) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    linarith
  have hCq_div : C_q / (L : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]
    have : C_q ≤ C_max := le_max_right _ _
    linarith
  have hChi_div : C_hi / (L : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 2)]
    have : C_hi ≤ C_max := le_max_left _ _
    linarith
  constructor
  · intro n hn3 hn6 O c₁ c₂ A_norm hA_nn hdiff
    have hb := (hhi L hL_hi P hB5 n hn3 hn6 O c₁ c₂ A_norm hA_nn hdiff).2.2.2
    have hpow_le : (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) ≤ (L : ℝ)⁻¹ := by
      have hexp : (2 : ℤ) - (n : ℤ) ≤ -1 := by omega
      calc (L : ℝ) ^ ((2 : ℤ) - (n : ℤ))
          ≤ (L : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hL_ge1 hexp
        _ = (L : ℝ)⁻¹ := zpow_neg_one (L : ℝ)
    have hrate : C_hi * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) ≤ 1 / 2 := by
      calc C_hi * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ))
          ≤ C_hi * (L : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow_le hChi.le
        _ = C_hi / (L : ℝ) := by rw [div_eq_mul_inv]
        _ ≤ 1 / 2 := hChi_div
    exact hb.trans (mul_le_mul_of_nonneg_right hrate hA_nn)
  · intro O c₁ c₂ A2_norm hA_nn hdiff
    have hb := (hq L hL_q P hB5 O c₁ c₂ A2_norm hA_nn hdiff).2.2.2
    exact hb.trans (mul_le_mul_of_nonneg_right hCq_div hA_nn)

/-- Channelwise full infinite-support higher-degree substitution on invariant-tensor-labeled
coefficient families `c : τ → LatticeSite → FullPathCoeffSpace n σ` (`[Fintype τ]`):
if `∑ t : τ, weightedL1Norm (c₁ t o - c₂ t o) ≤ A_norm` uniformly over `o ∈ blockAnchorSites L O`,
then summing the output weighted `ℓ¹` norm over all invariant tensor channels `t : τ` contracts
by the EXACT same factor `C_B * L^{2 - n}` (no `|τ|` loss when using per-channel bounds)! -/
public theorem fullTensorHigherSubst_sum_contraction
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star K1 K2 σ : ℝ} (hc : 0 < c_star) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hσ : 0 < σ) (hσ_le : σ ≤ c_star / 2) :
    ∃ (L₀ : ℕ) (C_B : ℝ), 16 ≤ L₀ ∧ 0 < C_B ∧
      ∀ (L : ℕ), L₀ ≤ L →
      ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
      ∀ (n : ℕ), 3 ≤ n → n ≤ 6 →
      ∀ {τ : Type*} [Fintype τ] (O : LatticeSite)
        (c₁ c₂ : τ → LatticeSite → FullPathCoeffSpace n σ) (A_ch : τ → ℝ),
        (∀ t, 0 ≤ A_ch t) →
        (∀ t, ∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ t o - c₂ t o) ≤ A_ch t) →
        (∑ t : τ, weightedL1Norm (fullHigherSubstOp L n P O (c₁ t) -
            fullHigherSubstOp L n P O (c₂ t))) ≤
          C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * ∑ t : τ, A_ch t := by
  obtain ⟨L₀, C_B, hL₀, hCB, hhi⟩ :=
    fullHigherSubstOp_diff_contraction H_blk hc hK1 hK2 hσ hσ_le
  refine ⟨L₀, C_B, hL₀, hCB, fun L hL P hB5 n hn3 hn6 τ _ O c₁ c₂ A_ch hA_nn hdiff => ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ =>
    (hhi L hL P hB5 n hn3 hn6 O (c₁ t) (c₂ t) (A_ch t) (hA_nn t) (hdiff t)).2.2.2

/-! ### 3. Unrestricted `t ≤ 0` Initial-Layer Extension (`ExternalInputs.lean:573`) -/

/-- Unrestricted-`t` printed `h = 0` initial kinetic energy: equals `printedH0Energy` for `t > 0`
and `0` for `t ≤ 0`, discharging `BlockClosureExternalInputs.initial_weight_eq` for ALL `t : ℝ`. -/
noncomputable def printedH0EnergyExt (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (c0 d0 t R_star : ℝ) (V : TorusConfig M m) : ℝ :=
  if 0 < t then printedH0Energy M m c0 d0 t R_star V else 0

/-- Unrestricted-`t` printed `h = 0` mandatory cover factor: equals `printedH0Cover` (with
radius `R_pad_of_t t ≥ maskReadingRadius M t R_star`) for `t > 0`, and `torusBoltzmannWeight`
for `t ≤ 0`. -/
noncomputable def printedH0CoverExt (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (c0 d0 t R_star β : ℝ) (R_pad_of_t : ℝ → ℕ) (V : TorusConfig M m) : ℝ :=
  if 0 < t then printedH0Cover M m c0 d0 t R_star β (R_pad_of_t t) V
  else torusBoltzmannWeight M m β V

private lemma measurable_torusBoltzmannWeight_ext (M : PCMGroupRep) (m : ℕ) [NeZero m] (β : ℝ) :
    Measurable (torusBoltzmannWeight M m β) := by
  unfold torusBoltzmannWeight torusSqChordEnergy
  have hfrob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
  have hedge : ∀ (x : TorusSite m) (step : TorusSite m),
      Measurable (fun V : TorusConfig M m => torusEdgeChord M V x step) := fun x step => by
    unfold torusEdgeChord PCMGroupRep.chordDist
    exact (Real.continuous_sqrt.comp (hfrob.comp
      ((M.ρ_continuous.comp (continuous_apply x)).sub
        (M.ρ_continuous.comp (continuous_apply (x + step)))))).measurable
  refine Real.measurable_exp.comp (measurable_const.mul ?_)
  refine Finset.measurable_sum Finset.univ fun x _ => ?_
  exact ((hedge x (stepX m)).pow_const 2).add ((hedge x (stepY m)).pow_const 2)

/-- Complete unrestricted-`t` verification of ALL `BlockClosureExternalInputs` `h = 0` fields
(including `initial_weight_eq` for ALL `t : ℝ`, ALL `β : ℝ`, ALL `V`, unrestricted measurability,
unrestricted `cover_nonneg`, reflection symmetry for ALL `t : ℝ`, and all positive-cutoff bounds)! -/
public theorem printedH0Ext_all_initial_fields (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {c0 d0 R_star : ℝ} (hc0 : 0 < c0) (hc0_le : c0 ≤ 1)
    (hd0 : 0 < d0) (hd0_half : d0 ≤ c0 / 2) (hR : 0 < R_star)
    (R_pad_of_t : ℝ → ℕ) (hRpad : ∀ t > 0, maskReadingRadius M t R_star ≤ R_pad_of_t t) :
    -- 1. Unrestricted `h = 0` Boltzmann identity for ALL `t β : ℝ` and ALL `V` (`ExternalInputs:573`)
    (∀ t β : ℝ, ∀ V : TorusConfig M m,
      retainedDensityWeight β (printedH0EnergyExt M m c0 d0 t R_star) (fun _ => 0)
        (printedH0CoverExt M m c0 d0 t R_star β R_pad_of_t) V =
      torusBoltzmannWeight M m β V) ∧
    -- 2. Unrestricted measurability for ALL `t β : ℝ`
    (∀ t : ℝ, Measurable (printedH0EnergyExt M m c0 d0 t R_star)) ∧
    (∀ t β : ℝ, Measurable (printedH0CoverExt M m c0 d0 t R_star β R_pad_of_t)) ∧
    -- 3. Unrestricted nonnegativity of the cover factor for ALL `t β : ℝ` and ALL `V`
    (∀ t β : ℝ, ∀ V : TorusConfig M m,
      0 ≤ printedH0CoverExt M m c0 d0 t R_star β R_pad_of_t V) ∧
    -- 4. Exact `x`-reflection symmetry for ALL `t : ℝ` and ALL `V`
    (∀ t : ℝ, ∀ V : TorusConfig M m,
      printedH0EnergyExt M m c0 d0 t R_star (fun x => V (reflectXSite x)) =
        printedH0EnergyExt M m c0 d0 t R_star V) ∧
    -- 5. Positive-cutoff kinetic lower bound (`ExternalInputs:620`)
    (∀ t : ℝ, 0 < t → ∀ V : TorusConfig M m,
      d0 * torusCappedChordSum M t V ≤ printedH0EnergyExt M m c0 d0 t R_star V) ∧
    -- 6. Band upper bound `≤ 1` and small-ball `Ξ = 1` & `E ≤ 4 m² / H` (`ExternalInputs:629–640`)
    (∀ P H β : ℝ, 2 ≤ P → 8 ≤ H → 0 ≤ β → ∀ V : TorusConfig M m,
      printedH0CoverExt M m c0 d0 (terminalCutoff P H) R_star β R_pad_of_t V ≤ 1) ∧
    (∀ P H β : ℝ, 2 ≤ P → 8 ≤ H → ∀ V : TorusConfig M m,
      torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      printedH0CoverExt M m c0 d0 (terminalCutoff P H) R_star β R_pad_of_t V = 1 ∧
      printedH0EnergyExt M m c0 d0 (terminalCutoff P H) R_star V ≤ 4 * (m : ℝ) ^ 2 / H) := by
  obtain ⟨hm_E, hm_C, hE_lo, hC_band, hsmall⟩ :=
    printedH0_full_layer_bounds M m hc0 hc0_le hd0 hd0_half hR
  have ht_cut_pos : ∀ P H : ℝ, 2 ≤ P → 8 ≤ H → 0 < terminalCutoff P H := fun P H hP hH => by
    unfold terminalCutoff
    have hH_pos : 0 < H := by linarith
    have hlog_pos : 0 < Real.log H := Real.log_pos (by linarith)
    positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t β V
    by_cases ht : 0 < t
    · have hE : printedH0EnergyExt M m c0 d0 t R_star = printedH0Energy M m c0 d0 t R_star := by
        ext W; simp [printedH0EnergyExt, ht]
      have hC : printedH0CoverExt M m c0 d0 t R_star β R_pad_of_t =
          printedH0Cover M m c0 d0 t R_star β (R_pad_of_t t) := by
        ext W; simp [printedH0CoverExt, ht]
      rw [hE, hC]
      exact printedH0_exact_boltzmann_factorization M m ht hR (hRpad t ht) V
    · unfold retainedDensityWeight printedH0EnergyExt printedH0CoverExt
      simp [ht]
  · intro t
    by_cases ht : 0 < t
    · have hE : printedH0EnergyExt M m c0 d0 t R_star = printedH0Energy M m c0 d0 t R_star := by
        ext W; simp [printedH0EnergyExt, ht]
      rw [hE]; exact hm_E t
    · have hE : printedH0EnergyExt M m c0 d0 t R_star = fun _ => 0 := by
        ext W; simp [printedH0EnergyExt, ht]
      rw [hE]; exact measurable_const
  · intro t β
    by_cases ht : 0 < t
    · have hC : printedH0CoverExt M m c0 d0 t R_star β R_pad_of_t =
          printedH0Cover M m c0 d0 t R_star β (R_pad_of_t t) := by
        ext W; simp [printedH0CoverExt, ht]
      rw [hC]; exact hm_C t β (R_pad_of_t t) ht (hRpad t ht)
    · have hC : printedH0CoverExt M m c0 d0 t R_star β R_pad_of_t = torusBoltzmannWeight M m β := by
        ext W; simp [printedH0CoverExt, ht]
      rw [hC]; exact measurable_torusBoltzmannWeight_ext M m β
  · intro t β V
    unfold printedH0CoverExt
    split_ifs with ht
    · unfold printedH0Cover
      refine Finset.prod_nonneg fun C _ => ?_
      unfold printedH0GuardedCompWeight
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · unfold torusBoltzmannWeight; exact (Real.exp_pos _).le
  · intro t V
    unfold printedH0EnergyExt
    split_ifs with ht
    · exact printedH0Energy_reflectX_eq M m c0 d0 t R_star V
    · rfl
  · intro t ht V
    simp only [printedH0EnergyExt, ht, ↓reduceIte]
    exact hE_lo t ht.le V
  · intro P H β hP hH hβ V
    have ht := ht_cut_pos P H hP hH
    simp only [printedH0CoverExt, ht, ↓reduceIte]
    exact (hC_band (terminalCutoff P H) β (R_pad_of_t (terminalCutoff P H)) ht.le hβ V).2
  · intro P H β hP hH V hV
    have ht := ht_cut_pos P H hP hH
    simp only [printedH0CoverExt, printedH0EnergyExt, ht, ↓reduceIte]
    exact hsmall P H β hP hH (R_pad_of_t (terminalCutoff P H)) V hV

/-! ### 4. Actual Coordinate-Hit `(D.1)` Verification & Concrete `ℤ²` Walk-Hit Multiplicity -/

/-- Elementary inequality `√e ≤ e^{1/8}` for `0 ≤ e ≤ 1`. -/
public lemma sqrt_le_rpow_eighth {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    Real.sqrt e ≤ e ^ (1 / 8 : ℝ) := by
  rcases eq_or_lt_of_le he0 with rfl | hpos
  · simp
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hpos he1 (by norm_num)

/-- Concrete `ℤ²` ball cardinality: the number of lattice sites `y ∈ ℤ²` with
`|y.1 - x.1| + |y.2 - x.2| ≤ R` is at most `(2 * R + 1)²`. -/
public lemma lattice_l1_ball_card_le (x : LatticeSite) (R : ℕ) :
    ((Finset.Icc (x.1 - (R : ℤ)) (x.1 + (R : ℤ)) ×ˢ
        Finset.Icc (x.2 - (R : ℤ)) (x.2 + (R : ℤ))).card : ℕ) = (2 * R + 1) ^ 2 := by
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (x.1 + (R : ℤ) + 1 - (x.1 - (R : ℤ))).toNat = 2 * R + 1 := by omega
  have h2 : (x.2 + (R : ℤ) + 1 - (x.2 - (R : ℤ))).toNat = 2 * R + 1 := by omega
  rw [h1, h2, sq]

/-- Concrete `ℤ²` walk coordinate-hit multiplicity bound (`v1.tex:1109–1119`):
for a fixed anchor site `x₀ ∈ ℤ²`, step radius `R_step : ℕ`, read radius `R_rad : ℕ`, and walk
length `k : ℕ`, any finite set `W` of `(k + 1)`-vertex walks `w : Fin (k + 1) → LatticeSite`
satisfying
1. step constraint `|w (j+1).1 - w j.1| ≤ R_step ∧ |w (j+1).2 - w j.2| ≤ R_step`, and
2. hit constraint `∃ j : Fin (k + 1), |w j.1 - x₀.1| ≤ R_rad ∧ |w j.2 - x₀.2| ≤ R_rad`
has cardinality `W.card ≤ (k + 1) * (2 * R_rad + 1)² * ((2 * R_step + 1)²)^k`! -/
public theorem lattice_walk_coord_hit_card_le (x₀ : LatticeSite) (R_rad R_step k : ℕ)
    (W : Finset (Fin (k + 1) → LatticeSite))
    (hstep : ∀ w ∈ W, ∀ (j : ℕ) (hj : j + 1 < k + 1),
      |(w ⟨j + 1, hj⟩).1 - (w ⟨j, Nat.lt_of_succ_lt hj⟩).1| ≤ (R_step : ℤ) ∧
      |(w ⟨j + 1, hj⟩).2 - (w ⟨j, Nat.lt_of_succ_lt hj⟩).2| ≤ (R_step : ℤ))
    (hhit : ∀ w ∈ W, ∃ j : Fin (k + 1),
      |(w j).1 - x₀.1| ≤ (R_rad : ℤ) ∧ |(w j).2 - x₀.2| ≤ (R_rad : ℤ)) :
    W.card ≤ (k + 1) * (2 * R_rad + 1) ^ 2 * ((2 * R_step + 1) ^ 2) ^ k := by
  let B_rad : Finset LatticeSite :=
    Finset.Icc (x₀.1 - (R_rad : ℤ)) (x₀.1 + (R_rad : ℤ)) ×ˢ
      Finset.Icc (x₀.2 - (R_rad : ℤ)) (x₀.2 + (R_rad : ℤ))
  let B_step : Finset LatticeSite :=
    Finset.Icc (-(R_step : ℤ)) (R_step : ℤ) ×ˢ
      Finset.Icc (-(R_step : ℤ)) (R_step : ℤ)
  have hBrad_card : B_rad.card = (2 * R_rad + 1) ^ 2 := lattice_l1_ball_card_le x₀ R_rad
  have hBstep_card : B_step.card = (2 * R_step + 1) ^ 2 := by
    have h := lattice_l1_ball_card_le (0, 0) R_step
    simpa [B_step] using h
  -- Encode each walk `w ∈ W` by `(j_hit, w j_hit, fun i : Fin k => w(i+1) - w(i))`!
  let encTarget := Fin (k + 1) × LatticeSite × (Fin k → LatticeSite)
  let T_fin : Finset encTarget :=
    (Finset.univ : Finset (Fin (k + 1))) ×ˢ
      (B_rad ×ˢ (Fintype.piFinset (fun _ : Fin k => B_step)))
  have hT_card : T_fin.card = (k + 1) * (2 * R_rad + 1) ^ 2 * ((2 * R_step + 1) ^ 2) ^ k := by
    dsimp only [T_fin]
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hBrad_card, hBstep_card]
    ring
  classical
  let enc : (Fin (k + 1) → LatticeSite) → encTarget := fun w =>
    if hw : w ∈ W then
      let j₀ := (hhit w hw).choose
      (j₀, w j₀, fun i : Fin k =>
        ((w ⟨i.val + 1, by omega⟩).1 - (w ⟨i.val, by omega⟩).1,
         (w ⟨i.val + 1, by omega⟩).2 - (w ⟨i.val, by omega⟩).2))
    else (⟨0, Nat.zero_lt_succ k⟩, (0, 0), fun _ => (0, 0))
  have henc_mem : ∀ w ∈ W, enc w ∈ T_fin := by
    intro w hw
    dsimp only [enc, T_fin]
    rw [dite_eq_left hw, Finset.mem_product, Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_, Fintype.mem_piFinset.mpr fun i => ?_⟩
    · have hj := (hhit w hw).choose_spec
      simp only [B_rad, Finset.mem_product, Finset.mem_Icc]
      constructor <;> constructor <;> linarith [abs_le.mp hj.1, abs_le.mp hj.2]
    · have hs := hstep w hw i.val (by omega)
      simp only [B_step, Finset.mem_product, Finset.mem_Icc]
      constructor <;> constructor <;> linarith [abs_le.mp hs.1, abs_le.mp hs.2]
  have henc_inj : Set.InjOn enc (W : Set (Fin (k + 1) → LatticeSite)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁' : w₁ ∈ W := Finset.mem_coe.mp hw₁
    have hw₂' : w₂ ∈ W := Finset.mem_coe.mp hw₂
    dsimp only [enc] at heq
    rw [dite_eq_left hw₁', dite_eq_left hw₂'] at heq
    have hj_eq : (hhit w₁ hw₁').choose = (hhit w₂ hw₂').choose := congrArg Prod.fst heq
    have hval_eq : w₁ (hhit w₁ hw₁').choose = w₂ (hhit w₂ hw₂').choose :=
      congrArg (fun p => p.2.1) heq
    have hdiff_eq := congrArg (fun p => p.2.2) heq
    let j₀ := (hhit w₁ hw₁').choose
    have hj₀_lt : j₀.val < k + 1 := j₀.isLt
    have hval_j0 : w₁ j₀ = w₂ j₀ := by
      dsimp only [j₀]; rw [hval_eq, hj_eq]
    have hstep_eq : ∀ (i : ℕ) (hi : i < k),
        ((w₁ ⟨i + 1, by omega⟩).1 - (w₁ ⟨i, by omega⟩).1,
         (w₁ ⟨i + 1, by omega⟩).2 - (w₁ ⟨i, by omega⟩).2) =
        ((w₂ ⟨i + 1, by omega⟩).1 - (w₂ ⟨i, by omega⟩).1,
         (w₂ ⟨i + 1, by omega⟩).2 - (w₂ ⟨i, by omega⟩).2) :=
      fun i hi => congrFun hdiff_eq ⟨i, hi⟩
    -- Reconstruct `w₁ m = w₂ m` for all `m : Fin (k + 1)` by stepping away from `j₀`
    have hright : ∀ (d : ℕ) (hd : j₀.val + d < k + 1),
        w₁ ⟨j₀.val + d, hd⟩ = w₂ ⟨j₀.val + d, hd⟩ := by
      intro d
      induction d with
      | zero => intro _; simpa using hval_j0
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hst := hstep_eq (j₀.val + d) (by omega)
        simp only [Prod.mk.injEq] at hst
        have hprev1 := congrArg Prod.fst hprev
        have hprev2 := congrArg Prod.snd hprev
        have hidx : (⟨j₀.val + (d + 1), hd⟩ : Fin (k + 1)) = ⟨j₀.val + d + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        exact Prod.ext (by omega) (by omega)
    have hleft : ∀ (d : ℕ) (hd : d ≤ j₀.val),
        w₁ ⟨j₀.val - d, by omega⟩ = w₂ ⟨j₀.val - d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; simpa using hval_j0
      | succ d ih =>
        intro hd
        have hnext := ih (by omega)
        have hst := hstep_eq (j₀.val - (d + 1)) (by omega)
        have hidx : j₀.val - (d + 1) + 1 = j₀.val - d := by omega
        simp only [hidx, Prod.mk.injEq] at hst
        have hnext1 := congrArg Prod.fst hnext
        have hnext2 := congrArg Prod.snd hnext
        exact Prod.ext (by omega) (by omega)
    ext m
    · have hm_lt : m.val < k + 1 := m.isLt
      by_cases hm : j₀.val ≤ m.val
      · have h := hright (m.val - j₀.val) (by omega)
        have heq_idx : (⟨j₀.val + (m.val - j₀.val), by omega⟩ : Fin (k + 1)) = m :=
          Fin.ext (by dsimp; omega)
        rw [heq_idx] at h; exact congrArg Prod.fst h
      · have h := hleft (j₀.val - m.val) (by omega)
        have heq_idx : (⟨j₀.val - (j₀.val - m.val), by omega⟩ : Fin (k + 1)) = m :=
          Fin.ext (by dsimp; omega)
        rw [heq_idx] at h; exact congrArg Prod.fst h
    · have hm_lt : m.val < k + 1 := m.isLt
      by_cases hm : j₀.val ≤ m.val
      · have h := hright (m.val - j₀.val) (by omega)
        have heq_idx : (⟨j₀.val + (m.val - j₀.val), by omega⟩ : Fin (k + 1)) = m :=
          Fin.ext (by dsimp; omega)
        rw [heq_idx] at h; exact congrArg Prod.snd h
      · have h := hleft (j₀.val - m.val) (by omega)
        have heq_idx : (⟨j₀.val - (j₀.val - m.val), by omega⟩ : Fin (k + 1)) = m :=
          Fin.ext (by dsimp; omega)
        rw [heq_idx] at h; exact congrArg Prod.snd h
  calc W.card
      = (W.image enc).card := (Finset.card_image_of_injOn henc_inj).symm
    _ ≤ T_fin.card := Finset.card_le_card (Finset.image_subset_iff.mpr henc_mem)
    _ = (k + 1) * (2 * R_rad + 1) ^ 2 * ((2 * R_step + 1) ^ 2) ^ k := hT_card

/-- **Exact Simultaneous Verification of `(D.1)` AND `(D.2)` from Per-Coordinate Hop-Class
Hit Multiplicities (`[SharpO4 App D]`, `v1.tex:1100–1135`):**
fixing ONE scalar coordinate `i : Fin N` and summing over ALL factors `α : ιR` reading `i`
(`i ∈ I_supp α`) yields BOTH:
- `(D.1)`: `∑_{α : i ∈ I_supp α} √(e_α) ≤ 1 / (64 c_*)` (and even with `e_α^{1/8}`!), AND
- `(D.2)`: `(2 + 4 c_* |I_supp α|) √(e_α) ≤ (1/4) log(1 / e_α)` for EVERY `α : ιR`,
uniformly for all `M ≥ M₀` independent of `N`, `ιR`, `I_supp`, `e_α`! -/
public theorem appD_verify_D1_and_D2_from_hop_hits
    {c_star C_I C_p C_e c_L B' : ℝ}
    (hc_star : 0 < c_star) (hCI : 0 ≤ C_I) (hCp : 1 ≤ C_p)
    (hCe : 0 < C_e) (hcL : 0 < c_L) (hB' : 0 ≤ B') (D : ℕ) :
    ∃ M₀ : ℝ, 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ (N : ℕ) (ιR : Type*) [Fintype ιR]
        (I_supp : ιR → Finset (Fin N)) (e_α : ιR → ℝ) (hop : ιR → ℕ),
        (∀ α, 1 ≤ hop α) →
        (∀ α, ((I_supp α).card : ℝ) ≤ C_I * (1 + (hop α : ℝ)) * M ^ D) →
        (∀ α, 0 < e_α α ∧ e_α α ≤ C_e * Real.exp (-c_L * M * (hop α : ℝ))) →
        (∀ (i : Fin N) (r : ℕ),
          ((Finset.univ.filter (fun α : ιR => i ∈ I_supp α ∧ hop α = r + 1)).card : ℝ) ≤
            (C_p * M ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D *
              Real.exp (B' * ((r + 1 : ℕ) : ℝ))) →
        (∀ α : ιR, 0 < e_α α ∧ e_α α ≤ 1) ∧
        (∀ i : Fin N, ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α),
            (e_α α) ^ (1 / 8 : ℝ) ≤ 1 / (64 * c_star)) ∧
        (∀ i : Fin N, ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α),
            Real.sqrt (e_α α) ≤ 1 / (64 * c_star)) ∧
        (∀ α : ιR, (2 + 4 * c_star * ((I_supp α).card : ℝ)) * Real.sqrt (e_α α) ≤
            (1 / 4 : ℝ) * Real.log (1 / e_α α)) := by
  obtain ⟨M₁, hM₁, hD2⟩ := appD_cond_D2_of_large_M hc_star hCI hCe hcL D
  obtain ⟨M₂, hM₂, hD1_ser⟩ := appD_weighted_eighth_path_sum_small
    hCp hCe hcL hB' (by positivity : (0 : ℝ) < 1 / (64 * c_star)) D
  refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun M hM N ιR _ I_supp e_α hop
    hhop_ge1 hI_card he_bounds hhit_card => ?_⟩
  have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) hM
  have hD2_all : ∀ α : ιR, e_α α ≤ 1 ∧
      (2 + 4 * c_star * ((I_supp α).card : ℝ)) * Real.sqrt (e_α α) ≤
        (1 / 4 : ℝ) * Real.log (1 / e_α α) := fun α =>
    hD2 M hM1 (hop α) (hhop_ge1 α) (I_supp α).card (e_α α)
      (hI_card α) (he_bounds α).1 (he_bounds α).2
  have he_01 : ∀ α : ιR, 0 < e_α α ∧ e_α α ≤ 1 := fun α => ⟨(he_bounds α).1, (hD2_all α).1⟩
  obtain ⟨hser_summ, hser_le⟩ := hD1_ser M hM2
  -- For each coordinate `i : Fin N`, partition `{α | i ∈ I_supp α}` by `r = hop α - 1`
  have hD1_eighth : ∀ i : Fin N, ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α),
      (e_α α) ^ (1 / 8 : ℝ) ≤ 1 / (64 * c_star) := by
    intro i
    classical
    let S_i : Finset ιR := Finset.univ.filter (fun α => i ∈ I_supp α)
    let R_max : ℕ := S_i.sup hop
    let part : ℕ → Finset ιR := fun r =>
      Finset.univ.filter (fun α : ιR => i ∈ I_supp α ∧ hop α = r + 1)
    have hdisj : (Finset.range R_max : Set ℕ).PairwiseDisjoint part := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro α h1 h2
      have eq1 := (Finset.mem_filter.mp h1).2.2
      have eq2 := (Finset.mem_filter.mp h2).2.2
      exact hne (by omega)
    have hbi : (Finset.range R_max).biUnion part = S_i := by
      ext α
      simp only [Finset.mem_biUnion, Finset.mem_range, part, S_i, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hi
        have h1 : 1 ≤ hop α := hhop_ge1 α
        have hle : hop α ≤ R_max := Finset.le_sup (f := hop) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        exact ⟨hop α - 1, by omega, hi, by omega⟩
    let term : ℕ → ℝ := fun r =>
      (C_p * M ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
        (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)
    have hterm_nn : ∀ r : ℕ, 0 ≤ term r := fun r => by
      have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_trans hM₁ hM1)
      have h1 : 0 ≤ (C_p * M ^ D) ^ (r + 2) := by positivity
      have h2 : 0 ≤ (2 + (r : ℝ)) ^ D := by positivity
      have h3 : 0 ≤ Real.exp (B' * ((r + 1 : ℕ) : ℝ)) := (Real.exp_pos _).le
      have h4 : 0 ≤ (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) :=
        Real.rpow_nonneg (mul_nonneg hCe.le (Real.exp_nonneg _)) _
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
    calc (∑ α ∈ S_i, (e_α α) ^ (1 / 8 : ℝ))
        = ∑ r ∈ Finset.range R_max, ∑ α ∈ part r, (e_α α) ^ (1 / 8 : ℝ) := by
          rw [← hbi, Finset.sum_biUnion hdisj]
      _ ≤ ∑ r ∈ Finset.range R_max, term r := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hpt : ∀ α ∈ part r, (e_α α) ^ (1 / 8 : ℝ) ≤
              (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) := by
            intro α hα
            have hhop_eq : hop α = r + 1 := (Finset.mem_filter.mp hα).2.2
            have hle := (he_bounds α).2
            rw [hhop_eq] at hle
            exact Real.rpow_le_rpow (he_bounds α).1.le hle (by norm_num)
          calc (∑ α ∈ part r, (e_α α) ^ (1 / 8 : ℝ))
              ≤ ∑ _α ∈ part r, (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) :=
                Finset.sum_le_sum hpt
            _ = ((part r).card : ℝ) *
                  (C_e * Real.exp (-c_L * M * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ term r :=
                mul_le_mul_of_nonneg_right (hhit_card i r)
                  (Real.rpow_nonneg (mul_nonneg hCe.le (Real.exp_nonneg _)) _)
      _ ≤ ∑' r : ℕ, term r := hser_summ.sum_le_tsum (Finset.range R_max) (fun r _ => hterm_nn r)
      _ ≤ 1 / (64 * c_star) := hser_le
  have hD1_sqrt : ∀ i : Fin N, ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α),
      Real.sqrt (e_α α) ≤ 1 / (64 * c_star) := fun i =>
    (Finset.sum_le_sum fun α _ => sqrt_le_rpow_eighth (he_01 α).1.le (he_01 α).2).trans
      (hD1_eighth i)
  exact ⟨he_01, hD1_eighth, hD1_sqrt, fun α => (hD2_all α).2⟩

/-- Direct application wrapper plugging `appD_verify_D1_and_D2_from_hop_hits` straight into
`SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product`! -/
public theorem appD_gaussian_product_from_hop_hits
    (H_blk : SharpO4ClusterBlockInputs)
    {c_star C_I C_p C_e c_L B' : ℝ}
    (hc_star : 0 < c_star) (hCI : 0 ≤ C_I) (hCp : 1 ≤ C_p)
    (hCe : 0 < C_e) (hcL : 0 < c_L) (hB' : 0 ≤ B') (D : ℕ) :
    ∃ M₀ : ℝ, 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ (N : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → (Fin N → ℝ)),
        (∀ v : Fin N → ℝ, ∃ σsq : NNReal, (σsq : ℝ) ≤ c_star * ∑ i : Fin N, (v i) ^ 2 ∧
          HasLaw (fun ω => ∑ i, v i * X ω i) (gaussianReal 0 σsq) P) →
        ∀ (ιR : Type) [Fintype ιR]
          (I_supp : ιR → Finset (Fin N)) (e_α : ιR → ℝ) (hop : ιR → ℕ)
          (R_fac : ιR → Ω → ℝ) (ord_prod fail_prod score : Ω → ℝ)
          (E_fail : Set Ω) (τ : ℝ) (n_fail : ℕ) (M_ord M_score : ℝ),
          (∀ α, 1 ≤ hop α) →
          (∀ α, ((I_supp α).card : ℝ) ≤ C_I * (1 + (hop α : ℝ)) * M ^ D) →
          (∀ α, 0 < e_α α ∧ e_α α ≤ C_e * Real.exp (-c_L * M * (hop α : ℝ))) →
          (∀ (i : Fin N) (r : ℕ),
            ((Finset.univ.filter (fun α : ιR => i ∈ I_supp α ∧ hop α = r + 1)).card : ℝ) ≤
              (C_p * M ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D *
                Real.exp (B' * ((r + 1 : ℕ) : ℝ))) →
          MeasurableSet E_fail →
          (n_fail = 0 → E_fail = Set.univ) →
          0 ≤ τ →
          (P E_fail).toReal ≤ Real.exp (-τ * (n_fail : ℝ)) →
          Measurable ord_prod →
          Measurable fail_prod →
          Measurable score →
          (∀ α, Measurable (R_fac α)) →
          (∀ ω, (ω ∈ E_fail → |fail_prod ω| ≤ 1) ∧ (ω ∉ E_fail → fail_prod ω = 0)) →
          0 ≤ M_ord → 0 ≤ M_score →
          (∀ ω, |ord_prod ω| ≤ M_ord) →
          Integrable (fun ω => (score ω) ^ 4) P →
          (∫ ω, (score ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ M_score →
          (∀ α ω, |R_fac α ω| ≤ Real.sqrt (e_α α) *
            Real.exp (2 * Real.sqrt (e_α α) * (1 + ∑ i ∈ I_supp α, (X ω i) ^ 2))) →
          Integrable (fun ω => ord_prod ω * fail_prod ω * score ω * ∏ α : ιR, R_fac α ω) P →
          |∫ ω, (ord_prod ω * fail_prod ω * score ω * ∏ α : ιR, R_fac α ω) ∂P| ≤
            M_ord * M_score * Real.exp (-(τ * (n_fail : ℝ)) / 2) *
              ∏ α : ιR, (e_α α) ^ (1 / 4 : ℝ) := by
  obtain ⟨M₀, hM₀, hver⟩ :=
    appD_verify_D1_and_D2_from_hop_hits hc_star hCI hCp hCe hcL hB' D
  refine ⟨M₀, hM₀, fun M hM N Ω _ P _ X hX ιR _ I_supp e_α hop R_fac ord_prod fail_prod
    score E_fail τ n_fail M_ord M_score hhop hI he hhit hEm hn0 hτ hPE hmO hmF hmS hmR hfail
    hMO hMS hord hsc4 hsc4b hRb hint => ?_⟩
  obtain ⟨he_01, _, hD1, hD2⟩ := hver M hM N ιR I_supp e_α hop hhop hI he hhit
  exact H_blk.sharpO4_appD_gaussian_product N c_star hc_star Ω P X hX ιR I_supp e_α R_fac
    ord_prod fail_prod score E_fail τ n_fail M_ord M_score he_01 hD1 hD2 hEm hn0 hτ hPE
    hmO hmF hmS hmR hfail hMO hMS hord hsc4 hsc4b hRb hint

/-! ### 5. Truncated Second-Order Cumulant Expansion for Unbounded Vertices (`v1.tex:1475–1478`) -/

/-- Elementary logarithm Lipschitz bound on `[a, ∞)` (`a > 0`): `|log x - log y| ≤ |x - y| / a`. -/
private lemma abs_log_sub_log_le_div {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have hle_case : ∀ u v : ℝ, a ≤ u → u ≤ v → Real.log v - Real.log u ≤ (v - u) / a := by
    intro u v hau huv
    have hu : 0 < u := lt_of_lt_of_le ha hau
    have hv : 0 < v := lt_of_lt_of_le hu huv
    rw [← Real.log_div hv.ne' hu.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu)
    have hsub : v / u - 1 = (v - u) / u := by field_simp [hu.ne']
    rw [hsub] at hlog
    exact hlog.trans (div_le_div_of_nonneg_left (by linarith) ha hau)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le ha hx) hxy)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle_case x y hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le ha hy) hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle_case y x hy hyx

/-- **Second-Order Cumulant Expansion with Truncation & Tail Control (`v1.tex:1475–1478`):**
extends `cumulant_second_order_asymp` from bounded vertices to **unbounded measurable vertices**
`V₁, V₂ : Ω → ℝ` (such as Gaussian polynomials) via a measurable good truncation event `E_good`
on which `|V₁| ≤ K₁` and `|V₂| ≤ K₂`, with explicit exponential and moment tail bounds on `E_goodᶜ`! -/
public theorem cumulant_second_order_asymp_with_truncation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (V₁ V₂ : Ω → ℝ) (hV₁_meas : Measurable V₁) (hV₂_meas : Measurable V₂)
    (hV₁_int : Integrable V₁ P) (hV₂_int : Integrable V₂ P)
    (hV₁sq_int : Integrable (fun ω => (V₁ ω) ^ 2) P)
    (E_good : Set Ω) (hE_meas : MeasurableSet E_good)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hV₁_good : ∀ ω ∈ E_good, |V₁ ω| ≤ K₁) (hV₂_good : ∀ ω ∈ E_good, |V₂ ω| ≤ K₂)
    (δ₀ δ₁ δ₂ δ₁₂ : ℝ) (_hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (_hδ₁₂ : 0 ≤ δ₁₂)
    (hP_bad : (P E_goodᶜ).toReal ≤ δ₀)
    (htail_V₁ : ∫ ω in E_goodᶜ, |V₁ ω| ∂P ≤ δ₁)
    (htail_V₂ : ∫ ω in E_goodᶜ, |V₂ ω| ∂P ≤ δ₂)
    (htail_V₁sq : ∫ ω in E_goodᶜ, (V₁ ω) ^ 2 ∂P ≤ δ₁₂) :
    ∃ (t₀ C_cum : ℝ), 0 < t₀ ∧ 0 ≤ C_cum ∧
      ∀ (t ε_tail : ℝ), |t| ≤ t₀ → 0 ≤ ε_tail →
        ε_tail + δ₀ ≤ 1 / 4 →
        Integrable (fun ω => Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω)) P →
        (∫ ω in E_goodᶜ, Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) ∂P) ≤ ε_tail →
        |(-Real.log (∫ ω, Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω) ∂P)) -
          (t * (∫ ω, V₁ ω ∂P) +
            t ^ 2 * ((∫ ω, V₂ ω ∂P) -
              (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2)))| ≤
          C_cum * |t| ^ 3 + 4 * (ε_tail + δ₀) +
            |t| * δ₁ + t ^ 2 * (δ₂ + (1 / 2 : ℝ) * (δ₁₂ + δ₁ * (2 * K₁ + δ₁))) := by
  let W₁ : Ω → ℝ := E_good.indicator V₁
  let W₂ : Ω → ℝ := E_good.indicator V₂
  have hW₁_meas : Measurable W₁ := hV₁_meas.indicator hE_meas
  have hW₂_meas : Measurable W₂ := hV₂_meas.indicator hE_meas
  have hW₁_bdd : ∀ ω, |W₁ ω| ≤ K₁ := fun ω => by
    dsimp only [W₁, Set.indicator]; split_ifs with h
    · exact hV₁_good ω h
    · simpa using hK₁
  have hW₂_bdd : ∀ ω, |W₂ ω| ≤ K₂ := fun ω => by
    dsimp only [W₂, Set.indicator]; split_ifs with h
    · exact hV₂_good ω h
    · simpa using hK₂
  obtain ⟨t₁, C_cum, ht₁_pos, hCcum_nn, hcum_W⟩ :=
    cumulant_second_order_asymp P W₁ W₂ hW₁_meas hW₂_meas K₁ K₂ hK₁ hK₂ hW₁_bdd hW₂_bdd
  let K : ℝ := K₁ + K₂ + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  let t₀ : ℝ := min t₁ (1 / (8 * K ^ 2))
  have ht₀_pos : 0 < t₀ := lt_min ht₁_pos (by positivity)
  refine ⟨t₀, C_cum, ht₀_pos, hCcum_nn, fun t ε_tail ht hε_nn hsmall_tail hexp_int hexp_tail => ?_⟩
  have ht_le_t1 : |t| ≤ t₁ := ht.trans (min_le_left _ _)
  have ht_le_K : |t| ≤ 1 / (8 * K ^ 2) := ht.trans (min_le_right _ _)
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith
  have ht_le1 : |t| ≤ 1 := by
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    have h1 : 1 / (8 * K ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    exact ht_le_K.trans h1
  have htK_half : |t| * K ≤ 1 / 2 := by
    have h1 : |t| * K ≤ (1 / (8 * K ^ 2)) * K := mul_le_mul_of_nonneg_right ht_le_K hK_pos.le
    have h2 : (1 / (8 * K ^ 2)) * K = 1 / (8 * K) := by field_simp [hK_pos.ne']
    have h3 : 1 / (8 * K) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let f_V : Ω → ℝ := fun ω => Real.exp (-t * V₁ ω - t ^ 2 * V₂ ω)
  let f_W : Ω → ℝ := fun ω => Real.exp (-t * W₁ ω - t ^ 2 * W₂ ω)
  have hfW_lo : ∀ ω, (1 / 2 : ℝ) ≤ f_W ω := fun ω => by
    have harg : -1 / 2 ≤ -t * W₁ ω - t ^ 2 * W₂ ω := by
      have h1 : |-t * W₁ ω - t ^ 2 * W₂ ω| ≤ |t| * K := by
        have ha := abs_sub (-t * W₁ ω) (t ^ 2 * W₂ ω)
        rw [abs_mul, abs_neg, abs_mul, abs_pow] at ha
        have h1' : |t| * |W₁ ω| ≤ |t| * K₁ := mul_le_mul_of_nonneg_left (hW₁_bdd ω) (abs_nonneg t)
        have h2' : |t| ^ 2 * |W₂ ω| ≤ |t| * K₂ := by
          have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
          calc |t| ^ 2 * |W₂ ω| ≤ |t| * |W₂ ω| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
            _ ≤ |t| * K₂ := mul_le_mul_of_nonneg_left (hW₂_bdd ω) (abs_nonneg t)
        dsimp only [K]; linarith [abs_nonneg t]
      linarith [(abs_le.mp (h1.trans htK_half)).1]
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      linarith
    exact hexp_half.trans (Real.exp_le_exp.mpr harg)
  have hfW_int : Integrable f_W P := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        ((hW₁_meas.const_mul (-t)).sub (hW₂_meas.const_mul (t ^ 2)))).aestronglyMeasurable
      (Real.exp (1 / 2)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 : |-t * W₁ ω - t ^ 2 * W₂ ω| ≤ |t| * K := by
      have ha := abs_sub (-t * W₁ ω) (t ^ 2 * W₂ ω)
      rw [abs_mul, abs_neg, abs_mul, abs_pow] at ha
      have h1' : |t| * |W₁ ω| ≤ |t| * K₁ := mul_le_mul_of_nonneg_left (hW₁_bdd ω) (abs_nonneg t)
      have h2' : |t| ^ 2 * |W₂ ω| ≤ |t| * K₂ := by
        have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
        calc |t| ^ 2 * |W₂ ω| ≤ |t| * |W₂ ω| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
          _ ≤ |t| * K₂ := mul_le_mul_of_nonneg_left (hW₂_bdd ω) (abs_nonneg t)
      dsimp only [K]; linarith [abs_nonneg t]
    exact (abs_le.mp (h1.trans htK_half)).2
  -- Compare `Z_V = ∫ f_V` and `Z_W = ∫ f_W`
  have hZ_W_ge : (1 / 2 : ℝ) ≤ ∫ ω, f_W ω ∂P := by
    have h := integral_mono (integrable_const (1 / 2 : ℝ)) hfW_int hfW_lo
    simpa [MeasureTheory.integral_const, measureReal_def] using h
  have hZ_diff : |(∫ ω, f_V ω ∂P) - (∫ ω, f_W ω ∂P)| ≤ ε_tail + δ₀ := by
    rw [← integral_add_compl hE_meas hexp_int, ← integral_add_compl hE_meas hfW_int]
    have hgood_eq : ∫ ω in E_good, f_V ω ∂P = ∫ ω in E_good, f_W ω ∂P :=
      setIntegral_congr_fun hE_meas fun ω hω => by simp [f_V, f_W, W₁, W₂, hω]
    rw [hgood_eq, add_sub_add_left_eq_sub]
    have hbad_W : ∫ ω in E_goodᶜ, f_W ω ∂P = (P E_goodᶜ).toReal := by
      have heq : ∫ ω in E_goodᶜ, f_W ω ∂P = ∫ _ω in E_goodᶜ, (1 : ℝ) ∂P :=
        setIntegral_congr_fun hE_meas.compl fun ω hω => by
          have hnot : ω ∉ E_good := hω
          simp [f_W, W₁, W₂, Set.indicator_of_notMem hnot]
      rw [heq, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [hbad_W]
    have h1 : 0 ≤ ∫ ω in E_goodᶜ, f_V ω ∂P :=
      setIntegral_nonneg hE_meas.compl fun ω _ => (Real.exp_pos _).le
    have h2 : 0 ≤ (P E_goodᶜ).toReal := ENNReal.toReal_nonneg
    calc |(∫ ω in E_goodᶜ, f_V ω ∂P) - (P E_goodᶜ).toReal|
        ≤ |∫ ω in E_goodᶜ, f_V ω ∂P| + |(P E_goodᶜ).toReal| := abs_sub _ _
      _ = (∫ ω in E_goodᶜ, f_V ω ∂P) + (P E_goodᶜ).toReal := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ ε_tail + δ₀ := add_le_add hexp_tail hP_bad
  have hZ_V_ge : (1 / 4 : ℝ) ≤ ∫ ω, f_V ω ∂P := by
    have h := (abs_le.mp hZ_diff).1
    linarith
  have hZ_W_ge' : (1 / 4 : ℝ) ≤ ∫ ω, f_W ω ∂P := le_trans (by norm_num) hZ_W_ge
  have hlog_diff : |(-Real.log (∫ ω, f_V ω ∂P)) - (-Real.log (∫ ω, f_W ω ∂P))| ≤
      4 * (ε_tail + δ₀) := by
    rw [show -Real.log (∫ ω, f_V ω ∂P) - -Real.log (∫ ω, f_W ω ∂P) =
        -(Real.log (∫ ω, f_V ω ∂P) - Real.log (∫ ω, f_W ω ∂P)) by ring, abs_neg]
    have h1 := abs_log_sub_log_le_div (by norm_num : (0 : ℝ) < 1 / 4) hZ_V_ge hZ_W_ge'
    calc |Real.log (∫ ω, f_V ω ∂P) - Real.log (∫ ω, f_W ω ∂P)|
        ≤ |(∫ ω, f_V ω ∂P) - (∫ ω, f_W ω ∂P)| / (1 / 4 : ℝ) := h1
      _ = 4 * |(∫ ω, f_V ω ∂P) - (∫ ω, f_W ω ∂P)| := by ring
      _ ≤ 4 * (ε_tail + δ₀) := by linarith
  -- Compare moments of `V` and `W`
  have hW₁_int : Integrable W₁ P := hV₁_int.indicator hE_meas
  have hW₂_int : Integrable W₂ P := hV₂_int.indicator hE_meas
  have hW₁sq_int : Integrable (fun ω => (W₁ ω) ^ 2) P :=
    Integrable.of_bound (hW₁_meas.pow_const 2).aestronglyMeasurable (K₁ ^ 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW₁_bdd ω) 2)
  have hm1_diff : |(∫ ω, V₁ ω ∂P) - (∫ ω, W₁ ω ∂P)| ≤ δ₁ := by
    rw [← integral_add_compl hE_meas hV₁_int, ← integral_add_compl hE_meas hW₁_int]
    have hge : ∫ ω in E_good, V₁ ω ∂P = ∫ ω in E_good, W₁ ω ∂P :=
      setIntegral_congr_fun hE_meas fun ω hω => by simp [W₁, hω]
    have hbc : ∫ ω in E_goodᶜ, W₁ ω ∂P = 0 := by
      have : ∫ ω in E_goodᶜ, W₁ ω ∂P = ∫ _ω in E_goodᶜ, (0 : ℝ) ∂P :=
        setIntegral_congr_fun hE_meas.compl fun ω hω => by
          have hnot : ω ∉ E_good := hω
          simp [W₁, Set.indicator_of_notMem hnot]
      rw [this, integral_zero]
    rw [hge, hbc, add_zero, add_sub_cancel_left]
    exact (abs_integral_le_integral_abs).trans htail_V₁
  have hm2_diff : |(∫ ω, V₂ ω ∂P) - (∫ ω, W₂ ω ∂P)| ≤ δ₂ := by
    rw [← integral_add_compl hE_meas hV₂_int, ← integral_add_compl hE_meas hW₂_int]
    have hge : ∫ ω in E_good, V₂ ω ∂P = ∫ ω in E_good, W₂ ω ∂P :=
      setIntegral_congr_fun hE_meas fun ω hω => by simp [W₂, hω]
    have hbc : ∫ ω in E_goodᶜ, W₂ ω ∂P = 0 := by
      have : ∫ ω in E_goodᶜ, W₂ ω ∂P = ∫ _ω in E_goodᶜ, (0 : ℝ) ∂P :=
        setIntegral_congr_fun hE_meas.compl fun ω hω => by
          have hnot : ω ∉ E_good := hω
          simp [W₂, Set.indicator_of_notMem hnot]
      rw [this, integral_zero]
    rw [hge, hbc, add_zero, add_sub_cancel_left]
    exact (abs_integral_le_integral_abs).trans htail_V₂
  have hm1sq_diff : |(∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, (W₁ ω) ^ 2 ∂P)| ≤ δ₁₂ := by
    rw [← integral_add_compl hE_meas hV₁sq_int, ← integral_add_compl hE_meas hW₁sq_int]
    have hge : ∫ ω in E_good, (V₁ ω) ^ 2 ∂P = ∫ ω in E_good, (W₁ ω) ^ 2 ∂P :=
      setIntegral_congr_fun hE_meas fun ω hω => by simp [W₁, hω]
    have hbc : ∫ ω in E_goodᶜ, (W₁ ω) ^ 2 ∂P = 0 := by
      have : ∫ ω in E_goodᶜ, (W₁ ω) ^ 2 ∂P = ∫ _ω in E_goodᶜ, (0 : ℝ) ∂P :=
        setIntegral_congr_fun hE_meas.compl fun ω hω => by
          have hnot : ω ∉ E_good := hω
          simp [W₁, Set.indicator_of_notMem hnot]
      rw [this, integral_zero]
    rw [hge, hbc, add_zero, add_sub_cancel_left]
    rw [abs_of_nonneg (setIntegral_nonneg hE_meas.compl fun ω _ => sq_nonneg _)]
    exact htail_V₁sq
  have hEW1_abs : |∫ ω, W₁ ω ∂P| ≤ K₁ := by
    calc |∫ ω, W₁ ω ∂P| ≤ ∫ ω, |W₁ ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, K₁ ∂P := integral_mono hW₁_int.abs (integrable_const K₁) hW₁_bdd
      _ = K₁ := by simp [MeasureTheory.integral_const, measureReal_def]
  have hm1_sq_diff : |(∫ ω, V₁ ω ∂P) ^ 2 - (∫ ω, W₁ ω ∂P) ^ 2| ≤ δ₁ * (2 * K₁ + δ₁) := by
    rw [show (∫ ω, V₁ ω ∂P) ^ 2 - (∫ ω, W₁ ω ∂P) ^ 2 =
        ((∫ ω, V₁ ω ∂P) - (∫ ω, W₁ ω ∂P)) * ((∫ ω, V₁ ω ∂P) + (∫ ω, W₁ ω ∂P)) by ring,
        abs_mul]
    have hsum : |(∫ ω, V₁ ω ∂P) + (∫ ω, W₁ ω ∂P)| ≤ 2 * K₁ + δ₁ := by
      have hEV1 : |∫ ω, V₁ ω ∂P| ≤ K₁ + δ₁ := by
        have := abs_sub_abs_le_abs_sub (∫ ω, V₁ ω ∂P) (∫ ω, W₁ ω ∂P)
        linarith
      linarith [abs_add_le (∫ ω, V₁ ω ∂P) (∫ ω, W₁ ω ∂P)]
    exact mul_le_mul hm1_diff hsum (abs_nonneg _) hδ₁
  -- Assemble all four pieces via triangle inequality!
  have hW_asymp := hcum_W t ht_le_t1
  let T_V : ℝ := t * (∫ ω, V₁ ω ∂P) +
    t ^ 2 * ((∫ ω, V₂ ω ∂P) - (1 / 2 : ℝ) * ((∫ ω, (V₁ ω) ^ 2 ∂P) - (∫ ω, V₁ ω ∂P) ^ 2))
  let T_W : ℝ := t * (∫ ω, W₁ ω ∂P) +
    t ^ 2 * ((∫ ω, W₂ ω ∂P) - (1 / 2 : ℝ) * ((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, W₁ ω ∂P) ^ 2))
  have hT_diff : |T_W - T_V| ≤
      |t| * δ₁ + t ^ 2 * (δ₂ + (1 / 2 : ℝ) * (δ₁₂ + δ₁ * (2 * K₁ + δ₁))) := by
    have hrew : T_W - T_V =
        t * ((∫ ω, W₁ ω ∂P) - (∫ ω, V₁ ω ∂P)) +
        t ^ 2 * (((∫ ω, W₂ ω ∂P) - (∫ ω, V₂ ω ∂P)) -
          (1 / 2 : ℝ) * (((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P)) -
            ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2))) := by dsimp only [T_W, T_V]; ring
    rw [hrew]
    have h1 := abs_add_le (t * ((∫ ω, W₁ ω ∂P) - (∫ ω, V₁ ω ∂P)))
      (t ^ 2 * (((∫ ω, W₂ ω ∂P) - (∫ ω, V₂ ω ∂P)) -
        (1 / 2 : ℝ) * (((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P)) -
          ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2))))
    rw [abs_mul, abs_sub_comm (∫ ω, W₁ ω ∂P), abs_mul, abs_of_nonneg (sq_nonneg t)] at h1
    have h2 : |((∫ ω, W₂ ω ∂P) - (∫ ω, V₂ ω ∂P)) -
        (1 / 2 : ℝ) * (((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P)) -
          ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2))| ≤
        δ₂ + (1 / 2 : ℝ) * (δ₁₂ + δ₁ * (2 * K₁ + δ₁)) := by
      have ha := abs_sub ((∫ ω, W₂ ω ∂P) - (∫ ω, V₂ ω ∂P))
        ((1 / 2 : ℝ) * (((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P)) -
          ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2)))
      rw [abs_sub_comm (∫ ω, W₂ ω ∂P), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha
      have hb := abs_sub ((∫ ω, (W₁ ω) ^ 2 ∂P) - (∫ ω, (V₁ ω) ^ 2 ∂P))
        ((∫ ω, W₁ ω ∂P) ^ 2 - (∫ ω, V₁ ω ∂P) ^ 2)
      rw [abs_sub_comm (∫ ω, (W₁ ω) ^ 2 ∂P), abs_sub_comm ((∫ ω, W₁ ω ∂P) ^ 2)] at hb
      linarith
    have h3 : |t| * |(∫ ω, V₁ ω ∂P) - (∫ ω, W₁ ω ∂P)| ≤ |t| * δ₁ :=
      mul_le_mul_of_nonneg_left hm1_diff (abs_nonneg t)
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
    linarith
  have hfinal : |(-Real.log (∫ ω, f_V ω ∂P)) - T_V| ≤
      |(-Real.log (∫ ω, f_V ω ∂P)) - (-Real.log (∫ ω, f_W ω ∂P))| +
      |(-Real.log (∫ ω, f_W ω ∂P)) - T_W| + |T_W - T_V| := by
    have h1 := abs_sub_le (-Real.log (∫ ω, f_V ω ∂P)) (-Real.log (∫ ω, f_W ω ∂P)) T_V
    have h2 := abs_sub_le (-Real.log (∫ ω, f_W ω ∂P)) T_W T_V
    linarith
  dsimp only [f_V, f_W, T_V, T_W] at hfinal hlog_diff hW_asymp hT_diff
  linarith

end PCMMassGap
