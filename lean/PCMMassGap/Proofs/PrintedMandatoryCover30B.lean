-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.MandatoryCover30B
public import PCMMassGap.Proofs.InitialLayerAndLaplace30B
public import PCMMassGap.Proofs.CoeffListOrbitAndBlockStep30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Exact Printed `h = 0` Mandatory Cover, Symmetric Line-Graph Distance, Complete Spin Supports & Site-Hit Norm

Proves the exact printed initial (`h = 0`) mandatory cover construction of
`v1.tex:874–882, 910–913, 1194–1202, 1280–1286` (`[SharpO4 (5.3), (5.9), §7.1]`) with ZERO extra axioms:

1. **Undirected Symmetric Line-Graph Bond Distance & Reflection Invariance:**
   - Defines `bondEnd1 e`, `bondEnd2 e`, `endpointMinDist m e f` (minimum Manhattan distance between
     endpoint sets `{e.1, e.2}` and `{f.1, f.2}`), and the undirected line-graph metric
     `symmBondDist m e f := if e = f then 0 else endpointMinDist m e f + 1`.
   - Proves symmetry, triangle inequality, exact reflection invariance under coordinate reversal
     (`symmBondDist_reflectX`, `printedH0Energy_reflectX_eq`), spin-root ball bound `≤ 4 (2 R + 1)²`,
     endpoint-overlap degree bound `≤ 8 (4 R + 1)²`, and uniform finite chord diameter `≤ 2 √(M.repDim)`.
2. **Exact Reflection-Symmetric Printed Mask `m_e(q)` & Finite Reading Radius (`v1.tex:880–882`):**
   - `printedBondMask M m t R_star V e` uses `symmBondDist m e f` and `maskReadingRadius M t R_star`.
   - Proves every bad edge has mask off, every deleted edge has a bad witness within
     `symmBondDist ≤ maskReadingRadius`, and `badBonds = ∅` forces all masks on.
3. **Complete Spin-Site Supports, Site-Overlap Adjacency & Canonical Deleted-Good-Row Assignment:**
   - Defines complete **spin-site supports** `paddedSpinSupp R_pad C : Finset (TorusSite m)`
     (balls of radius `R_pad` around BOTH endpoints of every bond `f ∈ C`) and site-overlap
     adjacency `endpointMinDist m f₁ f₂ ≤ 2 * R_pad`.
   - Proves distinct padded components have **strictly disjoint spin-site supports**
     `Disjoint (paddedSpinSupp R_pad C₁) (paddedSpinSupp R_pad C₂)` (no shared spins!), AND
     every deleted good row `e ∈ deletedGoodRowsOfComp ... C` has **BOTH endpoints inside
     `paddedSpinSupp R_pad C`**, reading ONLY spins inside `paddedSpinSupp R_pad C`!
4. **Locally Guarded Component Weights, Exact Boltzmann Factorization & Fixed-Universe Uniqueness:**
   - Defines `printedH0GuardedCompWeight` multiplying `printedH0CompWeight` by the local indicator
     `∀ f ∈ C, t < r_f`, so the weight vanishes at `V ≡ 1` for every nonempty `C` and satisfies
     the **global supremum bound** `0 ≤ w(C, V) ≤ exp(-((1/2 - d₀)/2) p_j² |C|)` for ALL `V`!
   - Proves `printedH0_exact_boltzmann_factorization`, `printedH0_is_mandatory_cover`,
     `mandatory_cover_unique_eq_paddedComponents`, and `printedH0_full_layer_bounds`.
5. **Self-Contained Spanning-Walk Counting & Exact `[SharpO4 (5.9)]` Spin-Site-Hit Norm Cap:**
   - Proves `connected_subgraphs_rooted_card_le` (`≤ (Δ + 1)^{2(k - 1)}`) and
     `printedH0_spin_site_hit_sum_le_exp_neg_quarter`: for ANY fixed **spin site `x₀ : TorusSite m`**
     and ANY linear load `C_load ≥ 0`, summing `exp(C_load * |C|) * exp(-((1/2 - d₀)/2) p_j² |C|)`
     over all nonempty connected components `C` whose complete spin-site support `paddedSpinSupp R_pad C`
     contains `x₀` is `≤ exp(-p_j^{1/4})` for all `H_j ≥ H_hit`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Undirected Symmetric Line-Graph Bond Metric, Reflection Invariance & Finite Chord Diameter -/

/-- Oriented representation of an undirected bond on the `m × m` torus:
`(x, false)` has endpoints `{x, x + e_1}`; `(x, true)` has endpoints `{x, x + e_2}`. -/
abbrev TorusBond (m : ℕ) := TorusSite m × Bool

/-- First endpoint of bond `e`. -/
def bondEnd1 {m : ℕ} (e : TorusBond m) : TorusSite m := e.1

/-- Second endpoint of bond `e`. -/
def bondEnd2 {m : ℕ} (e : TorusBond m) : TorusSite m :=
  e.1 + if e.2 then stepY m else stepX m

/-- Chord length of a torus bond `e` in configuration `V : TorusConfig M m`. -/
noncomputable def torusBondChord (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (V : TorusConfig M m) (e : TorusBond m) : ℝ :=
  torusEdgeChord M V e.1 (if e.2 then stepY m else stepX m)

/-- Wrap-around 1D distance on `ZMod m`: `min (a - b).val (b - a).val`. -/
def zmodDist (m : ℕ) (a b : ZMod m) : ℕ :=
  min (a - b).val (b - a).val

public lemma zmodDist_self (m : ℕ) (a : ZMod m) : zmodDist m a a = 0 := by
  simp [zmodDist]

public lemma zmodDist_symm (m : ℕ) (a b : ZMod m) : zmodDist m a b = zmodDist m b a :=
  min_comm _ _

public lemma zmodDist_neg (m : ℕ) (a b : ZMod m) : zmodDist m (-a) (-b) = zmodDist m a b := by
  unfold zmodDist
  rw [show -a - -b = b - a by ring, show -b - -a = a - b by ring, min_comm]

private lemma zmod_val_add_le {m : ℕ} [NeZero m] (x y : ZMod m) :
    (x + y).val ≤ x.val + y.val := by
  rw [ZMod.val_add]; exact Nat.mod_le _ _

private lemma zmodDist_add_neg_le {m : ℕ} [NeZero m] (u v : ZMod m) :
    min (u - v).val (v - u).val ≤ u.val + v.val := by
  have hu : u.val < m := ZMod.val_lt u
  have hv : v.val < m := ZMod.val_lt v
  rcases le_total v.val u.val with hvu | huv
  · have hlt : u.val - v.val < m := by omega
    have hcast : ((u.val - v.val : ℕ) : ZMod m) = u - v := by
      rw [Nat.cast_sub hvu, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hval : (u - v).val = u.val - v.val := by
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact (min_le_left _ _).trans (by omega)
  · have hlt : v.val - u.val < m := by omega
    have hcast : ((v.val - u.val : ℕ) : ZMod m) = v - u := by
      rw [Nat.cast_sub huv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hval : (v - u).val = v.val - u.val := by
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact (min_le_right _ _).trans (by omega)

public lemma zmodDist_triangle (m : ℕ) [NeZero m] (a b c : ZMod m) :
    zmodDist m a c ≤ zmodDist m a b + zmodDist m b c := by
  unfold zmodDist
  have h1 : a - c = (a - b) + (b - c) := by ring
  have h2 : c - a = (c - b) + (b - a) := by ring
  have h3 : a - c = (a - b) - (c - b) := by ring
  have h4 : c - a = (c - b) - (a - b) := by ring
  have h5 : a - c = (b - c) - (b - a) := by ring
  have h6 : c - a = (b - a) - (b - c) := by ring
  rcases min_cases (a - b).val (b - a).val with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    rcases min_cases (b - c).val (c - b).val with ⟨hbc, _⟩ | ⟨hbc, _⟩
  · rw [hab, hbc]; exact (min_le_left _ _).trans (by rw [h1]; exact zmod_val_add_le _ _)
  · rw [hab, hbc]; rw [h3, h4]; exact zmodDist_add_neg_le (a - b) (c - b)
  · rw [hab, hbc]; rw [h5, h6, add_comm (b - a).val (b - c).val]; exact zmodDist_add_neg_le (b - c) (b - a)
  · rw [hab, hbc]; exact (min_le_right _ _).trans (by rw [h2]; exact (zmod_val_add_le _ _).trans (by omega))

public lemma zmodDist_add_one_le (m : ℕ) [NeZero m] (a : ZMod m) :
    zmodDist m a (a + 1) ≤ 1 := by
  unfold zmodDist
  have h1 : (a + 1 - a).val ≤ 1 := by
    rw [show a + 1 - a = ((1 : ℕ) : ZMod m) by simp, ZMod.val_natCast]
    exact Nat.mod_le 1 m
  exact (min_le_right _ _).trans h1

/-- Exact 1D `ZMod m` ball cardinality bound: `|{b | zmodDist m a b ≤ R}| ≤ 2 R + 1`. -/
public lemma zmodDist_ball_card_le (m : ℕ) [NeZero m] (a : ZMod m) (R : ℕ) :
    (Finset.univ.filter (fun b : ZMod m => zmodDist m a b ≤ R)).card ≤ 2 * R + 1 := by
  let S₁ : Finset (ZMod m) := (Finset.range (R + 1)).image (fun k : ℕ => a + (k : ZMod m))
  let S₂ : Finset (ZMod m) := (Finset.Icc 1 R).image (fun k : ℕ => a - (k : ZMod m))
  have hsub : Finset.univ.filter (fun b : ZMod m => zmodDist m a b ≤ R) ⊆ S₁ ∪ S₂ := by
    intro b hb
    have hd : min (a - b).val (b - a).val ≤ R := (Finset.mem_filter.mp hb).2
    rw [Finset.mem_union]
    rcases min_le_iff.mp hd with h1 | h2
    · by_cases h0 : (a - b).val = 0
      · left
        refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ R), ?_⟩
        have hab0 : a - b = 0 := (ZMod.val_eq_zero (a - b)).mp h0
        have : a = b := sub_eq_zero.mp hab0
        simp [this]
      · right
        refine Finset.mem_image.mpr ⟨(a - b).val, Finset.mem_Icc.mpr ⟨by omega, h1⟩, ?_⟩
        rw [ZMod.natCast_zmod_val]; ring
    · left
      refine Finset.mem_image.mpr ⟨(b - a).val, Finset.mem_range.mpr (Nat.lt_succ_of_le h2), ?_⟩
      rw [ZMod.natCast_zmod_val]; ring
  have hc1 : S₁.card ≤ R + 1 := (Finset.card_image_le).trans (by simp)
  have hc2 : S₂.card ≤ R := (Finset.card_image_le).trans (by simp)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S₁ S₂).trans (by omega))

/-- Exact Manhattan distance on the `m × m` torus. -/
def torusSiteDist (m : ℕ) (x y : TorusSite m) : ℕ :=
  zmodDist m x.1 y.1 + zmodDist m x.2 y.2

public lemma torusSiteDist_self (m : ℕ) (x : TorusSite m) : torusSiteDist m x x = 0 := by
  simp [torusSiteDist, zmodDist_self]

public lemma torusSiteDist_symm (m : ℕ) (x y : TorusSite m) :
    torusSiteDist m x y = torusSiteDist m y x := by
  unfold torusSiteDist; rw [zmodDist_symm m x.1 y.1, zmodDist_symm m x.2 y.2]

public lemma torusSiteDist_triangle (m : ℕ) [NeZero m] (x y z : TorusSite m) :
    torusSiteDist m x z ≤ torusSiteDist m x y + torusSiteDist m y z := by
  unfold torusSiteDist
  have h1 := zmodDist_triangle m x.1 y.1 z.1
  have h2 := zmodDist_triangle m x.2 y.2 z.2
  omega

public lemma torusSiteDist_bondEnds_le_one (m : ℕ) [NeZero m] (e : TorusBond m) :
    torusSiteDist m (bondEnd1 e) (bondEnd2 e) ≤ 1 := by
  rcases e with ⟨x, b⟩
  cases b
  · change zmodDist m x.1 (x.1 + 1) + zmodDist m x.2 (x.2 + 0) ≤ 1
    rw [add_zero, zmodDist_self, add_zero]
    exact zmodDist_add_one_le m x.1
  · change zmodDist m x.1 (x.1 + 0) + zmodDist m x.2 (x.2 + 1) ≤ 1
    rw [add_zero, zmodDist_self, zero_add]
    exact zmodDist_add_one_le m x.2

/-- Exact 2D spin-site ball cardinality bound: `|{y | torusSiteDist m x y ≤ R}| ≤ (2 R + 1)²`. -/
public lemma torusSiteDist_ball_card_le (m : ℕ) [NeZero m] (x : TorusSite m) (R : ℕ) :
    (Finset.univ.filter (fun y : TorusSite m => torusSiteDist m x y ≤ R)).card ≤ (2 * R + 1) ^ 2 := by
  let B1 := Finset.univ.filter (fun a : ZMod m => zmodDist m x.1 a ≤ R)
  let B2 := Finset.univ.filter (fun b : ZMod m => zmodDist m x.2 b ≤ R)
  have hsub : Finset.univ.filter (fun y : TorusSite m => torusSiteDist m x y ≤ R) ⊆ B1 ×ˢ B2 := by
    intro y hy
    have hd : zmodDist m x.1 y.1 + zmodDist m x.2 y.2 ≤ R := (Finset.mem_filter.mp hy).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have hc1 := zmodDist_ball_card_le m x.1 R
  have hc2 := zmodDist_ball_card_le m x.2 R
  calc (Finset.univ.filter (fun y : TorusSite m => torusSiteDist m x y ≤ R)).card
      ≤ (B1 ×ˢ B2).card := Finset.card_le_card hsub
    _ = B1.card * B2.card := Finset.card_product B1 B2
    _ ≤ (2 * R + 1) * (2 * R + 1) := Nat.mul_le_mul hc1 hc2
    _ = (2 * R + 1) ^ 2 := by ring

/-- Minimum torus Manhattan distance between the endpoint sets `{bondEnd1 e, bondEnd2 e}` and
`{bondEnd1 f, bondEnd2 f}` (completely undirected and symmetric under all lattice symmetries!). -/
def endpointMinDist (m : ℕ) (e f : TorusBond m) : ℕ :=
  min (min (torusSiteDist m (bondEnd1 e) (bondEnd1 f)) (torusSiteDist m (bondEnd1 e) (bondEnd2 f)))
      (min (torusSiteDist m (bondEnd2 e) (bondEnd1 f)) (torusSiteDist m (bondEnd2 e) (bondEnd2 f)))

public lemma endpointMinDist_self (m : ℕ) (e : TorusBond m) : endpointMinDist m e e = 0 := by
  unfold endpointMinDist
  have h0 : torusSiteDist m (bondEnd1 e) (bondEnd1 e) = 0 := torusSiteDist_self m _
  omega

public lemma endpointMinDist_symm (m : ℕ) (e f : TorusBond m) :
    endpointMinDist m e f = endpointMinDist m f e := by
  unfold endpointMinDist
  rw [torusSiteDist_symm m (bondEnd1 e) (bondEnd1 f),
      torusSiteDist_symm m (bondEnd1 e) (bondEnd2 f),
      torusSiteDist_symm m (bondEnd2 e) (bondEnd1 f),
      torusSiteDist_symm m (bondEnd2 e) (bondEnd2 f)]
  omega

public lemma endpointMinDist_triangle_plus_one (m : ℕ) [NeZero m] (e f g : TorusBond m) :
    endpointMinDist m e g ≤ endpointMinDist m e f + endpointMinDist m f g + 1 := by
  have hf := torusSiteDist_bondEnds_le_one m f
  have hfs : torusSiteDist m (bondEnd2 f) (bondEnd1 f) ≤ 1 := by rwa [torusSiteDist_symm]
  have htri : ∀ (a b c : TorusSite m), torusSiteDist m a c ≤ torusSiteDist m a b + torusSiteDist m b c :=
    fun a b c => torusSiteDist_triangle m a b c
  unfold endpointMinDist
  have h11 : torusSiteDist m (bondEnd1 e) (bondEnd1 g) ≤
      torusSiteDist m (bondEnd1 e) (bondEnd1 f) + torusSiteDist m (bondEnd1 f) (bondEnd1 g) := htri _ _ _
  have h12 : torusSiteDist m (bondEnd1 e) (bondEnd2 g) ≤
      torusSiteDist m (bondEnd1 e) (bondEnd1 f) + torusSiteDist m (bondEnd1 f) (bondEnd2 g) := htri _ _ _
  have h11' : torusSiteDist m (bondEnd1 e) (bondEnd1 g) ≤
      torusSiteDist m (bondEnd1 e) (bondEnd1 f) + torusSiteDist m (bondEnd2 f) (bondEnd1 g) + 1 := by
    have := htri (bondEnd1 e) (bondEnd1 f) (bondEnd2 f)
    have := htri (bondEnd1 e) (bondEnd2 f) (bondEnd1 g)
    omega
  have h12' : torusSiteDist m (bondEnd1 e) (bondEnd2 g) ≤
      torusSiteDist m (bondEnd1 e) (bondEnd1 f) + torusSiteDist m (bondEnd2 f) (bondEnd2 g) + 1 := by
    have := htri (bondEnd1 e) (bondEnd1 f) (bondEnd2 f)
    have := htri (bondEnd1 e) (bondEnd2 f) (bondEnd2 g)
    omega
  have h21 : torusSiteDist m (bondEnd1 e) (bondEnd1 g) ≤
      torusSiteDist m (bondEnd1 e) (bondEnd2 f) + torusSiteDist m (bondEnd2 f) (bondEnd1 g) := htri _ _ _
  have h22 : torusSiteDist m (bondEnd1 e) (bondEnd2 g) ≤
      torusSiteDist m (bondEnd1 e) (bondEnd2 f) + torusSiteDist m (bondEnd2 f) (bondEnd2 g) := htri _ _ _
  have h21' : torusSiteDist m (bondEnd1 e) (bondEnd1 g) ≤
      torusSiteDist m (bondEnd1 e) (bondEnd2 f) + torusSiteDist m (bondEnd1 f) (bondEnd1 g) + 1 := by
    have := htri (bondEnd1 e) (bondEnd2 f) (bondEnd1 f)
    have := htri (bondEnd1 e) (bondEnd1 f) (bondEnd1 g)
    omega
  have h22' : torusSiteDist m (bondEnd1 e) (bondEnd2 g) ≤
      torusSiteDist m (bondEnd1 e) (bondEnd2 f) + torusSiteDist m (bondEnd1 f) (bondEnd2 g) + 1 := by
    have := htri (bondEnd1 e) (bondEnd2 f) (bondEnd1 f)
    have := htri (bondEnd1 e) (bondEnd1 f) (bondEnd2 g)
    omega
  have h31 : torusSiteDist m (bondEnd2 e) (bondEnd1 g) ≤
      torusSiteDist m (bondEnd2 e) (bondEnd1 f) + torusSiteDist m (bondEnd1 f) (bondEnd1 g) := htri _ _ _
  have h32 : torusSiteDist m (bondEnd2 e) (bondEnd2 g) ≤
      torusSiteDist m (bondEnd2 e) (bondEnd1 f) + torusSiteDist m (bondEnd1 f) (bondEnd2 g) := htri _ _ _
  have h31' : torusSiteDist m (bondEnd2 e) (bondEnd1 g) ≤
      torusSiteDist m (bondEnd2 e) (bondEnd1 f) + torusSiteDist m (bondEnd2 f) (bondEnd1 g) + 1 := by
    have := htri (bondEnd2 e) (bondEnd1 f) (bondEnd2 f)
    have := htri (bondEnd2 e) (bondEnd2 f) (bondEnd1 g)
    omega
  have h32' : torusSiteDist m (bondEnd2 e) (bondEnd2 g) ≤
      torusSiteDist m (bondEnd2 e) (bondEnd1 f) + torusSiteDist m (bondEnd2 f) (bondEnd2 g) + 1 := by
    have := htri (bondEnd2 e) (bondEnd1 f) (bondEnd2 f)
    have := htri (bondEnd2 e) (bondEnd2 f) (bondEnd2 g)
    omega
  have h41 : torusSiteDist m (bondEnd2 e) (bondEnd1 g) ≤
      torusSiteDist m (bondEnd2 e) (bondEnd2 f) + torusSiteDist m (bondEnd2 f) (bondEnd1 g) := htri _ _ _
  have h42 : torusSiteDist m (bondEnd2 e) (bondEnd2 g) ≤
      torusSiteDist m (bondEnd2 e) (bondEnd2 f) + torusSiteDist m (bondEnd2 f) (bondEnd2 g) := htri _ _ _
  have h41' : torusSiteDist m (bondEnd2 e) (bondEnd1 g) ≤
      torusSiteDist m (bondEnd2 e) (bondEnd2 f) + torusSiteDist m (bondEnd1 f) (bondEnd1 g) + 1 := by
    have := htri (bondEnd2 e) (bondEnd2 f) (bondEnd1 f)
    have := htri (bondEnd2 e) (bondEnd1 f) (bondEnd1 g)
    omega
  have h42' : torusSiteDist m (bondEnd2 e) (bondEnd2 g) ≤
      torusSiteDist m (bondEnd2 e) (bondEnd2 f) + torusSiteDist m (bondEnd1 f) (bondEnd2 g) + 1 := by
    have := htri (bondEnd2 e) (bondEnd2 f) (bondEnd1 f)
    have := htri (bondEnd2 e) (bondEnd1 f) (bondEnd2 g)
    omega
  omega

/-- Undirected symmetric line-graph distance on torus bonds: `0` for `e = f`, and
`endpointMinDist m e f + 1` for `e ≠ f` (invariant under ALL torus translations, rotations,
and coordinate reflections!). -/
def symmBondDist (m : ℕ) (e f : TorusBond m) : ℕ :=
  if e = f then 0 else endpointMinDist m e f + 1

public lemma symmBondDist_self (m : ℕ) (e : TorusBond m) : symmBondDist m e e = 0 := by
  simp [symmBondDist]

public lemma symmBondDist_symm (m : ℕ) (e f : TorusBond m) :
    symmBondDist m e f = symmBondDist m f e := by
  unfold symmBondDist
  by_cases h : e = f
  · subst h; simp
  · have h' : f ≠ e := Ne.symm h
    simp [h, h', endpointMinDist_symm]

public lemma symmBondDist_triangle (m : ℕ) [NeZero m] (e f g : TorusBond m) :
    symmBondDist m e g ≤ symmBondDist m e f + symmBondDist m f g := by
  unfold symmBondDist
  by_cases heg : e = g
  · simp [heg]
  · by_cases hef : e = f
    · subst hef; simp [heg]
    · by_cases hfg : f = g
      · subst hfg; simp [heg]
      · simp only [heg, hef, hfg, ↓reduceIte]
        have := endpointMinDist_triangle_plus_one m e f g
        omega

/-- First-coordinate reflection on torus sites `x ↦ (-x.1, x.2)`. -/
def reflectXSite {m : ℕ} (x : TorusSite m) : TorusSite m := (-x.1, x.2)

/-- Induced undirected bond reflection on `TorusBond m`: vertical bonds keep their base `(-x.1, x.2)`,
while horizontal bonds `(x, false)` connecting `{x, x + e_1}` map to `((-x.1 - 1, x.2), false)`
connecting `{(-x.1 - 1, x.2), (-x.1, x.2)}` (preserving the exact unordered endpoint pair!). -/
def reflectXBond {m : ℕ} (e : TorusBond m) : TorusBond m :=
  if e.2 then ((-e.1.1, e.1.2), true) else ((-e.1.1 - 1, e.1.2), false)

public lemma reflectXBond_involutive {m : ℕ} (e : TorusBond m) :
    reflectXBond (reflectXBond e) = e := by
  rcases e with ⟨⟨x1, x2⟩, b⟩
  cases b <;> simp [reflectXBond]

public lemma torusSiteDist_reflectX (m : ℕ) (x y : TorusSite m) :
    torusSiteDist m (reflectXSite x) (reflectXSite y) = torusSiteDist m x y := by
  unfold torusSiteDist reflectXSite
  rw [zmodDist_neg]

public lemma endpointMinDist_reflectX (m : ℕ) (e f : TorusBond m) :
    endpointMinDist m (reflectXBond e) (reflectXBond f) = endpointMinDist m e f := by
  have hends : ∀ a : TorusBond m,
      (bondEnd1 (reflectXBond a) = reflectXSite (bondEnd1 a) ∧
       bondEnd2 (reflectXBond a) = reflectXSite (bondEnd2 a)) ∨
      (bondEnd1 (reflectXBond a) = reflectXSite (bondEnd2 a) ∧
       bondEnd2 (reflectXBond a) = reflectXSite (bondEnd1 a)) := by
    intro a; rcases a with ⟨⟨x1, x2⟩, b⟩
    cases b
    · right
      constructor
      · refine Prod.ext ?_ ?_
        · dsimp [reflectXBond, reflectXSite, bondEnd1, bondEnd2, stepX]; ring
        · simp [reflectXBond, reflectXSite, bondEnd1, bondEnd2, stepX]
      · refine Prod.ext ?_ ?_
        · dsimp [reflectXBond, reflectXSite, bondEnd1, bondEnd2, stepX]; ring
        · simp [reflectXBond, reflectXSite, bondEnd1, bondEnd2, stepX]
    · left
      constructor <;> ext <;> simp [reflectXBond, reflectXSite, bondEnd1, bondEnd2, stepY]
  unfold endpointMinDist
  rcases hends e with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> rcases hends f with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩ <;>
    rw [he1, he2, hf1, hf2, torusSiteDist_reflectX, torusSiteDist_reflectX,
        torusSiteDist_reflectX, torusSiteDist_reflectX] <;> omega

public lemma symmBondDist_reflectX (m : ℕ) (e f : TorusBond m) :
    symmBondDist m (reflectXBond e) (reflectXBond f) = symmBondDist m e f := by
  unfold symmBondDist
  have hinj : reflectXBond e = reflectXBond f ↔ e = f :=
    ⟨fun h => by have := congrArg reflectXBond h; simpa [reflectXBond_involutive] using this,
     fun h => h ▸ rfl⟩
  by_cases h : e = f
  · simp [h]
  · have h' : reflectXBond e ≠ reflectXBond f := fun heq => h (hinj.mp heq)
    simp [h, h', endpointMinDist_reflectX]

/-- Exact spin-root ball cardinality bound:
`|{f : TorusBond m | torusSiteDist m x₀ (bondEnd1 f) ≤ R ∨ torusSiteDist m x₀ (bondEnd2 f) ≤ R}| ≤ 4 * (2 R + 1)²`. -/
public theorem spinRoot_bond_ball_card_le (m : ℕ) [NeZero m] (x₀ : TorusSite m) (R : ℕ) :
    (Finset.univ.filter (fun f : TorusBond m =>
      torusSiteDist m x₀ (bondEnd1 f) ≤ R ∨ torusSiteDist m x₀ (bondEnd2 f) ≤ R)).card ≤
      4 * (2 * R + 1) ^ 2 := by
  let B := Finset.univ.filter (fun y : TorusSite m => torusSiteDist m x₀ y ≤ R)
  let S₁ := B.image (fun y => (y, false))
  let S₂ := B.image (fun y => (y, true))
  let S₃ := B.image (fun y => (y - stepX m, false))
  let S₄ := B.image (fun y => (y - stepY m, true))
  have hsub : Finset.univ.filter (fun f : TorusBond m =>
      torusSiteDist m x₀ (bondEnd1 f) ≤ R ∨ torusSiteDist m x₀ (bondEnd2 f) ≤ R) ⊆
      (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with h1 | h2
    · rcases f with ⟨y, b⟩
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1⟩, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1⟩, rfl⟩))
    · rcases f with ⟨y, b⟩
      cases b
      · refine Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨y + stepX m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩))
        ext <;> simp [stepX]
      · refine Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y + stepY m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩))
        ext <;> simp [stepY]
  have hB : B.card ≤ (2 * R + 1) ^ 2 := torusSiteDist_ball_card_le m x₀ R
  have hc1 : S₁.card ≤ B.card := Finset.card_image_le
  have hc2 : S₂.card ≤ B.card := Finset.card_image_le
  have hc3 : S₃.card ≤ B.card := Finset.card_image_le
  have hc4 : S₄.card ≤ B.card := Finset.card_image_le
  have hu12 := Finset.card_union_le S₁ S₂
  have hu34 := Finset.card_union_le S₃ S₄
  have hu := Finset.card_union_le (S₁ ∪ S₂) (S₃ ∪ S₄)
  have hle := Finset.card_le_card hsub
  omega

/-- Exact endpoint-overlap adjacency degree bound:
`|{g : TorusBond m | endpointMinDist m f g ≤ 2 * R}| ≤ 8 * (4 * R + 1)²`. -/
public theorem endpointMinDist_ball_card_le (m : ℕ) [NeZero m] (f : TorusBond m) (R : ℕ) :
    (Finset.univ.filter (fun g : TorusBond m => endpointMinDist m f g ≤ 2 * R)).card ≤
      8 * (4 * R + 1) ^ 2 := by
  let A₁ := Finset.univ.filter (fun g : TorusBond m =>
    torusSiteDist m (bondEnd1 f) (bondEnd1 g) ≤ 2 * R ∨ torusSiteDist m (bondEnd1 f) (bondEnd2 g) ≤ 2 * R)
  let A₂ := Finset.univ.filter (fun g : TorusBond m =>
    torusSiteDist m (bondEnd2 f) (bondEnd1 g) ≤ 2 * R ∨ torusSiteDist m (bondEnd2 f) (bondEnd2 g) ≤ 2 * R)
  have hsub : Finset.univ.filter (fun g : TorusBond m => endpointMinDist m f g ≤ 2 * R) ⊆ A₁ ∪ A₂ := by
    intro g hg
    have hd : endpointMinDist m f g ≤ 2 * R := (Finset.mem_filter.mp hg).2
    unfold endpointMinDist at hd
    rw [Finset.mem_union]
    rcases min_le_iff.mp hd with h1 | h2
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, min_le_iff.mp h1⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, min_le_iff.mp h2⟩
  have h1 : A₁.card ≤ 4 * (2 * (2 * R) + 1) ^ 2 := spinRoot_bond_ball_card_le m (bondEnd1 f) (2 * R)
  have h2 : A₂.card ≤ 4 * (2 * (2 * R) + 1) ^ 2 := spinRoot_bond_ball_card_le m (bondEnd2 f) (2 * R)
  have hu := Finset.card_union_le A₁ A₂
  have hle := Finset.card_le_card hsub
  have hrew : 2 * (2 * R) = 4 * R := by omega
  rw [hrew] at h1 h2
  omega

/-- Exact Frobenius norm identity for unitary representation matrices: `frobNormSq (M.ρ g) = M.repDim`. -/
public lemma frobNormSq_rho_eq_repDim (M : PCMGroupRep) (g : M.G) :
    frobNormSq (M.ρ g) = (M.repDim : ℝ) := by
  unfold frobNormSq frobInner
  rw [M.ρ_unitary g]
  simp [Matrix.trace, Matrix.diag]

/-- Uniform finite chord diameter on compact unitary representations (`v1.tex:881–882`):
for EVERY `g₁, g₂ ∈ M.G`, `M.chordDist g₁ g₂ ≤ 2 * √(M.repDim)`. -/
public theorem chordDist_le_two_sqrt_repDim (M : PCMGroupRep) (g₁ g₂ : M.G) :
    M.chordDist g₁ g₂ ≤ 2 * Real.sqrt (M.repDim : ℝ) := by
  unfold PCMGroupRep.chordDist
  have hsum_nn : 0 ≤ frobNormSq (M.ρ g₁ + M.ρ g₂) := by
    unfold frobNormSq frobInner Matrix.trace Matrix.diag
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((M.ρ g₁ + M.ρ g₂) j i).re, sq_nonneg ((M.ρ g₁ + M.ρ g₂) j i).im]
  have hpara : frobNormSq (M.ρ g₁ - M.ρ g₂) + frobNormSq (M.ρ g₁ + M.ρ g₂) =
      2 * frobNormSq (M.ρ g₁) + 2 * frobNormSq (M.ρ g₂) := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Complex.sub_re, Complex.sub_re, Complex.sub_re,
        Complex.add_re, Complex.add_re, Complex.add_re]
    ring
  have hle : frobNormSq (M.ρ g₁ - M.ρ g₂) ≤ 4 * (M.repDim : ℝ) := by
    rw [frobNormSq_rho_eq_repDim, frobNormSq_rho_eq_repDim] at hpara
    linarith
  calc Real.sqrt (frobNormSq (M.ρ g₁ - M.ρ g₂))
      ≤ Real.sqrt (4 * (M.repDim : ℝ)) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt 4 * Real.sqrt (M.repDim : ℝ) := Real.sqrt_mul (by norm_num) _
    _ = 2 * Real.sqrt (M.repDim : ℝ) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

public lemma torusBondChord_le_diam (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (V : TorusConfig M m) (e : TorusBond m) :
    torusBondChord M m V e ≤ 2 * Real.sqrt (M.repDim : ℝ) :=
  chordDist_le_two_sqrt_repDim M _ _

public lemma torusBondChord_reflectX (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (V : TorusConfig M m) (e : TorusBond m) :
    torusBondChord M m (fun x => V (reflectXSite x)) (reflectXBond e) = torusBondChord M m V e := by
  rcases e with ⟨⟨x1, x2⟩, b⟩
  cases b
  · unfold torusBondChord torusEdgeChord reflectXBond reflectXSite PCMGroupRep.chordDist
    simp only [Bool.false_eq_true, ↓reduceIte, stepX, Prod.mk_add_mk, add_zero]
    have h1 : (-(-x1 - 1), x2) = (x1 + 1, x2) := Prod.ext (by ring) rfl
    have h2 : (-(-x1 - 1 + 1), x2) = (x1, x2) := Prod.ext (by ring) rfl
    rw [h1, h2]
    have hneg : M.ρ (V (x1 + 1, x2)) - M.ρ (V (x1, x2)) =
        -(M.ρ (V (x1, x2)) - M.ρ (V (x1 + 1, x2))) := by abel
    rw [hneg]
    congr 1; unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  · unfold torusBondChord torusEdgeChord reflectXBond reflectXSite
    simp [stepY]

/-- Exact equivalence between summing over `TorusBond m` and summing `(X, Y)` over `TorusSite m`. -/
public lemma sum_torusBond_eq {m : ℕ} [NeZero m] (F : TorusBond m → ℝ) :
    (∑ e : TorusBond m, F e) = ∑ x : TorusSite m, (F (x, false) + F (x, true)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_comm]

/-! ### 2. Exact Reflection-Symmetric Printed Mask `m_e(q)` & Finite Reading Radius (`v1.tex:880–882`) -/

/-- Set of bad bonds `Bad(V) = {e | r_e > t}` at cutoff `t`. -/
noncomputable def badBonds (M : PCMGroupRep) (m : ℕ) [NeZero m] (t : ℝ)
    (V : TorusConfig M m) : Finset (TorusBond m) :=
  Finset.univ.filter (fun e => t < torusBondChord M m V e)

/-- Exact reflection-symmetric printed mask `m_e(q) ∈ {false, true}` (`v1.tex:880–882`):
`true` iff `∀ f, r_f ≤ t * exp(symmBondDist(e, f) / R_*)`. -/
noncomputable def printedBondMask (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (t R_star : ℝ) (V : TorusConfig M m) (e : TorusBond m) : Bool :=
  decide (∀ f : TorusBond m,
    torusBondChord M m V f ≤ t * Real.exp ((symmBondDist m e f : ℝ) / R_star))

/-- Exact finite mask reading radius `R_mask(t, R_*) := ⌈R_* log(max 1 (2 √N / t))⌉₊`,
derived from the finite chord diameter `2 √(M.repDim)` (`v1.tex:881–882`). -/
noncomputable def maskReadingRadius (M : PCMGroupRep) (t R_star : ℝ) : ℕ :=
  Nat.ceil (R_star * Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)))

/-- Exact reflection invariance of `printedBondMask`! -/
public theorem printedBondMask_reflectX (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (t R_star : ℝ) (V : TorusConfig M m) (e : TorusBond m) :
    printedBondMask M m t R_star (fun x => V (reflectXSite x)) (reflectXBond e) =
      printedBondMask M m t R_star V e := by
  unfold printedBondMask
  congr 1; apply propext; constructor
  · intro h f
    have hf := h (reflectXBond f)
    rwa [torusBondChord_reflectX, symmBondDist_reflectX] at hf
  · intro h f
    have hf := h (reflectXBond f)
    rw [← torusBondChord_reflectX M m V (reflectXBond f), reflectXBond_involutive] at hf
    have hd : symmBondDist m (reflectXBond e) f = symmBondDist m e (reflectXBond f) := by
      conv_lhs => rw [← reflectXBond_involutive f]
      exact symmBondDist_reflectX m e (reflectXBond f)
    rwa [hd]

/-- Every bad edge (`e ∈ badBonds`) has its own mask strictly `false` (`symmBondDist(e, e) = 0`). -/
public theorem printedBondMask_bad_eq_false (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (t R_star : ℝ) (V : TorusConfig M m) (e : TorusBond m)
    (he : e ∈ badBonds M m t V) :
    printedBondMask M m t R_star V e = false := by
  have hgt : t < torusBondChord M m V e := (Finset.mem_filter.mp he).2
  unfold printedBondMask
  rw [decide_eq_false_iff_not]
  intro hall
  have h0 := hall e
  rw [symmBondDist_self, Nat.cast_zero, zero_div, Real.exp_zero, mul_one] at h0
  linarith

/-- If `badBonds = ∅` (`∀ f, r_f ≤ t`), then EVERY bond has `printedBondMask = true`. -/
public theorem printedBondMask_all_true_of_bad_empty (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {t R_star : ℝ} (ht : 0 ≤ t) (hR : 0 < R_star) (V : TorusConfig M m)
    (hbad : badBonds M m t V = ∅) (e : TorusBond m) :
    printedBondMask M m t R_star V e = true := by
  unfold printedBondMask
  rw [decide_eq_true_iff]
  intro f
  have hnot : f ∉ badBonds M m t V := by rw [hbad]; exact Finset.notMem_empty f
  have hle : torusBondChord M m V f ≤ t := by
    by_contra hgt
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ f, lt_of_not_ge hgt⟩)
  have hexp : 1 ≤ Real.exp ((symmBondDist m e f : ℝ) / R_star) :=
    Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hR.le)
  calc torusBondChord M m V f ≤ t := hle
    _ = t * 1 := (mul_one t).symm
    _ ≤ t * Real.exp ((symmBondDist m e f : ℝ) / R_star) := mul_le_mul_of_nonneg_left hexp ht

/-- Every deleted edge (`printedBondMask = false`) has an actual violating witness `f ∈ badBonds`
strictly within `symmBondDist m e f ≤ maskReadingRadius M t R_star`! -/
public theorem printedBondMask_false_exists_witness (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {t R_star : ℝ} (ht : 0 < t) (hR : 0 < R_star) (V : TorusConfig M m) (e : TorusBond m)
    (hmask : printedBondMask M m t R_star V e = false) :
    ∃ f ∈ badBonds M m t V, symmBondDist m e f ≤ maskReadingRadius M t R_star := by
  unfold printedBondMask at hmask
  rw [decide_eq_false_iff_not] at hmask
  push Not at hmask
  rcases hmask with ⟨f, hf_gt⟩
  have hexp_ge1 : 1 ≤ Real.exp ((symmBondDist m e f : ℝ) / R_star) :=
    Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hR.le)
  have hf_bad : f ∈ badBonds M m t V := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
    have : t ≤ t * Real.exp ((symmBondDist m e f : ℝ) / R_star) :=
      le_mul_of_one_le_right ht.le hexp_ge1
    linarith
  refine ⟨f, hf_bad, ?_⟩
  by_contra hfar
  push Not at hfar
  have hfar_real : R_star * Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)) <
      (symmBondDist m e f : ℝ) := by
    have hceil : R_star * Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)) ≤
        (maskReadingRadius M t R_star : ℝ) := Nat.le_ceil _
    have hlt : (maskReadingRadius M t R_star : ℝ) < (symmBondDist m e f : ℝ) := by
      exact_mod_cast hfar
    linarith
  have hdiv_gt : Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)) <
      (symmBondDist m e f : ℝ) / R_star := by
    rwa [lt_div_iff₀ hR, mul_comm]
  have hmax_pos : 0 < max 1 (2 * Real.sqrt (M.repDim : ℝ) / t) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_gt : max 1 (2 * Real.sqrt (M.repDim : ℝ) / t) <
      Real.exp ((symmBondDist m e f : ℝ) / R_star) := by
    have := Real.exp_strictMono hdiv_gt
    rwa [Real.exp_log hmax_pos] at this
  have hdiam_lt : 2 * Real.sqrt (M.repDim : ℝ) <
      t * Real.exp ((symmBondDist m e f : ℝ) / R_star) := by
    have h1 : 2 * Real.sqrt (M.repDim : ℝ) / t < Real.exp ((symmBondDist m e f : ℝ) / R_star) :=
      lt_of_le_of_lt (le_max_right _ _) hexp_gt
    have := mul_lt_mul_of_pos_left h1 ht
    rwa [mul_div_cancel₀ _ ht.ne'] at this
  linarith [torusBondChord_le_diam M m V f]

/-! ### 3. Complete Spin-Site Supports, Site-Overlap Adjacency & Canonical Deleted-Good-Row Assignment -/

/-- Reflexive-transitive reachability inside `Bad` by endpoint-overlap hops
`endpointMinDist m a b ≤ D` (`D = 2 * R_pad` corresponds to overlap of radius-`R_pad` spin supports!). -/
def paddedReachable {m : ℕ} (Bad : Finset (TorusBond m)) (D : ℕ) :
    TorusBond m → TorusBond m → Prop :=
  Relation.ReflTransGen (fun a b => a ∈ Bad ∧ b ∈ Bad ∧ endpointMinDist m a b ≤ D)

public lemma paddedReachable_refl {m : ℕ} (Bad : Finset (TorusBond m)) (D : ℕ) (a : TorusBond m) :
    paddedReachable Bad D a a :=
  Relation.ReflTransGen.refl

public lemma paddedReachable_trans {m : ℕ} (Bad : Finset (TorusBond m)) (D : ℕ)
    {a b c : TorusBond m} (h1 : paddedReachable Bad D a b) (h2 : paddedReachable Bad D b c) :
    paddedReachable Bad D a c :=
  Relation.ReflTransGen.trans h1 h2

public lemma paddedReachable_symm {m : ℕ} (Bad : Finset (TorusBond m)) (D : ℕ)
    {a b : TorusBond m} (h : paddedReachable Bad D a b) :
    paddedReachable Bad D b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨ha, hb, hd⟩
    exact Relation.ReflTransGen.head ⟨hb, ha, by rwa [endpointMinDist_symm]⟩ ih

/-- Single `D`-padded connected component of `Bad` containing `f`. -/
noncomputable def paddedComp {m : ℕ} (Bad : Finset (TorusBond m)) (D : ℕ)
    (f : TorusBond m) : Finset (TorusBond m) :=
  Bad.filter (fun g => paddedReachable Bad D f g)

/-- Set of all `D`-padded connected components of `Bad`. -/
noncomputable def paddedComponents {m : ℕ} (Bad : Finset (TorusBond m)) (D : ℕ) :
    Finset (Finset (TorusBond m)) :=
  Bad.image (paddedComp Bad D)

/-- Complete **spin-site support** of a component `C`: all spin sites `x : TorusSite m` within
Manhattan distance `≤ R_pad` of EITHER endpoint of some bond `f ∈ C`! -/
noncomputable def paddedSpinSupp {m : ℕ} [NeZero m] (R_pad : ℕ) (C : Finset (TorusBond m)) :
    Finset (TorusSite m) :=
  Finset.univ.filter (fun x : TorusSite m =>
    ∃ f ∈ C, torusSiteDist m x (bondEnd1 f) ≤ R_pad ∨ torusSiteDist m x (bondEnd2 f) ≤ R_pad)

/-- Local existential deletion predicate using the reflection-symmetric `symmBondDist`:
bond `e` is deleted by AT LEAST ONE witness `f ∈ C`. Reads ONLY bonds in `C`! -/
def isDeletedBy (M : PCMGroupRep) (m : ℕ) [NeZero m] (t R_star : ℝ)
    (V : TorusConfig M m) (C : Finset (TorusBond m)) (e : TorusBond m) : Prop :=
  ∃ f ∈ C, t * Real.exp ((symmBondDist m e f : ℝ) / R_star) < torusBondChord M m V f

/-- Local canonical deleted-good-row set assigned to component `C` (`[SharpO4 §7.1]`):
all good edges `e` (`r_e ≤ t`) whose BOTH endpoints lie in `paddedSpinSupp R_pad C` and which
are deleted by at least one witness `f ∈ C`. Depends EXCLUSIVELY on spins inside
`paddedSpinSupp R_pad C` (complete spin support, reflection-symmetric, zero tie-breaking)! -/
noncomputable def deletedGoodRowsOfComp (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (t R_star : ℝ) (R_pad : ℕ) (V : TorusConfig M m) (C : Finset (TorusBond m)) :
    Finset (TorusBond m) :=
  Finset.univ.filter (fun e : TorusBond m =>
    bondEnd1 e ∈ paddedSpinSupp R_pad C ∧
    bondEnd2 e ∈ paddedSpinSupp R_pad C ∧
    torusBondChord M m V e ≤ t ∧
    isDeletedBy M m t R_star V C e)

public lemma paddedComp_eq_of_mem {m : ℕ} (Bad : Finset (TorusBond m)) (D : ℕ)
    {f g : TorusBond m} (hg : g ∈ paddedComp Bad D f) :
    paddedComp Bad D g = paddedComp Bad D f := by
  have hreach : paddedReachable Bad D f g := (Finset.mem_filter.mp hg).2
  ext x
  simp only [paddedComp, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hgx⟩; exact ⟨hx, paddedReachable_trans Bad D hreach hgx⟩
  · rintro ⟨hx, hfx⟩; exact ⟨hx, paddedReachable_trans Bad D (paddedReachable_symm Bad D hreach) hfx⟩

/-- Complete structural theorem for `paddedComponents Bad (2 * R_pad)`:
nonempty, subset of `Bad`, exact partition of `Bad`, `> 2 * R_pad` endpoint separation between
distinct components, AND **strictly disjoint spin-site supports** `paddedSpinSupp R_pad C`! -/
public theorem paddedComponents_properties {m : ℕ} [NeZero m]
    (Bad : Finset (TorusBond m)) (R_pad : ℕ) :
    (∀ C ∈ paddedComponents Bad (2 * R_pad), C.Nonempty ∧ C ⊆ Bad) ∧
    (∀ C₁ ∈ paddedComponents Bad (2 * R_pad), ∀ C₂ ∈ paddedComponents Bad (2 * R_pad),
      C₁ ≠ C₂ → ∀ f₁ ∈ C₁, ∀ f₂ ∈ C₂, 2 * R_pad < endpointMinDist m f₁ f₂) ∧
    (∀ C₁ ∈ paddedComponents Bad (2 * R_pad), ∀ C₂ ∈ paddedComponents Bad (2 * R_pad),
      C₁ ≠ C₂ → Disjoint (paddedSpinSupp R_pad C₁) (paddedSpinSupp R_pad C₂)) ∧
    (∀ C₁ ∈ paddedComponents Bad (2 * R_pad), ∀ C₂ ∈ paddedComponents Bad (2 * R_pad),
      C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
    (paddedComponents Bad (2 * R_pad)).biUnion id = Bad := by
  have hne : ∀ C ∈ paddedComponents Bad (2 * R_pad), C.Nonempty ∧ C ⊆ Bad := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨f, hf, rfl⟩
    exact ⟨⟨f, Finset.mem_filter.mpr ⟨hf, paddedReachable_refl Bad _ f⟩⟩, Finset.filter_subset _ _⟩
  have hsep : ∀ C₁ ∈ paddedComponents Bad (2 * R_pad), ∀ C₂ ∈ paddedComponents Bad (2 * R_pad),
      C₁ ≠ C₂ → ∀ f₁ ∈ C₁, ∀ f₂ ∈ C₂, 2 * R_pad < endpointMinDist m f₁ f₂ := by
    intro C₁ hC₁ C₂ hC₂ hneC f₁ hf₁ f₂ hf₂
    rcases Finset.mem_image.mp hC₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨a₂, _, rfl⟩
    by_contra hle
    push Not at hle
    have hf₁_bad : f₁ ∈ Bad := (Finset.mem_filter.mp hf₁).1
    have hf₂_bad : f₂ ∈ Bad := (Finset.mem_filter.mp hf₂).1
    have hstep : paddedReachable Bad (2 * R_pad) f₁ f₂ :=
      Relation.ReflTransGen.single ⟨hf₁_bad, hf₂_bad, hle⟩
    have hf₂_in₁ : f₂ ∈ paddedComp Bad (2 * R_pad) a₁ :=
      Finset.mem_filter.mpr ⟨hf₂_bad, paddedReachable_trans Bad _ (Finset.mem_filter.mp hf₁).2 hstep⟩
    have heq₁ : paddedComp Bad (2 * R_pad) f₂ = paddedComp Bad (2 * R_pad) a₁ :=
      paddedComp_eq_of_mem Bad _ hf₂_in₁
    have heq₂ : paddedComp Bad (2 * R_pad) f₂ = paddedComp Bad (2 * R_pad) a₂ :=
      paddedComp_eq_of_mem Bad _ hf₂
    exact hneC (heq₁.symm.trans heq₂)
  have hdisj_spin : ∀ C₁ ∈ paddedComponents Bad (2 * R_pad), ∀ C₂ ∈ paddedComponents Bad (2 * R_pad),
      C₁ ≠ C₂ → Disjoint (paddedSpinSupp R_pad C₁) (paddedSpinSupp R_pad C₂) := by
    intro C₁ hC₁ C₂ hC₂ hneC
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases (Finset.mem_filter.mp hx₁).2 with ⟨f₁, hf₁, hd₁⟩
    rcases (Finset.mem_filter.mp hx₂).2 with ⟨f₂, hf₂, hd₂⟩
    have hend_le : endpointMinDist m f₁ f₂ ≤ 2 * R_pad := by
      unfold endpointMinDist
      rcases hd₁ with h1a | h1b <;> rcases hd₂ with h2a | h2b
      · have := torusSiteDist_triangle m (bondEnd1 f₁) x (bondEnd1 f₂)
        rw [torusSiteDist_symm m (bondEnd1 f₁) x] at this; omega
      · have := torusSiteDist_triangle m (bondEnd1 f₁) x (bondEnd2 f₂)
        rw [torusSiteDist_symm m (bondEnd1 f₁) x] at this; omega
      · have := torusSiteDist_triangle m (bondEnd2 f₁) x (bondEnd1 f₂)
        rw [torusSiteDist_symm m (bondEnd2 f₁) x] at this; omega
      · have := torusSiteDist_triangle m (bondEnd2 f₁) x (bondEnd2 f₂)
        rw [torusSiteDist_symm m (bondEnd2 f₁) x] at this; omega
    have hgt := hsep C₁ hC₁ C₂ hC₂ hneC f₁ hf₁ f₂ hf₂
    omega
  have hdisj : ∀ C₁ ∈ paddedComponents Bad (2 * R_pad), ∀ C₂ ∈ paddedComponents Bad (2 * R_pad),
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hneC
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have h1 : bondEnd1 f ∈ paddedSpinSupp R_pad C₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf₁, Or.inl (by simp [torusSiteDist_self])⟩
    have h2 : bondEnd1 f ∈ paddedSpinSupp R_pad C₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf₂, Or.inl (by simp [torusSiteDist_self])⟩
    exact Finset.disjoint_left.mp (hdisj_spin C₁ hC₁ C₂ hC₂ hneC) h1 h2
  have hbi : (paddedComponents Bad (2 * R_pad)).biUnion id = Bad := by
    ext f
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, hfC⟩; exact (hne C hC).2 hfC
    · intro hf
      exact ⟨paddedComp Bad (2 * R_pad) f,
        Finset.mem_image_of_mem _ hf,
        Finset.mem_filter.mpr ⟨hf, paddedReachable_refl Bad _ f⟩⟩
  exact ⟨hne, hsep, hdisj_spin, hdisj, hbi⟩

/-- Canonical witness-uniqueness partition of ALL deleted good rows across `paddedComponents`
using complete spin-site supports:
every deleted good edge `e ∉ Bad` with `m_e = false` has BOTH endpoints inside `paddedSpinSupp R_pad C`
for a **unique** component `C ∈ paddedComponents Bad (2 * R_pad)` (zero tie-breaking, zero
double counting, strictly disjoint spin supports)! -/
public theorem deletedGoodRows_partition (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {t R_star : ℝ} (ht : 0 < t) (hR : 0 < R_star) {R_pad : ℕ}
    (hRpad : maskReadingRadius M t R_star ≤ R_pad) (V : TorusConfig M m) :
    let Bad := badBonds M m t V
    let Comps := paddedComponents Bad (2 * R_pad)
    (∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ →
      Disjoint (deletedGoodRowsOfComp M m t R_star R_pad V C₁)
        (deletedGoodRowsOfComp M m t R_star R_pad V C₂)) ∧
    Comps.biUnion (deletedGoodRowsOfComp M m t R_star R_pad V) =
      Finset.univ.filter (fun e : TorusBond m =>
        e ∉ Bad ∧ printedBondMask M m t R_star V e = false) := by
  intro Bad Comps
  obtain ⟨_, _, hdisj_spin, _, _⟩ := paddedComponents_properties Bad R_pad
  constructor
  · intro C₁ hC₁ C₂ hC₂ hneC
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hx₁ : bondEnd1 e ∈ paddedSpinSupp R_pad C₁ := (Finset.mem_filter.mp he₁).2.1
    have hx₂ : bondEnd1 e ∈ paddedSpinSupp R_pad C₂ := (Finset.mem_filter.mp he₂).2.1
    exact Finset.disjoint_left.mp (hdisj_spin C₁ hC₁ C₂ hC₂ hneC) hx₁ hx₂
  · ext e
    simp only [Finset.mem_biUnion, deletedGoodRowsOfComp, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, _, _, hle, ⟨f, _, hviol⟩⟩
      refine ⟨?_, ?_⟩
      · intro hbe
        have hgt : t < torusBondChord M m V e := (Finset.mem_filter.mp hbe).2
        linarith
      · unfold printedBondMask
        rw [decide_eq_false_iff_not]
        intro hall
        linarith [hall f]
    · rintro ⟨hnot, hmask⟩
      have hle : torusBondChord M m V e ≤ t := by
        by_contra hgt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, lt_of_not_ge hgt⟩)
      unfold printedBondMask at hmask
      rw [decide_eq_false_iff_not] at hmask
      push Not at hmask
      rcases hmask with ⟨f, hviol⟩
      have hexp_ge1 : 1 ≤ Real.exp ((symmBondDist m e f : ℝ) / R_star) :=
        Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hR.le)
      have hf_bad : f ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ f, by
        have : t ≤ t * Real.exp ((symmBondDist m e f : ℝ) / R_star) :=
          le_mul_of_one_le_right ht.le hexp_ge1
        linarith⟩
      have hef : e ≠ f := fun heq => hnot (heq ▸ hf_bad)
      have hdist_symm : symmBondDist m e f ≤ maskReadingRadius M t R_star := by
        by_contra hfar
        push Not at hfar
        have hfar_real : R_star * Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)) <
            (symmBondDist m e f : ℝ) := by
          have hceil : R_star * Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)) ≤
              (maskReadingRadius M t R_star : ℝ) := Nat.le_ceil _
          have hlt : (maskReadingRadius M t R_star : ℝ) < (symmBondDist m e f : ℝ) := by
            exact_mod_cast hfar
          linarith
        have hdiv_gt : Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)) <
            (symmBondDist m e f : ℝ) / R_star := by rwa [lt_div_iff₀ hR, mul_comm]
        have hmax_pos : 0 < max 1 (2 * Real.sqrt (M.repDim : ℝ) / t) :=
          lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hexp_gt : max 1 (2 * Real.sqrt (M.repDim : ℝ) / t) <
            Real.exp ((symmBondDist m e f : ℝ) / R_star) := by
          have := Real.exp_strictMono hdiv_gt
          rwa [Real.exp_log hmax_pos] at this
        have hdiam_lt : 2 * Real.sqrt (M.repDim : ℝ) <
            t * Real.exp ((symmBondDist m e f : ℝ) / R_star) := by
          have h1 : 2 * Real.sqrt (M.repDim : ℝ) / t < Real.exp ((symmBondDist m e f : ℝ) / R_star) :=
            lt_of_le_of_lt (le_max_right _ _) hexp_gt
          have := mul_lt_mul_of_pos_left h1 ht
          rwa [mul_div_cancel₀ _ ht.ne'] at this
        linarith [torusBondChord_le_diam M m V f]
      -- Since `e ≠ f`, `endpointMinDist m e f + 1 = symmBondDist m e f ≤ R_pad`,
      -- so BOTH `bondEnd1 e` AND `bondEnd2 e` lie within `R_pad` of an endpoint of `f`!
      have hend_le : endpointMinDist m e f + 1 ≤ R_pad := by
        have h1 : symmBondDist m e f = endpointMinDist m e f + 1 := by simp [symmBondDist, hef]
        omega
      have he_ends := torusSiteDist_bondEnds_le_one m e
      have he_ends' : torusSiteDist m (bondEnd2 e) (bondEnd1 e) ≤ 1 := by rwa [torusSiteDist_symm]
      have hboth_in :
          (torusSiteDist m (bondEnd1 e) (bondEnd1 f) ≤ R_pad ∨
           torusSiteDist m (bondEnd1 e) (bondEnd2 f) ≤ R_pad) ∧
          (torusSiteDist m (bondEnd2 e) (bondEnd1 f) ≤ R_pad ∨
           torusSiteDist m (bondEnd2 e) (bondEnd2 f) ≤ R_pad) := by
        have hmin : endpointMinDist m e f ≤ R_pad - 1 := by omega
        unfold endpointMinDist at hmin
        rcases min_le_iff.mp hmin with h1 | h2
        · rcases min_le_iff.mp h1 with h11 | h12
          · refine ⟨Or.inl (by omega), Or.inl ?_⟩
            have := torusSiteDist_triangle m (bondEnd2 e) (bondEnd1 e) (bondEnd1 f); omega
          · refine ⟨Or.inr (by omega), Or.inr ?_⟩
            have := torusSiteDist_triangle m (bondEnd2 e) (bondEnd1 e) (bondEnd2 f); omega
        · rcases min_le_iff.mp h2 with h21 | h22
          · refine ⟨Or.inl ?_, Or.inl (by omega)⟩
            have := torusSiteDist_triangle m (bondEnd1 e) (bondEnd2 e) (bondEnd1 f); omega
          · refine ⟨Or.inr ?_, Or.inr (by omega)⟩
            have := torusSiteDist_triangle m (bondEnd1 e) (bondEnd2 e) (bondEnd2 f); omega
      have hf_mem : f ∈ paddedComp Bad (2 * R_pad) f :=
        Finset.mem_filter.mpr ⟨hf_bad, paddedReachable_refl Bad _ f⟩
      refine ⟨paddedComp Bad (2 * R_pad) f, Finset.mem_image_of_mem _ hf_bad,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, hboth_in.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_mem, hboth_in.2⟩,
        hle, ⟨f, hf_mem, hviol⟩⟩

/-! ### 4. Reflection-Invariant Printed `h = 0` Energy, Guarded Weights & Exact Factorization -/

/-- Exact reflection-symmetric printed `h = 0` (`ℓ₀ = √(1 - c₀) Id`) retained kinetic energy
(`v1.tex:874–882, 1194–1202, 1280`):
`E_{0, t}(V) = ∑_e (S_t(r_e) + ((1 - c₀)/2) m_e(V) r_e²)`. -/
noncomputable def printedH0Energy (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (c0 d0 t R_star : ℝ) (V : TorusConfig M m) : ℝ :=
  ∑ e : TorusBond m,
    (printedEdgeS c0 d0 t (torusBondChord M m V e) +
      if printedBondMask M m t R_star V e then (1 - c0) * (torusBondChord M m V e) ^ 2 / 2 else 0)

/-- Exact reflection invariance of `printedH0Energy` under first-coordinate reversal! -/
public theorem printedH0Energy_reflectX_eq (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (c0 d0 t R_star : ℝ) (V : TorusConfig M m) :
    printedH0Energy M m c0 d0 t R_star (fun x => V (reflectXSite x)) =
      printedH0Energy M m c0 d0 t R_star V := by
  unfold printedH0Energy
  refine Finset.sum_bij (fun e _ => reflectXBond e) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro e₁ _ e₂ _ heq
    have := congrArg reflectXBond heq; simpa [reflectXBond_involutive] using this
  · intro e _; exact ⟨reflectXBond e, Finset.mem_univ _, reflectXBond_involutive e⟩
  · intro e _
    have hch := torusBondChord_reflectX M m V (reflectXBond e)
    rw [reflectXBond_involutive] at hch
    have hm := printedBondMask_reflectX M m t R_star V (reflectXBond e)
    rw [reflectXBond_involutive] at hm
    rw [hch, hm]

/-- Raw exponential component excess weight `w_raw(C, V)` for a padded bad-edge component `C`. -/
noncomputable def printedH0CompWeight (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (c0 d0 t R_star β : ℝ) (R_pad : ℕ) (V : TorusConfig M m)
    (C : Finset (TorusBond m)) : ℝ :=
  Real.exp (-β *
    ((∑ f ∈ C, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f)) +
     ∑ e ∈ deletedGoodRowsOfComp M m t R_star R_pad V C,
       (1 - c0) * (torusBondChord M m V e) ^ 2 / 2))

/-- Locally guarded component excess weight `w_init(C, V)`: multiplies `printedH0CompWeight` by the
local bad-inventory indicator `∀ f ∈ C, t < r_f`, so it vanishes on the identity `V ≡ 1` for
every nonempty `C` and obeys the global supremum decay bound over ALL configurations `V`! -/
noncomputable def printedH0GuardedCompWeight (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (c0 d0 t R_star β : ℝ) (R_pad : ℕ) (V : TorusConfig M m)
    (C : Finset (TorusBond m)) : ℝ :=
  if ∀ f ∈ C, t < torusBondChord M m V f then
    printedH0CompWeight M m c0 d0 t R_star β R_pad V C
  else 0

/-- Exact printed `h = 0` mandatory cover factor `Ξ_{0, t, β}(V)` as the product of guarded
component weights over the disjoint padded connected components of `badBonds M m t V`. -/
noncomputable def printedH0Cover (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (c0 d0 t R_star β : ℝ) (R_pad : ℕ) (V : TorusConfig M m) : ℝ :=
  ∏ C ∈ paddedComponents (badBonds M m t V) (2 * R_pad),
    printedH0GuardedCompWeight M m c0 d0 t R_star β R_pad V C

/-- Exact `h = 0` Boltzmann weight factorization (`v1.tex:874–882, 1280–1286`):
`exp(-β E_{0, t}^{\mathrm{printed}}(V)) * ∏_{C ∈ Components(Bad(V))} w_init(C, V) = torusBoltzmannWeight M m β V`
IDENTICALLY for EVERY configuration `V : TorusConfig M m`! -/
public theorem printedH0_exact_boltzmann_factorization (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {c0 d0 t R_star β : ℝ} (ht : 0 < t) (hR : 0 < R_star) {R_pad : ℕ}
    (hRpad : maskReadingRadius M t R_star ≤ R_pad) (V : TorusConfig M m) :
    retainedDensityWeight β (printedH0Energy M m c0 d0 t R_star) (fun _ => 0)
      (printedH0Cover M m c0 d0 t R_star β R_pad) V =
    torusBoltzmannWeight M m β V := by
  let Bad := badBonds M m t V
  let Comps := paddedComponents Bad (2 * R_pad)
  let DelGood := Finset.univ.filter (fun e : TorusBond m =>
    e ∉ Bad ∧ printedBondMask M m t R_star V e = false)
  obtain ⟨hne_bad, _, _, hdisj_bad, hbi_bad⟩ := paddedComponents_properties Bad R_pad
  obtain ⟨hdisj_dg, hbi_dg⟩ := deletedGoodRows_partition M m ht hR hRpad V
  unfold retainedDensityWeight printedH0Cover torusBoltzmannWeight torusSqChordEnergy
  have hguard_eq : (∏ C ∈ Comps, printedH0GuardedCompWeight M m c0 d0 t R_star β R_pad V C) =
      ∏ C ∈ Comps, printedH0CompWeight M m c0 d0 t R_star β R_pad V C := by
    refine Finset.prod_congr rfl fun C hC => ?_
    unfold printedH0GuardedCompWeight
    have hall : ∀ f ∈ C, t < torusBondChord M m V f := fun f hf =>
      (Finset.mem_filter.mp ((hne_bad C hC).2 hf)).2
    split_ifs
    rfl
  change Real.exp (-β * printedH0Energy M m c0 d0 t R_star V - 0) *
      (∏ C ∈ Comps, printedH0GuardedCompWeight M m c0 d0 t R_star β R_pad V C) = _
  rw [hguard_eq]
  unfold printedH0CompWeight
  rw [sub_zero, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hsum_bad :
      (∑ C ∈ Comps, ∑ f ∈ C,
        ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f)) =
      ∑ f ∈ Bad, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f) := by
    have hpd : (Comps : Set (Finset (TorusBond m))).PairwiseDisjoint id :=
      fun C₁ hC₁ C₂ hC₂ hne => hdisj_bad C₁ hC₁ C₂ hC₂ hne
    change (∑ C ∈ Comps, ∑ f ∈ id C,
      ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f)) = _
    rw [← Finset.sum_biUnion hpd, hbi_bad]
  have hsum_dg :
      (∑ C ∈ Comps, ∑ e ∈ deletedGoodRowsOfComp M m t R_star R_pad V C,
        (1 - c0) * (torusBondChord M m V e) ^ 2 / 2) =
      ∑ e ∈ DelGood, (1 - c0) * (torusBondChord M m V e) ^ 2 / 2 := by
    have hpd : (Comps : Set (Finset (TorusBond m))).PairwiseDisjoint
        (deletedGoodRowsOfComp M m t R_star R_pad V) :=
      fun C₁ hC₁ C₂ hC₂ hne => hdisj_dg C₁ hC₁ C₂ hC₂ hne
    rw [← Finset.sum_biUnion hpd, hbi_dg]
  have hpart_all : (∑ e : TorusBond m, (torusBondChord M m V e) ^ 2 / 2) =
      printedH0Energy M m c0 d0 t R_star V +
        (∑ f ∈ Bad, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f)) +
        (∑ e ∈ DelGood, (1 - c0) * (torusBondChord M m V e) ^ 2 / 2) := by
    have h1 : (∑ f ∈ Bad, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f)) =
        ∑ e : TorusBond m,
          if e ∈ Bad then ((torusBondChord M m V e) ^ 2 / 2 - d0 * t * torusBondChord M m V e) else 0 := by
      rw [← Finset.sum_filter]; simp [Bad]
    have h2 : (∑ e ∈ DelGood, (1 - c0) * (torusBondChord M m V e) ^ 2 / 2) =
        ∑ e : TorusBond m,
          if e ∉ Bad ∧ printedBondMask M m t R_star V e = false then
            (1 - c0) * (torusBondChord M m V e) ^ 2 / 2 else 0 := by
      rw [← Finset.sum_filter]
    rw [h1, h2]
    unfold printedH0Energy
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hbe : e ∈ Bad
    · have hgt : t < torusBondChord M m V e := (Finset.mem_filter.mp hbe).2
      have hnotle : ¬torusBondChord M m V e ≤ t := not_le.mpr hgt
      have hmf : printedBondMask M m t R_star V e = false :=
        printedBondMask_bad_eq_false M m t R_star V e hbe
      simp only [hbe, ↓reduceIte, not_true_eq_false, false_and, hmf, Bool.false_eq_true,
        printedEdgeS, hnotle]
      ring
    · have hle : torusBondChord M m V e ≤ t := by
        by_contra hgt
        exact hbe (Finset.mem_filter.mpr ⟨Finset.mem_univ e, lt_of_not_ge hgt⟩)
      cases hm : printedBondMask M m t R_star V e
      · simp only [hbe, not_false_eq_true, true_and, ↓reduceIte, Bool.false_eq_true,
          printedEdgeS, hle]
        ring
      · simp only [hbe, not_false_eq_true, true_and, Bool.true_eq_false, ↓reduceIte,
          printedEdgeS, hle]
        ring
  have hcomp_sum :
      (∑ C ∈ Comps, -β *
        ((∑ f ∈ C, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f)) +
         ∑ e ∈ deletedGoodRowsOfComp M m t R_star R_pad V C,
           (1 - c0) * (torusBondChord M m V e) ^ 2 / 2)) =
      -β * ((∑ f ∈ Bad, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f)) +
        ∑ e ∈ DelGood, (1 - c0) * (torusBondChord M m V e) ^ 2 / 2) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_bad, hsum_dg]
  have hsq_eq : (1 / 2 : ℝ) * ∑ x : TorusSite m,
      (torusEdgeChord M V x (stepX m) ^ 2 + torusEdgeChord M V x (stepY m) ^ 2) =
      ∑ e : TorusBond m, (torusBondChord M m V e) ^ 2 / 2 := by
    rw [sum_torusBond_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold torusBondChord; simp; ring
  rw [hcomp_sum]
  have hmul_part := congrArg (fun z => -β * z) hpart_all
  have hmul_sq := congrArg (fun z => -β * z) hsq_eq
  linarith

/-- The padded component family `paddedComponents (badBonds M m t V) (2 * R_pad)` is an exact
`IsMandatoryCover` with **strictly disjoint spin-site supports** `paddedSpinSupp R_pad C`,
nonempty inventories, and exact `Ξ = 1` collapse whenever `badBonds = ∅`! -/
public theorem printedH0_is_mandatory_cover (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (c0 d0 t R_star β : ℝ) (R_pad : ℕ) (V : TorusConfig M m) :
    let Bad := badBonds M m t V
    let Comps := paddedComponents Bad (2 * R_pad)
    IsMandatoryCover
      (fun C₁ C₂ => ¬Disjoint (paddedSpinSupp R_pad C₁) (paddedSpinSupp R_pad C₂))
      id Bad Comps ∧
    (∀ C ∈ Comps, C.Nonempty) ∧
    (Bad = ∅ → printedH0Cover M m c0 d0 t R_star β R_pad V = 1) := by
  intro Bad Comps
  obtain ⟨hne, _, hdisj_spin, hdisj, hbi⟩ := paddedComponents_properties Bad R_pad
  refine ⟨⟨fun C₁ hC₁ C₂ hC₂ hneC => not_not.mpr (hdisj_spin C₁ hC₁ C₂ hC₂ hneC),
    hdisj, hbi⟩, fun C hC => (hne C hC).1, ?_⟩
  intro hbad
  unfold printedH0Cover
  have hCe : paddedComponents (badBonds M m t V) (2 * R_pad) = ∅ := by
    change paddedComponents Bad (2 * R_pad) = ∅
    rw [hbad]; simp [paddedComponents]
  rw [hCe, Finset.prod_empty]

/-- Global configuration-uniform supremum bound for the locally guarded component weight
`printedH0GuardedCompWeight` (ZERO `C ⊆ badBonds` assumption required!):
1. For EVERY `C : Finset (TorusBond m)` and EVERY configuration `V : TorusConfig M m`,
   `0 ≤ printedH0GuardedCompWeight ... V C ≤ exp(-((1/2 - d₀)/2) p_j² |C|)`;
2. On the identity configuration `V ≡ 1`, `printedH0GuardedCompWeight ... (fun _ => 1) C = 0`
   for every nonempty label `C`! -/
public theorem printedH0GuardedCompWeight_global_band_decay (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {c0 d0 R_star β H_j p_j : ℝ} (hc0_le : c0 ≤ 1) (hd0 : 0 ≤ d0) (hd0_lt : d0 < 1 / 2)
    (hHj : 0 < H_j) (hβ : H_j / 2 ≤ β) (hpj : 0 < p_j) (R_pad : ℕ)
    (C : Finset (TorusBond m)) :
    let t := H_j ^ (-(1 / 2 : ℝ)) * p_j
    (∀ V : TorusConfig M m,
      0 ≤ printedH0GuardedCompWeight M m c0 d0 t R_star β R_pad V C ∧
      printedH0GuardedCompWeight M m c0 d0 t R_star β R_pad V C ≤
        Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ))) ∧
    (C.Nonempty → printedH0GuardedCompWeight M m c0 d0 t R_star β R_pad (fun _ => 1) C = 0) := by
  intro t
  have ht_pos : 0 < t := mul_pos (Real.rpow_pos_of_pos hHj _) hpj
  have hβ_pos : 0 < β := by linarith
  constructor
  · intro V
    unfold printedH0GuardedCompWeight
    split_ifs with hall
    · refine ⟨(Real.exp_pos _).le, ?_⟩
      unfold printedH0CompWeight
      apply Real.exp_le_exp.mpr
      have hdg_nn : 0 ≤ ∑ e ∈ deletedGoodRowsOfComp M m t R_star R_pad V C,
          (1 - c0) * (torusBondChord M m V e) ^ 2 / 2 :=
        Finset.sum_nonneg fun e _ => by
          have hc1 : 0 ≤ 1 - c0 := by linarith
          positivity
      have hbad_ge : (1 / 2 - d0) * t ^ 2 * (C.card : ℝ) ≤
          ∑ f ∈ C, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f) := by
        have hpt : ∀ f ∈ C, (1 / 2 - d0) * t ^ 2 ≤
            (torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f := by
          intro f hf
          have hgt : t < torusBondChord M m V f := hall f hf
          have htr : t * torusBondChord M m V f ≤ (torusBondChord M m V f) ^ 2 := by nlinarith
          have ht2 : t ^ 2 ≤ (torusBondChord M m V f) ^ 2 := by nlinarith
          nlinarith
        calc (1 / 2 - d0) * t ^ 2 * (C.card : ℝ)
            = ∑ _f ∈ C, (1 / 2 - d0) * t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ f ∈ C, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f) :=
              Finset.sum_le_sum hpt
      have ht2_eq : H_j * t ^ 2 = p_j ^ 2 := by
        dsimp only [t]
        rw [mul_pow, ← Real.rpow_natCast (H_j ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hHj.le]
        norm_num
        rw [Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hHj.ne', one_mul]
      have hβt2 : p_j ^ 2 / 2 ≤ β * t ^ 2 := by
        have h1 : (H_j / 2) * t ^ 2 ≤ β * t ^ 2 := mul_le_mul_of_nonneg_right hβ (sq_nonneg t)
        linarith
      have hC_nn : 0 ≤ (C.card : ℝ) := Nat.cast_nonneg C.card
      have hcoeff : ((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ) ≤
          β * ((1 / 2 - d0) * t ^ 2 * (C.card : ℝ)) := by
        have h1 : (1 / 2 - d0) * (p_j ^ 2 / 2) ≤ (1 / 2 - d0) * (β * t ^ 2) :=
          mul_le_mul_of_nonneg_left hβt2 (by linarith)
        have h2 := mul_le_mul_of_nonneg_right h1 hC_nn
        linarith
      have h3 : β * ((1 / 2 - d0) * t ^ 2 * (C.card : ℝ)) ≤
          β * ((∑ f ∈ C, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f)) +
            ∑ e ∈ deletedGoodRowsOfComp M m t R_star R_pad V C,
              (1 - c0) * (torusBondChord M m V e) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
      linarith
    · exact ⟨le_rfl, (Real.exp_pos _).le⟩
  · rintro ⟨f₀, hf₀⟩
    unfold printedH0GuardedCompWeight
    have h0 : torusBondChord M m (fun _ => 1) f₀ = 0 := by
      unfold torusBondChord torusEdgeChord PCMGroupRep.chordDist frobNormSq frobInner; simp
    have hnot : ¬(∀ f ∈ C, t < torusBondChord M m (fun _ => 1) f) := fun hall => by
      have := hall f₀ hf₀; linarith
    simp only [hnot, ↓reduceIte]

private lemma measurable_torusBondChord (M : PCMGroupRep) (m : ℕ) [NeZero m]
    (e : TorusBond m) :
    Measurable (fun V : TorusConfig M m => torusBondChord M m V e) := by
  unfold torusBondChord torusEdgeChord PCMGroupRep.chordDist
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
    ((M.ρ_continuous.comp (continuous_apply e.1)).sub
      (M.ρ_continuous.comp (continuous_apply (e.1 + if e.2 then stepY m else stepX m)))))).measurable

/-- Complete `BlockClosureExternalInputs` `h = 0` verification for the reflection-symmetric
printed initial kinetic energy `printedH0Energy` and guarded mandatory cover `printedH0Cover`:
1. Both `printedH0Energy` and `printedH0Cover` are measurable;
2. `d₀ * torusCappedChordSum M t V ≤ printedH0Energy M m c0 d0 t R_star V` (sharp `d₀` lower bound);
3. `0 < printedH0Cover ≤ 1`;
4. On the small ball `torusMaxDistId M V ≤ H^{-1/2}` (`H ≥ 8, P ≥ 2`), `printedH0Cover = 1` AND
   `printedH0Energy ≤ 4 * m² / H`! -/
public theorem printedH0_full_layer_bounds (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {c0 d0 R_star : ℝ} (_hc0 : 0 < c0) (hc0_le : c0 ≤ 1)
    (hd0 : 0 < d0) (hd0_half : d0 ≤ c0 / 2) (hR : 0 < R_star) :
    (∀ t, Measurable (printedH0Energy M m c0 d0 t R_star)) ∧
    (∀ t β R_pad, 0 < t → maskReadingRadius M t R_star ≤ R_pad →
      Measurable (printedH0Cover M m c0 d0 t R_star β R_pad)) ∧
    (∀ t ≥ 0, ∀ V, d0 * torusCappedChordSum M t V ≤ printedH0Energy M m c0 d0 t R_star V) ∧
    (∀ t β R_pad, 0 ≤ t → 0 ≤ β → ∀ V,
      0 < printedH0Cover M m c0 d0 t R_star β R_pad V ∧
      printedH0Cover M m c0 d0 t R_star β R_pad V ≤ 1) ∧
    (∀ P H β : ℝ, 2 ≤ P → 8 ≤ H → ∀ R_pad V,
      torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      printedH0Cover M m c0 d0 (terminalCutoff P H) R_star β R_pad V = 1 ∧
      printedH0Energy M m c0 d0 (terminalCutoff P H) R_star V ≤ 4 * (m : ℝ) ^ 2 / H) := by
  have hm_mask : ∀ t e, MeasurableSet {V : TorusConfig M m | printedBondMask M m t R_star V e = true} := by
    intro t e
    have heq : {V : TorusConfig M m | printedBondMask M m t R_star V e = true} =
        ⋂ f : TorusBond m, {V : TorusConfig M m |
          torusBondChord M m V f ≤ t * Real.exp ((symmBondDist m e f : ℝ) / R_star)} := by
      ext V; simp [printedBondMask]
    rw [heq]
    exact MeasurableSet.iInter fun f =>
      measurableSet_le (measurable_torusBondChord M m f) measurable_const
  have hm_E : ∀ t, Measurable (printedH0Energy M m c0 d0 t R_star) := by
    intro t
    have hm_S : Measurable (printedEdgeS c0 d0 t) := by
      unfold printedEdgeS
      exact Measurable.ite (measurableSet_Iic : MeasurableSet {r : ℝ | r ≤ t})
        ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)
        ((measurable_const.mul measurable_const).mul measurable_id)
    unfold printedH0Energy
    refine Finset.measurable_sum Finset.univ fun e _ => ?_
    exact (hm_S.comp (measurable_torusBondChord M m e)).add
      (Measurable.ite (hm_mask t e)
        ((measurable_const.mul ((measurable_torusBondChord M m e).pow_const 2)).div_const 2)
        measurable_const)
  have hm_C : ∀ t β R_pad, 0 < t → maskReadingRadius M t R_star ≤ R_pad →
      Measurable (printedH0Cover M m c0 d0 t R_star β R_pad) := by
    intro t β R_pad ht hRpad
    have hfun : printedH0Cover M m c0 d0 t R_star β R_pad =
        fun V => torusBoltzmannWeight M m β V * Real.exp (β * printedH0Energy M m c0 d0 t R_star V) := by
      ext V
      have hfac := printedH0_exact_boltzmann_factorization M m (c0 := c0) (d0 := d0) (β := β) ht hR hRpad V
      unfold retainedDensityWeight at hfac
      rw [sub_zero] at hfac
      calc printedH0Cover M m c0 d0 t R_star β R_pad V
          = (Real.exp (-β * printedH0Energy M m c0 d0 t R_star V) *
              printedH0Cover M m c0 d0 t R_star β R_pad V) *
              Real.exp (β * printedH0Energy M m c0 d0 t R_star V) := by
            rw [mul_right_comm, ← Real.exp_add]; ring_nf; simp
        _ = torusBoltzmannWeight M m β V * Real.exp (β * printedH0Energy M m c0 d0 t R_star V) := by
            rw [hfac]
    rw [hfun]
    have hm_boltz : Measurable (torusBoltzmannWeight M m β) := by
      unfold torusBoltzmannWeight torusSqChordEnergy
      refine Real.measurable_exp.comp (measurable_const.mul ?_)
      refine Finset.measurable_sum Finset.univ fun x _ => ?_
      have hx : Measurable (fun V => torusBondChord M m V (x, false)) :=
        measurable_torusBondChord M m (x, false)
      have hy : Measurable (fun V => torusBondChord M m V (x, true)) :=
        measurable_torusBondChord M m (x, true)
      exact (hx.pow_const 2).add (hy.pow_const 2)
    exact hm_boltz.mul (Real.measurable_exp.comp ((hm_E t).const_mul β))
  refine ⟨hm_E, hm_C, ?_, ?_, ?_⟩
  · intro t ht V
    unfold printedH0Energy torusCappedChordSum
    rw [sum_torusBond_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_add]
    have hnn : ∀ e : TorusBond m,
        0 ≤ if printedBondMask M m t R_star V e then (1 - c0) * (torusBondChord M m V e) ^ 2 / 2 else 0 :=
      fun e => by
        split_ifs
        · have : 0 ≤ 1 - c0 := by linarith
          positivity
        · exact le_rfl
    have hx := printedEdgeS_ge_d0_min (c0 := c0) (d0 := d0) (t := t)
      (r := torusEdgeChord M V x (stepX m)) hd0.le hd0_half ht
    have hy := printedEdgeS_ge_d0_min (c0 := c0) (d0 := d0) (t := t)
      (r := torusEdgeChord M V x (stepY m)) hd0.le hd0_half ht
    have hnnx := hnn (x, false)
    have hnny := hnn (x, true)
    dsimp only [torusBondChord] at hnnx hnny ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hnnx hnny ⊢
    linarith
  · intro t β R_pad ht hβ V
    unfold printedH0Cover
    have hguard_eq : (∏ C ∈ paddedComponents (badBonds M m t V) (2 * R_pad),
          printedH0GuardedCompWeight M m c0 d0 t R_star β R_pad V C) =
        ∏ C ∈ paddedComponents (badBonds M m t V) (2 * R_pad),
          printedH0CompWeight M m c0 d0 t R_star β R_pad V C := by
      refine Finset.prod_congr rfl fun C hC => ?_
      unfold printedH0GuardedCompWeight
      have hall : ∀ f ∈ C, t < torusBondChord M m V f := fun f hf =>
        (Finset.mem_filter.mp (((paddedComponents_properties (badBonds M m t V) R_pad).1 C hC).2 hf)).2
      split_ifs
      rfl
    rw [hguard_eq]
    refine ⟨Finset.prod_pos fun C _ => Real.exp_pos _, ?_⟩
    unfold printedH0CompWeight
    rw [← Real.exp_sum, Real.exp_le_one_iff]
    refine Finset.sum_nonpos fun C hC => ?_
    have hC_sub : C ⊆ badBonds M m t V :=
      ((paddedComponents_properties (badBonds M m t V) R_pad).1 C hC).2
    have hsum1 : 0 ≤ ∑ f ∈ C, ((torusBondChord M m V f) ^ 2 / 2 - d0 * t * torusBondChord M m V f) :=
      Finset.sum_nonneg fun f hf => by
        have hgt : t < torusBondChord M m V f := (Finset.mem_filter.mp (hC_sub hf)).2
        have hd0_le : d0 ≤ 1 / 2 := by linarith
        have htr : t * torusBondChord M m V f ≤ (torusBondChord M m V f) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (torusBondChord M m V f)]
    have hsum2 : 0 ≤ ∑ e ∈ deletedGoodRowsOfComp M m t R_star R_pad V C,
        (1 - c0) * (torusBondChord M m V e) ^ 2 / 2 :=
      Finset.sum_nonneg fun e _ => by
        have : 0 ≤ 1 - c0 := by linarith
        positivity
    nlinarith
  · intro P H β hP hH R_pad V hsmall
    have hinit := init_small_ball_cover_one_and_energy_le M m P H 1 hP hH V hsmall
    have hbad_empty : badBonds M m (terminalCutoff P H) V = ∅ := by
      ext e
      simp only [badBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
      have hcov1 : initRetainedCover M m (terminalCutoff P H) 1 V = 1 := hinit.1
      unfold initRetainedCover at hcov1
      have hzero : -(1 / 2 : ℝ) * ∑ x : TorusSite m,
          (initEdgeExcess (terminalCutoff P H) (torusEdgeChord M V x (stepX m)) +
           initEdgeExcess (terminalCutoff P H) (torusEdgeChord M V x (stepY m))) = 0 :=
        Real.exp_injective (by simpa [Real.exp_zero] using hcov1)
      have hsum0 : (∑ x : TorusSite m,
          (initEdgeExcess (terminalCutoff P H) (torusEdgeChord M V x (stepX m)) +
           initEdgeExcess (terminalCutoff P H) (torusEdgeChord M V x (stepY m)))) = 0 := by linarith
      have hx0 : initEdgeExcess (terminalCutoff P H) (torusEdgeChord M V e.1 (stepX m)) +
          initEdgeExcess (terminalCutoff P H) (torusEdgeChord M V e.1 (stepY m)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          add_nonneg (initEdgeExcess_nonneg _ _) (initEdgeExcess_nonneg _ _)).mp hsum0 e.1 (Finset.mem_univ _)
      have he_exc0 : initEdgeExcess (terminalCutoff P H) (torusBondChord M m V e) = 0 := by
        rcases e with ⟨x, b⟩
        cases b
        · have := initEdgeExcess_nonneg (terminalCutoff P H) (torusEdgeChord M V x (stepX m))
          have := initEdgeExcess_nonneg (terminalCutoff P H) (torusEdgeChord M V x (stepY m))
          dsimp only [torusBondChord]; simp; linarith
        · have := initEdgeExcess_nonneg (terminalCutoff P H) (torusEdgeChord M V x (stepX m))
          have := initEdgeExcess_nonneg (terminalCutoff P H) (torusEdgeChord M V x (stepY m))
          dsimp only [torusBondChord]; simp; linarith
      by_contra hgt
      push Not at hgt
      unfold initEdgeExcess at he_exc0
      have hnotle : ¬torusBondChord M m V e ≤ terminalCutoff P H := not_le.mpr hgt
      simp [hnotle] at he_exc0
      linarith
    have hcov_eq : printedH0Cover M m c0 d0 (terminalCutoff P H) R_star β R_pad V = 1 :=
      (printedH0_is_mandatory_cover M m c0 d0 (terminalCutoff P H) R_star β R_pad V).2.2 hbad_empty
    refine ⟨hcov_eq, ?_⟩
    have hE_le : printedH0Energy M m c0 d0 (terminalCutoff P H) R_star V ≤
        initRetainedEnergy M m (terminalCutoff P H) V := by
      unfold printedH0Energy initRetainedEnergy
      rw [sum_torusBond_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hle_bond : ∀ e : TorusBond m,
          printedEdgeS c0 d0 (terminalCutoff P H) (torusBondChord M m V e) +
            (if printedBondMask M m (terminalCutoff P H) R_star V e then
              (1 - c0) * (torusBondChord M m V e) ^ 2 / 2 else 0) ≤
          (1 / 2 : ℝ) * initEdgeEnergy (terminalCutoff P H) (torusBondChord M m V e) := by
        intro e
        have hnotbad : e ∉ badBonds M m (terminalCutoff P H) V := by
          rw [hbad_empty]; exact Finset.notMem_empty e
        have hle : torusBondChord M m V e ≤ terminalCutoff P H := by
          by_contra hgt
          exact hnotbad (Finset.mem_filter.mpr ⟨Finset.mem_univ e, lt_of_not_ge hgt⟩)
        unfold printedEdgeS initEdgeEnergy
        simp only [hle, ↓reduceIte]
        split_ifs
        · ring_nf; exact le_rfl
        · have : 0 ≤ 1 - c0 := by linarith
          nlinarith [sq_nonneg (torusBondChord M m V e)]
      have hx := hle_bond (x, false)
      have hy := hle_bond (x, true)
      dsimp only [torusBondChord] at hx hy ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
      linarith
    exact hE_le.trans hinit.2

/-! ### 5. Connected-Subgraph Counting, Fixed-Universe Uniqueness & Spin-Site-Hit Norm Cap -/

/-- A subset `C : Finset V` is connected under `adj` if every pair in `C` is joined by an
`adj`-path staying inside `C`. -/
def IsConnectedFinset {V : Type*} (adj : V → V → Prop) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ adj a b) u v

private inductive InGraphPath {V : Type*} (adj : V → V → Prop) (C : Finset V) :
    V → V → ℕ → Prop
  | zero {u : V} : u ∈ C → InGraphPath adj C u u 0
  | step {u v w : V} {n : ℕ} : u ∈ C → v ∈ C → adj u v → InGraphPath adj C v w n →
      InGraphPath adj C u w (n + 1)

private lemma inGraphPath_of_reflTransGen {V : Type*} {adj : V → V → Prop} {C : Finset V}
    {u v : V} (hu : u ∈ C) (h : Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ adj a b) u v) :
    ∃ n : ℕ, InGraphPath adj C u v n := by
  induction h with
  | refl => exact ⟨0, InGraphPath.zero hu⟩
  | tail _ hstep ih =>
    rcases ih with ⟨n, hp⟩
    rcases hstep with ⟨_, hb, hadj⟩
    have happend : ∀ {x y z : V} {k : ℕ}, InGraphPath adj C x y k → z ∈ C → adj y z →
        InGraphPath adj C x z (k + 1) := by
      intro x y z k hxy
      induction hxy with
      | zero hx => intro hz hyz; exact InGraphPath.step hx hz hyz (InGraphPath.zero hz)
      | step hx hv hxv _ ih' => intro hz hyz; exact InGraphPath.step hx hv hxv (ih' hz hyz)
    exact ⟨n + 1, happend hp hb hadj⟩

private lemma reflTransGen_of_inGraphPath {V : Type*} {adj : V → V → Prop} {C : Finset V}
    {u v : V} {n : ℕ} (hp : InGraphPath adj C u v n) :
    Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ adj a b) u v := by
  induction hp with
  | zero _ => exact Relation.ReflTransGen.refl
  | step hu hv huv _ ih => exact Relation.ReflTransGen.head ⟨hu, hv, huv⟩ ih

private lemma inGraphPath_symm {V : Type*} {adj : V → V → Prop}
    (hsymm : ∀ a b, adj a b → adj b a) {C : Finset V} {u v : V} {n : ℕ}
    (hp : InGraphPath adj C u v n) :
    InGraphPath adj C v u n := by
  have happend : ∀ {x y z : V} {k : ℕ}, InGraphPath adj C x y k → z ∈ C → adj y z →
      InGraphPath adj C x z (k + 1) := by
    intro x y z k hxy
    induction hxy with
    | zero hx => intro hz hyz; exact InGraphPath.step hx hz hyz (InGraphPath.zero hz)
    | step hx hv hxv _ ih' => intro hz hyz; exact InGraphPath.step hx hv hxv (ih' hz hyz)
  induction hp with
  | zero hu => exact InGraphPath.zero hu
  | step hu hv huv _ ih => exact happend ih hu (hsymm _ _ huv)

private lemma exists_noncut_leaf {V : Type*} [DecidableEq V]
    {adj : V → V → Prop} (hsymm : ∀ a b, adj a b → adj b a)
    {C : Finset V} {v₀ : V} (hv₀ : v₀ ∈ C) (hcard : 2 ≤ C.card)
    (hconn : IsConnectedFinset adj C) :
    ∃ u ∈ C, u ≠ v₀ ∧ (∃ p ∈ C.erase u, adj p u) ∧ IsConnectedFinset adj (C.erase u) := by
  have hex : ∀ x : V, x ∈ C → ∃ n : ℕ, InGraphPath adj C v₀ x n :=
    fun x hx => inGraphPath_of_reflTransGen hv₀ (hconn v₀ hv₀ x hx)
  let d : V → ℕ := fun x => if hx : x ∈ C then Nat.find (hex x hx) else 0
  obtain ⟨u, huC, hu_max⟩ := Finset.exists_max_image C d ⟨v₀, hv₀⟩
  have hu_pos : 1 ≤ d u := by
    have hne : (C.erase v₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h1 : (C.erase v₀).card = 0 := by rw [hemp]; simp
      have h2 := Finset.card_erase_of_mem hv₀
      omega
    rcases hne with ⟨y, hy⟩
    have hyC : y ∈ C := Finset.mem_of_mem_erase hy
    have hyv₀ : y ≠ v₀ := (Finset.mem_erase.mp hy).1
    have hdy_pos : 1 ≤ d y := by
      by_contra h0
      have hd0 : Nat.find (hex y hyC) = 0 := by simp only [d, hyC, ↓reduceDIte] at h0; omega
      have hp0 := Nat.find_spec (hex y hyC)
      rw [hd0] at hp0
      cases hp0
      exact hyv₀ rfl
    exact hdy_pos.trans (hu_max y hyC)
  have huv₀ : u ≠ v₀ := by
    intro heq
    have h0 : d v₀ = 0 := by
      simp only [d, hv₀, ↓reduceDIte]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex v₀ hv₀) (InGraphPath.zero hv₀))
    rw [heq] at hu_pos
    omega
  have hpu_spec : InGraphPath adj C v₀ u (d u) := by
    simpa [d, huC] using Nat.find_spec (hex u huC)
  have hex_parent : ∀ {x y : V} {k : ℕ}, InGraphPath adj C x y (k + 1) →
      ∃ p ∈ C, adj p y ∧ InGraphPath adj C x p k := by
    intro x y k hpath
    generalize hlen : k + 1 = m at hpath
    induction hpath generalizing k with
    | zero => omega
    | step hx hv hxv hrest ih =>
      cases k with
      | zero =>
        cases hlen
        cases hrest with
        | zero => exact ⟨_, hx, hxv, InGraphPath.zero hx⟩
      | succ k' =>
        rename_i _ _ _ n
        have hlen' : k' + 1 = n := by omega
        obtain ⟨p, hpC, hpy, hvp⟩ := ih hlen'
        exact ⟨p, hpC, hpy, InGraphPath.step hx hv hxv hvp⟩
  have hdu_succ : d u = (d u - 1) + 1 := by omega
  have hpu_spec' : InGraphPath adj C v₀ u ((d u - 1) + 1) := hdu_succ ▸ hpu_spec
  obtain ⟨p, hpC, hpu, hv₀p⟩ := hex_parent hpu_spec'
  have hp_ne_u : p ≠ u := by
    intro heq
    subst heq
    have hv₀p' : InGraphPath adj C v₀ p (Nat.find (hex p hpC) - 1) := by
      simpa [d, hpC] using hv₀p
    have hle : d p ≤ d p - 1 := by
      simp only [d, hpC, ↓reduceDIte]
      exact Nat.find_min' (hex p hpC) hv₀p'
    omega
  have havoid_clean : ∀ (k : ℕ) (y : V), InGraphPath adj C v₀ y k →
      k ≤ d u → y ≠ u → InGraphPath adj (C.erase u) v₀ y k := by
    intro k
    induction k with
    | zero =>
      intro y hp _ hne
      cases hp
      exact InGraphPath.zero (Finset.mem_erase.mpr ⟨hne, hv₀⟩)
    | succ k ih =>
      intro y hp hkle hyu
      obtain ⟨q, hqC, hqy, hv₀q⟩ := hex_parent hp
      have hq_ne_u : q ≠ u := by
        intro heq
        subst heq
        have hle : d q ≤ k := by
          simp only [d, hqC, ↓reduceDIte]
          exact Nat.find_min' (hex q hqC) hv₀q
        omega
      have hq_path : InGraphPath adj (C.erase u) v₀ q k := ih q hv₀q (by omega) hq_ne_u
      have hy_in : y ∈ C.erase u := by
        have hyC : y ∈ C := by
          clear hq_path hkle hq_ne_u ih
          have hrt := reflTransGen_of_inGraphPath hp
          cases hrt with
          | refl => exact hv₀
          | tail _ hs => exact hs.2.1
        exact Finset.mem_erase.mpr ⟨hyu, hyC⟩
      have happend : ∀ {a b c : V} {n : ℕ}, InGraphPath adj (C.erase u) a b n →
          c ∈ C.erase u → adj b c → InGraphPath adj (C.erase u) a c (n + 1) := by
        intro a b c n hab
        induction hab with
        | zero ha => intro hc hbc; exact InGraphPath.step ha hc hbc (InGraphPath.zero hc)
        | step ha hw haw _ ih' => intro hc hbc; exact InGraphPath.step ha hw haw (ih' hc hbc)
      exact happend hq_path hy_in hqy
  refine ⟨u, huC, huv₀, ⟨p, Finset.mem_erase.mpr ⟨hp_ne_u, hpC⟩, hpu⟩, ?_⟩
  intro x hx y hy
  have hxC : x ∈ C := Finset.mem_of_mem_erase hx
  have hyC : y ∈ C := Finset.mem_of_mem_erase hy
  have hpx : InGraphPath adj (C.erase u) v₀ x (d x) :=
    havoid_clean (d x) x (by simpa [d, hxC] using Nat.find_spec (hex x hxC))
      (hu_max x hxC) (Finset.mem_erase.mp hx).1
  have hpy : InGraphPath adj (C.erase u) v₀ y (d y) :=
    havoid_clean (d y) y (by simpa [d, hyC] using Nat.find_spec (hex y hyC))
      (hu_max y hyC) (Finset.mem_erase.mp hy).1
  exact Relation.ReflTransGen.trans
    (reflTransGen_of_inGraphPath (inGraphPath_symm hsymm hpx))
    (reflTransGen_of_inGraphPath hpy)

private def IsRootedWalk {V : Type*} (adj : V → V → Prop) (v₀ : V) (n : ℕ)
    (w : Fin (n + 1) → V) : Prop :=
  w ⟨0, Nat.zero_lt_succ n⟩ = v₀ ∧
  ∀ i : Fin n,
    w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ∨
    adj (w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private lemma exists_spanning_rooted_walk {V : Type*} [DecidableEq V]
    {adj : V → V → Prop} (hsymm : ∀ a b, adj a b → adj b a) :
    ∀ (k : ℕ) (C : Finset V) (v₀ : V),
      C.card = k + 1 → v₀ ∈ C → IsConnectedFinset adj C →
      ∃ w : Fin (2 * k + 1) → V, IsRootedWalk adj v₀ (2 * k) w ∧ Finset.univ.image w = C := by
  intro k
  induction k with
  | zero =>
    intro C v₀ hcard hv₀ _
    have hCeq : C = {v₀} := Finset.card_eq_one.mp hcard |>.elim fun x hx => by
      subst hx; have := Finset.mem_singleton.mp hv₀; subst this; rfl
    refine ⟨fun _ => v₀, ⟨rfl, fun i => Fin.elim0 i⟩, ?_⟩
    rw [hCeq]; ext x; simp
  | succ k ih =>
    intro C v₀ hcard hv₀ hconn
    obtain ⟨u, huC, huv₀, ⟨p, hp_er, hpu⟩, hconn_er⟩ :=
      exists_noncut_leaf hsymm hv₀ (by omega) hconn
    have hcard_er : (C.erase u).card = k + 1 := by
      have := Finset.card_erase_of_mem huC; omega
    have hv₀_er : v₀ ∈ C.erase u := Finset.mem_erase.mpr ⟨huv₀.symm, hv₀⟩
    obtain ⟨w', ⟨hw'0, hw'step⟩, hw'img⟩ := ih (C.erase u) v₀ hcard_er hv₀_er hconn_er
    have hp_img : p ∈ Finset.univ.image w' := by rw [hw'img]; exact hp_er
    rcases Finset.mem_image.mp hp_img with ⟨i₀, _, hi₀⟩
    let w : Fin (2 * (k + 1) + 1) → V := fun j =>
      if h1 : j.val ≤ i₀.val then w' ⟨j.val, lt_of_le_of_lt h1 i₀.isLt⟩
      else if j.val = i₀.val + 1 then u
      else if j.val = i₀.val + 2 then p
      else w' ⟨j.val - 2, by have := j.isLt; omega⟩
    have hw_le : ∀ (j : Fin (2 * (k + 1) + 1)) (h : j.val ≤ i₀.val),
        w j = w' ⟨j.val, lt_of_le_of_lt h i₀.isLt⟩ := fun j h => by
      dsimp only [w]; simp [h]
    have hw_eq1 : ∀ (j : Fin (2 * (k + 1) + 1)), j.val = i₀.val + 1 → w j = u := fun j h => by
      dsimp only [w]; simp [h]
    have hw_eq2 : ∀ (j : Fin (2 * (k + 1) + 1)), j.val = i₀.val + 2 → w j = p := fun j h => by
      dsimp only [w]; simp [h]
    have hw_gt : ∀ (j : Fin (2 * (k + 1) + 1)) (h : i₀.val + 2 < j.val),
        w j = w' ⟨j.val - 2, by have := j.isLt; omega⟩ := fun j h => by
      have hn1 : ¬(j.val ≤ i₀.val) := by omega
      have hn2 : ¬(j.val = i₀.val + 1) := by omega
      have hn3 : ¬(j.val = i₀.val + 2) := by omega
      dsimp only [w]; simp [hn1, hn2, hn3]
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · rw [hw_le ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_le _)]
      exact hw'0
    · intro i
      let j₁ : Fin (2 * (k + 1) + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let j₂ : Fin (2 * (k + 1) + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      change w j₁ = w j₂ ∨ adj (w j₁) (w j₂)
      by_cases hlt : i.val < i₀.val
      · rw [hw_le j₁ (le_of_lt hlt), hw_le j₂ hlt]
        exact hw'step ⟨i.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₀.isLt)⟩
      · by_cases heq0 : i.val = i₀.val
        · rw [hw_le j₁ (le_of_eq heq0), hw_eq1 j₂ (by dsimp only [j₂]; omega)]
          have hwi : w' ⟨j₁.val, lt_of_le_of_lt (le_of_eq heq0) i₀.isLt⟩ = p := by
            rw [← hi₀]; congr 1; exact Fin.ext heq0
          rw [hwi]; exact Or.inr hpu
        · by_cases heq1 : i.val = i₀.val + 1
          · rw [hw_eq1 j₁ heq1, hw_eq2 j₂ (by dsimp only [j₂]; omega)]
            exact Or.inr (hsymm _ _ hpu)
          · by_cases heq2 : i.val = i₀.val + 2
            · rw [hw_eq2 j₁ heq2, hw_gt j₂ (by dsimp only [j₂]; omega)]
              have hi₀_lt : i₀.val < 2 * k := by have := i.isLt; omega
              have hstep := hw'step ⟨i₀.val, hi₀_lt⟩
              have heq_a : w' ⟨i₀.val, Nat.lt_succ_of_lt hi₀_lt⟩ = p := hi₀
              have heq_b : w' ⟨j₂.val - 2, by have := j₂.isLt; omega⟩ =
                  w' ⟨i₀.val + 1, Nat.succ_lt_succ hi₀_lt⟩ := by
                congr 1; exact Fin.ext (by dsimp only [j₂]; omega)
              rw [heq_b, ← heq_a]
              exact hstep
            · rw [hw_gt j₁ (by dsimp only [j₁]; omega), hw_gt j₂ (by dsimp only [j₂]; omega)]
              have hlt' : i.val - 2 < 2 * k := by have := i.isLt; omega
              have hstep := hw'step ⟨i.val - 2, hlt'⟩
              have heq_a : w' ⟨j₁.val - 2, by have := j₁.isLt; omega⟩ =
                  w' ⟨i.val - 2, Nat.lt_succ_of_lt hlt'⟩ := rfl
              have heq_b : w' ⟨j₂.val - 2, by have := j₂.isLt; omega⟩ =
                  w' ⟨(i.val - 2) + 1, Nat.succ_lt_succ hlt'⟩ := by
                congr 1; exact Fin.ext (by dsimp only [j₂]; omega)
              rw [heq_a, heq_b]
              exact hstep
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        dsimp only [w]
        split_ifs with h1 h2 h3
        · exact Finset.mem_of_mem_erase (hw'img ▸ Finset.mem_image_of_mem w' (Finset.mem_univ _))
        · exact huC
        · exact Finset.mem_of_mem_erase hp_er
        · exact Finset.mem_of_mem_erase (hw'img ▸ Finset.mem_image_of_mem w' (Finset.mem_univ _))
      · intro hxC
        by_cases hxu : x = u
        · subst hxu
          refine ⟨⟨i₀.val + 1, by have := i₀.isLt; omega⟩, hw_eq1 _ rfl⟩
        · have hx_er : x ∈ C.erase u := Finset.mem_erase.mpr ⟨hxu, hxC⟩
          rw [← hw'img] at hx_er
          rcases Finset.mem_image.mp hx_er with ⟨j, _, rfl⟩
          by_cases hle : j.val ≤ i₀.val
          · refine ⟨⟨j.val, by have := j.isLt; omega⟩, ?_⟩
            rw [hw_le _ hle]
          · refine ⟨⟨j.val + 2, by have := j.isLt; omega⟩, ?_⟩
            rw [hw_gt _ (by dsimp; omega)]
            exact congrArg w' (Fin.ext (by dsimp; omega))

private lemma rooted_walk_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (v₀ : V) (Δ : ℕ)
    (hdeg : ∀ v : V, (Finset.univ.filter (fun u => adj v u)).card ≤ Δ) :
    ∀ n : ℕ, (Finset.univ.filter (IsRootedWalk adj v₀ n)).card ≤ (Δ + 1) ^ n := by
  intro n
  induction n with
  | zero =>
    have hsub : Finset.univ.filter (IsRootedWalk adj v₀ 0) ⊆ {fun _ => v₀} := by
      intro w hw
      rw [Finset.mem_singleton]
      ext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := i.isLt; omega)
      rw [hi]
      exact (Finset.mem_filter.mp hw).2.1
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ n ih =>
    let W_prev := Finset.univ.filter (IsRootedWalk adj v₀ n)
    let extOf (w : Fin (n + 1) → V) : Finset (Fin (n + 2) → V) :=
      (insert (w ⟨n, Nat.lt_succ_self n⟩)
        (Finset.univ.filter (fun u => adj (w ⟨n, Nat.lt_succ_self n⟩) u))).image
          (fun u => Fin.snoc w u)
    have hsub : Finset.univ.filter (IsRootedWalk adj v₀ (n + 1)) ⊆ W_prev.biUnion extOf := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hw0, hwstep⟩
      let w_init : Fin (n + 1) → V := Fin.init w
      have hw_init : w_init ∈ W_prev := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simpa [w_init, Fin.init] using hw0
        · intro i
          simpa [w_init, Fin.init] using hwstep ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      refine Finset.mem_biUnion.mpr ⟨w_init, hw_init, Finset.mem_image.mpr ⟨w (Fin.last (n + 1)), ?_, ?_⟩⟩
      · have hlast := hwstep ⟨n, Nat.lt_succ_self n⟩
        rw [Finset.mem_insert, Finset.mem_filter]
        rcases hlast with heq | hadj
        · left; simpa [w_init, Fin.init, Fin.last] using heq.symm
        · right; exact ⟨Finset.mem_univ _, by simpa [w_init, Fin.init, Fin.last] using hadj⟩
      · exact Fin.snoc_init_self w
    have hcard_ext : ∀ w ∈ W_prev, (extOf w).card ≤ Δ + 1 := fun w _ => by
      have h1 : (extOf w).card ≤
          (insert (w ⟨n, Nat.lt_succ_self n⟩)
            (Finset.univ.filter (fun u => adj (w ⟨n, Nat.lt_succ_self n⟩) u))).card :=
        Finset.card_image_le
      have h2 := Finset.card_insert_le (w ⟨n, Nat.lt_succ_self n⟩)
        (Finset.univ.filter (fun u => adj (w ⟨n, Nat.lt_succ_self n⟩) u))
      have h3 := hdeg (w ⟨n, Nat.lt_succ_self n⟩)
      omega
    calc (Finset.univ.filter (IsRootedWalk adj v₀ (n + 1))).card
        ≤ (W_prev.biUnion extOf).card := Finset.card_le_card hsub
      _ ≤ ∑ w ∈ W_prev, (extOf w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ W_prev, (Δ + 1) := Finset.sum_le_sum hcard_ext
      _ = W_prev.card * (Δ + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Δ + 1) ^ n * (Δ + 1) := Nat.mul_le_mul_right (Δ + 1) ih
      _ = (Δ + 1) ^ (n + 1) := (pow_succ (Δ + 1) n).symm

/-- Self-contained rooted connected-subgraph counting theorem:
in any finite symmetric graph `(V, adj)` of max degree `≤ Δ`, the number of connected subsets
`C : Finset V` of cardinality `k ≥ 1` containing a fixed root `v₀` is at most `(Δ + 1)^{2(k - 1)}`! -/
public theorem connected_subgraphs_rooted_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsymm : ∀ a b, adj a b → adj b a) (v₀ : V) (Δ : ℕ)
    (hdeg : ∀ v : V, (Finset.univ.filter (fun u => adj v u)).card ≤ Δ)
    (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter (fun C : Finset V =>
      C.card = k ∧ v₀ ∈ C ∧ IsConnectedFinset adj C)).card ≤ (Δ + 1) ^ (2 * (k - 1)) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hsub : Finset.univ.filter (fun C : Finset V =>
      C.card = k' + 1 ∧ v₀ ∈ C ∧ IsConnectedFinset adj C) ⊆
      (Finset.univ.filter (IsRootedWalk adj v₀ (2 * k'))).image (fun w => Finset.univ.image w) := by
    intro C hC
    rcases (Finset.mem_filter.mp hC).2 with ⟨hcard, hv₀, hconn⟩
    obtain ⟨w, hw, himg⟩ := exists_spanning_rooted_walk hsymm k' C v₀ hcard hv₀ hconn
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, himg⟩
  have hrew : 2 * (k' + 1 - 1) = 2 * k' := by omega
  rw [hrew]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (rooted_walk_card_le adj v₀ Δ hdeg (2 * k')))

/-- Exact fixed-label-universe uniqueness of the mandatory cover of `Bad` under the
site-overlap adjacency `endpointMinDist m f₁ f₂ ≤ 2 * R_pad`:
ANY `IsMandatoryCover` `F` of `Bad` whose members are nonempty connected subsets pairwise
separated by `endpointMinDist > 2 * R_pad` equals `paddedComponents Bad (2 * R_pad)` identically! -/
public theorem mandatory_cover_unique_eq_paddedComponents {m : ℕ} [NeZero m]
    (Bad : Finset (TorusBond m)) (R_pad : ℕ) (F : Finset (Finset (TorusBond m)))
    (hF_ne : ∀ C ∈ F, C.Nonempty)
    (hF_conn : ∀ C ∈ F, IsConnectedFinset (fun a b => endpointMinDist m a b ≤ 2 * R_pad) C)
    (hF_cov : IsMandatoryCover
      (fun C₁ C₂ => ∃ f₁ ∈ C₁, ∃ f₂ ∈ C₂, endpointMinDist m f₁ f₂ ≤ 2 * R_pad) id Bad F) :
    F = paddedComponents Bad (2 * R_pad) := by
  have hsub_bad : ∀ C ∈ F, C ⊆ Bad := fun C hC f hf => by
    rw [← hF_cov.2.2]; exact Finset.mem_biUnion.mpr ⟨C, hC, hf⟩
  have hC_eq_comp : ∀ C ∈ F, ∀ f ∈ C, C = paddedComp Bad (2 * R_pad) f := by
    intro C hC f hf
    ext g
    simp only [paddedComp, Finset.mem_filter]
    constructor
    · intro hg
      refine ⟨hsub_bad C hC hg, ?_⟩
      have hrt := hF_conn C hC f hf g hg
      induction hrt with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        exact Relation.ReflTransGen.tail (ih hs.1) ⟨hsub_bad C hC hs.1, hsub_bad C hC hs.2.1, hs.2.2⟩
    · rintro ⟨_, hreach⟩
      induction hreach with
      | refl => exact hf
      | @tail a b _ hstep ih =>
        rcases hstep with ⟨haBad, hbBad, hdist⟩
        rw [← hF_cov.2.2] at hbBad
        rcases Finset.mem_biUnion.mp hbBad with ⟨C', hC', hbC'⟩
        by_cases hEq : C = C'
        · rwa [hEq]
        · exact absurd ⟨a, ih haBad, b, hbC', hdist⟩ (hF_cov.1 C hC C' hC' hEq)
  ext C
  constructor
  · intro hC
    obtain ⟨f, hf⟩ := hF_ne C hC
    rw [hC_eq_comp C hC f hf]
    exact Finset.mem_image_of_mem _ (hsub_bad C hC hf)
  · intro hC
    rcases Finset.mem_image.mp hC with ⟨f, hfBad, rfl⟩
    rw [← hF_cov.2.2] at hfBad
    rcases Finset.mem_biUnion.mp hfBad with ⟨C', hC', hfC'⟩
    rwa [← hC_eq_comp C' hC' f hfC']

private lemma site_hit_exp_margins {c_bad C_B C_load L_const u p_j : ℝ}
    (hcbad : 0 < c_bad) (hCB : 1 ≤ C_B) (hCload : 0 ≤ C_load)
    (hL_def : L_const = Real.log (2 * C_B) + C_load + 6)
    (hu_ge2 : 2 ≤ u) (hu_big : 2 * (L_const + 2) / c_bad ≤ u)
    (hpj_ge_u2 : u ^ 2 ≤ p_j) :
    C_B * u ^ 4 * Real.exp (C_load - c_bad * p_j ^ 2) ≤ 1 / 2 ∧
    2 * (C_B * u ^ 4) * Real.exp (C_load - c_bad * p_j ^ 2) ≤ Real.exp (-(p_j ^ (1 / 4 : ℝ))) := by
  have hu_pos : 0 < u := by linarith
  have hpj_ge4 : 4 ≤ p_j := by nlinarith
  have hpj_pos : 0 < p_j := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hLconst_pos : 0 < L_const := by
    have : 0 ≤ Real.log (2 * C_B) := Real.log_nonneg (by linarith)
    linarith
  have hlog_CB : Real.log (2 * C_B * u ^ 4) + C_load ≤ L_const + 4 * u := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlogu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have hcast : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [hcast]
    linarith
  have hquarter_le : p_j ^ (1 / 4 : ℝ) ≤ p_j := by
    calc p_j ^ (1 / 4 : ℝ) ≤ p_j ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = p_j := Real.rpow_one p_j
  have hmargin : L_const + 4 * u + p_j ^ (1 / 4 : ℝ) ≤ c_bad * p_j ^ 2 := by
    have hcu : 2 * (L_const + 2) ≤ c_bad * u := by
      have h1 := (div_le_iff₀ hcbad).mp hu_big
      linarith
    have h4u : 4 * u ≤ 2 * u ^ 2 := by nlinarith
    have h1 : L_const + 4 * u + p_j ^ (1 / 4 : ℝ) ≤ (L_const + 2) * u ^ 2 + p_j := by
      have : L_const ≤ L_const * u ^ 2 := le_mul_of_one_le_right hLconst_pos.le (by nlinarith)
      linarith
    have h2 : (L_const + 2) * u ^ 2 + p_j ≤ (L_const + 2) * p_j + p_j := by
      have := mul_le_mul_of_nonneg_left hpj_ge_u2 (by linarith : 0 ≤ L_const + 2)
      linarith
    have h3 : (L_const + 3) * p_j ≤ (c_bad * u) * p_j := by
      have hL3 : L_const + 3 ≤ 2 * (L_const + 2) := by linarith
      exact mul_le_mul_of_nonneg_right (hL3.trans hcu) hpj_pos.le
    have h4 : (c_bad * u) * p_j ≤ c_bad * p_j ^ 2 := by
      have hup : u ≤ p_j := by nlinarith
      calc (c_bad * u) * p_j = c_bad * (u * p_j) := by ring
        _ ≤ c_bad * (p_j * p_j) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hup hpj_pos.le) hcbad.le
        _ = c_bad * p_j ^ 2 := by ring
    linarith
  have hlead : 2 * (C_B * u ^ 4) * Real.exp (C_load - c_bad * p_j ^ 2) ≤
      Real.exp (-(p_j ^ (1 / 4 : ℝ))) := by
    have hlog1 : Real.log (2 * C_B * u ^ 4) ≤ c_bad * p_j ^ 2 - C_load - p_j ^ (1 / 4 : ℝ) := by
      linarith
    have hexp1 : 2 * C_B * u ^ 4 ≤ Real.exp (c_bad * p_j ^ 2 - C_load - p_j ^ (1 / 4 : ℝ)) := by
      have := Real.exp_le_exp.mpr hlog1
      rwa [Real.exp_log (by positivity)] at this
    have hmul := mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos (C_load - c_bad * p_j ^ 2)).le
    rw [← Real.exp_add, show c_bad * p_j ^ 2 - C_load - p_j ^ (1 / 4 : ℝ) +
        (C_load - c_bad * p_j ^ 2) = -(p_j ^ (1 / 4 : ℝ)) by ring] at hmul
    linarith
  have hhalf : C_B * u ^ 4 * Real.exp (C_load - c_bad * p_j ^ 2) ≤ 1 / 2 := by
    have hexp_le1 : Real.exp (-(p_j ^ (1 / 4 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg hpj_pos.le (1 / 4 : ℝ)])
    linarith
  exact ⟨hhalf, hlead⟩

private lemma spin_site_hit_finset_sum_le {m : ℕ} [NeZero m] (R_pad : ℕ) (lam_step : ℝ)
    (x₀ : TorusSite m)
    (hratio_half : ((8 * (4 * R_pad + 1) ^ 2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp lam_step ≤ 1 / 2) :
    let adj : TorusBond m → TorusBond m → Prop := fun a b => endpointMinDist m a b ≤ 2 * R_pad
    (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
        C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
      Real.exp (lam_step * (C.card : ℝ))) ≤
    2 * (4 * (2 * (R_pad : ℝ) + 1) ^ 2) * Real.exp lam_step := by
  intro adj
  let Δ : ℕ := 8 * (4 * R_pad + 1) ^ 2
  have hdeg : ∀ v : TorusBond m, (Finset.univ.filter (fun u => adj v u)).card ≤ Δ := fun v =>
    endpointMinDist_ball_card_le m v R_pad
  let S_hit := Finset.univ.filter (fun C : Finset (TorusBond m) =>
    C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C)
  let B_root := Finset.univ.filter (fun f₀ : TorusBond m =>
    torusSiteDist m x₀ (bondEnd1 f₀) ≤ R_pad ∨ torusSiteDist m x₀ (bondEnd2 f₀) ≤ R_pad)
  let N_max : ℕ := Fintype.card (TorusBond m)
  let S_root (f₀ : TorusBond m) (k : ℕ) : Finset (Finset (TorusBond m)) :=
    Finset.univ.filter (fun C : Finset (TorusBond m) =>
      C.card = k ∧ f₀ ∈ C ∧ IsConnectedFinset adj C)
  have hcover : S_hit ⊆ B_root.biUnion (fun f₀ => (Finset.Icc 1 N_max).biUnion (S_root f₀)) := by
    intro C hC
    rcases (Finset.mem_filter.mp hC).2 with ⟨hne, hconn, hx₀⟩
    rcases (Finset.mem_filter.mp hx₀).2 with ⟨f₀, hf₀C, hd₀⟩
    refine Finset.mem_biUnion.mpr ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, hd₀⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨C.card, Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr hne,
      Finset.card_le_univ C⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ C, rfl, hf₀C, hconn⟩⟩
  have hbiUnion_le : ∀ {α β : Type} [DecidableEq β] (s : Finset α) (t : α → Finset β)
      (g : β → ℝ), (∀ x, 0 ≤ g x) → ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
    intro α β _ s t g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ x ∈ t a ∪ s.biUnion t, g x ≤ ∑ x ∈ t a, g x + ∑ x ∈ s.biUnion t, g x := by
        have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
        have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg fun x _ => hg x
        linarith
      linarith
  have hsum_le1 :
      (∑ C ∈ S_hit, Real.exp (lam_step * (C.card : ℝ))) ≤
      ∑ f₀ ∈ B_root, ∑ k ∈ Finset.Icc 1 N_max,
        ∑ C ∈ S_root f₀ k, Real.exp (lam_step * (C.card : ℝ)) := by
    calc (∑ C ∈ S_hit, Real.exp (lam_step * (C.card : ℝ)))
        ≤ ∑ C ∈ B_root.biUnion (fun f₀ => (Finset.Icc 1 N_max).biUnion (S_root f₀)),
            Real.exp (lam_step * (C.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ ∑ f₀ ∈ B_root, ∑ C ∈ (Finset.Icc 1 N_max).biUnion (S_root f₀),
            Real.exp (lam_step * (C.card : ℝ)) :=
          hbiUnion_le B_root _ _ (fun _ => (Real.exp_pos _).le)
      _ ≤ ∑ f₀ ∈ B_root, ∑ k ∈ Finset.Icc 1 N_max,
            ∑ C ∈ S_root f₀ k, Real.exp (lam_step * (C.card : ℝ)) :=
          Finset.sum_le_sum fun f₀ _ => hbiUnion_le (Finset.Icc 1 N_max) _ _ (fun _ => (Real.exp_pos _).le)
  have hinner : ∀ f₀ ∈ B_root,
      (∑ k ∈ Finset.Icc 1 N_max, ∑ C ∈ S_root f₀ k, Real.exp (lam_step * (C.card : ℝ))) ≤
      2 * Real.exp lam_step := by
    intro f₀ _
    have hterm : ∀ k ∈ Finset.Icc 1 N_max,
        (∑ C ∈ S_root f₀ k, Real.exp (lam_step * (C.card : ℝ))) ≤
        Real.exp lam_step * (1 / 2 : ℝ) ^ (k - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcard_le : ((S_root f₀ k).card : ℝ) ≤ (((Δ + 1 : ℕ) : ℝ) ^ 2) ^ (k - 1) := by
        have hnat := connected_subgraphs_rooted_card_le adj
          (fun a b h => by dsimp only [adj] at h ⊢; rwa [endpointMinDist_symm]) f₀ Δ
          (fun v => by convert hdeg v) k hk1
        have hcast : ((S_root f₀ k).card : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) ^ (2 * (k - 1)) := by
          exact_mod_cast hnat
        rwa [pow_mul] at hcast
      have hsum_eq : (∑ C ∈ S_root f₀ k, Real.exp (lam_step * (C.card : ℝ))) =
          ((S_root f₀ k).card : ℝ) * Real.exp (lam_step * (k : ℝ)) := by
        have hcongr : ∀ C ∈ S_root f₀ k,
            Real.exp (lam_step * (C.card : ℝ)) = Real.exp (lam_step * (k : ℝ)) := by
          intro C hC; rw [(Finset.mem_filter.mp hC).2.1]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hexp_split : Real.exp (lam_step * (k : ℝ)) =
          Real.exp lam_step * Real.exp lam_step ^ (k - 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      rw [hsum_eq, hexp_split]
      calc ((S_root f₀ k).card : ℝ) * (Real.exp lam_step * Real.exp lam_step ^ (k - 1))
          ≤ (((Δ + 1 : ℕ) : ℝ) ^ 2) ^ (k - 1) * (Real.exp lam_step * Real.exp lam_step ^ (k - 1)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = Real.exp lam_step * (((Δ + 1 : ℕ) : ℝ) ^ 2 * Real.exp lam_step) ^ (k - 1) := by
            rw [mul_pow]; ring
        _ ≤ Real.exp lam_step * (1 / 2 : ℝ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_half (k - 1))
              (Real.exp_pos _).le
    have hgeom : (∑ k ∈ Finset.Icc 1 N_max, (1 / 2 : ℝ) ^ (k - 1)) ≤ 2 := by
      have hbij : (∑ k ∈ Finset.Icc 1 N_max, (1 / 2 : ℝ) ^ (k - 1)) =
          ∑ j ∈ Finset.range N_max, (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range]; rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rcases Finset.mem_Icc.mp hk₁ with ⟨h1, _⟩
          rcases Finset.mem_Icc.mp hk₂ with ⟨h2, _⟩; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hrew : ((1 / 2 : ℝ) ^ N_max - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N_max := by ring
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ N_max := by positivity
      linarith
    calc (∑ k ∈ Finset.Icc 1 N_max, ∑ C ∈ S_root f₀ k, Real.exp (lam_step * (C.card : ℝ)))
        ≤ ∑ k ∈ Finset.Icc 1 N_max, Real.exp lam_step * (1 / 2 : ℝ) ^ (k - 1) :=
          Finset.sum_le_sum hterm
      _ = Real.exp lam_step * ∑ k ∈ Finset.Icc 1 N_max, (1 / 2 : ℝ) ^ (k - 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp lam_step * 2 := mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
      _ = 2 * Real.exp lam_step := mul_comm _ _
  have hBroot_card : (B_root.card : ℝ) ≤ 4 * (2 * (R_pad : ℝ) + 1) ^ 2 := by
    have hnat := spinRoot_bond_ball_card_le m x₀ R_pad
    exact_mod_cast hnat
  calc (∑ C ∈ S_hit, Real.exp (lam_step * (C.card : ℝ)))
      ≤ ∑ f₀ ∈ B_root, 2 * Real.exp lam_step := hsum_le1.trans (Finset.sum_le_sum hinner)
    _ = (B_root.card : ℝ) * (2 * Real.exp lam_step) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (2 * (R_pad : ℝ) + 1) ^ 2) * (2 * Real.exp lam_step) :=
        mul_le_mul_of_nonneg_right hBroot_card (by positivity)
    _ = 2 * (4 * (2 * (R_pad : ℝ) + 1) ^ 2) * Real.exp lam_step := by ring

/-- Exact `[SharpO4 (5.9)]` **spin-site-hit** norm bound (WITH arbitrary linear load `exp(C_load * |C|)`)
for the reflection-symmetric printed `h = 0` mandatory cover (`v1.tex:910–913, 1280–1286`):
for ANY fixed **spin site `x₀ : TorusSite m`** (NOT just a bond!), summing
`exp(C_load * |C|) * exp(-((1/2 - d₀)/2) p_j² |C|)` (which uniformly dominates
`exp(C_load * |C|) * sup_V printedH0GuardedCompWeight ... V C`!) over ALL nonempty
site-overlap-connected bond subsets `C` whose complete spin-site support `paddedSpinSupp R_pad C`
contains `x₀` is `≤ Real.exp (-(p_j ^ (1 / 4 : ℝ)))` for all `H_j ≥ H_hit`! -/
public theorem printedH0_spin_site_hit_sum_le_exp_neg_quarter
    (M : PCMGroupRep) {d0 R_star P C_load : ℝ}
    (_hd0 : 0 ≤ d0) (hd0_lt : d0 < 1 / 2) (hR : 0 < R_star) (hP : 2 ≤ P) (hCload : 0 ≤ C_load) :
    ∃ H_hit : ℝ, 8 ≤ H_hit ∧
      ∀ (m : ℕ) [NeZero m] (H_j : ℝ), H_hit ≤ H_j →
        let p_j := (Real.log H_j) ^ P
        let t := H_j ^ (-(1 / 2 : ℝ)) * p_j
        let R_pad := maskReadingRadius M t R_star
        let adj : TorusBond m → TorusBond m → Prop := fun a b => endpointMinDist m a b ≤ 2 * R_pad
        ∀ (x₀ : TorusSite m),
          (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
              C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
            Real.exp (C_load * (C.card : ℝ)) *
              Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ))) ≤
          Real.exp (-(p_j ^ (1 / 4 : ℝ))) := by
  let c_bad : ℝ := (1 / 2 - d0) / 2
  have hcbad : 0 < c_bad := by dsimp only [c_bad]; linarith
  let C_R : ℝ := R_star * (Real.log (2 * Real.sqrt (M.repDim : ℝ) + 1) + 1) + 1
  have hCR_pos : 0 < C_R := by
    have := Real.log_nonneg (by linarith [Real.sqrt_nonneg (M.repDim : ℝ)] :
      (1 : ℝ) ≤ 2 * Real.sqrt (M.repDim : ℝ) + 1)
    dsimp only [C_R]; positivity
  -- `Δ + 1 = 8 * (4 R + 1)² + 1 ≤ 160 * (C_R + 1)² u²`, so `(Δ + 1)² ≤ 25600 * (C_R + 1)^4 u^4`,
  -- and `4 * (2 R + 1)² ≤ 36 * (C_R + 1)² u² ≤ 36 * (C_R + 1)² u^4`!
  let C_B : ℝ := max (25600 * (C_R + 1) ^ 4) (72 * (C_R + 1) ^ 2) + 1
  have hCB_ge1 : 1 ≤ C_B := by
    dsimp only [C_B]
    linarith [le_max_left (25600 * (C_R + 1) ^ 4) (72 * (C_R + 1) ^ 2),
      show (0 : ℝ) ≤ 25600 * (C_R + 1) ^ 4 by positivity]
  let L_const : ℝ := Real.log (2 * C_B) + C_load + 6
  let u₀ : ℝ := max 2 (2 * (L_const + 2) / c_bad + 2)
  let H_hit : ℝ := max 8 (Real.exp u₀)
  refine ⟨H_hit, le_max_left _ _, fun m _ H_j hHj => ?_⟩
  intro p_j t R_pad adj x₀
  have hHj_ge8 : 8 ≤ H_j := le_trans (le_max_left _ _) hHj
  have hHj_pos : 0 < H_j := by linarith
  let u : ℝ := Real.log H_j
  have hu_ge_u0 : u₀ ≤ u := by
    have h1 : Real.exp u₀ ≤ H_j := le_trans (le_max_right _ _) hHj
    have h2 := Real.log_le_log (Real.exp_pos u₀) h1
    rwa [Real.log_exp] at h2
  have hu_ge2 : 2 ≤ u := le_trans (le_max_left _ _) hu_ge_u0
  have hu_big : 2 * (L_const + 2) / c_bad ≤ u := by
    have := le_max_right (2 : ℝ) (2 * (L_const + 2) / c_bad + 2)
    linarith
  have hpj_ge_u2 : u ^ 2 ≤ p_j := by
    dsimp only [p_j]
    calc u ^ 2 = u ^ (2 : ℝ) := (Real.rpow_two u).symm
      _ ≤ u ^ P := Real.rpow_le_rpow_of_exponent_le (by linarith) hP
  have hpj_ge4 : 4 ≤ p_j := by nlinarith
  have hpj_pos : 0 < p_j := by linarith
  have ht_pos : 0 < t := mul_pos (Real.rpow_pos_of_pos hHj_pos _) hpj_pos
  have hRpad_le : (R_pad : ℝ) ≤ C_R * u := by
    have hratio_le : max 1 (2 * Real.sqrt (M.repDim : ℝ) / t) ≤
        (2 * Real.sqrt (M.repDim : ℝ) + 1) * H_j := by
      refine max_le ?_ ?_
      · have hnn : 0 ≤ 2 * Real.sqrt (M.repDim : ℝ) := by positivity
        nlinarith
      · dsimp only [t]
        have hinv : (H_j ^ (-(1 / 2 : ℝ)))⁻¹ = H_j ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_neg hHj_pos.le, inv_inv]
        have hsqrt_le : H_j ^ (1 / 2 : ℝ) ≤ H_j := by
          calc H_j ^ (1 / 2 : ℝ) ≤ H_j ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = H_j := Real.rpow_one H_j
        have h1 : 2 * Real.sqrt (M.repDim : ℝ) / (H_j ^ (-(1 / 2 : ℝ)) * p_j) =
            (2 * Real.sqrt (M.repDim : ℝ) / p_j) * H_j ^ (1 / 2 : ℝ) := by
          rw [div_mul_eq_div_div, div_eq_mul_inv (2 * Real.sqrt (M.repDim : ℝ)), hinv]; ring
        have h2 : 2 * Real.sqrt (M.repDim : ℝ) / p_j ≤ 2 * Real.sqrt (M.repDim : ℝ) + 1 := by
          have := div_le_self (by positivity : 0 ≤ 2 * Real.sqrt (M.repDim : ℝ)) (by linarith : 1 ≤ p_j)
          linarith
        rw [h1]
        exact mul_le_mul h2 hsqrt_le (Real.rpow_nonneg hHj_pos.le _) (by positivity)
    have hlog_le : Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)) ≤
        Real.log (2 * Real.sqrt (M.repDim : ℝ) + 1) + u := by
      have hpos1 : 0 < max 1 (2 * Real.sqrt (M.repDim : ℝ) / t) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hpos2 : 0 < 2 * Real.sqrt (M.repDim : ℝ) + 1 := by positivity
      calc Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t))
          ≤ Real.log ((2 * Real.sqrt (M.repDim : ℝ) + 1) * H_j) := Real.log_le_log hpos1 hratio_le
        _ = Real.log (2 * Real.sqrt (M.repDim : ℝ) + 1) + u := Real.log_mul hpos2.ne' hHj_pos.ne'
    have hceil_le : (R_pad : ℝ) ≤ R_star * Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)) + 1 := by
      dsimp only [R_pad, maskReadingRadius]
      exact (Nat.ceil_lt_add_one (mul_nonneg hR.le (Real.log_nonneg (le_max_left _ _)))).le
    have h1 : R_star * Real.log (max 1 (2 * Real.sqrt (M.repDim : ℝ) / t)) + 1 ≤
        R_star * (Real.log (2 * Real.sqrt (M.repDim : ℝ) + 1) + u) + 1 := by
      have := mul_le_mul_of_nonneg_left hlog_le hR.le; linarith
    have hRlog_nn : 0 ≤ R_star * Real.log (2 * Real.sqrt (M.repDim : ℝ) + 1) :=
      mul_nonneg hR.le (Real.log_nonneg (by linarith [Real.sqrt_nonneg (M.repDim : ℝ)]))
    have h2 : R_star * (Real.log (2 * Real.sqrt (M.repDim : ℝ) + 1) + u) + 1 ≤ C_R * u := by
      dsimp only [C_R]; nlinarith
    linarith
  have hΔ_sq : ((8 * (4 * R_pad + 1) ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ C_B * u ^ 4 := by
    have h1 : ((8 * (4 * R_pad + 1) ^ 2 + 1 : ℕ) : ℝ) ≤ 160 * (C_R + 1) ^ 2 * u ^ 2 := by
      have hcast : ((8 * (4 * R_pad + 1) ^ 2 + 1 : ℕ) : ℝ) = 8 * (4 * (R_pad : ℝ) + 1) ^ 2 + 1 := by
        push_cast; ring
      rw [hcast]
      have h4R : 4 * (R_pad : ℝ) + 1 ≤ 4 * (C_R + 1) * u := by nlinarith
      have hsq : (4 * (R_pad : ℝ) + 1) ^ 2 ≤ (4 * (C_R + 1) * u) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4R 2
      have h1_le : (1 : ℝ) ≤ 32 * (C_R + 1) ^ 2 * u ^ 2 := by nlinarith
      nlinarith
    have hsq2 : ((8 * (4 * R_pad + 1) ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ (160 * (C_R + 1) ^ 2 * u ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hCB_ge : 25600 * (C_R + 1) ^ 4 ≤ C_B := by
      dsimp only [C_B]; linarith [le_max_left (25600 * (C_R + 1) ^ 4) (72 * (C_R + 1) ^ 2)]
    calc ((8 * (4 * R_pad + 1) ^ 2 + 1 : ℕ) : ℝ) ^ 2 ≤ 25600 * (C_R + 1) ^ 4 * u ^ 4 := by
          linarith [show (160 * (C_R + 1) ^ 2 * u ^ 2) ^ 2 = 25600 * (C_R + 1) ^ 4 * u ^ 4 by ring]
      _ ≤ C_B * u ^ 4 := mul_le_mul_of_nonneg_right hCB_ge (by positivity)
  have hball_le : (4 * (2 * (R_pad : ℝ) + 1) ^ 2) ≤ C_B * u ^ 4 := by
    have h2R : 2 * (R_pad : ℝ) + 1 ≤ 3 * (C_R + 1) * u := by nlinarith
    have hsq : (2 * (R_pad : ℝ) + 1) ^ 2 ≤ (3 * (C_R + 1) * u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2R 2
    have hCB_ge : 72 * (C_R + 1) ^ 2 ≤ C_B := by
      dsimp only [C_B]; linarith [le_max_right (25600 * (C_R + 1) ^ 4) (72 * (C_R + 1) ^ 2)]
    have hu24 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
    calc 4 * (2 * (R_pad : ℝ) + 1) ^ 2 ≤ 36 * (C_R + 1) ^ 2 * u ^ 2 := by
          linarith [show (3 * (C_R + 1) * u) ^ 2 = 9 * (C_R + 1) ^ 2 * u ^ 2 by ring]
      _ ≤ 72 * (C_R + 1) ^ 2 * u ^ 4 := by
          have : 0 ≤ 36 * (C_R + 1) ^ 2 := by positivity
          nlinarith
      _ ≤ C_B * u ^ 4 := mul_le_mul_of_nonneg_right hCB_ge (by positivity)
  obtain ⟨hCB_half, hCB_lead⟩ := site_hit_exp_margins hcbad hCB_ge1 hCload rfl hu_ge2 hu_big hpj_ge_u2
  have hratio_half : ((8 * (4 * R_pad + 1) ^ 2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (C_load - c_bad * p_j ^ 2) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hΔ_sq (Real.exp_pos _).le).trans hCB_half
  have hlead_le : 2 * (4 * (2 * (R_pad : ℝ) + 1) ^ 2) * Real.exp (C_load - c_bad * p_j ^ 2) ≤
      Real.exp (-(p_j ^ (1 / 4 : ℝ))) :=
    (mul_le_mul_of_nonneg_right (by linarith : 2 * (4 * (2 * (R_pad : ℝ) + 1) ^ 2) ≤ 2 * (C_B * u ^ 4))
      (Real.exp_pos _).le).trans hCB_lead
  have hrew :
      (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
          C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
        Real.exp (C_load * (C.card : ℝ)) * Real.exp (-c_bad * p_j ^ 2 * (C.card : ℝ))) =
      ∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
          C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
        Real.exp ((C_load - c_bad * p_j ^ 2) * (C.card : ℝ)) :=
    Finset.sum_congr rfl fun C _ => by rw [← Real.exp_add]; congr 1; ring
  change (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
      C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
    Real.exp (C_load * (C.card : ℝ)) * Real.exp (-c_bad * p_j ^ 2 * (C.card : ℝ))) ≤ _
  rw [hrew]
  exact (spin_site_hit_finset_sum_le R_pad (C_load - c_bad * p_j ^ 2) x₀ hratio_half).trans hlead_le

end PCMMassGap
