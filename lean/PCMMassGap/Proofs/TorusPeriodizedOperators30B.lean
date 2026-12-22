-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.BulkCanonicalOrbit30B
public import PCMMassGap.Proofs.MultiLayerLaplace30B
public import PCMMassGap.Proofs.CommonClosureAndLock30B
public import PCMMassGap.Proofs.OneStepPhysicalKernelPushforward30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Torus Periodization, Schur-Complement Decomposition & Uniform-in-`h` Coercivity of `ScalarBlockOperatorFamily`

Pure Lean bridge connecting `SharpO4ClusterBlockInputs.sharpO4_scalar_operators`
(`Defs/SharpO4Defs.lean`) to BOTH Section 3 (uniform-in-`h` kinetic coercivity and
upper equivalence on finite tori) and Section 4 (exact multi-layer Gaussian Schur-complement
decomposition of `multiLayerScalarQuadForm`), with ZERO extra axioms:

1. **Uniform Exponential Decay & Zero Row Sums of `ScalarBlockOperatorFamily`:**
   - `fam_K_exp_tsum`: uniform-in-`h` weighted `ℓ¹` exponential decay of `fam.K h`
     (`∑' y, |fam.K h x y| * exp(m_op * dist(x, y)) ≤ max (4 + 4 exp m_op) C_M²`), derived from
     `K_zero`, `completion_4_8_V`, `XstarX_eq_K`, and `M_asym_bounds`.
   - `fam_K_row_sum_zero`: exact `∑' y, fam.K h x y = 0` for all `h, x`.
   - `fam_P_eq_C_Qstar`: exact identity `fam.P h x y = ∑' z, fam.C_ker h x z * blockAvgKernel prof L y z`.
   - `fam_trans_inv`: purely algebraic induction on `h` proving `ℤ²`-translation invariance of
     `fam.K h`, `L ℤ²`-translation invariance of `fam.C_ker h`, and `(L ℤ², ℤ²)`-equivariance of
     `fam.P h` directly from `ScalarBlockOperatorFamily` (no extra hypothesis).
2. **Exact Finite-Torus Periodization (`torusK`, `torusP`, `torusC`, `torusQ`):**
   - `torusLatticeEquiv n : TorusSite n × LatticeSite ≃ LatticeSite`.
   - Exact finite-torus matrix identities for every `h, m`:
     - `torusK_zero_quad` (matches `torusDirichletEnergy`),
     - `torus_KC_plus_QstarQC_eq_I`, `torus_KP_eq_Qstar_Knext`, `torus_I_sub_QP_eq_Knext`,
       `torus_P_eq_C_Qstar`.
3. **Exact 1-Step & Multi-Layer Gaussian Schur-Complement Decomposition:**
   - `torus_one_step_schur_quad`:
     `⟨u, K_h u⟩ + ‖v - Q u‖² = ⟨v, K_{h+1} v⟩ + ⟨u - P_h v, (K_h + Q^* Q)(u - P_h v)⟩`.
   - `multiLayerScalarQuadForm_schur_decomp`: exact `s`-layer telescoping decomposition of
     `MultiLayerLaplace30B.multiLayerScalarQuadForm` for `smoothL5` weights.
4. **Uniform-in-`h` Kinetic Coercivity & Upper Equivalence (`1 / 1350 ≤ K_h / (-Δ) ≤ C_upper`):**
   - `torusK_one_lower_bound`: `⟨v, K_1 v⟩ ≥ (1 / 675) ‖∇ v‖²` for ALL `L ≥ 6`, `m ≥ 1`, `v`.
   - `torusK_uniform_coercive_and_upper`: once `fam.C_hist / (fam.m_op² * L) ≤ 1 / 1350`,
     `(1 / 1350) ‖∇ v‖² ≤ ⟨v, K_h v⟩ ≤ C_upper ‖∇ v‖²` UNIFORMLY for ALL `h ≥ 0`, `m ≥ 1`, `v`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Lattice Distance, Shifts & Exponential Summability Helpers -/

/-- `ℓ¹` distance on `ℤ²`. -/
def latDist (x y : LatticeSite) : ℝ :=
  ((|x.1 - y.1| + |x.2 - y.2| : ℤ) : ℝ)

private lemma latDist_nonneg (x y : LatticeSite) : 0 ≤ latDist x y := by
  unfold latDist; positivity

private lemma latDist_symm (x y : LatticeSite) : latDist x y = latDist y x := by
  unfold latDist; rw [abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2]

private lemma latDist_triangle (x z y : LatticeSite) :
    latDist x y ≤ latDist x z + latDist z y := by
  unfold latDist
  have h1 : |x.1 - y.1| ≤ |x.1 - z.1| + |z.1 - y.1| := abs_sub_le x.1 z.1 y.1
  have h2 : |x.2 - y.2| ≤ |x.2 - z.2| + |z.2 - y.2| := abs_sub_le x.2 z.2 y.2
  have hsum : |x.1 - y.1| + |x.2 - y.2| ≤ (|x.1 - z.1| + |x.2 - z.2|) + (|z.1 - y.1| + |z.2 - y.2|) := by
    omega
  exact_mod_cast hsum

private lemma latDist_add_right (x y a : LatticeSite) :
    latDist (x.1 + a.1, x.2 + a.2) (y.1 + a.1, y.2 + a.2) = latDist x y := by
  unfold latDist
  have h1 : x.1 + a.1 - (y.1 + a.1) = x.1 - y.1 := by ring
  have h2 : x.2 + a.2 - (y.2 + a.2) = x.2 - y.2 := by ring
  rw [h1, h2]

/-- Shift a lattice site by `a`. -/
def latAdd (x a : LatticeSite) : LatticeSite := (x.1 + a.1, x.2 + a.2)

/-- Scale a lattice site by integer `n`. -/
def latScale (n : ℤ) (k : LatticeSite) : LatticeSite := (n * k.1, n * k.2)

private lemma latAdd_zero (x : LatticeSite) : latAdd x (0, 0) = x := by
  cases x; simp [latAdd]

private lemma latAdd_assoc (x a b : LatticeSite) :
    latAdd (latAdd x a) b = latAdd x (latAdd a b) := by
  cases x; cases a; cases b; simp [latAdd, add_assoc]

private lemma latAdd_neg_cancel (x a : LatticeSite) :
    latAdd (latAdd x a) (-a.1, -a.2) = x := by
  cases x; cases a; simp [latAdd]

/-- `ℤ`-exponential summability `∑' k : ℤ, exp(-m * |k|)` for `m > 0`. -/
private lemma int_exp_abs_summable {m : ℝ} (hm : 0 < m) :
    Summable (fun k : ℤ => Real.exp (-m * ((|k| : ℤ) : ℝ))) := by
  have hlt1 : Real.exp (-m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => Real.exp (-m) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
  have hnat : Summable (fun n : ℕ => Real.exp (-m * (n : ℝ))) := by
    refine hgeom.congr fun n => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩

/-- `ℤ²`-exponential summability `∑' y : LatticeSite, exp(-m * latDist x y)` for `m > 0`. -/
private lemma lattice_exp_dist_summable {m : ℝ} (hm : 0 < m) (x : LatticeSite) :
    Summable (fun y : LatticeSite => Real.exp (-m * latDist x y)) := by
  have h1 := int_exp_abs_summable hm
  have hprod : Summable (fun d : LatticeSite =>
      Real.exp (-m * ((|d.1| : ℤ) : ℝ)) * Real.exp (-m * ((|d.2| : ℤ) : ℝ))) :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let e : LatticeSite ≃ LatticeSite :=
    { toFun := fun y => (x.1 - y.1, x.2 - y.2)
      invFun := fun d => (x.1 - d.1, x.2 - d.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  rw [← e.summable_iff]
  refine hprod.congr fun d => ?_
  change Real.exp (-m * ((|d.1| : ℤ) : ℝ)) * Real.exp (-m * ((|d.2| : ℤ) : ℝ)) =
    Real.exp (-m * latDist x (x.1 - d.1, x.2 - d.2))
  unfold latDist
  have h1' : x.1 - (x.1 - d.1) = d.1 := by ring
  have h2' : x.2 - (x.2 - d.2) = d.2 := by ring
  rw [h1', h2', ← Real.exp_add]
  congr 1; push_cast; ring

private lemma abs_tsum_le_of_abs_summable {ι : Type*} {f : ι → ℝ}
    (hf : Summable (fun i => |f i|)) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hf)

private lemma summable_tsum_fst_of_abs {α β : Type*} {f : α × β → ℝ}
    (hf : Summable (fun p => |f p|)) :
    Summable (fun a => ∑' b, f (a, b)) := by
  have hmp := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hf
  refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun a => ?_) hmp.2)
  exact abs_tsum_le_of_abs_summable (hmp.1 a)

private lemma tsum_comm_of_abs {α β : Type*} {f : α × β → ℝ}
    (hf : Summable (fun p => |f p|)) :
    (∑' a, ∑' b, f (a, b)) = ∑' b, ∑' a, f (a, b) := by
  have hmp := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hf
  have hmp' := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hf.prod_symm
  exact (Summable.tsum_comm' (f := fun a b => f (a, b))
    (Summable.of_abs hf)
    (fun a => Summable.of_abs (hmp.1 a))
    (fun b => Summable.of_abs (hmp'.1 b))).symm

private def lapStencil (p : LatticeSite) : Finset LatticeSite :=
  {p, (p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}

private lemma discreteLaplacian2D_eq_zero_of_not_mem (p z : LatticeSite) (hz : z ∉ lapStencil p) :
    discreteLaplacian2D p z = 0 := by
  unfold discreteLaplacian2D
  have hne : p ≠ z := fun heq => hz (by subst heq; simp [lapStencil])
  have hnd : |p.1 - z.1| + |p.2 - z.2| ≠ 1 := by
    intro hd
    apply hz
    simp only [lapStencil, Finset.mem_insert, Finset.mem_singleton]
    rcases abs_cases (p.1 - z.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (p.2 - z.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    · have hcases : (z.1 = p.1 + 1 ∧ z.2 = p.2) ∨ (z.1 = p.1 - 1 ∧ z.2 = p.2) ∨
          (z.1 = p.1 ∧ z.2 = p.2 + 1) ∨ (z.1 = p.1 ∧ z.2 = p.2 - 1) := by omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr (Or.inl (Prod.ext ha hb))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext ha hb)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext ha hb))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext ha hb))))
  simp [hne, hnd]

private lemma sum_lapStencil_mul (p : LatticeSite) (g : LatticeSite → ℝ) :
    (∑ z ∈ lapStencil p, discreteLaplacian2D p z * g z) =
      4 * g p - g (p.1 + 1, p.2) - g (p.1 - 1, p.2) - g (p.1, p.2 + 1) - g (p.1, p.2 - 1) := by
  have hd1 : p ∉ ({(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} : Finset LatticeSite) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => by have := congrArg Prod.fst h; omega,
            fun h => by have := congrArg Prod.fst h; omega,
            fun h => by have := congrArg Prod.snd h; omega,
            fun h => by have := congrArg Prod.snd h; omega⟩
  have hd2 : (p.1 + 1, p.2) ∉ ({(p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} : Finset LatticeSite) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => by have := congrArg Prod.fst h; omega,
            fun h => by have := congrArg Prod.fst h; omega,
            fun h => by have := congrArg Prod.fst h; omega⟩
  have hd3 : (p.1 - 1, p.2) ∉ ({(p.1, p.2 + 1), (p.1, p.2 - 1)} : Finset LatticeSite) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => by have := congrArg Prod.fst h; omega,
            fun h => by have := congrArg Prod.fst h; omega⟩
  have hd4 : (p.1, p.2 + 1) ∉ ({(p.1, p.2 - 1)} : Finset LatticeSite) := by
    simp only [Finset.mem_singleton]
    exact fun h => by have := congrArg Prod.snd h; omega
  dsimp only [lapStencil]
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_insert hd4,
    Finset.sum_singleton]
  have hv0 : discreteLaplacian2D p p = 4 := by simp [discreteLaplacian2D]
  have hv1 : discreteLaplacian2D p (p.1 + 1, p.2) = -1 := by
    unfold discreteLaplacian2D
    have hn : p ≠ (p.1 + 1, p.2) := fun h => by have := congrArg Prod.fst h; omega
    simp [hn]
  have hv2 : discreteLaplacian2D p (p.1 - 1, p.2) = -1 := by
    unfold discreteLaplacian2D
    have hn : p ≠ (p.1 - 1, p.2) := fun h => by have := congrArg Prod.fst h; omega
    simp [hn]
  have hv3 : discreteLaplacian2D p (p.1, p.2 + 1) = -1 := by
    unfold discreteLaplacian2D
    have hn : p ≠ (p.1, p.2 + 1) := fun h => by have := congrArg Prod.snd h; omega
    simp [hn]
  have hv4 : discreteLaplacian2D p (p.1, p.2 - 1) = -1 := by
    unfold discreteLaplacian2D
    have hn : p ≠ (p.1, p.2 - 1) := fun h => by have := congrArg Prod.snd h; omega
    simp [hn]
  rw [hv0, hv1, hv2, hv3, hv4]; ring

/-- Elementary quadratic-vs-exponential bound: `t^2 ≤ (2 / m^2) * exp(m * t)` for `m > 0`, `t ≥ 0`. -/
private lemma sq_le_two_div_sq_mul_exp {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    t ^ 2 ≤ (2 / m ^ 2) * Real.exp (m * t) := by
  have hmt : 0 ≤ m * t := mul_nonneg hm.le ht
  have hexp := Real.sum_le_exp_of_nonneg hmt 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
  have hsq : (m * t) ^ 2 / 2 ≤ Real.exp (m * t) := by
    norm_num at hexp; linarith
  have hmul : t ^ 2 * m ^ 2 ≤ 2 * Real.exp (m * t) := by
    have : (m * t) ^ 2 = t ^ 2 * m ^ 2 := by ring
    linarith
  calc t ^ 2 = (t ^ 2 * m ^ 2) / m ^ 2 := by field_simp [hm.ne']
    _ ≤ (2 * Real.exp (m * t)) / m ^ 2 := div_le_div_of_nonneg_right hmul (sq_nonneg m)
    _ = (2 / m ^ 2) * Real.exp (m * t) := by ring

/-! ### 2. `blockAvgKernel` Support, Normalization & Equivariance -/

/-- Fine sites in the `L × L` block of coarse site `w : LatticeSite`. -/
def fineBlockFinset (L : ℕ) (w : LatticeSite) : Finset LatticeSite :=
  Finset.Ico ((L : ℤ) * w.1) ((L : ℤ) * w.1 + (L : ℤ)) ×ˢ
    Finset.Ico ((L : ℤ) * w.2) ((L : ℤ) * w.2 + (L : ℤ))

private lemma blockAvgKernel_eq_zero_of_not_mem (prof : SmoothL5Profile1D) (L : ℕ)
    (w x : LatticeSite) (hx : x ∉ fineBlockFinset L w) :
    blockAvgKernel prof L w x = 0 := by
  unfold blockAvgKernel
  split_ifs with h
  · exfalso; apply hx
    simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
  · rfl

private lemma blockAvgKernel_shift (prof : SmoothL5Profile1D) (L : ℕ)
    (w x a : LatticeSite) :
    blockAvgKernel prof L (latAdd w a) (latAdd x (latScale (L : ℤ) a)) =
      blockAvgKernel prof L w x := by
  unfold blockAvgKernel latAdd latScale
  have hc1 : (L : ℤ) * (w.1 + a.1) ≤ x.1 + (L : ℤ) * a.1 ∧
      x.1 + (L : ℤ) * a.1 < (L : ℤ) * (w.1 + a.1) + (L : ℤ) ∧
      (L : ℤ) * (w.2 + a.2) ≤ x.2 + (L : ℤ) * a.2 ∧
      x.2 + (L : ℤ) * a.2 < (L : ℤ) * (w.2 + a.2) + (L : ℤ) ↔
      (L : ℤ) * w.1 ≤ x.1 ∧ x.1 < (L : ℤ) * w.1 + (L : ℤ) ∧
      (L : ℤ) * w.2 ≤ x.2 ∧ x.2 < (L : ℤ) * w.2 + (L : ℤ) := by
    constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  by_cases h : (L : ℤ) * w.1 ≤ x.1 ∧ x.1 < (L : ℤ) * w.1 + (L : ℤ) ∧
      (L : ℤ) * w.2 ≤ x.2 ∧ x.2 < (L : ℤ) * w.2 + (L : ℤ)
  · have h' := hc1.mpr h
    simp only [h, h']
    have hd1 : x.1 + (L : ℤ) * a.1 - (L : ℤ) * (w.1 + a.1) = x.1 - (L : ℤ) * w.1 := by ring
    have hd2 : x.2 + (L : ℤ) * a.2 - (L : ℤ) * (w.2 + a.2) = x.2 - (L : ℤ) * w.2 := by ring
    rw [hd1, hd2]
  · have h' : ¬((L : ℤ) * (w.1 + a.1) ≤ x.1 + (L : ℤ) * a.1 ∧
        x.1 + (L : ℤ) * a.1 < (L : ℤ) * (w.1 + a.1) + (L : ℤ) ∧
        (L : ℤ) * (w.2 + a.2) ≤ x.2 + (L : ℤ) * a.2 ∧
        x.2 + (L : ℤ) * a.2 < (L : ℤ) * (w.2 + a.2) + (L : ℤ)) := fun hc => h (hc1.mp hc)
    simp only [h, h', ↓reduceIte]

/-- Unique coarse block containing fine site `x` (when `0 < L`). -/
def coarseOfFine (L : ℕ) (x : LatticeSite) : LatticeSite :=
  (x.1 / (L : ℤ), x.2 / (L : ℤ))

private lemma blockAvgKernel_eq_zero_of_ne_coarse (prof : SmoothL5Profile1D) {L : ℕ} (hL : 0 < L)
    (w x : LatticeSite) (hw : w ≠ coarseOfFine L x) :
    blockAvgKernel prof L w x = 0 := by
  unfold blockAvgKernel
  split_ifs with h
  · exfalso; apply hw
    unfold coarseOfFine
    have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have h1 : x.1 / (L : ℤ) = w.1 := by
      have hdiv : (x.1 - (L : ℤ) * w.1) / (L : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
      have heq : x.1 = (x.1 - (L : ℤ) * w.1) + (L : ℤ) * w.1 := by ring
      rw [heq, Int.add_mul_ediv_left _ _ hLpos.ne', hdiv, zero_add]
    have h2 : x.2 / (L : ℤ) = w.2 := by
      have hdiv : (x.2 - (L : ℤ) * w.2) / (L : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
      have heq : x.2 = (x.2 - (L : ℤ) * w.2) + (L : ℤ) * w.2 := by ring
      rw [heq, Int.add_mul_ediv_left _ _ hLpos.ne', hdiv, zero_add]
    exact Prod.ext h1.symm h2.symm
  · rfl

private lemma blockAvgKernel_sum_fine_eq_one {L : ℕ} (hL : 6 ≤ L) (w : LatticeSite) :
    ∑ x ∈ fineBlockFinset L w, blockAvgKernel smoothL5Profile1D L w x = 1 := by
  have hbij : (∑ x ∈ fineBlockFinset L w, blockAvgKernel smoothL5Profile1D L w x) =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p := by
    refine Finset.sum_bij (fun x hx =>
      (⟨Int.toNat (x.1 - (L : ℤ) * w.1), by
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx; omega⟩,
       ⟨Int.toNat (x.2 - (L : ℤ) * w.2), by
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx; omega⟩)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx₁ hx₂
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro p _
      refine ⟨((L : ℤ) * w.1 + (p.1.val : ℤ), (L : ℤ) * w.2 + (p.2.val : ℤ)), ?_, ?_⟩
      · simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · ext <;> simp
    · intro x hx
      simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx
      unfold blockAvgKernel
      have hcond : (L : ℤ) * w.1 ≤ x.1 ∧ x.1 < (L : ℤ) * w.1 + (L : ℤ) ∧
          (L : ℤ) * w.2 ≤ x.2 ∧ x.2 < (L : ℤ) * w.2 + (L : ℤ) :=
        ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
      simp only [hcond]
      exact blockAvgWeight_smoothL5Profile1D_eq hL
        (⟨Int.toNat (x.1 - (L : ℤ) * w.1), by omega⟩,
         ⟨Int.toNat (x.2 - (L : ℤ) * w.2), by omega⟩)
  rw [hbij, smoothL5BumpWeight_sum L hL]

private lemma tsum_blockAvgKernel_mul (prof : SmoothL5Profile1D) (L : ℕ)
    (w : LatticeSite) (f : LatticeSite → ℝ) :
    ∑' x : LatticeSite, blockAvgKernel prof L w x * f x =
      ∑ x ∈ fineBlockFinset L w, blockAvgKernel prof L w x * f x :=
  tsum_eq_sum fun x hx => by rw [blockAvgKernel_eq_zero_of_not_mem prof L w x hx, zero_mul]

private lemma tsum_blockAvgKernel_coarse_mul (prof : SmoothL5Profile1D) {L : ℕ} (hL : 0 < L)
    (x : LatticeSite) (f : LatticeSite → ℝ) :
    ∑' w : LatticeSite, blockAvgKernel prof L w x * f w =
      blockAvgKernel prof L (coarseOfFine L x) x * f (coarseOfFine L x) :=
  tsum_eq_single (coarseOfFine L x) fun w hw => by
    rw [blockAvgKernel_eq_zero_of_ne_coarse prof hL w x hw, zero_mul]

/-! ### 3. Uniform Exponential Decay, Zero Row Sums & Translation Invariance of `ScalarBlockOperatorFamily` -/

/-- Uniform exponential decay constant for `fam.K h` across all `h : ℕ`. -/
public noncomputable def famKExpConst {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) : ℝ :=
  max (4 + 4 * Real.exp fam.m_op) (fam.C_M ^ 2)

private lemma famKExpConst_nonneg {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) : 0 ≤ famKExpConst fam :=
  le_trans (sq_nonneg fam.C_M) (le_max_right _ _)

/-- Uniform-in-`h` weighted `ℓ¹` exponential decay of `fam.K h`:
`Summable` AND `∑' y, |fam.K h x y| * exp(fam.m_op * latDist x y) ≤ famKExpConst fam` for EVERY `h, x`! -/
public theorem fam_K_exp_tsum {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.K h x y| * Real.exp (fam.m_op * latDist x y)) ∧
    ∑' y : LatticeSite, |fam.K h x y| * Real.exp (fam.m_op * latDist x y) ≤ famKExpConst fam := by
  cases h with
  | zero =>
    have hzero_out : ∀ y, y ∉ lapStencil x →
        |fam.K 0 x y| * Real.exp (fam.m_op * latDist x y) = 0 := fun y hy => by
      rw [fam.K_zero, discreteLaplacian2D_eq_zero_of_not_mem x y hy, abs_zero, zero_mul]
    have hsumm : Summable (fun y : LatticeSite => |fam.K 0 x y| * Real.exp (fam.m_op * latDist x y)) :=
      summable_of_ne_finset_zero hzero_out
    refine ⟨hsumm, ?_⟩
    rw [tsum_eq_sum hzero_out]
    have hle : ∑ y ∈ lapStencil x, |fam.K 0 x y| * Real.exp (fam.m_op * latDist x y) ≤
        4 + 4 * Real.exp fam.m_op := by
      have hd1 : x ∉ ({(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)} : Finset LatticeSite) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => by have := congrArg Prod.fst h; omega,
                fun h => by have := congrArg Prod.fst h; omega,
                fun h => by have := congrArg Prod.snd h; omega,
                fun h => by have := congrArg Prod.snd h; omega⟩
      have hd2 : (x.1 + 1, x.2) ∉ ({(x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)} : Finset LatticeSite) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => by have := congrArg Prod.fst h; omega,
                fun h => by have := congrArg Prod.fst h; omega,
                fun h => by have := congrArg Prod.fst h; omega⟩
      have hd3 : (x.1 - 1, x.2) ∉ ({(x.1, x.2 + 1), (x.1, x.2 - 1)} : Finset LatticeSite) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => by have := congrArg Prod.fst h; omega,
                fun h => by have := congrArg Prod.fst h; omega⟩
      have hd4 : (x.1, x.2 + 1) ∉ ({(x.1, x.2 - 1)} : Finset LatticeSite) := by
        simp only [Finset.mem_singleton]
        exact fun h => by have := congrArg Prod.snd h; omega
      dsimp only [lapStencil]
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_insert hd4,
        Finset.sum_singleton]
      have hv0 : |fam.K 0 x x| * Real.exp (fam.m_op * latDist x x) = 4 := by
        rw [fam.K_zero]; unfold discreteLaplacian2D latDist; simp
      have hnb : ∀ (a b : ℤ), |a| + |b| = 1 →
          |fam.K 0 x (x.1 + a, x.2 + b)| * Real.exp (fam.m_op * latDist x (x.1 + a, x.2 + b)) =
            Real.exp fam.m_op := by
        intro a b hab
        rw [fam.K_zero]; unfold discreteLaplacian2D latDist
        have hne : x ≠ (x.1 + a, x.2 + b) := fun h => by
          have h1 : x.1 = x.1 + a := congrArg Prod.fst h
          have h2 : x.2 = x.2 + b := congrArg Prod.snd h
          have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          rw [ha0, hb0] at hab; norm_num at hab
        have hd : |x.1 - (x.1 + a)| + |x.2 - (x.2 + b)| = 1 := by
          have ha : x.1 - (x.1 + a) = -a := by ring
          have hb : x.2 - (x.2 + b) = -b := by ring
          rw [ha, hb, abs_neg, abs_neg, hab]
        simp only [hne, hd, ↓reduceIte]; norm_num
      have h1 := hnb 1 0 (by norm_num)
      have h2 := hnb (-1) 0 (by norm_num)
      have h3 := hnb 0 1 (by norm_num)
      have h4 := hnb 0 (-1) (by norm_num)
      simp only [add_zero, ← sub_eq_add_neg] at h1 h2 h3 h4
      rw [hv0, h1, h2, h3, h4]; linarith
    exact hle.trans (le_max_left _ _)
  | succ h =>
    have hrowX : ∀ w : LatticeSite,
        Summable (fun e : Fin 4 × LatticeSite => |fam.X_ker (h + 1) e w| * Real.exp (fam.m_op * latDist w e.2)) ∧
        ∑' e : Fin 4 × LatticeSite, |fam.X_ker (h + 1) e w| * Real.exp (fam.m_op * latDist w e.2) ≤ fam.C_M := by
      intro w
      have hfin : ∀ S : Finset (Fin 4 × LatticeSite),
          ∑ e ∈ S, |fam.X_ker (h + 1) e w| * Real.exp (fam.m_op * latDist w e.2) ≤ fam.C_M := by
        intro S
        have hbd := (fam.M_asym_bounds h).2.2.2.2.1 w S
        simpa only [fam.completion_4_8_V h, latDist] using hbd
      exact ⟨summable_of_sum_le (fun _ => by positivity) hfin,
        Real.tsum_le_of_sum_le (fun _ => by positivity) hfin⟩
    have hcolX : ∀ e : Fin 4 × LatticeSite,
        Summable (fun y : LatticeSite => |fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2)) ∧
        ∑' y : LatticeSite, |fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2) ≤ fam.C_M := by
      intro e
      have hfin : ∀ S : Finset LatticeSite,
          ∑ y ∈ S, |fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2) ≤ fam.C_M := by
        intro S
        have hbd := (fam.M_asym_bounds h).2.2.2.2.2.1 e S
        simpa only [fam.completion_4_8_V h, latDist] using hbd
      exact ⟨summable_of_sum_le (fun _ => by positivity) hfin,
        Real.tsum_le_of_sum_le (fun _ => by positivity) hfin⟩
    have hfinK : ∀ S : Finset LatticeSite,
        ∑ y ∈ S, |fam.K (h + 1) x y| * Real.exp (fam.m_op * latDist x y) ≤ fam.C_M ^ 2 := by
      intro S
      have hpt : ∀ y ∈ S, |fam.K (h + 1) x y| * Real.exp (fam.m_op * latDist x y) ≤
          ∑' e : Fin 4 × LatticeSite,
            (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) *
            (|fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2)) := by
        intro y _
        rw [← fam.XstarX_eq_K (h + 1) x y]
        have hterm_le : ∀ e : Fin 4 × LatticeSite,
            |fam.X_ker (h + 1) e x * fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist x y) ≤
            (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) *
            (|fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2)) := by
          intro e
          have htri : latDist x y ≤ latDist x e.2 + latDist y e.2 := by
            rw [latDist_symm y e.2]; exact latDist_triangle x e.2 y
          have hexp : Real.exp (fam.m_op * latDist x y) ≤
              Real.exp (fam.m_op * latDist x e.2) * Real.exp (fam.m_op * latDist y e.2) := by
            rw [← Real.exp_add, ← mul_add]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri fam.hm_op.le)
          rw [abs_mul]
          calc |fam.X_ker (h + 1) e x| * |fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist x y)
              ≤ (|fam.X_ker (h + 1) e x| * |fam.X_ker (h + 1) e y|) *
                  (Real.exp (fam.m_op * latDist x e.2) * Real.exp (fam.m_op * latDist y e.2)) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) *
                (|fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2)) := by ring
        have hupper_summ : Summable (fun e : Fin 4 × LatticeSite =>
            (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) *
            (|fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2))) := by
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun e => ?_)
            ((hrowX x).1.mul_right fam.C_M)
          have hye : |fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2) ≤ fam.C_M :=
            ((hcolX e).1.le_tsum y (fun _ _ => by positivity)).trans (hcolX e).2
          exact mul_le_mul_of_nonneg_left hye (by positivity)
        have hprod_abs_summ : Summable (fun e : Fin 4 × LatticeSite =>
            |fam.X_ker (h + 1) e x * fam.X_ker (h + 1) e y|) := by
          refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => ?_) hupper_summ
          have h1 : 1 ≤ Real.exp (fam.m_op * latDist x y) :=
            Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg x y))
          calc |fam.X_ker (h + 1) e x * fam.X_ker (h + 1) e y|
              ≤ |fam.X_ker (h + 1) e x * fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist x y) :=
                le_mul_of_one_le_right (abs_nonneg _) h1
            _ ≤ _ := hterm_le e
        calc |∑' e, fam.X_ker (h + 1) e x * fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist x y)
            ≤ (∑' e, |fam.X_ker (h + 1) e x * fam.X_ker (h + 1) e y|) * Real.exp (fam.m_op * latDist x y) :=
              mul_le_mul_of_nonneg_right (abs_tsum_le_of_abs_summable hprod_abs_summ) (Real.exp_pos _).le
          _ = ∑' e, |fam.X_ker (h + 1) e x * fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist x y) :=
              (tsum_mul_right).symm
          _ ≤ ∑' e, (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) *
                (|fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2)) :=
              (hprod_abs_summ.mul_right _).tsum_le_tsum hterm_le hupper_summ
      have hsumm_e : ∀ y ∈ S, Summable (fun e : Fin 4 × LatticeSite =>
          (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) *
          (|fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2))) := by
        intro y _
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun e => ?_)
          ((hrowX x).1.mul_right fam.C_M)
        have hye : |fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2) ≤ fam.C_M :=
          ((hcolX e).1.le_tsum y (fun _ _ => by positivity)).trans (hcolX e).2
        exact mul_le_mul_of_nonneg_left hye (by positivity)
      calc ∑ y ∈ S, |fam.K (h + 1) x y| * Real.exp (fam.m_op * latDist x y)
          ≤ ∑ y ∈ S, ∑' e : Fin 4 × LatticeSite,
              (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) *
              (|fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2)) :=
            Finset.sum_le_sum hpt
        _ = ∑' e : Fin 4 × LatticeSite, ∑ y ∈ S,
              (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) *
              (|fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2)) :=
            (Summable.tsum_finsetSum hsumm_e).symm
        _ = ∑' e : Fin 4 × LatticeSite,
              (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) *
              (∑ y ∈ S, |fam.X_ker (h + 1) e y| * Real.exp (fam.m_op * latDist y e.2)) := by
            congr 1; ext e; rw [← Finset.mul_sum]
        _ ≤ ∑' e : Fin 4 × LatticeSite,
              (|fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) * fam.C_M := by
            refine Summable.tsum_le_tsum ?_ ?_ ((hrowX x).1.mul_right fam.C_M)
            · intro e
              have hS := ((hcolX e).1.sum_le_tsum S (fun _ _ => by positivity)).trans (hcolX e).2
              exact mul_le_mul_of_nonneg_left hS (by positivity)
            · exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun e =>
                mul_le_mul_of_nonneg_left
                  (((hcolX e).1.sum_le_tsum S (fun _ _ => by positivity)).trans (hcolX e).2)
                  (by positivity)) ((hrowX x).1.mul_right fam.C_M)
        _ = (∑' e : Fin 4 × LatticeSite,
              |fam.X_ker (h + 1) e x| * Real.exp (fam.m_op * latDist x e.2)) * fam.C_M := tsum_mul_right
        _ ≤ fam.C_M * fam.C_M := mul_le_mul_of_nonneg_right (hrowX x).2 fam.hC_M
        _ = fam.C_M ^ 2 := by ring
    exact ⟨summable_of_sum_le (fun _ => by positivity) hfinK,
      (Real.tsum_le_of_sum_le (fun _ => by positivity) hfinK).trans (le_max_right _ _)⟩

private lemma fam_K_abs_summable {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.K h x y|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) (fam_K_exp_tsum fam h x).1
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg x y)))

private lemma fam_K_abs_tsum_le {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) (x : LatticeSite) :
    ∑' y : LatticeSite, |fam.K h x y| ≤ famKExpConst fam := by
  refine ((fam_K_abs_summable fam h x).tsum_le_tsum (fun y => ?_)
    (fam_K_exp_tsum fam h x).1).trans (fam_K_exp_tsum fam h x).2
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg x y)))

private lemma fam_P_exp_tsum {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) ∧
    ∑' y : LatticeSite, |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y) ≤ fam.C0 :=
  ⟨summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x),
   Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x)⟩

private lemma fam_P_abs_summable {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.P h x y|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) (fam_P_exp_tsum fam h x).1
  have hd : 0 ≤ siteDistToCoarse L x y := by unfold siteDistToCoarse; positivity
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le hd))

private lemma fam_P_abs_le_C0 {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) (x y : LatticeSite) :
    |fam.P h x y| ≤ fam.C0 := by
  have h1 := ((fam.P_row_bounds h).1 x {y})
  simp only [Finset.sum_singleton] at h1
  have hd : 0 ≤ siteDistToCoarse L x y := by unfold siteDistToCoarse; positivity
  have hexp : 1 ≤ Real.exp (fam.m_op * siteDistToCoarse L x y) :=
    Real.one_le_exp (mul_nonneg fam.hm_op.le hd)
  exact (le_mul_of_one_le_right (abs_nonneg _) hexp).trans h1

private lemma fam_C_abs_summable {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.C_ker h x y|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => fam.C_decay h x y)
    ((lattice_exp_dist_summable fam.hm_C x).mul_left fam.C_cov)

private lemma fam_C_abs_le {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h : ℕ) (x y : LatticeSite) :
    |fam.C_ker h x y| ≤ fam.C_cov := by
  calc |fam.C_ker h x y| ≤ fam.C_cov * Real.exp (-fam.m_C * latDist x y) := fam.C_decay h x y
    _ ≤ fam.C_cov * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [fam.hm_C, latDist_nonneg x y])) fam.hC_cov
    _ = fam.C_cov := mul_one _

/-- Exact zero row sums `∑' y, fam.K h x y = 0` for EVERY `h, x` (`L ≥ 6`, `smoothL5Profile1D`). -/
public theorem fam_K_row_sum_zero {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    ∑' y : LatticeSite, fam.K h x y = 0 := by
  cases h with
  | zero =>
    have hzero_out : ∀ y, y ∉ lapStencil x → fam.K 0 x y = 0 := fun y hy => by
      rw [fam.K_zero]; exact discreteLaplacian2D_eq_zero_of_not_mem x y hy
    rw [tsum_eq_sum hzero_out]
    have hmul1 : (∑ y ∈ lapStencil x, fam.K 0 x y) =
        ∑ y ∈ lapStencil x, discreteLaplacian2D x y * (1 : ℝ) :=
      Finset.sum_congr rfl fun y _ => by rw [fam.K_zero, mul_one]
    rw [hmul1, sum_lapStencil_mul]; ring
  | succ h =>
    have hrew : (fun y : LatticeSite => fam.K (h + 1) x y) =
        fun y => (if x = y then (1 : ℝ) else 0) -
          ∑ z ∈ fineBlockFinset L x, blockAvgKernel smoothL5Profile1D L x z * fam.P h z y := by
      ext y; rw [← fam.I_sub_QP_eq_Knext h x y, tsum_blockAvgKernel_mul]
    rw [hrew]
    have hsumm1 : Summable (fun y : LatticeSite => if x = y then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {x}) fun y hy => by
        have hne : x ≠ y := fun heq => hy (by subst heq; simp)
        simp [hne]
    have hsumm2 : ∀ z ∈ fineBlockFinset L x,
        Summable (fun y : LatticeSite => blockAvgKernel smoothL5Profile1D L x z * fam.P h z y) :=
      fun z _ => (Summable.of_abs (fam_P_abs_summable fam h z)).mul_left _
    have hite1 : (∑' y : LatticeSite, if x = y then (1 : ℝ) else 0) = 1 := by
      rw [tsum_eq_single x (fun y hy => by simp [hy.symm])]; simp
    rw [hsumm1.tsum_sub (summable_sum hsumm2), hite1, Summable.tsum_finsetSum hsumm2]
    have hinner : ∑ z ∈ fineBlockFinset L x,
        ∑' y : LatticeSite, blockAvgKernel smoothL5Profile1D L x z * fam.P h z y = 1 := by
      simp_rw [tsum_mul_left, fam.P_constant_one h, mul_one]
      exact blockAvgKernel_sum_fine_eq_one hL x
    linarith

/-- Helper: finite-row + exponentially-decaying kernel associativity for `(C_h * (K_h + Q^* Q)) * f`. -/
private lemma fam_C_left_cancel {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (f : LatticeSite → ℝ) (B_f : ℝ) (hf : ∀ z, |f z| ≤ B_f)
    (x : LatticeSite) :
    ∑' u : LatticeSite, fam.C_ker h x u *
      ((∑' z : LatticeSite, fam.K h u z * f z) +
       (∑' z : LatticeSite,
         (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w u *
           blockAvgKernel smoothL5Profile1D L w z) * f z)) = f x := by
  have hB_nn : 0 ≤ B_f := le_trans (abs_nonneg _) (hf x)
  have hLpos : 0 < L := by omega
  -- Define `A u z := K h u z + (Q^* Q) u z`
  let QQ : LatticeSite → LatticeSite → ℝ := fun u z =>
    ∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w u * blockAvgKernel smoothL5Profile1D L w z
  have hQQ_eq : ∀ u z, QQ u z =
      blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u *
        blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z := fun u z =>
    tsum_blockAvgKernel_coarse_mul smoothL5Profile1D hLpos u _
  have hQQ_sum_le : ∀ u, Summable (fun z => |QQ u z|) ∧ ∑' z, |QQ u z| ≤ 1 := by
    intro u
    have hzero : ∀ z, z ∉ fineBlockFinset L (coarseOfFine L u) → |QQ u z| = 0 := fun z hz => by
      rw [hQQ_eq, blockAvgKernel_eq_zero_of_not_mem _ L _ z hz, mul_zero, abs_zero]
    refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
    rw [tsum_eq_sum hzero]
    have hnn : ∀ z, 0 ≤ blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z := fun z => by
      unfold blockAvgKernel; split_ifs with hc
      · rw [blockAvgWeight_smoothL5Profile1D_eq hL
            (⟨Int.toNat (z.1 - (L : ℤ) * (coarseOfFine L u).1), by omega⟩,
             ⟨Int.toNat (z.2 - (L : ℤ) * (coarseOfFine L u).2), by omega⟩)]
        exact smoothL5BumpWeight_nonneg L hL _
      · exact le_rfl
    have hu_le1 : blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u ≤ 1 := by
      by_cases hu : u ∈ fineBlockFinset L (coarseOfFine L u)
      · calc blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u
            ≤ ∑ z ∈ fineBlockFinset L (coarseOfFine L u),
                blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z :=
              Finset.single_le_sum (fun z _ => hnn z) hu
          _ = 1 := blockAvgKernel_sum_fine_eq_one hL _
      · rw [blockAvgKernel_eq_zero_of_not_mem _ L _ u hu]; norm_num
    calc ∑ z ∈ fineBlockFinset L (coarseOfFine L u), |QQ u z|
        = ∑ z ∈ fineBlockFinset L (coarseOfFine L u),
            blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u *
              blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z := by
          refine Finset.sum_congr rfl fun z _ => by rw [hQQ_eq, abs_of_nonneg (mul_nonneg (hnn u) (hnn z))]
      _ = blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u *
            ∑ z ∈ fineBlockFinset L (coarseOfFine L u),
              blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z := (Finset.mul_sum _ _ _).symm
      _ = blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u := by rw [blockAvgKernel_sum_fine_eq_one hL, mul_one]
      _ ≤ 1 := hu_le1
  -- Double-sum Fubini for `C * K * f` and `C * (Q^* Q) * f`
  have hS1_abs : Summable (fun p : LatticeSite × LatticeSite =>
      |fam.C_ker h x p.1 * (fam.K h p.1 p.2 * f p.2)|) := by
    have hrow : ∀ u : LatticeSite,
        Summable (fun z : LatticeSite => |fam.C_ker h x u * (fam.K h u z * f z)|) ∧
        ∑' z : LatticeSite, |fam.C_ker h x u * (fam.K h u z * f z)| ≤
          |fam.C_ker h x u| * (famKExpConst fam * B_f) := by
      intro u
      have hdom : ∀ z, |fam.C_ker h x u * (fam.K h u z * f z)| ≤
          (|fam.C_ker h x u| * B_f) * |fam.K h u z| := fun z => by
        rw [abs_mul, abs_mul]
        calc |fam.C_ker h x u| * (|fam.K h u z| * |f z|)
            ≤ |fam.C_ker h x u| * (|fam.K h u z| * B_f) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)) (abs_nonneg _)
          _ = (|fam.C_ker h x u| * B_f) * |fam.K h u z| := by ring
      have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdom
        ((fam_K_abs_summable fam h u).mul_left _)
      refine ⟨hs, ?_⟩
      calc ∑' z, |fam.C_ker h x u * (fam.K h u z * f z)|
          ≤ ∑' z, (|fam.C_ker h x u| * B_f) * |fam.K h u z| :=
            hs.tsum_le_tsum hdom ((fam_K_abs_summable fam h u).mul_left _)
        _ = (|fam.C_ker h x u| * B_f) * ∑' z, |fam.K h u z| := tsum_mul_left
        _ ≤ (|fam.C_ker h x u| * B_f) * famKExpConst fam :=
            mul_le_mul_of_nonneg_left (fam_K_abs_tsum_le fam h u) (by positivity)
        _ = |fam.C_ker h x u| * (famKExpConst fam * B_f) := by ring
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun u => (hrow u).1,
       Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
        (fun u => (hrow u).2) ((fam_C_abs_summable fam h x).mul_right _)⟩
  have hS2_abs : Summable (fun p : LatticeSite × LatticeSite =>
      |fam.C_ker h x p.1 * (QQ p.1 p.2 * f p.2)|) := by
    have hrow : ∀ u : LatticeSite,
        Summable (fun z : LatticeSite => |fam.C_ker h x u * (QQ u z * f z)|) ∧
        ∑' z : LatticeSite, |fam.C_ker h x u * (QQ u z * f z)| ≤ |fam.C_ker h x u| * B_f := by
      intro u
      have hdom : ∀ z, |fam.C_ker h x u * (QQ u z * f z)| ≤ (|fam.C_ker h x u| * B_f) * |QQ u z| := fun z => by
        rw [abs_mul, abs_mul]
        calc |fam.C_ker h x u| * (|QQ u z| * |f z|)
            ≤ |fam.C_ker h x u| * (|QQ u z| * B_f) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)) (abs_nonneg _)
          _ = (|fam.C_ker h x u| * B_f) * |QQ u z| := by ring
      have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdom
        ((hQQ_sum_le u).1.mul_left _)
      refine ⟨hs, ?_⟩
      calc ∑' z, |fam.C_ker h x u * (QQ u z * f z)|
          ≤ ∑' z, (|fam.C_ker h x u| * B_f) * |QQ u z| :=
            hs.tsum_le_tsum hdom ((hQQ_sum_le u).1.mul_left _)
        _ = (|fam.C_ker h x u| * B_f) * ∑' z, |QQ u z| := tsum_mul_left
        _ ≤ (|fam.C_ker h x u| * B_f) * 1 := mul_le_mul_of_nonneg_left (hQQ_sum_le u).2 (by positivity)
        _ = |fam.C_ker h x u| * B_f := mul_one _
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun u => (hrow u).1,
       Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
        (fun u => (hrow u).2) ((fam_C_abs_summable fam h x).mul_right _)⟩
  have hsplit : (fun u : LatticeSite => fam.C_ker h x u *
      ((∑' z, fam.K h u z * f z) + (∑' z, QQ u z * f z))) =
      fun u => (∑' z, fam.C_ker h x u * (fam.K h u z * f z)) +
               (∑' z, fam.C_ker h x u * (QQ u z * f z)) := by
    ext u; rw [mul_add, tsum_mul_left, tsum_mul_left]
  rw [show (∑' u, fam.C_ker h x u * ((∑' z, fam.K h u z * f z) +
      (∑' z, (∑' w, blockAvgKernel smoothL5Profile1D L w u *
        blockAvgKernel smoothL5Profile1D L w z) * f z))) =
      ∑' u, ((∑' z, fam.C_ker h x u * (fam.K h u z * f z)) +
             (∑' z, fam.C_ker h x u * (QQ u z * f z))) by rw [← hsplit]]
  rw [Summable.tsum_add (summable_tsum_fst_of_abs hS1_abs) (summable_tsum_fst_of_abs hS2_abs)]
  rw [tsum_comm_of_abs hS1_abs, tsum_comm_of_abs hS2_abs]
  have hsum_z1 : Summable (fun z => ∑' u, fam.C_ker h x u * (fam.K h u z * f z)) :=
    summable_tsum_fst_of_abs hS1_abs.prod_symm
  have hsum_z2 : Summable (fun z => ∑' u, fam.C_ker h x u * (QQ u z * f z)) :=
    summable_tsum_fst_of_abs hS2_abs.prod_symm
  rw [← Summable.tsum_add hsum_z1 hsum_z2]
  have hinner : ∀ z : LatticeSite,
      (∑' u, fam.C_ker h x u * (fam.K h u z * f z)) +
      (∑' u, fam.C_ker h x u * (QQ u z * f z)) = (if z = x then (1 : ℝ) else 0) * f z := by
    intro z
    have h1 : ∑' u, fam.C_ker h x u * (fam.K h u z * f z) =
        (∑' u, fam.K h z u * fam.C_ker h u x) * f z := by
      rw [← tsum_mul_right]; congr 1; ext u; rw [fam.K_symm h z u, fam.C_symm h u x]; ring
    have h2 : ∑' u, fam.C_ker h x u * (QQ u z * f z) =
        (∑' u, QQ z u * fam.C_ker h u x) * f z := by
      rw [← tsum_mul_right]; congr 1; ext u
      have hQQ_symm : QQ z u = QQ u z := by
        dsimp only [QQ]; congr 1; ext w; ring
      rw [hQQ_symm, fam.C_symm h u x]; ring
    rw [h1, h2, ← add_mul, fam.KC_plus_QstarQC_eq_I h z x]
  simp_rw [hinner]
  rw [tsum_eq_single x (fun z hz => by simp [hz])]
  simp

/-- Exact identity `P_h = C_h * Q^*` derived directly from `ScalarBlockOperatorFamily`! -/
public theorem fam_P_eq_C_Qstar {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x y : LatticeSite) :
    fam.P h x y = ∑' z : LatticeSite, fam.C_ker h x z * blockAvgKernel smoothL5Profile1D L y z := by
  have hLpos : 0 < L := by omega
  have hKPQ : ∀ u : LatticeSite,
      (∑' z : LatticeSite, fam.K h u z * fam.P h z y) +
      (∑' z : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w u *
          blockAvgKernel smoothL5Profile1D L w z) * fam.P h z y) =
      blockAvgKernel smoothL5Profile1D L y u := by
    intro u
    rw [fam.KP_eq_Qstar_Knext h u y]
    have h1 : ∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w u * fam.K (h + 1) w y =
        blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u * fam.K (h + 1) (coarseOfFine L u) y :=
      tsum_blockAvgKernel_coarse_mul smoothL5Profile1D hLpos u _
    have h2 : ∑' z : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w u *
          blockAvgKernel smoothL5Profile1D L w z) * fam.P h z y =
        blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u *
          ∑' z : LatticeSite, blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z * fam.P h z y := by
      have heq : (fun z => (∑' w, blockAvgKernel smoothL5Profile1D L w u *
            blockAvgKernel smoothL5Profile1D L w z) * fam.P h z y) =
          fun z => blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) u *
            (blockAvgKernel smoothL5Profile1D L (coarseOfFine L u) z * fam.P h z y) := by
        ext z
        rw [tsum_blockAvgKernel_coarse_mul smoothL5Profile1D hLpos u _]; ring
      rw [heq, tsum_mul_left]
    rw [h1, h2, ← mul_add, ← fam.I_sub_QP_eq_Knext h (coarseOfFine L u) y]
    ring_nf
    by_cases hy : coarseOfFine L u = y
    · rw [hy]; simp
    · simp only [hy, ↓reduceIte, mul_zero]
      exact (blockAvgKernel_eq_zero_of_ne_coarse smoothL5Profile1D hLpos y u (Ne.symm hy)).symm
  have hcancel := fam_C_left_cancel hL fam h (fun z => fam.P h z y) fam.C0
    (fun z => fam_P_abs_le_C0 fam h z y) x
  simp_rw [hKPQ] at hcancel
  exact hcancel.symm

/-- Purely algebraic derivation of full translation invariance of `ScalarBlockOperatorFamily`:
for EVERY `h : ℕ` and `a x y : LatticeSite`:
1. `fam.K h (x + a) (y + a) = fam.K h x y` (`ℤ²`-translation invariance),
2. `fam.C_ker h (x + L a) (y + L a) = fam.C_ker h x y` (`L ℤ²`-translation invariance),
3. `fam.P h (x + L a) (y + a) = fam.P h x y` (`(L ℤ², ℤ²)`-equivariance)! -/
public theorem fam_trans_inv {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) :
    ∀ h : ℕ,
      (∀ a x y : LatticeSite, fam.K h (latAdd x a) (latAdd y a) = fam.K h x y) ∧
      (∀ a x y : LatticeSite,
        fam.C_ker h (latAdd x (latScale (L : ℤ) a)) (latAdd y (latScale (L : ℤ) a)) = fam.C_ker h x y) ∧
      (∀ a x y : LatticeSite,
        fam.P h (latAdd x (latScale (L : ℤ) a)) (latAdd y a) = fam.P h x y) := by
  have hstep : ∀ h : ℕ,
      (∀ a x y : LatticeSite, fam.K h (latAdd x a) (latAdd y a) = fam.K h x y) →
      (∀ a x y : LatticeSite,
        fam.C_ker h (latAdd x (latScale (L : ℤ) a)) (latAdd y (latScale (L : ℤ) a)) = fam.C_ker h x y) ∧
      (∀ a x y : LatticeSite,
        fam.P h (latAdd x (latScale (L : ℤ) a)) (latAdd y a) = fam.P h x y) ∧
      (∀ a x y : LatticeSite, fam.K (h + 1) (latAdd x a) (latAdd y a) = fam.K (h + 1) x y) := by
    intro h hK_inv
    have hC_inv : ∀ a x y : LatticeSite,
        fam.C_ker h (latAdd x (latScale (L : ℤ) a)) (latAdd y (latScale (L : ℤ) a)) = fam.C_ker h x y := by
      intro a x y
      let shiftLa : LatticeSite ≃ LatticeSite :=
        { toFun := fun z => latAdd z (latScale (L : ℤ) a)
          invFun := fun z => latAdd z (latScale (L : ℤ) (-a.1, -a.2))
          left_inv := fun ⟨z1, z2⟩ => by simp [latAdd, latScale]
          right_inv := fun ⟨z1, z2⟩ => by simp [latAdd, latScale] }
      let shifta : LatticeSite ≃ LatticeSite :=
        { toFun := fun w => latAdd w a
          invFun := fun w => latAdd w (-a.1, -a.2)
          left_inv := fun ⟨w1, w2⟩ => by simp [latAdd]
          right_inv := fun ⟨w1, w2⟩ => by simp [latAdd] }
      let f : LatticeSite → ℝ := fun z =>
        fam.C_ker h (latAdd z (latScale (L : ℤ) a)) (latAdd y (latScale (L : ℤ) a))
      have hAf : ∀ u : LatticeSite,
          (∑' z, fam.K h u z * f z) +
          (∑' z, (∑' w, blockAvgKernel smoothL5Profile1D L w u *
            blockAvgKernel smoothL5Profile1D L w z) * f z) = if u = y then 1 else 0 := by
        intro u
        have h1 : ∑' z, fam.K h u z * f z =
            ∑' z', fam.K h (latAdd u (latScale (L : ℤ) a)) z' *
              fam.C_ker h z' (latAdd y (latScale (L : ℤ) a)) := by
          rw [← shiftLa.tsum_eq (fun z' => fam.K h (latAdd u (latScale (L : ℤ) a)) z' *
            fam.C_ker h z' (latAdd y (latScale (L : ℤ) a)))]
          congr 1; ext z
          change fam.K h u z * f z =
            fam.K h (latAdd u (latScale (L : ℤ) a)) (latAdd z (latScale (L : ℤ) a)) * f z
          rw [hK_inv (latScale (L : ℤ) a) u z]
        have h2 : ∑' z, (∑' w, blockAvgKernel smoothL5Profile1D L w u *
              blockAvgKernel smoothL5Profile1D L w z) * f z =
            ∑' z', (∑' w', blockAvgKernel smoothL5Profile1D L w' (latAdd u (latScale (L : ℤ) a)) *
              blockAvgKernel smoothL5Profile1D L w' z') *
              fam.C_ker h z' (latAdd y (latScale (L : ℤ) a)) := by
          rw [← shiftLa.tsum_eq (fun z' => (∑' w', blockAvgKernel smoothL5Profile1D L w'
            (latAdd u (latScale (L : ℤ) a)) * blockAvgKernel smoothL5Profile1D L w' z') *
            fam.C_ker h z' (latAdd y (latScale (L : ℤ) a)))]
          congr 1; ext z
          change (∑' w, blockAvgKernel smoothL5Profile1D L w u *
              blockAvgKernel smoothL5Profile1D L w z) * f z =
            (∑' w', blockAvgKernel smoothL5Profile1D L w' (latAdd u (latScale (L : ℤ) a)) *
              blockAvgKernel smoothL5Profile1D L w' (latAdd z (latScale (L : ℤ) a))) * f z
          congr 1
          rw [← shifta.tsum_eq (fun w' => blockAvgKernel smoothL5Profile1D L w'
            (latAdd u (latScale (L : ℤ) a)) *
            blockAvgKernel smoothL5Profile1D L w' (latAdd z (latScale (L : ℤ) a)))]
          congr 1; ext w
          change blockAvgKernel smoothL5Profile1D L w u * blockAvgKernel smoothL5Profile1D L w z =
            blockAvgKernel smoothL5Profile1D L (latAdd w a) (latAdd u (latScale (L : ℤ) a)) *
            blockAvgKernel smoothL5Profile1D L (latAdd w a) (latAdd z (latScale (L : ℤ) a))
          rw [blockAvgKernel_shift, blockAvgKernel_shift]
        rw [h1, h2, fam.KC_plus_QstarQC_eq_I h (latAdd u (latScale (L : ℤ) a)) (latAdd y (latScale (L : ℤ) a))]
        have hiff : latAdd u (latScale (L : ℤ) a) = latAdd y (latScale (L : ℤ) a) ↔ u = y := by
          constructor
          · intro heq
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            dsimp only [latAdd] at h1 h2
            exact Prod.ext (by omega) (by omega)
          · rintro rfl; rfl
        simp [hiff]
      have hcancel := fam_C_left_cancel hL fam h f fam.C_cov (fun z => fam_C_abs_le fam h _ _) x
      simp_rw [hAf] at hcancel
      rw [tsum_eq_single y (fun u hu => by simp [hu])] at hcancel
      simpa [f] using hcancel.symm
    have hP_inv : ∀ a x y : LatticeSite,
        fam.P h (latAdd x (latScale (L : ℤ) a)) (latAdd y a) = fam.P h x y := by
      intro a x y
      rw [fam_P_eq_C_Qstar hL fam h, fam_P_eq_C_Qstar hL fam h]
      let shiftLa : LatticeSite ≃ LatticeSite :=
        { toFun := fun z => latAdd z (latScale (L : ℤ) a)
          invFun := fun z => latAdd z (latScale (L : ℤ) (-a.1, -a.2))
          left_inv := fun ⟨z1, z2⟩ => by simp [latAdd, latScale]
          right_inv := fun ⟨z1, z2⟩ => by simp [latAdd, latScale] }
      rw [← shiftLa.tsum_eq (fun z' => fam.C_ker h (latAdd x (latScale (L : ℤ) a)) z' *
        blockAvgKernel smoothL5Profile1D L (latAdd y a) z')]
      congr 1; ext z
      change fam.C_ker h (latAdd x (latScale (L : ℤ) a)) (latAdd z (latScale (L : ℤ) a)) *
          blockAvgKernel smoothL5Profile1D L (latAdd y a) (latAdd z (latScale (L : ℤ) a)) = _
      rw [hC_inv a x z, blockAvgKernel_shift]
    have hK_next : ∀ a x y : LatticeSite, fam.K (h + 1) (latAdd x a) (latAdd y a) = fam.K (h + 1) x y := by
      intro a x y
      rw [← fam.I_sub_QP_eq_Knext h, ← fam.I_sub_QP_eq_Knext h]
      have hiff : latAdd x a = latAdd y a ↔ x = y := by
        constructor
        · intro heq
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp only [latAdd] at h1 h2; exact Prod.ext (by omega) (by omega)
        · rintro rfl; rfl
      congr 1
      · simp [hiff]
      · let shiftLa : LatticeSite ≃ LatticeSite :=
          { toFun := fun z => latAdd z (latScale (L : ℤ) a)
            invFun := fun z => latAdd z (latScale (L : ℤ) (-a.1, -a.2))
            left_inv := fun ⟨z1, z2⟩ => by simp [latAdd, latScale]
            right_inv := fun ⟨z1, z2⟩ => by simp [latAdd, latScale] }
        rw [← shiftLa.tsum_eq (fun z' => blockAvgKernel smoothL5Profile1D L (latAdd x a) z' *
          fam.P h z' (latAdd y a))]
        congr 1; ext z
        change blockAvgKernel smoothL5Profile1D L (latAdd x a) (latAdd z (latScale (L : ℤ) a)) *
            fam.P h (latAdd z (latScale (L : ℤ) a)) (latAdd y a) = _
        rw [blockAvgKernel_shift, hP_inv]
    exact ⟨hC_inv, hP_inv, hK_next⟩
  have hK_all : ∀ h : ℕ, ∀ a x y : LatticeSite, fam.K h (latAdd x a) (latAdd y a) = fam.K h x y := by
    intro h
    induction h with
    | zero =>
      intro a x y
      rw [fam.K_zero, fam.K_zero]
      unfold discreteLaplacian2D latAdd
      have hiff : (x.1 + a.1, x.2 + a.2) = (y.1 + a.1, y.2 + a.2) ↔ x = y := by
        constructor
        · intro heq; exact Prod.ext (by have := congrArg Prod.fst heq; omega)
            (by have := congrArg Prod.snd heq; omega)
        · rintro rfl; rfl
      have hd1 : x.1 + a.1 - (y.1 + a.1) = x.1 - y.1 := by ring
      have hd2 : x.2 + a.2 - (y.2 + a.2) = x.2 - y.2 := by ring
      simp [hiff, hd1, hd2]
    | succ h ih => exact (hstep h ih).2.2
  intro h
  exact ⟨hK_all h, (hstep h (hK_all h)).1, (hstep h (hK_all h)).2.1⟩

/-! ### 4. Exact Finite-Torus Periodization & Matrix Identities -/

/-- Canonical lift of a torus site `x : TorusSite n` to `{0, ..., n - 1}² ⊂ ℤ²`. -/
def liftSite {n : ℕ} (x : TorusSite n) : LatticeSite :=
  ((x.1.val : ℤ), (x.2.val : ℤ))

/-- Bijection `TorusSite n × LatticeSite ≃ LatticeSite` sending `(z, k) ↦ liftSite z + n • k`. -/
def torusLatticeEquiv (n : ℕ) [NeZero n] : TorusSite n × LatticeSite ≃ LatticeSite where
  toFun := fun p => latAdd (liftSite p.1) (latScale (n : ℤ) p.2)
  invFun := fun x => (((x.1 : ZMod n), (x.2 : ZMod n)), (x.1 / (n : ℤ), x.2 / (n : ℤ)))
  left_inv := by
    rintro ⟨⟨z1, z2⟩, ⟨k1, k2⟩⟩
    have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
    have hz1_lt : (z1.val : ℤ) < (n : ℤ) := by exact_mod_cast z1.val_lt
    have hz2_lt : (z2.val : ℤ) < (n : ℤ) := by exact_mod_cast z2.val_lt
    have hmod1 : (((z1.val : ℤ) + (n : ℤ) * k1 : ℤ) : ZMod n) = z1 := by
      push_cast; simp
    have hmod2 : (((z2.val : ℤ) + (n : ℤ) * k2 : ℤ) : ZMod n) = z2 := by
      push_cast; simp
    have hdiv1 : ((z1.val : ℤ) + (n : ℤ) * k1) / (n : ℤ) = k1 := by
      rw [Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by omega) hz1_lt, zero_add]
    have hdiv2 : ((z2.val : ℤ) + (n : ℤ) * k2) / (n : ℤ) = k2 := by
      rw [Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by omega) hz2_lt, zero_add]
    exact Prod.ext (Prod.ext hmod1 hmod2) (Prod.ext hdiv1 hdiv2)
  right_inv := by
    rintro ⟨x1, x2⟩
    have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
    have hval1 : (((x1 : ZMod n).val : ℤ)) = x1 % (n : ℤ) := ZMod.val_intCast x1
    have hval2 : (((x2 : ZMod n).val : ℤ)) = x2 % (n : ℤ) := ZMod.val_intCast x2
    have he1 : ((x1 : ZMod n).val : ℤ) + (n : ℤ) * (x1 / (n : ℤ)) = x1 := by
      rw [hval1, Int.emod_add_mul_ediv]
    have he2 : ((x2 : ZMod n).val : ℤ) + (n : ℤ) * (x2 / (n : ℤ)) = x2 := by
      rw [hval2, Int.emod_add_mul_ediv]
    exact Prod.ext he1 he2

/-- Periodized free precision kernel `K_h^{(n)}` on `TorusSite n`. -/
noncomputable def torusK {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h n : ℕ) [NeZero n]
    (x y : TorusSite n) : ℝ :=
  ∑' k : LatticeSite, fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))

/-- Periodized conditional covariance kernel `C_h^{(m L)}` on `TorusSite (m * L)`. -/
noncomputable def torusC {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h m : ℕ) [NeZero m] [NeZero L]
    (x y : TorusSite (m * L)) : ℝ :=
  ∑' k : LatticeSite, fam.C_ker h (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k))

/-- Periodized conditional mean kernel `P_h^{(m)}` from `TorusSite m` to `TorusSite (m * L)`. -/
noncomputable def torusP {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h m : ℕ) [NeZero m] [NeZero L]
    (x : TorusSite (m * L)) (y : TorusSite m) : ℝ :=
  ∑' k : LatticeSite, fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))

/-- Periodized block-averaging kernel `Q^{(m)}` from `TorusSite (m * L)` to `TorusSite m`. -/
noncomputable def torusQ (prof : SmoothL5Profile1D) (L m : ℕ) [NeZero m] [NeZero L]
    (y : TorusSite m) (x : TorusSite (m * L)) : ℝ :=
  ∑' k : LatticeSite, blockAvgKernel prof L (liftSite y) (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k))

/-- Discrete Dirichlet energy `∑_x ((u(x + e_1) - u(x))^2 + (u(x + e_2) - u(x))^2)` on `TorusSite n`. -/
def torusDirichletEnergy (n : ℕ) [NeZero n] (u : TorusSite n → ℝ) : ℝ :=
  ∑ x : TorusSite n, ((u (x + stepX n) - u x) ^ 2 + (u (x + stepY n) - u x) ^ 2)

/-- Helper: splitting a `Summable` sum over `LatticeSite` into `∑ z : TorusSite n, ∑' k : LatticeSite`. -/
private lemma tsum_lattice_eq_torus_sum {n : ℕ} [NeZero n] (f : LatticeSite → ℝ)
    (hf : Summable f) :
    ∑' x : LatticeSite, f x =
      ∑ z : TorusSite n, ∑' k : LatticeSite, f (latAdd (liftSite z) (latScale (n : ℤ) k)) := by
  have hcomp : Summable (fun p : TorusSite n × LatticeSite => f (torusLatticeEquiv n p)) :=
    (torusLatticeEquiv n).summable_iff.mpr hf
  rw [← (torusLatticeEquiv n).tsum_eq, Summable.tsum_prod' hcomp (fun z => hcomp.prod_factor z),
    tsum_fintype]
  rfl

private lemma torusK_summable {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h n : ℕ) [NeZero n] (x y : TorusSite n) :
    Summable (fun k : LatticeSite => |fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))|) :=
  ((torusLatticeEquiv n).summable_iff.mpr (fam_K_abs_summable fam h (liftSite x))).prod_factor y

private lemma torusC_summable {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h m : ℕ) [NeZero m] [NeZero L]
    (x y : TorusSite (m * L)) :
    Summable (fun k : LatticeSite =>
      |fam.C_ker h (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k))|) :=
  ((torusLatticeEquiv (m * L)).summable_iff.mpr (fam_C_abs_summable fam h (liftSite x))).prod_factor y

private lemma torusP_summable {prof : SmoothL5Profile1D} {L : ℕ}
    (fam : ScalarBlockOperatorFamily prof L) (h m : ℕ) [NeZero m] [NeZero L]
    (x : TorusSite (m * L)) (y : TorusSite m) :
    Summable (fun k : LatticeSite => |fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))|) :=
  ((torusLatticeEquiv m).summable_iff.mpr (fam_P_abs_summable fam h (liftSite x))).prod_factor y

/-- Exact action of `torusQ smoothL5Profile1D L m` matches `smoothL5BumpWeight L` on sub-blocks! -/
public theorem torusQ_apply_eq {L : ℕ} (hL : 6 ≤ L) [NeZero L] (m : ℕ) [NeZero m]
    (Y : TorusSite m) (u : TorusSite (m * L) → ℝ) :
    (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
        u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
           ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) := by
  -- Notice `liftSite Y` has coordinates in `[0, m)` so `fineBlockFinset L (liftSite Y) ⊆ [0, m L)^2`!
  -- Hence only `k = (0, 0)` contributes to `torusQ`!
  have hQ_single : ∀ x : TorusSite (m * L),
      torusQ smoothL5Profile1D L m Y x =
        blockAvgKernel smoothL5Profile1D L (liftSite Y) (liftSite x) := by
    intro x
    unfold torusQ
    rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
    · simp [latAdd, latScale]
    · intro k hk
      apply blockAvgKernel_eq_zero_of_not_mem
      intro hmem
      simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, latAdd, liftSite, latScale] at hmem
      have hx1 : (x.1.val : ℤ) < ((m * L : ℕ) : ℤ) := by exact_mod_cast x.1.val_lt
      have hx2 : (x.2.val : ℤ) < ((m * L : ℕ) : ℤ) := by exact_mod_cast x.2.val_lt
      have hY1 : (Y.1.val : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast Y.1.val_lt
      have hY2 : (Y.2.val : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast Y.2.val_lt
      have hmL : ((m * L : ℕ) : ℤ) = (L : ℤ) * (m : ℤ) := by push_cast; ring
      have hk1 : k.1 = 0 := by nlinarith [hmem.1.1, hmem.1.2, hx1, hY1, hmL]
      have hk2 : k.2 = 0 := by nlinarith [hmem.2.1, hmem.2.2, hx2, hY2, hmL]
      exact hk (Prod.ext hk1 hk2)
  simp_rw [hQ_single]
  -- Biject the support `{x | liftSite x ∈ fineBlockFinset L (liftSite Y)}` with `Fin L × Fin L`!
  have hsub : ∀ p : Fin L × Fin L,
      liftSite ((((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                 ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) : TorusSite (m * L)) =
      ((L : ℤ) * (Y.1.val : ℤ) + (p.1.val : ℤ), (L : ℤ) * (Y.2.val : ℤ) + (p.2.val : ℤ)) := by
    intro p
    have h1 : Y.1.val * L + p.1.val < m * L := by
      have hY : Y.1.val + 1 ≤ m := Y.1.val_lt
      have hp : p.1.val < L := p.1.isLt
      nlinarith
    have h2 : Y.2.val * L + p.2.val < m * L := by
      have hY : Y.2.val + 1 ≤ m := Y.2.val_lt
      have hp : p.2.val < L := p.2.isLt
      nlinarith
    unfold liftSite
    dsimp only
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2]
    ext <;> push_cast <;> ring
  let emb : Fin L × Fin L → TorusSite (m * L) := fun p =>
    (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
     ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))
  have hemb_inj : Function.Injective emb := by
    intro p q heq
    have hl := congrArg liftSite heq
    rw [hsub p, hsub q] at hl
    have h1 := congrArg Prod.fst hl
    have h2 := congrArg Prod.snd hl
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun p _ q _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [hsub p]
    unfold blockAvgKernel liftSite
    have hc : (L : ℤ) * (Y.1.val : ℤ) ≤ (L : ℤ) * (Y.1.val : ℤ) + (p.1.val : ℤ) ∧
        (L : ℤ) * (Y.1.val : ℤ) + (p.1.val : ℤ) < (L : ℤ) * (Y.1.val : ℤ) + (L : ℤ) ∧
        (L : ℤ) * (Y.2.val : ℤ) ≤ (L : ℤ) * (Y.2.val : ℤ) + (p.2.val : ℤ) ∧
        (L : ℤ) * (Y.2.val : ℤ) + (p.2.val : ℤ) < (L : ℤ) * (Y.2.val : ℤ) + (L : ℤ) := by
      have hp1 : p.1.val < L := p.1.isLt
      have hp2 : p.2.val < L := p.2.isLt
      omega
    simp only [hc]
    have hd1 : Int.toNat ((L : ℤ) * (Y.1.val : ℤ) + (p.1.val : ℤ) - (L : ℤ) * (Y.1.val : ℤ)) = p.1.val := by
      omega
    have hd2 : Int.toNat ((L : ℤ) * (Y.2.val : ℤ) + (p.2.val : ℤ) - (L : ℤ) * (Y.2.val : ℤ)) = p.2.val := by
      omega
    rw [hd1, hd2]
    exact blockAvgWeight_smoothL5Profile1D_eq hL p
  · intro x _ hx_not
    have hnot_mem : liftSite x ∉ fineBlockFinset L (liftSite Y) := by
      intro hmem
      apply hx_not
      simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, liftSite] at hmem
      refine Finset.mem_image.mpr ⟨(⟨Int.toNat ((x.1.val : ℤ) - (L : ℤ) * (Y.1.val : ℤ)), by omega⟩,
        ⟨Int.toNat ((x.2.val : ℤ) - (L : ℤ) * (Y.2.val : ℤ)), by omega⟩), Finset.mem_univ _, ?_⟩
      dsimp only [emb]
      have h1 : Y.1.val * L + Int.toNat ((x.1.val : ℤ) - (L : ℤ) * (Y.1.val : ℤ)) = x.1.val := by
        have hcomm : (L : ℤ) * (Y.1.val : ℤ) = ((Y.1.val * L : ℕ) : ℤ) := by push_cast; ring
        omega
      have h2 : Y.2.val * L + Int.toNat ((x.2.val : ℤ) - (L : ℤ) * (Y.2.val : ℤ)) = x.2.val := by
        have hcomm : (L : ℤ) * (Y.2.val : ℤ) = ((Y.2.val * L : ℕ) : ℤ) := by push_cast; ring
        omega
      rw [h1, h2]
      exact Prod.ext (ZMod.natCast_zmod_val x.1) (ZMod.natCast_zmod_val x.2)
    rw [blockAvgKernel_eq_zero_of_not_mem _ L _ _ hnot_mem, zero_mul]

/-- Symmetry of `torusK`. -/
public theorem torusK_symm {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (x y : TorusSite n) :
    torusK fam h n x y = torusK fam h n y x := by
  unfold torusK
  let negE : LatticeSite ≃ LatticeSite :=
    { toFun := fun k => (-k.1, -k.2)
      invFun := fun k => (-k.1, -k.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  rw [← negE.tsum_eq (fun k => fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)))]
  congr 1; ext k
  change fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) (-k.1, -k.2))) = _
  rw [fam.K_symm h]
  have htr := (fam_trans_inv hL fam h).1 (latScale (n : ℤ) k)
    (latAdd (liftSite y) (latScale (n : ℤ) (-k.1, -k.2))) (liftSite x)
  rw [← htr]
  congr 1
  simp [latAdd, latScale]

/-- Symmetry of `torusC`. -/
public theorem torusC_symm {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (x y : TorusSite (m * L)) :
    torusC fam h m x y = torusC fam h m y x := by
  unfold torusC
  let negE : LatticeSite ≃ LatticeSite :=
    { toFun := fun k => (-k.1, -k.2)
      invFun := fun k => (-k.1, -k.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  rw [← negE.tsum_eq (fun k => fam.C_ker h (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)))]
  congr 1; ext k
  change fam.C_ker h (liftSite x) (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) = _
  rw [fam.C_symm h]
  have htr := (fam_trans_inv hL fam h).2.1 (latScale (m : ℤ) k)
    (latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) (liftSite x)
  rw [← htr]
  have hsc : latScale (L : ℤ) (latScale (m : ℤ) k) = latScale ((m * L : ℕ) : ℤ) k := by
    ext <;> simp [latScale] <;> ring
  rw [hsc]
  congr 1
  simp [latAdd, latScale]

/-- Exact zero row sums of `torusK`. -/
public theorem torusK_row_sum_zero {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (x : TorusSite n) :
    ∑ y : TorusSite n, torusK fam h n x y = 0 := by
  unfold torusK
  rw [← tsum_lattice_eq_torus_sum (fun z => fam.K h (liftSite x) z)
    (Summable.of_abs (fam_K_abs_summable fam h (liftSite x)))]
  exact fam_K_row_sum_zero hL fam h (liftSite x)

/-- Exact row sum 1 of `torusP`. -/
public theorem torusP_row_sum_one {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (x : TorusSite (m * L)) :
    ∑ y : TorusSite m, torusP fam h m x y = 1 := by
  unfold torusP
  rw [← tsum_lattice_eq_torus_sum (fun z => fam.P h (liftSite x) z)
    (Summable.of_abs (fam_P_abs_summable fam h (liftSite x)))]
  exact fam.P_constant_one h (liftSite x)

/-- Exact `h = 0` periodized quadratic form equals `torusDirichletEnergy n u`! -/
public theorem torusK_zero_quad {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (n : ℕ) [NeZero n]
    (u : TorusSite n → ℝ) :
    (∑ x : TorusSite n, ∑ y : TorusSite n, u x * torusK fam 0 n x y * u y) =
      torusDirichletEnergy n u := by
  -- Evaluate `∑ y, torusK fam 0 n x y * u y` as `4 u x - u(x+e1) - u(x-e1) - u(x+e2) - u(x-e2)`!
  have hrow : ∀ x : TorusSite n,
      (∑ y : TorusSite n, torusK fam 0 n x y * u y) =
        4 * u x - u (x + stepX n) - u (x - stepX n) - u (x + stepY n) - u (x - stepY n) := by
    intro x
    let uExt : LatticeSite → ℝ := fun z => u ((z.1 : ZMod n), (z.2 : ZMod n))
    have hu_per : ∀ (y : TorusSite n) (k : LatticeSite),
        uExt (latAdd (liftSite y) (latScale (n : ℤ) k)) = u y := by
      intro y k
      dsimp only [uExt, latAdd, liftSite, latScale]
      congr 1; ext <;> simp
    have hsum_eq : (∑ y : TorusSite n, torusK fam 0 n x y * u y) =
        ∑' z : LatticeSite, fam.K 0 (liftSite x) z * uExt z := by
      have hsumm : Summable (fun z : LatticeSite => fam.K 0 (liftSite x) z * uExt z) := by
        let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : TorusSite n => |u y|)
        refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
          ((fam_K_abs_summable fam 0 (liftSite x)).mul_right B))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun y : TorusSite n => |u y|) (Finset.mem_univ _)) (abs_nonneg _)
      rw [tsum_lattice_eq_torus_sum (n := n) _ hsumm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp_rw [hu_per y, tsum_mul_right]; rfl
    rw [hsum_eq]
    let p := liftSite x
    have hzero_out : ∀ z, z ∉ lapStencil p → fam.K 0 p z * uExt z = 0 := fun z hz => by
      rw [fam.K_zero, discreteLaplacian2D_eq_zero_of_not_mem p z hz, zero_mul]
    rw [tsum_eq_sum hzero_out]
    have heq_lap : (∑ z ∈ lapStencil p, fam.K 0 p z * uExt z) =
        ∑ z ∈ lapStencil p, discreteLaplacian2D p z * uExt z :=
      Finset.sum_congr rfl fun z _ => by rw [fam.K_zero]
    rw [heq_lap, sum_lapStencil_mul]
    have hv0 : uExt p = u x := by dsimp only [uExt, p, liftSite]; congr 1; ext <;> simp
    have hv1 : uExt (p.1 + 1, p.2) = u (x + stepX n) := by
      dsimp only [uExt, p, liftSite, stepX]; congr 1; ext <;> simp
    have hv2 : uExt (p.1 - 1, p.2) = u (x - stepX n) := by
      dsimp only [uExt, p, liftSite, stepX]; congr 1; ext <;> simp
    have hv3 : uExt (p.1, p.2 + 1) = u (x + stepY n) := by
      dsimp only [uExt, p, liftSite, stepY]; congr 1; ext <;> simp
    have hv4 : uExt (p.1, p.2 - 1) = u (x - stepY n) := by
      dsimp only [uExt, p, liftSite, stepY]; congr 1; ext <;> simp
    rw [hv0, hv1, hv2, hv3, hv4]
  have hmul : (∑ x : TorusSite n, ∑ y : TorusSite n, u x * torusK fam 0 n x y * u y) =
      ∑ x : TorusSite n, u x * (∑ y : TorusSite n, torusK fam 0 n x y * u y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hmul]
  simp_rw [hrow]
  -- Discrete integration by parts on `TorusSite n`
  have hshift : ∀ (s : TorusSite n) (g : TorusSite n → ℝ),
      ∑ x : TorusSite n, g (x + s) = ∑ x : TorusSite n, g x := fun s g =>
    Equiv.sum_comp (Equiv.addRight s) g
  have hedge : ∀ s : TorusSite n,
      ∑ x : TorusSite n, (u (x + s) - u x) ^ 2 =
        ∑ x : TorusSite n, u x * (2 * u x - u (x + s) - u (x - s)) := by
    intro s
    have hl : ∑ x : TorusSite n, (u (x + s) - u x) ^ 2 =
        (∑ x, u (x + s) ^ 2) - 2 * (∑ x, u (x + s) * u x) + ∑ x, u x ^ 2 := by
      have hpt : ∀ x : TorusSite n, (u (x + s) - u x) ^ 2 =
          u (x + s) ^ 2 - 2 * (u (x + s) * u x) + u x ^ 2 := fun x => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hr : ∑ x : TorusSite n, u x * (2 * u x - u (x + s) - u (x - s)) =
        2 * (∑ x, u x ^ 2) - (∑ x, u x * u (x + s)) - ∑ x, u x * u (x - s) := by
      have hp : ∀ x, u x * (2 * u x - u (x + s) - u (x - s)) =
          2 * u x ^ 2 - u x * u (x + s) - u x * u (x - s) := fun x => by ring
      simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 := hshift s (fun x => u x ^ 2)
    have h2 : ∑ x, u x * u (x - s) = ∑ x, u (x + s) * u x := by
      have := hshift s (fun x => u x * u (x - s))
      have hsimp : (∑ x : TorusSite n, u (x + s) * u (x + s - s)) = ∑ x, u (x + s) * u x :=
        Finset.sum_congr rfl fun x _ => by
          have : x + s - s = x := by abel
          rw [this]
      linarith
    have h3 : ∑ x, u x * u (x + s) = ∑ x, u (x + s) * u x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hl, hr, h1, h2, h3]; ring
  unfold torusDirichletEnergy
  rw [Finset.sum_add_distrib, hedge (stepX n), hedge (stepY n), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Exact finite-torus composition of two periodized kernels with `(a, b)`-periodicity. -/
private lemma periodized_comp_eq {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (A : LatticeSite → LatticeSite → ℝ) (B : LatticeSite → LatticeSite → ℝ)
    (hB_per : ∀ (k : LatticeSite) (z y : LatticeSite),
      B (latAdd z (latScale (n₁ : ℤ) k)) (latAdd y (latScale (n₂ : ℤ) k)) = B z y)
    (x : LatticeSite) (y : LatticeSite)
    (hAB_abs : Summable (fun p : LatticeSite × LatticeSite => |A x p.1 * B p.1 (latAdd y (latScale (n₂ : ℤ) p.2))|)) :
    (∑ z : TorusSite n₁,
      (∑' k₁ : LatticeSite, A x (latAdd (liftSite z) (latScale (n₁ : ℤ) k₁))) *
      (∑' k₂ : LatticeSite, B (liftSite z) (latAdd y (latScale (n₂ : ℤ) k₂)))) =
    ∑' k : LatticeSite, ∑' w : LatticeSite, A x w * B w (latAdd y (latScale (n₂ : ℤ) k)) := by
  rw [← tsum_comm_of_abs hAB_abs]
  -- Split `∑' w : LatticeSite` via `torusLatticeEquiv n₁`!
  rw [tsum_lattice_eq_torus_sum (n := n₁) _ (summable_tsum_fst_of_abs hAB_abs)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hinner : ∀ k₁ : LatticeSite,
      (∑' k : LatticeSite, A x (latAdd (liftSite z) (latScale (n₁ : ℤ) k₁)) *
        B (latAdd (liftSite z) (latScale (n₁ : ℤ) k₁)) (latAdd y (latScale (n₂ : ℤ) k))) =
      A x (latAdd (liftSite z) (latScale (n₁ : ℤ) k₁)) *
        (∑' k₂ : LatticeSite, B (liftSite z) (latAdd y (latScale (n₂ : ℤ) k₂))) := by
    intro k₁
    rw [tsum_mul_left]
    congr 1
    let shiftk : LatticeSite ≃ LatticeSite :=
      { toFun := fun k₂ => latAdd k₂ k₁
        invFun := fun k => (k.1 - k₁.1, k.2 - k₁.2)
        left_inv := fun ⟨a, b⟩ => by simp [latAdd]
        right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
    rw [← shiftk.tsum_eq (fun k => B (latAdd (liftSite z) (latScale (n₁ : ℤ) k₁)) (latAdd y (latScale (n₂ : ℤ) k)))]
    congr 1; ext k₂
    change B (latAdd (liftSite z) (latScale (n₁ : ℤ) k₁)) (latAdd y (latScale (n₂ : ℤ) (latAdd k₂ k₁))) = _
    have heq : latAdd y (latScale (n₂ : ℤ) (latAdd k₂ k₁)) =
        latAdd (latAdd y (latScale (n₂ : ℤ) k₂)) (latScale (n₂ : ℤ) k₁) := by
      ext <;> simp [latAdd, latScale] <;> ring
    rw [heq, hB_per k₁ (liftSite z) (latAdd y (latScale (n₂ : ℤ) k₂))]
  simp_rw [hinner]
  rw [tsum_mul_right]

/-- Exact finite-torus `I - Q P_h = K_{h+1}` identity! -/
public theorem torus_I_sub_QP_eq_Knext {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (w y : TorusSite m) :
    (if w = y then (1 : ℝ) else 0) -
      ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m w x * torusP fam h m x y =
    torusK fam (h + 1) m w y := by
  have hQ_supp : ∀ x : LatticeSite, x ∉ fineBlockFinset L (liftSite w) →
      blockAvgKernel smoothL5Profile1D L (liftSite w) x = 0 :=
    blockAvgKernel_eq_zero_of_not_mem _ L (liftSite w)
  have hAB_abs : Summable (fun p : LatticeSite × LatticeSite =>
      |blockAvgKernel smoothL5Profile1D L (liftSite w) p.1 *
        fam.P h p.1 (latAdd (liftSite y) (latScale (m : ℤ) p.2))|) := by
    have hrow : ∀ z : LatticeSite,
        Summable (fun k : LatticeSite =>
          |blockAvgKernel smoothL5Profile1D L (liftSite w) z *
            fam.P h z (latAdd (liftSite y) (latScale (m : ℤ) k))|) := fun z => by
      simp_rw [abs_mul]
      exact (((torusLatticeEquiv m).summable_iff.mpr (fam_P_abs_summable fam h z)).prod_factor y).mul_left _
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨hrow, summable_of_ne_finset_zero (s := fineBlockFinset L (liftSite w)) fun z hz => by
        simp [hQ_supp z hz]⟩
  have hP_per : ∀ (k z z' : LatticeSite),
      fam.P h (latAdd z (latScale ((m * L : ℕ) : ℤ) k)) (latAdd z' (latScale (m : ℤ) k)) = fam.P h z z' := by
    intro k z z'
    have hsc : latScale ((m * L : ℕ) : ℤ) k = latScale (L : ℤ) (latScale (m : ℤ) k) := by
      ext <;> simp [latScale] <;> ring
    rw [hsc]
    exact (fam_trans_inv hL fam h).2.2 (latScale (m : ℤ) k) z z'
  have hcomp := periodized_comp_eq (n₁ := m * L) (n₂ := m)
    (blockAvgKernel smoothL5Profile1D L) (fam.P h) hP_per (liftSite w) (liftSite y) hAB_abs
  change (if w = y then (1 : ℝ) else 0) -
      (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m w x * torusP fam h m x y) = _
  rw [show (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m w x * torusP fam h m x y) =
      ∑' k : LatticeSite, ∑' z : LatticeSite,
        blockAvgKernel smoothL5Profile1D L (liftSite w) z *
          fam.P h z (latAdd (liftSite y) (latScale (m : ℤ) k)) from hcomp]
  unfold torusK
  have hite_tsum : (if w = y then (1 : ℝ) else 0) =
      ∑' k : LatticeSite, if liftSite w = latAdd (liftSite y) (latScale (m : ℤ) k) then (1 : ℝ) else 0 := by
    by_cases hwy : w = y
    · subst hwy
      simp only [↓reduceIte]
      rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
      · simp [latAdd, latScale]
      · intro k hk
        have hne : liftSite w ≠ latAdd (liftSite w) (latScale (m : ℤ) k) := by
          intro heq
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          dsimp only [latAdd, latScale] at h1 h2
          have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast NeZero.pos m
          have hk1 : k.1 = 0 := by nlinarith
          have hk2 : k.2 = 0 := by nlinarith
          exact hk (Prod.ext hk1 hk2)
        simp [hne]
    · simp only [hwy, ↓reduceIte]
      have h0 : ∀ k : LatticeSite,
          (if liftSite w = latAdd (liftSite y) (latScale (m : ℤ) k) then (1 : ℝ) else 0) = 0 := by
        intro k
        have hne : liftSite w ≠ latAdd (liftSite y) (latScale (m : ℤ) k) := by
          intro heq
          apply hwy
          have h1 := congrArg (fun a : ℤ => (a : ZMod m)) (congrArg Prod.fst heq)
          have h2 := congrArg (fun a : ℤ => (a : ZMod m)) (congrArg Prod.snd heq)
          dsimp only [liftSite, latAdd, latScale] at h1 h2
          push_cast at h1 h2
          simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at h1 h2
          exact Prod.ext h1 h2
        simp [hne]
      simp_rw [h0, tsum_zero]
  rw [hite_tsum]
  have hs1 : Summable (fun k : LatticeSite =>
      if liftSite w = latAdd (liftSite y) (latScale (m : ℤ) k) then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by
      have hne : liftSite w ≠ latAdd (liftSite y) (latScale (m : ℤ) k) := by
        intro heq
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        dsimp only [liftSite, latAdd, latScale] at h1 h2
        have hw1 : (w.1.val : ℤ) < (m : ℤ) := by exact_mod_cast w.1.val_lt
        have hw2 : (w.2.val : ℤ) < (m : ℤ) := by exact_mod_cast w.2.val_lt
        have hy1 : (y.1.val : ℤ) < (m : ℤ) := by exact_mod_cast y.1.val_lt
        have hy2 : (y.2.val : ℤ) < (m : ℤ) := by exact_mod_cast y.2.val_lt
        have hk1 : k.1 = 0 := by nlinarith
        have hk2 : k.2 = 0 := by nlinarith
        have hk0 : k = (0, 0) := Prod.ext hk1 hk2
        exact hk (by simp [hk0])
      simp [hne]
  have hs2 : Summable (fun k : LatticeSite => ∑' z : LatticeSite,
      blockAvgKernel smoothL5Profile1D L (liftSite w) z *
        fam.P h z (latAdd (liftSite y) (latScale (m : ℤ) k))) :=
    summable_tsum_fst_of_abs hAB_abs.prod_symm
  rw [← hs1.tsum_sub hs2]
  congr 1; ext k
  exact fam.I_sub_QP_eq_Knext h (liftSite w) (latAdd (liftSite y) (latScale (m : ℤ) k))

/-- Exact finite-torus `K_h P_h = Q^* K_{h+1}` identity! -/
public theorem torus_KP_eq_Qstar_Knext {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (x : TorusSite (m * L)) (y : TorusSite m) :
    (∑ z : TorusSite (m * L), torusK fam h (m * L) x z * torusP fam h m z y) =
      ∑ w : TorusSite m, torusQ smoothL5Profile1D L m w x * torusK fam (h + 1) m w y := by
  have hP_per : ∀ (k z z' : LatticeSite),
      fam.P h (latAdd z (latScale ((m * L : ℕ) : ℤ) k)) (latAdd z' (latScale (m : ℤ) k)) = fam.P h z z' := by
    intro k z z'
    have hsc : latScale ((m * L : ℕ) : ℤ) k = latScale (L : ℤ) (latScale (m : ℤ) k) := by
      ext <;> simp [latScale] <;> ring
    rw [hsc]
    exact (fam_trans_inv hL fam h).2.2 (latScale (m : ℤ) k) z z'
  have hAB1_abs : Summable (fun p : LatticeSite × LatticeSite =>
      |fam.K h (liftSite x) p.1 * fam.P h p.1 (latAdd (liftSite y) (latScale (m : ℤ) p.2))|) := by
    have hrow : ∀ z : LatticeSite,
        Summable (fun k : LatticeSite =>
          |fam.K h (liftSite x) z * fam.P h z (latAdd (liftSite y) (latScale (m : ℤ) k))|) ∧
        ∑' k : LatticeSite,
          |fam.K h (liftSite x) z * fam.P h z (latAdd (liftSite y) (latScale (m : ℤ) k))| ≤
          |fam.K h (liftSite x) z| * fam.C0 := by
      intro z
      have hs : Summable (fun k : LatticeSite => |fam.P h z (latAdd (liftSite y) (latScale (m : ℤ) k))|) :=
        ((torusLatticeEquiv m).summable_iff.mpr (fam_P_abs_summable fam h z)).prod_factor y
      have hts : ∑' k : LatticeSite, |fam.P h z (latAdd (liftSite y) (latScale (m : ℤ) k))| ≤ fam.C0 := by
        have h1 : ∑' k, |fam.P h z (latAdd (liftSite y) (latScale (m : ℤ) k))| ≤
            ∑ y' : TorusSite m, ∑' k : LatticeSite, |fam.P h z (latAdd (liftSite y') (latScale (m : ℤ) k))| :=
          Finset.single_le_sum (f := fun y' : TorusSite m =>
            ∑' k : LatticeSite, |fam.P h z (latAdd (liftSite y') (latScale (m : ℤ) k))|)
            (fun _ _ => tsum_nonneg fun _ => abs_nonneg _) (Finset.mem_univ y)
        rw [← tsum_lattice_eq_torus_sum (n := m) (fun u => |fam.P h z u|) (fam_P_abs_summable fam h z)] at h1
        have h2 : ∑' u, |fam.P h z u| ≤ fam.C0 :=
          ((fam_P_abs_summable fam h z).tsum_le_tsum (fun u =>
            le_mul_of_one_le_right (abs_nonneg _)
              (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity))))
            (fam_P_exp_tsum fam h z).1).trans (fam_P_exp_tsum fam h z).2
        exact h1.trans h2
      refine ⟨by simpa only [abs_mul] using hs.mul_left |fam.K h (liftSite x) z|, ?_⟩
      simp_rw [abs_mul, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hts (abs_nonneg _)
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun z => (hrow z).1,
       Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
        (fun z => (hrow z).2) ((fam_K_abs_summable fam h (liftSite x)).mul_right fam.C0)⟩
  have hLHS := periodized_comp_eq (n₁ := m * L) (n₂ := m)
    (fam.K h) (fam.P h) hP_per (liftSite x) (liftSite y) hAB1_abs
  have hLpos : 0 < L := by omega
  have hAB2_abs : Summable (fun p : LatticeSite × LatticeSite =>
      |blockAvgKernel smoothL5Profile1D L p.1 (liftSite x) *
        fam.K (h + 1) p.1 (latAdd (liftSite y) (latScale (m : ℤ) p.2))|) := by
    have hrow : ∀ w : LatticeSite,
        Summable (fun k : LatticeSite =>
          |blockAvgKernel smoothL5Profile1D L w (liftSite x) *
            fam.K (h + 1) w (latAdd (liftSite y) (latScale (m : ℤ) k))|) := fun w => by
      simp_rw [abs_mul]
      exact (((torusLatticeEquiv m).summable_iff.mpr (fam_K_abs_summable fam (h + 1) w)).prod_factor y).mul_left _
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨hrow, summable_of_ne_finset_zero (s := {coarseOfFine L (liftSite x)}) fun w hw => by
        have hne : w ≠ coarseOfFine L (liftSite x) := by simpa using hw
        simp [blockAvgKernel_eq_zero_of_ne_coarse _ hLpos w _ hne]⟩
  have hK_per : ∀ (k w z' : LatticeSite),
      fam.K (h + 1) (latAdd w (latScale (m : ℤ) k)) (latAdd z' (latScale (m : ℤ) k)) = fam.K (h + 1) w z' :=
    fun k w z' => (fam_trans_inv hL fam (h + 1)).1 (latScale (m : ℤ) k) w z'
  have hRHS := periodized_comp_eq (n₁ := m) (n₂ := m)
    (fun x' w => blockAvgKernel smoothL5Profile1D L w x') (fam.K (h + 1)) hK_per
    (liftSite x) (liftSite y) hAB2_abs
  -- Relate `torusQ ... w x` to `∑' k₁, blockAvgKernel ... (liftSite w + m k₁) (liftSite x)`
  have hQ_flip : ∀ w : TorusSite m,
      torusQ smoothL5Profile1D L m w x =
        ∑' k₁ : LatticeSite, blockAvgKernel smoothL5Profile1D L
          (latAdd (liftSite w) (latScale (m : ℤ) k₁)) (liftSite x) := by
    intro w
    unfold torusQ
    let negE : LatticeSite ≃ LatticeSite :=
      { toFun := fun k => (-k.1, -k.2)
        invFun := fun k => (-k.1, -k.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
    rw [← negE.tsum_eq (fun k => blockAvgKernel smoothL5Profile1D L (liftSite w)
      (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k)))]
    congr 1; ext k
    change blockAvgKernel smoothL5Profile1D L (liftSite w)
        (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) = _
    have h := blockAvgKernel_shift smoothL5Profile1D L
      (liftSite w) (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) (latScale (m : ℤ) k)
    rw [← h]
    congr 1
    ext <;> simp [latAdd, latScale] <;> ring
  simp_rw [hQ_flip]
  change (∑ z : TorusSite (m * L),
      (∑' k₁, fam.K h (liftSite x) (latAdd (liftSite z) (latScale ((m * L : ℕ) : ℤ) k₁))) *
      (∑' k₂, fam.P h (liftSite z) (latAdd (liftSite y) (latScale (m : ℤ) k₂)))) =
    ∑ w : TorusSite m,
      (∑' k₁, blockAvgKernel smoothL5Profile1D L (latAdd (liftSite w) (latScale (m : ℤ) k₁)) (liftSite x)) *
      (∑' k₂, fam.K (h + 1) (liftSite w) (latAdd (liftSite y) (latScale (m : ℤ) k₂)))
  rw [hLHS, hRHS]
  congr 1; ext k
  exact fam.KP_eq_Qstar_Knext h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))

/-- Exact finite-torus `P_h = C_h Q^*` identity! -/
public theorem torus_P_eq_C_Qstar {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (x : TorusSite (m * L)) (y : TorusSite m) :
    torusP fam h m x y =
      ∑ z : TorusSite (m * L), torusC fam h m x z * torusQ smoothL5Profile1D L m y z := by
  have hQ_per : ∀ (k z z' : LatticeSite),
      blockAvgKernel smoothL5Profile1D L (latAdd z' (latScale (m : ℤ) k))
        (latAdd z (latScale ((m * L : ℕ) : ℤ) k)) =
      blockAvgKernel smoothL5Profile1D L z' z := by
    intro k z z'
    have hsc : latScale ((m * L : ℕ) : ℤ) k = latScale (L : ℤ) (latScale (m : ℤ) k) := by
      ext <;> simp [latScale] <;> ring
    rw [hsc]; exact blockAvgKernel_shift _ L z' z (latScale (m : ℤ) k)
  have hQ_flip : ∀ z : TorusSite (m * L),
      torusQ smoothL5Profile1D L m y z =
        ∑' k₂ : LatticeSite, blockAvgKernel smoothL5Profile1D L
          (latAdd (liftSite y) (latScale (m : ℤ) k₂)) (liftSite z) := by
    intro z; unfold torusQ
    let negE : LatticeSite ≃ LatticeSite :=
      { toFun := fun k => (-k.1, -k.2)
        invFun := fun k => (-k.1, -k.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
    rw [← negE.tsum_eq (fun k => blockAvgKernel smoothL5Profile1D L (liftSite y)
      (latAdd (liftSite z) (latScale ((m * L : ℕ) : ℤ) k)))]
    congr 1; ext k
    change blockAvgKernel smoothL5Profile1D L (liftSite y)
        (latAdd (liftSite z) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) = _
    have h1 := blockAvgKernel_shift smoothL5Profile1D L
      (liftSite y) (latAdd (liftSite z) (latScale ((m * L : ℕ) : ℤ) (-k.1, -k.2))) (latScale (m : ℤ) k)
    rw [← h1]; congr 1; ext <;> simp [latAdd, latScale] <;> ring
  have hLpos : 0 < L := by omega
  have hAB_abs : Summable (fun p : LatticeSite × LatticeSite =>
      |fam.C_ker h (liftSite x) p.1 *
        blockAvgKernel smoothL5Profile1D L (latAdd (liftSite y) (latScale (m : ℤ) p.2)) p.1|) := by
    have hrow : ∀ z : LatticeSite,
        Summable (fun k : LatticeSite =>
          |fam.C_ker h (liftSite x) z *
            blockAvgKernel smoothL5Profile1D L (latAdd (liftSite y) (latScale (m : ℤ) k)) z|) ∧
        ∑' k : LatticeSite,
          |fam.C_ker h (liftSite x) z *
            blockAvgKernel smoothL5Profile1D L (latAdd (liftSite y) (latScale (m : ℤ) k)) z| ≤
          |fam.C_ker h (liftSite x) z| := by
      intro z
      let k0 : LatticeSite := ((coarseOfFine L z).1 / (m : ℤ), (coarseOfFine L z).2 / (m : ℤ))
      -- At most one `k` gives `latAdd (liftSite y) (latScale m k) = coarseOfFine L z`!
      have hzero : ∀ k : LatticeSite,
          latAdd (liftSite y) (latScale (m : ℤ) k) ≠ coarseOfFine L z →
          |fam.C_ker h (liftSite x) z *
            blockAvgKernel smoothL5Profile1D L (latAdd (liftSite y) (latScale (m : ℤ) k)) z| = 0 := by
        intro k hk
        rw [blockAvgKernel_eq_zero_of_ne_coarse _ hLpos _ z hk, mul_zero, abs_zero]
      have hQ_le1 : ∀ w : LatticeSite, |blockAvgKernel smoothL5Profile1D L w z| ≤ 1 := by
        intro w
        unfold blockAvgKernel; split_ifs with hc
        · rw [blockAvgWeight_smoothL5Profile1D_eq hL
              (⟨Int.toNat (z.1 - (L : ℤ) * w.1), by omega⟩,
               ⟨Int.toNat (z.2 - (L : ℤ) * w.2), by omega⟩)]
          rw [abs_of_nonneg (smoothL5BumpWeight_nonneg L hL _)]
          calc smoothL5BumpWeight L _
              ≤ ∑ p : Fin L × Fin L, smoothL5BumpWeight L p :=
                Finset.single_le_sum (fun p _ => smoothL5BumpWeight_nonneg L hL p) (Finset.mem_univ _)
            _ = 1 := smoothL5BumpWeight_sum L hL
        · simp
      by_cases hex : ∃ k : LatticeSite, latAdd (liftSite y) (latScale (m : ℤ) k) = coarseOfFine L z
      · rcases hex with ⟨k1, hk1⟩
        have hne : ∀ k ≠ k1, latAdd (liftSite y) (latScale (m : ℤ) k) ≠ coarseOfFine L z := by
          intro k hkk heq
          apply hkk
          have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast NeZero.pos m
          have h1 : (liftSite y).1 + (m : ℤ) * k.1 = (liftSite y).1 + (m : ℤ) * k1.1 := by
            have := congrArg Prod.fst (heq.trans hk1.symm); exact this
          have h2 : (liftSite y).2 + (m : ℤ) * k.2 = (liftSite y).2 + (m : ℤ) * k1.2 := by
            have := congrArg Prod.snd (heq.trans hk1.symm); exact this
          exact Prod.ext (by nlinarith) (by nlinarith)
        refine ⟨summable_of_ne_finset_zero (s := {k1}) fun k hk =>
          hzero k (hne k (by simpa using hk)), ?_⟩
        rw [tsum_eq_single k1 (fun k hk => hzero k (hne k hk)), abs_mul]
        calc |fam.C_ker h (liftSite x) z| *
              |blockAvgKernel smoothL5Profile1D L (latAdd (liftSite y) (latScale (m : ℤ) k1)) z|
            ≤ |fam.C_ker h (liftSite x) z| * 1 := mul_le_mul_of_nonneg_left (hQ_le1 _) (abs_nonneg _)
          _ = |fam.C_ker h (liftSite x) z| := mul_one _
      · push Not at hex
        have hall0 : ∀ k, |fam.C_ker h (liftSite x) z *
            blockAvgKernel smoothL5Profile1D L (latAdd (liftSite y) (latScale (m : ℤ) k)) z| = 0 :=
          fun k => hzero k (hex k)
        simp_rw [hall0]
        exact ⟨summable_zero, by simp⟩
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun z => (hrow z).1,
       Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
        (fun z => (hrow z).2) (fam_C_abs_summable fam h (liftSite x))⟩
  simp_rw [hQ_flip]
  have hcomp := periodized_comp_eq (n₁ := m * L) (n₂ := m)
    (fam.C_ker h) (fun z y' => blockAvgKernel smoothL5Profile1D L y' z)
    hQ_per (liftSite x) (liftSite y) hAB_abs
  change torusP fam h m x y = ∑ z : TorusSite (m * L),
    (∑' k₁, fam.C_ker h (liftSite x) (latAdd (liftSite z) (latScale ((m * L : ℕ) : ℤ) k₁))) *
    (∑' k₂, blockAvgKernel smoothL5Profile1D L (latAdd (liftSite y) (latScale (m : ℤ) k₂)) (liftSite z))
  rw [hcomp]
  unfold torusP
  congr 1; ext k
  exact fam_P_eq_C_Qstar hL fam h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))

/-! ### 5. Exact 1-Step & Multi-Layer Gaussian Schur-Complement Decomposition -/

/-- **Exact 1-Step Torus Quadratic Completion (Schur Complement):**
for EVERY `h, m`, `u : TorusSite (m * L) → ℝ`, `v : TorusSite m → ℝ`, with `r := u - P_h v`:
`⟨u, K_h u⟩ + ‖v - Q u‖² = ⟨v, K_{h+1} v⟩ + ⟨r, K_h r⟩ + ‖Q r‖²`! -/
public theorem torus_one_step_schur_quad {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (u : TorusSite (m * L) → ℝ) (v : TorusSite m → ℝ) :
    let Qu : TorusSite m → ℝ := fun Y => ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x
    let Pv : TorusSite (m * L) → ℝ := fun x => ∑ Y : TorusSite m, torusP fam h m x Y * v Y
    let r : TorusSite (m * L) → ℝ := fun x => u x - Pv x
    let Qr : TorusSite m → ℝ := fun Y => ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * r x
    (∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L), u x * torusK fam h (m * L) x y * u y) +
      (∑ Y : TorusSite m, (v Y - Qu Y) ^ 2) =
    (∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam (h + 1) m Y Z * v Z) +
      (∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L), r x * torusK fam h (m * L) x y * r y) +
      (∑ Y : TorusSite m, (Qr Y) ^ 2) := by
  intro Qu Pv r Qr
  -- Key linear identity: `v - Q(P_h v) = K_{h+1} v`, so `v - Q u = K_{h+1} v - Q r`!
  let Kv : TorusSite m → ℝ := fun Y => ∑ Z : TorusSite m, torusK fam (h + 1) m Y Z * v Z
  have hQPv : ∀ Y : TorusSite m, v Y - (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * Pv x) = Kv Y := by
    intro Y
    have hswap : (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * Pv x) =
        ∑ Z : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * torusP fam h m x Z) * v Z := by
      dsimp only [Pv]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hswap]
    have hv_sum : v Y = ∑ Z : TorusSite m, (if Y = Z then (1 : ℝ) else 0) * v Z := by
      rw [Finset.sum_eq_single Y]
      · simp
      · intro Z _ hZY; simp [hZY.symm]
      · intro h; exact absurd (Finset.mem_univ Y) h
    conv_lhs => arg 1; rw [hv_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [← sub_mul, torus_I_sub_QP_eq_Knext hL fam h m Y Z]
  have hres : ∀ Y : TorusSite m, v Y - Qu Y = Kv Y - Qr Y := by
    intro Y
    have hQu : Qu Y = (∑ x, torusQ smoothL5Profile1D L m Y x * Pv x) + Qr Y := by
      dsimp only [Qu, Qr, r]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith [hQPv Y, hQu]
  -- Key cross-term cancellation: `⟨r, K_h (P_h v)⟩ = ⟨Q r, K_{h+1} v⟩`!
  have hKP : ∀ x : TorusSite (m * L),
      (∑ y : TorusSite (m * L), torusK fam h (m * L) x y * Pv y) =
        ∑ Y : TorusSite m, torusQ smoothL5Profile1D L m Y x * Kv Y := by
    intro x
    have hL1 : (∑ y : TorusSite (m * L), torusK fam h (m * L) x y * Pv y) =
        ∑ Z : TorusSite m, (∑ y : TorusSite (m * L), torusK fam h (m * L) x y * torusP fam h m y Z) * v Z := by
      dsimp only [Pv]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
    have hR1 : (∑ Y : TorusSite m, torusQ smoothL5Profile1D L m Y x * Kv Y) =
        ∑ Z : TorusSite m, (∑ Y : TorusSite m, torusQ smoothL5Profile1D L m Y x * torusK fam (h + 1) m Y Z) * v Z := by
      dsimp only [Kv]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Y _ => by ring
    rw [hL1, hR1]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [torus_KP_eq_Qstar_Knext hL fam h m x Z]
  have hcross : ∀ w : TorusSite (m * L) → ℝ,
      (∑ x, ∑ y, w x * torusK fam h (m * L) x y * Pv y) =
        ∑ Y : TorusSite m, (∑ x, torusQ smoothL5Profile1D L m Y x * w x) * Kv Y := by
    intro w
    calc (∑ x, ∑ y, w x * torusK fam h (m * L) x y * Pv y)
        = ∑ x, w x * (∑ y, torusK fam h (m * L) x y * Pv y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x, w x * (∑ Y, torusQ smoothL5Profile1D L m Y x * Kv Y) := by
          refine Finset.sum_congr rfl fun x _ => by rw [hKP x]
      _ = ∑ Y, (∑ x, torusQ smoothL5Profile1D L m Y x * w x) * Kv Y := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
  -- Expand `⟨u, K_h u⟩ = ⟨Pv + r, K_h (Pv + r)⟩ = ⟨Pv, K_h Pv⟩ + 2 ⟨r, K_h Pv⟩ + ⟨r, K_h r⟩`
  have hu_exp : (∑ x, ∑ y, u x * torusK fam h (m * L) x y * u y) =
      (∑ x, ∑ y, Pv x * torusK fam h (m * L) x y * Pv y) +
      2 * (∑ x, ∑ y, r x * torusK fam h (m * L) x y * Pv y) +
      (∑ x, ∑ y, r x * torusK fam h (m * L) x y * r y) := by
    have hsym : (∑ x, ∑ y, Pv x * torusK fam h (m * L) x y * r y) =
        ∑ x, ∑ y, r x * torusK fam h (m * L) x y * Pv y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [torusK_symm hL fam h (m * L) y x]; ring
    have hpt : ∀ x y, u x * torusK fam h (m * L) x y * u y =
        Pv x * torusK fam h (m * L) x y * Pv y +
        Pv x * torusK fam h (m * L) x y * r y +
        r x * torusK fam h (m * L) x y * Pv y +
        r x * torusK fam h (m * L) x y * r y := fun x y => by
      have : u x = Pv x + r x := by dsimp only [r]; ring
      have : u y = Pv y + r y := by dsimp only [r]; ring
      linarith [show (Pv x + r x) * torusK fam h (m * L) x y * (Pv y + r y) =
        Pv x * torusK fam h (m * L) x y * Pv y +
        Pv x * torusK fam h (m * L) x y * r y +
        r x * torusK fam h (m * L) x y * Pv y +
        r x * torusK fam h (m * L) x y * r y by ring]
    simp_rw [hpt, Finset.sum_add_distrib]
    linarith [hsym]
  have hobs_exp : (∑ Y : TorusSite m, (v Y - Qu Y) ^ 2) =
      (∑ Y, Kv Y ^ 2) - 2 * (∑ Y, Qr Y * Kv Y) + ∑ Y, Qr Y ^ 2 := by
    have hpt : ∀ Y : TorusSite m, (v Y - Qu Y) ^ 2 =
        Kv Y ^ 2 - 2 * (Qr Y * Kv Y) + Qr Y ^ 2 := fun Y => by rw [hres Y]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hPv_term : (∑ x, ∑ y, Pv x * torusK fam h (m * L) x y * Pv y) + ∑ Y, Kv Y ^ 2 =
      ∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam (h + 1) m Y Z * v Z := by
    rw [hcross Pv]
    have hsum : (∑ Y, (∑ x, torusQ smoothL5Profile1D L m Y x * Pv x) * Kv Y) + ∑ Y, Kv Y ^ 2 =
        ∑ Y, v Y * Kv Y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hY := hQPv Y
      rw [← hY]; ring
    rw [hsum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    dsimp only [Kv]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => by ring
  have hcross_r := hcross r
  change (∑ x, ∑ y, r x * torusK fam h (m * L) x y * Pv y) = ∑ Y, Qr Y * Kv Y at hcross_r
  rw [hu_exp, hobs_exp, hcross_r]
  linarith [hPv_term]

/-- Generalized cast-free `s`-layer Schur-complement identity starting from arbitrary bottom
history `h0 : ℕ`: `⟨f (last s), K_{h0} f (last s)⟩ + ∑_{r < s} ‖f r - Q f (r+1)‖²` equals
`⟨f 0, K_{h0 + s} f 0⟩ + ∑_{r < s} ⟨res_r, (K_{h0 + s - 1 - r} + Q^* Q) res_r⟩`. -/
private theorem multiLayer_schur_decomp_aux
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p) :
    ∀ (s : ℕ) (h0 m : ℕ) [NeZero m]
      (f : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ),
      (∑ x : TorusSite (torusDim m L (Fin.last s).val),
        ∑ y : TorusSite (torusDim m L (Fin.last s).val),
          f (Fin.last s) x * torusK fam h0 (torusDim m L (Fin.last s).val) x y * f (Fin.last s) y) +
      (∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
        (obsScalarResid spec m f r Y) ^ 2) =
      (∑ Y : TorusSite m, ∑ Z : TorusSite m, f 0 Y * torusK fam (h0 + s) m Y Z * f 0 Z) +
      ∑ r : Fin s,
        let m_c := torusDim m L r.castSucc.val
        let h_r := h0 + (s - 1 - r.val)
        let res : TorusSite (m_c * L) → ℝ := fun x =>
          f r.succ x - ∑ Y : TorusSite m_c, torusP fam h_r m_c x Y * f r.castSucc Y
        (∑ x : TorusSite (m_c * L), ∑ y : TorusSite (m_c * L),
            res x * torusK fam h_r (m_c * L) x y * res y) +
        (∑ Y : TorusSite m_c,
            (∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * res x) ^ 2) := by
  intro s
  induction s with
  | zero =>
    intro h0 m _ f
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  | succ s ih =>
    intro h0 m _ f
    -- Peel off the bottom observation layer `r = Fin.last s` (`torusDim m L (s + 1) = torusDim m L s * L` definitionally!)
    let m_bot : ℕ := torusDim m L s
    let fTop : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ :=
      fun r => f r.castSucc
    have hsplit_obs :
        (∑ r : Fin (s + 1), ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          (obsScalarResid spec m f r Y) ^ 2) =
        (∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          (obsScalarResid spec m fTop r Y) ^ 2) +
        ∑ Y : TorusSite m_bot,
          (f (Fin.last s).castSucc Y -
            ∑ x : TorusSite (m_bot * L), torusQ smoothL5Profile1D L m_bot Y x * f (Fin.last (s + 1)) x) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Y _ => ?_
        rfl
      · refine Finset.sum_congr rfl fun Y _ => ?_
        unfold obsScalarResid
        rw [torusQ_apply_eq hL m_bot Y (f (Fin.last (s + 1)))]
        congr 2
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hbwt p]; rfl
    have hschur := torus_one_step_schur_quad hL fam h0 m_bot (f (Fin.last (s + 1))) (f (Fin.last s).castSucc)
    have hih := ih (h0 + 1) m fTop
    have hadd_eq : h0 + 1 + s = h0 + (s + 1) := by omega
    rw [hadd_eq] at hih
    have hsplit_rhs :
        (∑ r : Fin (s + 1),
          let m_c := torusDim m L r.castSucc.val
          let h_r := h0 + (s + 1 - 1 - r.val)
          let res : TorusSite (m_c * L) → ℝ := fun x =>
            f r.succ x - ∑ Y : TorusSite m_c, torusP fam h_r m_c x Y * f r.castSucc Y
          (∑ x : TorusSite (m_c * L), ∑ y : TorusSite (m_c * L),
              res x * torusK fam h_r (m_c * L) x y * res y) +
          (∑ Y : TorusSite m_c,
              (∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * res x) ^ 2)) =
        (∑ r : Fin s,
          let m_c := torusDim m L r.castSucc.val
          let h_r := (h0 + 1) + (s - 1 - r.val)
          let res : TorusSite (m_c * L) → ℝ := fun x =>
            fTop r.succ x - ∑ Y : TorusSite m_c, torusP fam h_r m_c x Y * fTop r.castSucc Y
          (∑ x : TorusSite (m_c * L), ∑ y : TorusSite (m_c * L),
              res x * torusK fam h_r (m_c * L) x y * res y) +
          (∑ Y : TorusSite m_c,
              (∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * res x) ^ 2)) +
        (let res : TorusSite (m_bot * L) → ℝ := fun x =>
            f (Fin.last (s + 1)) x - ∑ Y : TorusSite m_bot, torusP fam h0 m_bot x Y * f (Fin.last s).castSucc Y;
          (∑ x : TorusSite (m_bot * L), ∑ y : TorusSite (m_bot * L),
              res x * torusK fam h0 (m_bot * L) x y * res y) +
          (∑ Y : TorusSite m_bot,
              (∑ x : TorusSite (m_bot * L), torusQ smoothL5Profile1D L m_bot Y x * res x) ^ 2)) := by
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hr_eq : h0 + (s + 1 - 1 - r.castSucc.val) = (h0 + 1) + (s - 1 - r.val) := by
          have := r.isLt; simp only [Fin.val_castSucc]; omega
        simp only [hr_eq]; rfl
      · have hlast_eq : h0 + (s + 1 - 1 - (Fin.last s).val) = h0 := by simp
        simp only [hlast_eq]; rfl
    rw [hsplit_obs, hsplit_rhs]
    have hbot_eq :
        (∑ x : TorusSite (m_bot * L), ∑ y : TorusSite (m_bot * L),
            f (Fin.last (s + 1)) x * torusK fam h0 (m_bot * L) x y * f (Fin.last (s + 1)) y) +
        (∑ Y : TorusSite m_bot,
            (f (Fin.last s).castSucc Y -
              ∑ x : TorusSite (m_bot * L), torusQ smoothL5Profile1D L m_bot Y x * f (Fin.last (s + 1)) x) ^ 2) =
        (∑ Y : TorusSite m_bot, ∑ Z : TorusSite m_bot,
            fTop (Fin.last s) Y * torusK fam (h0 + 1) m_bot Y Z * fTop (Fin.last s) Z) +
        (let res : TorusSite (m_bot * L) → ℝ := fun x =>
            f (Fin.last (s + 1)) x - ∑ Y : TorusSite m_bot, torusP fam h0 m_bot x Y * f (Fin.last s).castSucc Y;
          (∑ x : TorusSite (m_bot * L), ∑ y : TorusSite (m_bot * L),
              res x * torusK fam h0 (m_bot * L) x y * res y) +
          (∑ Y : TorusSite m_bot,
              (∑ x : TorusSite (m_bot * L), torusQ smoothL5Profile1D L m_bot Y x * res x) ^ 2)) := by
      dsimp only [fTop]; linarith [hschur]
    have hih' :
        (∑ Y : TorusSite m_bot, ∑ Z : TorusSite m_bot,
            fTop (Fin.last s) Y * torusK fam (h0 + 1) m_bot Y Z * fTop (Fin.last s) Z) +
        (∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
            (obsScalarResid spec m fTop r Y) ^ 2) =
        (∑ Y : TorusSite m, ∑ Z : TorusSite m, f 0 Y * torusK fam (h0 + (s + 1)) m Y Z * f 0 Z) +
        ∑ r : Fin s,
          let m_c := torusDim m L r.castSucc.val
          let h_r := (h0 + 1) + (s - 1 - r.val)
          let res : TorusSite (m_c * L) → ℝ := fun x =>
            fTop r.succ x - ∑ Y : TorusSite m_c, torusP fam h_r m_c x Y * fTop r.castSucc Y
          (∑ x : TorusSite (m_c * L), ∑ y : TorusSite (m_c * L),
              res x * torusK fam h_r (m_c * L) x y * res y) +
          (∑ Y : TorusSite m_c,
              (∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * res x) ^ 2) := hih
    change (∑ x : TorusSite (m_bot * L), ∑ y : TorusSite (m_bot * L),
          f (Fin.last (s + 1)) x * torusK fam h0 (m_bot * L) x y * f (Fin.last (s + 1)) y) +
        ((∑ r : Fin s, ∑ Y : TorusSite (torusDim m L r.castSucc.val),
            (obsScalarResid spec m fTop r Y) ^ 2) +
         ∑ Y : TorusSite m_bot,
            (f (Fin.last s).castSucc Y -
              ∑ x : TorusSite (m_bot * L), torusQ smoothL5Profile1D L m_bot Y x * f (Fin.last (s + 1)) x) ^ 2) = _
    linarith [hbot_eq, hih']

/-- **Exact `s`-Layer Schur-Complement Decomposition of `multiLayerScalarQuadForm`:**
for ANY `smoothL5` specification (`spec.b_wt p = smoothL5BumpWeight L p`), `s : ℕ`, `m ≥ 1`, and
any multi-layer scalar stack `f`:
`multiLayerScalarQuadForm spec m s f` decomposes EXACTLY into the top coarse energy
`⟨f 0, torusK fam s m (f 0)⟩` plus the `s` decoupled conditional layer energies
`⟨r_j, (K_{s-1-j} + Q^* Q) r_j⟩` with `r_j = f (j+1) - torusP_{s-1-j} (f j)`! -/
public theorem multiLayerScalarQuadForm_schur_decomp
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (s : ℕ) (m : ℕ) [NeZero m]
    (f : ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) → ℝ) :
    multiLayerScalarQuadForm spec m s f =
      (∑ Y : TorusSite m, ∑ Z : TorusSite m, f 0 Y * torusK fam s m Y Z * f 0 Z) +
      ∑ r : Fin s,
        let m_c := torusDim m L r.castSucc.val
        let h_r := s - 1 - r.val
        let res : TorusSite (m_c * L) → ℝ := fun x =>
          f r.succ x - ∑ Y : TorusSite m_c, torusP fam h_r m_c x Y * f r.castSucc Y
        (∑ x : TorusSite (m_c * L), ∑ y : TorusSite (m_c * L),
            res x * torusK fam h_r (m_c * L) x y * res y) +
        (∑ Y : TorusSite m_c,
            (∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * res x) ^ 2) := by
  have h := multiLayer_schur_decomp_aux M hL fam spec hbwt s 0 m f
  rw [torusK_zero_quad fam (torusDim m L (Fin.last s).val) (f (Fin.last s))] at h
  simpa only [zero_add, multiLayerScalarQuadForm, torusDirichletEnergy] using h

/-! ### 6. Uniform-in-`h` Kinetic Coercivity & Upper Equivalence (`torusK` vs `torusDirichletEnergy`) -/

/-- Block-partition bijection `TorusSite m × (Fin L × Fin L) ≃ TorusSite (m * L)`. -/
private def torusBlockProdEquiv (m L : ℕ) [NeZero m] [NeZero L] :
    TorusSite m × (Fin L × Fin L) ≃ TorusSite (m * L) where
  toFun := fun q =>
    (((q.1.1.val * L + q.2.1.val : ℕ) : ZMod (m * L)),
     ((q.1.2.val * L + q.2.2.val : ℕ) : ZMod (m * L)))
  invFun := fun x =>
    ((((x.1.val / L : ℕ) : ZMod m), ((x.2.val / L : ℕ) : ZMod m)),
     (⟨x.1.val % L, Nat.mod_lt _ (NeZero.pos L)⟩, ⟨x.2.val % L, Nat.mod_lt _ (NeZero.pos L)⟩))
  left_inv := by
    rintro ⟨⟨Y1, Y2⟩, ⟨p1, p2⟩⟩
    have hLpos : 0 < L := NeZero.pos L
    have hlt1 : Y1.val * L + p1.val < m * L := by
      have := Y1.val_lt; have := p1.isLt; nlinarith
    have hlt2 : Y2.val * L + p2.val < m * L := by
      have := Y2.val_lt; have := p2.isLt; nlinarith
    have hv1 : ((Y1.val * L + p1.val : ℕ) : ZMod (m * L)).val = Y1.val * L + p1.val :=
      ZMod.val_natCast_of_lt hlt1
    have hv2 : ((Y2.val * L + p2.val : ℕ) : ZMod (m * L)).val = Y2.val * L + p2.val :=
      ZMod.val_natCast_of_lt hlt2
    have hdiv1 : (Y1.val * L + p1.val) / L = Y1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p1.isLt, add_zero]
    have hdiv2 : (Y2.val * L + p2.val) / L = Y2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt p2.isLt, add_zero]
    have hmod1 : (Y1.val * L + p1.val) % L = p1.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p1.isLt]
    have hmod2 : (Y2.val * L + p2.val) % L = p2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p2.isLt]
    exact Prod.ext
      (Prod.ext (by dsimp only; rw [hv1, hdiv1, ZMod.natCast_zmod_val])
        (by dsimp only; rw [hv2, hdiv2, ZMod.natCast_zmod_val]))
      (Prod.ext (Fin.ext (by dsimp only; rw [hv1, hmod1]))
        (Fin.ext (by dsimp only; rw [hv2, hmod2])))
  right_inv := by
    rintro ⟨x1, x2⟩
    have hLpos : 0 < L := NeZero.pos L
    have hd1 : x1.val / L < m := by
      have hlt : x1.val < L * m := lt_of_lt_of_eq x1.val_lt (mul_comm m L)
      exact Nat.div_lt_of_lt_mul hlt
    have hd2 : x2.val / L < m := by
      have hlt : x2.val < L * m := lt_of_lt_of_eq x2.val_lt (mul_comm m L)
      exact Nat.div_lt_of_lt_mul hlt
    have hv1 : ((x1.val / L : ℕ) : ZMod m).val = x1.val / L := ZMod.val_natCast_of_lt hd1
    have hv2 : ((x2.val / L : ℕ) : ZMod m).val = x2.val / L := ZMod.val_natCast_of_lt hd2
    dsimp only
    rw [hv1, hv2, mul_comm (x1.val / L) L, Nat.div_add_mod, mul_comm (x2.val / L) L, Nat.div_add_mod]
    exact Prod.ext (ZMod.natCast_zmod_val x1) (ZMod.natCast_zmod_val x2)

/-- Exact 1-step lower bound for `torusK fam 1 m`:
for EVERY `L ≥ 6`, `m ≥ 1`, and `v : TorusSite m → ℝ`:
`(1 / 675) * torusDirichletEnergy m v ≤ ∑ x, ∑ y, v x * torusK fam 1 m x y * v y`! -/
public theorem torusK_one_lower_bound {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m]
    (v : TorusSite m → ℝ) :
    (1 / 675 : ℝ) * torusDirichletEnergy m v ≤
      ∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam 1 m Y Z * v Z := by
  let u : TorusSite (m * L) → ℝ := fun x => ∑ Y : TorusSite m, torusP fam 0 m x Y * v Y
  let Qu : TorusSite m → ℝ := fun Y => ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x
  have hschur := torus_one_step_schur_quad hL fam 0 m u v
  have hr0 : ∀ x, u x - (∑ Y : TorusSite m, torusP fam 0 m x Y * v Y) = 0 := fun x => sub_self _
  simp only [hr0, zero_mul, mul_zero, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0),
    add_zero] at hschur
  rw [torusK_zero_quad fam (m * L) u] at hschur
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hcs_finL : ∀ g : ℕ → ℝ, (g L - g 0) ^ 2 ≤ (L : ℝ) * ∑ k : Fin L, (g (k.val + 1) - g k.val) ^ 2 := by
    intro g
    let a : Fin L → ℝ := fun k => g (k.val + 1) - g k.val
    have htel : g L - g 0 = ∑ k : Fin L, a k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) L, Finset.sum_range_sub]
    change (g L - g 0) ^ 2 ≤ (L : ℝ) * ∑ k : Fin L, (a k) ^ 2
    rw [htel]
    have hdiff_nn : 0 ≤ ∑ i : Fin L, ∑ j : Fin L, (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs_id : (∑ i : Fin L, ∑ j : Fin L, (a i - a j) ^ 2) =
        2 * (L : ℝ) * (∑ i : Fin L, (a i) ^ 2) - 2 * (∑ i : Fin L, a i) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hjensen_wt : ∀ d : Fin L × Fin L → ℝ,
      (∑ p : Fin L × Fin L, smoothL5BumpWeight L p * d p) ^ 2 ≤
        ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * (d p) ^ 2 := by
    intro d
    set μ := ∑ q : Fin L × Fin L, smoothL5BumpWeight L q * d q
    have hnn : 0 ≤ ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * (d p - μ) ^ 2 :=
      Finset.sum_nonneg fun p _ => mul_nonneg (smoothL5BumpWeight_nonneg L hL p) (sq_nonneg _)
    have hexp : (∑ p : Fin L × Fin L, smoothL5BumpWeight L p * (d p - μ) ^ 2) =
        (∑ p : Fin L × Fin L, smoothL5BumpWeight L p * (d p) ^ 2) - μ ^ 2 := by
      have h1 : ∀ p, smoothL5BumpWeight L p * (d p - μ) ^ 2 =
          smoothL5BumpWeight L p * (d p) ^ 2 - 2 * μ * (smoothL5BumpWeight L p * d p) +
            μ ^ 2 * smoothL5BumpWeight L p := fun p => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        smoothL5BumpWeight_sum L hL]
      ring
    linarith
  -- Step A1: horizontal Dirichlet energy `∑ Y, (Qu(Y + e_1) - Qu Y)^2 ≤ 225 * ∑ x, (u(x + e_1) - u x)^2`
  have hQu_x : (∑ Y : TorusSite m, (Qu (Y + stepX m) - Qu Y) ^ 2) ≤
      225 * ∑ x : TorusSite (m * L), (u (x + stepX (m * L)) - u x) ^ 2 := by
    have hterm : ∀ Y : TorusSite m, (Qu (Y + stepX m) - Qu Y) ^ 2 ≤
        (225 / (L : ℝ)) * ∑ p : Fin L × Fin L, ∑ k : Fin L,
          (u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0) + stepX (m * L)) -
           u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0))) ^ 2 := by
      intro Y
      have hQ1 : Qu (Y + stepX m) = ∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
          u (((Y.1.val * L + p.1.val + L : ℕ) : ZMod (m * L)),
             ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) := by
        dsimp only [Qu]; rw [torusQ_apply_eq hL m (Y + stepX m) u]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 2
        refine Prod.ext ?_ ?_
        · dsimp only [stepX]
          have h1 : (Y.1 + 1).val ≡ Y.1.val + 1 [MOD m] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            simp
          have h2 : (Y.1 + 1).val * L ≡ (Y.1.val + 1) * L [MOD m * L] := by
            rw [Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h1]
          have h3 : (Y.1.val + 1) * L = Y.1.val * L + L := by ring
          rw [h3] at h2
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
            (by simpa [Nat.add_assoc, Nat.add_comm L p.1.val] using h2.add_right p.1.val)
        · dsimp only [stepX]; simp
      have hdiff : Qu (Y + stepX m) - Qu Y =
          ∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
            (u (((Y.1.val * L + p.1.val + L : ℕ) : ZMod (m * L)),
                ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) -
             u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))) := by
        rw [hQ1]; dsimp only [Qu]; rw [torusQ_apply_eq hL m Y u, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      have h1 := hdiff ▸ hjensen_wt (fun p =>
        u (((Y.1.val * L + p.1.val + L : ℕ) : ZMod (m * L)),
           ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) -
        u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
           ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))))
      have h2 : (∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
            (u (((Y.1.val * L + p.1.val + L : ℕ) : ZMod (m * L)),
                ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) -
             u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))) ^ 2) ≤
          ∑ p : Fin L × Fin L, (225 / (L : ℝ) ^ 2) *
            ((L : ℝ) * ∑ k : Fin L,
              (u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0) + stepX (m * L)) -
               u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0))) ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hcs := hcs_finL (fun k =>
          u (((Y.1.val * L + p.1.val + k : ℕ) : ZMod (m * L)),
             ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))))
        have hstep_eq : ∀ k : Fin L,
            (((Y.1.val * L + p.1.val + (k.val + 1) : ℕ) : ZMod (m * L)),
             ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) =
            torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0) + stepX (m * L) ∧
            (((Y.1.val * L + p.1.val + k.val : ℕ) : ZMod (m * L)),
             ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))) =
            torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0) := fun k => by
          constructor <;> ext <;> simp [torusBlockProdEquiv, stepX, Nat.cast_add, add_assoc]
        simp_rw [fun k => (hstep_eq k).1, fun k => (hstep_eq k).2] at hcs
        have hmul := mul_le_mul (smoothL5BumpWeight_le L hL p) hcs (sq_nonneg _) (by positivity)
        simpa only [add_zero] using hmul
      calc (Qu (Y + stepX m) - Qu Y) ^ 2
          ≤ _ := h1.trans h2
        _ = (225 / (L : ℝ)) * ∑ p : Fin L × Fin L, ∑ k : Fin L,
              (u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0) + stepX (m * L)) -
               u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0))) ^ 2 := by
            have hcoef : (225 / (L : ℝ) ^ 2) * (L : ℝ) = 225 / (L : ℝ) := by field_simp [hL_pos.ne']
            simp_rw [← mul_assoc, hcoef, ← Finset.mul_sum]
    calc ∑ Y : TorusSite m, (Qu (Y + stepX m) - Qu Y) ^ 2
        ≤ ∑ Y : TorusSite m, (225 / (L : ℝ)) * ∑ p : Fin L × Fin L, ∑ k : Fin L,
            (u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0) + stepX (m * L)) -
             u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0))) ^ 2 :=
          Finset.sum_le_sum fun Y _ => hterm Y
      _ = (225 / (L : ℝ)) * ∑ k : Fin L, ∑ q : TorusSite m × (Fin L × Fin L),
            (u (torusBlockProdEquiv m L q + ((k.val : ZMod (m * L)), 0) + stepX (m * L)) -
             u (torusBlockProdEquiv m L q + ((k.val : ZMod (m * L)), 0))) ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          have hswap1 : ∀ Y : TorusSite m,
              (∑ p : Fin L × Fin L, ∑ k : Fin L,
                (u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0) + stepX (m * L)) -
                 u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0))) ^ 2) =
              ∑ k : Fin L, ∑ p : Fin L × Fin L,
                (u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0) + stepX (m * L)) -
                 u (torusBlockProdEquiv m L (Y, p) + ((k.val : ZMod (m * L)), 0))) ^ 2 :=
            fun Y => Finset.sum_comm
          simp_rw [hswap1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ =>
            (Fintype.sum_prod_type (fun q : TorusSite m × (Fin L × Fin L) =>
              (u (torusBlockProdEquiv m L q + ((k.val : ZMod (m * L)), 0) + stepX (m * L)) -
               u (torusBlockProdEquiv m L q + ((k.val : ZMod (m * L)), 0))) ^ 2)).symm
      _ = (225 / (L : ℝ)) * ∑ _k : Fin L, ∑ x : TorusSite (m * L), (u (x + stepX (m * L)) - u x) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Equiv.sum_comp (torusBlockProdEquiv m L) (fun x =>
            (u (x + ((k.val : ZMod (m * L)), 0) + stepX (m * L)) -
             u (x + ((k.val : ZMod (m * L)), 0))) ^ 2)]
          exact Equiv.sum_comp (Equiv.addRight (((k.val : ZMod (m * L)), 0) : TorusSite (m * L)))
            (fun x => (u (x + stepX (m * L)) - u x) ^ 2)
      _ = 225 * ∑ x : TorusSite (m * L), (u (x + stepX (m * L)) - u x) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hL_pos.ne']
  -- Step A2: vertical Dirichlet energy `∑ Y, (Qu(Y + e_2) - Qu Y)^2 ≤ 225 * ∑ x, (u(x + e_2) - u x)^2`
  have hQu_y : (∑ Y : TorusSite m, (Qu (Y + stepY m) - Qu Y) ^ 2) ≤
      225 * ∑ x : TorusSite (m * L), (u (x + stepY (m * L)) - u x) ^ 2 := by
    have hterm : ∀ Y : TorusSite m, (Qu (Y + stepY m) - Qu Y) ^ 2 ≤
        (225 / (L : ℝ)) * ∑ p : Fin L × Fin L, ∑ k : Fin L,
          (u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))) + stepY (m * L)) -
           u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))))) ^ 2 := by
      intro Y
      have hQ1 : Qu (Y + stepY m) = ∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
          u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
             ((Y.2.val * L + p.2.val + L : ℕ) : ZMod (m * L))) := by
        dsimp only [Qu]; rw [torusQ_apply_eq hL m (Y + stepY m) u]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 2
        refine Prod.ext ?_ ?_
        · dsimp only [stepY]; simp
        · dsimp only [stepY]
          have h1 : (Y.2 + 1).val ≡ Y.2.val + 1 [MOD m] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            simp
          have h2 : (Y.2 + 1).val * L ≡ (Y.2.val + 1) * L [MOD m * L] := by
            rw [Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h1]
          have h3 : (Y.2.val + 1) * L = Y.2.val * L + L := by ring
          rw [h3] at h2
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
            (by simpa [Nat.add_assoc, Nat.add_comm L p.2.val] using h2.add_right p.2.val)
      have hdiff : Qu (Y + stepY m) - Qu Y =
          ∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
            (u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                ((Y.2.val * L + p.2.val + L : ℕ) : ZMod (m * L))) -
             u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))) := by
        rw [hQ1]; dsimp only [Qu]; rw [torusQ_apply_eq hL m Y u, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      have h1 := hdiff ▸ hjensen_wt (fun p =>
        u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
           ((Y.2.val * L + p.2.val + L : ℕ) : ZMod (m * L))) -
        u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
           ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L))))
      have h2 : (∑ p : Fin L × Fin L, smoothL5BumpWeight L p *
            (u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                ((Y.2.val * L + p.2.val + L : ℕ) : ZMod (m * L))) -
             u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))) ^ 2) ≤
          ∑ p : Fin L × Fin L, (225 / (L : ℝ) ^ 2) *
            ((L : ℝ) * ∑ k : Fin L,
              (u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))) + stepY (m * L)) -
               u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))))) ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hcs := hcs_finL (fun k =>
          u (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
             ((Y.2.val * L + p.2.val + k : ℕ) : ZMod (m * L))))
        have hstep_eq : ∀ k : Fin L,
            (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
             ((Y.2.val * L + p.2.val + (k.val + 1) : ℕ) : ZMod (m * L))) =
            torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))) + stepY (m * L) ∧
            (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
             ((Y.2.val * L + p.2.val + k.val : ℕ) : ZMod (m * L))) =
            torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))) := fun k => by
          constructor <;> ext <;> simp [torusBlockProdEquiv, stepY, Nat.cast_add, add_assoc]
        simp_rw [fun k => (hstep_eq k).1, fun k => (hstep_eq k).2] at hcs
        have hmul := mul_le_mul (smoothL5BumpWeight_le L hL p) hcs (sq_nonneg _) (by positivity)
        simpa only [add_zero] using hmul
      calc (Qu (Y + stepY m) - Qu Y) ^ 2
          ≤ _ := h1.trans h2
        _ = (225 / (L : ℝ)) * ∑ p : Fin L × Fin L, ∑ k : Fin L,
              (u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))) + stepY (m * L)) -
               u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))))) ^ 2 := by
            have hcoef : (225 / (L : ℝ) ^ 2) * (L : ℝ) = 225 / (L : ℝ) := by field_simp [hL_pos.ne']
            simp_rw [← mul_assoc, hcoef, ← Finset.mul_sum]
    calc ∑ Y : TorusSite m, (Qu (Y + stepY m) - Qu Y) ^ 2
        ≤ ∑ Y : TorusSite m, (225 / (L : ℝ)) * ∑ p : Fin L × Fin L, ∑ k : Fin L,
            (u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))) + stepY (m * L)) -
             u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))))) ^ 2 :=
          Finset.sum_le_sum fun Y _ => hterm Y
      _ = (225 / (L : ℝ)) * ∑ k : Fin L, ∑ q : TorusSite m × (Fin L × Fin L),
            (u (torusBlockProdEquiv m L q + (0, (k.val : ZMod (m * L))) + stepY (m * L)) -
             u (torusBlockProdEquiv m L q + (0, (k.val : ZMod (m * L))))) ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          have hswap1 : ∀ Y : TorusSite m,
              (∑ p : Fin L × Fin L, ∑ k : Fin L,
                (u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))) + stepY (m * L)) -
                 u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))))) ^ 2) =
              ∑ k : Fin L, ∑ p : Fin L × Fin L,
                (u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))) + stepY (m * L)) -
                 u (torusBlockProdEquiv m L (Y, p) + (0, (k.val : ZMod (m * L))))) ^ 2 :=
            fun Y => Finset.sum_comm
          simp_rw [hswap1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ =>
            (Fintype.sum_prod_type (fun q : TorusSite m × (Fin L × Fin L) =>
              (u (torusBlockProdEquiv m L q + (0, (k.val : ZMod (m * L))) + stepY (m * L)) -
               u (torusBlockProdEquiv m L q + (0, (k.val : ZMod (m * L))))) ^ 2)).symm
      _ = (225 / (L : ℝ)) * ∑ _k : Fin L, ∑ x : TorusSite (m * L), (u (x + stepY (m * L)) - u x) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Equiv.sum_comp (torusBlockProdEquiv m L) (fun x =>
            (u (x + (0, (k.val : ZMod (m * L))) + stepY (m * L)) -
             u (x + (0, (k.val : ZMod (m * L))))) ^ 2)]
          exact Equiv.sum_comp (Equiv.addRight ((0, (k.val : ZMod (m * L))) : TorusSite (m * L)))
            (fun x => (u (x + stepY (m * L)) - u x) ^ 2)
      _ = 225 * ∑ x : TorusSite (m * L), (u (x + stepY (m * L)) - u x) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hL_pos.ne']
  -- Step B: Combine `torusDirichletEnergy m v ≤ 3 * torusDirichletEnergy m Qu + 12 * ∑ Y, (v Y - Qu Y)^2`
  have htri : torusDirichletEnergy m v ≤
      3 * torusDirichletEnergy m Qu + 12 * ∑ Y : TorusSite m, (v Y - Qu Y) ^ 2 := by
    have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have hshiftX : ∑ Y : TorusSite m, (v (Y + stepX m) - Qu (Y + stepX m)) ^ 2 =
        ∑ Y : TorusSite m, (v Y - Qu Y) ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (stepX m)) (fun Y => (v Y - Qu Y) ^ 2)
    have hshiftY : ∑ Y : TorusSite m, (v (Y + stepY m) - Qu (Y + stepY m)) ^ 2 =
        ∑ Y : TorusSite m, (v Y - Qu Y) ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (stepY m)) (fun Y => (v Y - Qu Y) ^ 2)
    have hx : ∑ Y : TorusSite m, (v (Y + stepX m) - v Y) ^ 2 ≤
        3 * (∑ Y, (Qu (Y + stepX m) - Qu Y) ^ 2) + 6 * ∑ Y, (v Y - Qu Y) ^ 2 := by
      have h1 : ∀ Y : TorusSite m, (v (Y + stepX m) - v Y) ^ 2 ≤
          3 * ((Qu (Y + stepX m) - Qu Y) ^ 2 +
               (v (Y + stepX m) - Qu (Y + stepX m)) ^ 2 +
               (v Y - Qu Y) ^ 2) := fun Y => by
        have heq : v (Y + stepX m) - v Y =
            (Qu (Y + stepX m) - Qu Y) + (v (Y + stepX m) - Qu (Y + stepX m)) + (-(v Y - Qu Y)) := by ring
        rw [heq]
        have := h3sq (Qu (Y + stepX m) - Qu Y) (v (Y + stepX m) - Qu (Y + stepX m)) (-(v Y - Qu Y))
        linarith [show (-(v Y - Qu Y)) ^ 2 = (v Y - Qu Y) ^ 2 by ring]
      calc ∑ Y, (v (Y + stepX m) - v Y) ^ 2
          ≤ ∑ Y, 3 * ((Qu (Y + stepX m) - Qu Y) ^ 2 +
              (v (Y + stepX m) - Qu (Y + stepX m)) ^ 2 + (v Y - Qu Y) ^ 2) := Finset.sum_le_sum fun Y _ => h1 Y
        _ = 3 * (∑ Y, (Qu (Y + stepX m) - Qu Y) ^ 2) +
            3 * (∑ Y, (v (Y + stepX m) - Qu (Y + stepX m)) ^ 2) +
            3 * (∑ Y, (v Y - Qu Y) ^ 2) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
        _ = 3 * (∑ Y, (Qu (Y + stepX m) - Qu Y) ^ 2) + 6 * ∑ Y, (v Y - Qu Y) ^ 2 := by
          rw [hshiftX]; ring
    have hy : ∑ Y : TorusSite m, (v (Y + stepY m) - v Y) ^ 2 ≤
        3 * (∑ Y, (Qu (Y + stepY m) - Qu Y) ^ 2) + 6 * ∑ Y, (v Y - Qu Y) ^ 2 := by
      have h1 : ∀ Y : TorusSite m, (v (Y + stepY m) - v Y) ^ 2 ≤
          3 * ((Qu (Y + stepY m) - Qu Y) ^ 2 +
               (v (Y + stepY m) - Qu (Y + stepY m)) ^ 2 +
               (v Y - Qu Y) ^ 2) := fun Y => by
        have heq : v (Y + stepY m) - v Y =
            (Qu (Y + stepY m) - Qu Y) + (v (Y + stepY m) - Qu (Y + stepY m)) + (-(v Y - Qu Y)) := by ring
        rw [heq]
        have := h3sq (Qu (Y + stepY m) - Qu Y) (v (Y + stepY m) - Qu (Y + stepY m)) (-(v Y - Qu Y))
        linarith [show (-(v Y - Qu Y)) ^ 2 = (v Y - Qu Y) ^ 2 by ring]
      calc ∑ Y, (v (Y + stepY m) - v Y) ^ 2
          ≤ ∑ Y, 3 * ((Qu (Y + stepY m) - Qu Y) ^ 2 +
              (v (Y + stepY m) - Qu (Y + stepY m)) ^ 2 + (v Y - Qu Y) ^ 2) := Finset.sum_le_sum fun Y _ => h1 Y
        _ = 3 * (∑ Y, (Qu (Y + stepY m) - Qu Y) ^ 2) +
            3 * (∑ Y, (v (Y + stepY m) - Qu (Y + stepY m)) ^ 2) +
            3 * (∑ Y, (v Y - Qu Y) ^ 2) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
        _ = 3 * (∑ Y, (Qu (Y + stepY m) - Qu Y) ^ 2) + 6 * ∑ Y, (v Y - Qu Y) ^ 2 := by
          rw [hshiftY]; ring
    unfold torusDirichletEnergy
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  have hQu_tot : torusDirichletEnergy m Qu ≤ 225 * torusDirichletEnergy (m * L) u := by
    unfold torusDirichletEnergy
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  have hobs_nn : 0 ≤ ∑ Y : TorusSite m, (v Y - Qu Y) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [hschur, htri, hQu_tot, hobs_nn]

/-- General quadratic-vs-Dirichlet bound for any symmetric `ℤ²`-translation-invariant zero-row-sum
kernel `A` with finite second-moment sum `∑' d, |A (0, 0) d| * latDist (0, 0) d ^ 2 ≤ B`! -/
private theorem symm_zero_row_quad_le_dirichlet
    (A : LatticeSite → LatticeSite → ℝ) (B : ℝ)
    (hA_symm : ∀ x y, A x y = A y x)
    (hA_trans : ∀ a x y, A (latAdd x a) (latAdd y a) = A x y)
    (hA_abs : Summable (fun y : LatticeSite => |A (0, 0) y|))
    (hA_row0 : ∑' y : LatticeSite, A (0, 0) y = 0)
    (hA_sq : Summable (fun d : LatticeSite => |A (0, 0) d| * latDist (0, 0) d ^ 2))
    (hA_sq_le : ∑' d : LatticeSite, |A (0, 0) d| * latDist (0, 0) d ^ 2 ≤ B)
    (m : ℕ) [NeZero m] (v : TorusSite m → ℝ) :
    let Am : TorusSite m → TorusSite m → ℝ :=
      fun x y => ∑' k : LatticeSite, A (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))
    |∑ x : TorusSite m, ∑ y : TorusSite m, v x * Am x y * v y| ≤
      (B / 2) * torusDirichletEnergy m v := by
  intro Am
  -- Step 1: Symmetry & zero row sum of `Am`
  have hAm_symm : ∀ x y, Am x y = Am y x := by
    intro x y; dsimp only [Am]
    let negE : LatticeSite ≃ LatticeSite :=
      { toFun := fun k => (-k.1, -k.2)
        invFun := fun k => (-k.1, -k.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
    rw [← negE.tsum_eq (fun k => A (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)))]
    congr 1; ext k
    change A (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) (-k.1, -k.2))) = _
    rw [hA_symm, ← hA_trans (latScale (m : ℤ) k) (latAdd (liftSite y) (latScale (m : ℤ) (-k.1, -k.2))) (liftSite x)]
    congr 1; simp [latAdd, latScale]
  have hAm_row0 : ∀ x, ∑ y : TorusSite m, Am x y = 0 := by
    intro x; dsimp only [Am]
    have hsumm : Summable (fun z : LatticeSite => A (liftSite x) z) := by
      let sh : LatticeSite ≃ LatticeSite :=
        { toFun := fun d => latAdd d (liftSite x)
          invFun := fun z => (z.1 - (liftSite x).1, z.2 - (liftSite x).2)
          left_inv := fun ⟨a, b⟩ => by simp [latAdd]
          right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
      rw [← sh.summable_iff]
      refine (Summable.of_abs hA_abs).congr fun d => ?_
      change A (0, 0) d = A (liftSite x) (latAdd d (liftSite x))
      have h1 := hA_trans (liftSite x) (0, 0) d
      simpa [latAdd] using h1.symm
    rw [← tsum_lattice_eq_torus_sum (n := m) _ hsumm]
    let sh : LatticeSite ≃ LatticeSite :=
      { toFun := fun d => latAdd d (liftSite x)
        invFun := fun z => (z.1 - (liftSite x).1, z.2 - (liftSite x).2)
        left_inv := fun ⟨a, b⟩ => by simp [latAdd]
        right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
    rw [← sh.tsum_eq (fun z => A (liftSite x) z)]
    have heq : (fun d : LatticeSite => A (liftSite x) (sh d)) = fun d => A (0, 0) d := by
      ext d; change A (liftSite x) (latAdd d (liftSite x)) = A (0, 0) d
      have h1 := hA_trans (liftSite x) (0, 0) d; simpa [latAdd] using h1
    rw [heq, hA_row0]
  -- Step 2: Exact quadratic difference identity `∑_{x,y} v x Am x y v y = -(1/2) ∑_{x,y} Am x y (v x - v y)^2`
  have hquad_eq : (∑ x : TorusSite m, ∑ y : TorusSite m, v x * Am x y * v y) =
      -(1 / 2 : ℝ) * ∑ x : TorusSite m, ∑ y : TorusSite m, Am x y * (v x - v y) ^ 2 := by
    have h1 : (∑ x : TorusSite m, ∑ y : TorusSite m, Am x y * (v x - v y) ^ 2) =
        (∑ x, v x ^ 2 * ∑ y, Am x y) + (∑ y, v y ^ 2 * ∑ x, Am y x) -
          2 * ∑ x, ∑ y, v x * Am x y * v y := by
      have hpt : ∀ x y, Am x y * (v x - v y) ^ 2 =
          v x ^ 2 * Am x y + v y ^ 2 * Am y x - 2 * (v x * Am x y * v y) := fun x y => by
        rw [hAm_symm y x]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hAm_row0, mul_zero, Finset.sum_const_zero] at h1
    linarith
  -- Step 3: For each fixed `d : LatticeSite`, `∑ x, (v (x + mod d) - v x)^2 ≤ latDist (0, 0) d ^ 2 * torusDirichletEnergy m v`!
  have hdisp : ∀ d : LatticeSite,
      (∑ x : TorusSite m, (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2) ≤
        latDist (0, 0) d ^ 2 * torusDirichletEnergy m v := by
    intro d
    let n1 : ℕ := d.1.natAbs
    let n2 : ℕ := d.2.natAbs
    let s1 : TorusSite m := if 0 ≤ d.1 then stepX m else -stepX m
    let s2 : TorusSite m := if 0 ≤ d.2 then stepY m else -stepY m
    have hwalk_dir : ∀ (s : TorusSite m) (n : ℕ) (w : TorusSite m → ℝ),
        (∑ x : TorusSite m, (w (x + ((n : ℕ) • s)) - w x) ^ 2) ≤
          (n : ℝ) ^ 2 * ∑ x : TorusSite m, (w (x + s) - w x) ^ 2 := by
      intro s n w
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hcs_n : ∀ x : TorusSite m,
            (w (x + (n • s)) - w x) ^ 2 ≤
              (n : ℝ) * ∑ k : Fin n, (w (x + ((k.val + 1) • s)) - w (x + (k.val • s))) ^ 2 := by
          intro x
          let a : Fin n → ℝ := fun k => w (x + ((k.val + 1) • s)) - w (x + (k.val • s))
          have htel : w (x + (n • s)) - w x = ∑ k : Fin n, a k := by
            rw [Fin.sum_univ_eq_sum_range (fun k => w (x + ((k + 1) • s)) - w (x + (k • s))) n,
              Finset.sum_range_sub (fun k => w (x + (k • s)))]
            simp
          change (w (x + (n • s)) - w x) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, (a k) ^ 2
          rw [htel]
          have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hid : (∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2) =
              2 * (n : ℝ) * (∑ i : Fin n, (a i) ^ 2) - 2 * (∑ i : Fin n, a i) ^ 2 := by
            simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, ← Finset.sum_mul]
            ring
          linarith
        calc ∑ x : TorusSite m, (w (x + (n • s)) - w x) ^ 2
            ≤ ∑ x : TorusSite m, (n : ℝ) * ∑ k : Fin n,
                (w (x + ((k.val + 1) • s)) - w (x + (k.val • s))) ^ 2 :=
              Finset.sum_le_sum fun x _ => hcs_n x
          _ = (n : ℝ) * ∑ k : Fin n, ∑ x : TorusSite m,
                (w ((x + (k.val • s)) + s) - w (x + (k.val • s))) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
              have hstep : x + ((k.val + 1) • s) = (x + (k.val • s)) + s := by
                rw [add_nsmul, one_nsmul, add_assoc]
              rw [hstep]
          _ = (n : ℝ) * ∑ _k : Fin n, ∑ x : TorusSite m, (w (x + s) - w x) ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun k _ =>
                Equiv.sum_comp (Equiv.addRight (k.val • s)) (fun x => (w (x + s) - w x) ^ 2)
          _ = (n : ℝ) ^ 2 * ∑ x : TorusSite m, (w (x + s) - w x) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsplit_d : (((d.1 : ZMod m), (d.2 : ZMod m)) : TorusSite m) = (n1 • s1) + (n2 • s2) := by
      have h1 : (d.1 : ZMod m) = (n1 • s1).1 := by
        dsimp only [n1, s1]
        split_ifs with h0
        · change (d.1 : ZMod m) = d.1.natAbs • (1 : ZMod m)
          rw [nsmul_eq_mul, mul_one]
          have hnat : (d.1.natAbs : ℤ) = d.1 := Int.natAbs_of_nonneg h0
          rw [← hnat]; simp
        · change (d.1 : ZMod m) = d.1.natAbs • (-(1 : ZMod m))
          rw [nsmul_eq_mul, mul_neg, mul_one]
          have hnat : -(d.1.natAbs : ℤ) = d.1 := by omega
          rw [← hnat]; simp
      have h2 : (d.2 : ZMod m) = (n2 • s2).2 := by
        dsimp only [n2, s2]
        split_ifs with h0
        · change (d.2 : ZMod m) = d.2.natAbs • (1 : ZMod m)
          rw [nsmul_eq_mul, mul_one]
          have hnat : (d.2.natAbs : ℤ) = d.2 := Int.natAbs_of_nonneg h0
          rw [← hnat]; simp
        · change (d.2 : ZMod m) = d.2.natAbs • (-(1 : ZMod m))
          rw [nsmul_eq_mul, mul_neg, mul_one]
          have hnat : -(d.2.natAbs : ℤ) = d.2 := by omega
          rw [← hnat]; simp
      have hz1 : (n1 • s1).2 = 0 := by
        dsimp only [s1]; split_ifs
        · change n1 • (0 : ZMod m) = 0; simp
        · change n1 • (-(0 : ZMod m)) = 0; simp
      have hz2 : (n2 • s2).1 = 0 := by
        dsimp only [s2]; split_ifs
        · change n2 • (0 : ZMod m) = 0; simp
        · change n2 • (-(0 : ZMod m)) = 0; simp
      exact Prod.ext
        (by change (d.1 : ZMod m) = (n1 • s1).1 + (n2 • s2).1; rw [h1, hz2, add_zero])
        (by change (d.2 : ZMod m) = (n1 • s1).2 + (n2 • s2).2; rw [h2, hz1, zero_add])
    have hs1_en : ∑ x : TorusSite m, (v (x + s1) - v x) ^ 2 =
        ∑ x : TorusSite m, (v (x + stepX m) - v x) ^ 2 := by
      dsimp only [s1]; split_ifs
      · rfl
      · have h := Equiv.sum_comp (Equiv.addRight (-stepX m)) (fun x => (v (x + stepX m) - v x) ^ 2)
        rw [← h]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (v (x + -stepX m) - v x) ^ 2 = (v (x + -stepX m + stepX m) - v (x + -stepX m)) ^ 2
        have : x + -stepX m + stepX m = x := by abel
        rw [this]; ring
    have hs2_en : ∑ x : TorusSite m, (v (x + s2) - v x) ^ 2 =
        ∑ x : TorusSite m, (v (x + stepY m) - v x) ^ 2 := by
      dsimp only [s2]; split_ifs
      · rfl
      · have h := Equiv.sum_comp (Equiv.addRight (-stepY m)) (fun x => (v (x + stepY m) - v x) ^ 2)
        rw [← h]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (v (x + -stepY m) - v x) ^ 2 = (v (x + -stepY m + stepY m) - v (x + -stepY m)) ^ 2
        have : x + -stepY m + stepY m = x := by abel
        rw [this]; ring
    have hlat : latDist (0, 0) d = (n1 : ℝ) + (n2 : ℝ) := by
      unfold latDist; dsimp only [n1, n2]
      have h1 : |0 - d.1| = (d.1.natAbs : ℤ) := by rw [zero_sub, abs_neg]; exact Int.abs_eq_natAbs d.1
      have h2 : |0 - d.2| = (d.2.natAbs : ℤ) := by rw [zero_sub, abs_neg]; exact Int.abs_eq_natAbs d.2
      rw [h1, h2, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
    -- Optimal Cauchy-Schwarz weight: `(a + b)^2 ≤ (1 + r) a^2 + (1 + 1/r) b^2` with `r = n2 / n1` gives
    -- `((n1 + n2) * (n1 * Ex + n2 * Ey))`! Even simpler: by `hwalk_dir` on `s1` and `s2`:
    -- If `n1 = 0` or `n2 = 0`, one term vanishes; otherwise use `(a + b)^2 ≤ (n1+n2)/n1 * a^2 + (n1+n2)/n2 * b^2`!
    by_cases hn1 : n1 = 0
    · have h0 : n1 • s1 = 0 := by rw [hn1, zero_smul]
      rw [hsplit_d, h0, zero_add, hlat, hn1, Nat.cast_zero, zero_add]
      have hw := hwalk_dir s2 n2 v
      rw [hs2_en] at hw
      have hex_nn : 0 ≤ ∑ x : TorusSite m, (v (x + stepX m) - v x) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      unfold torusDirichletEnergy; rw [Finset.sum_add_distrib]
      nlinarith [sq_nonneg (n2 : ℝ)]
    · by_cases hn2 : n2 = 0
      · have h0 : n2 • s2 = 0 := by rw [hn2, zero_smul]
        rw [hsplit_d, h0, add_zero, hlat, hn2, Nat.cast_zero, add_zero]
        have hw := hwalk_dir s1 n1 v
        rw [hs1_en] at hw
        have hey_nn : 0 ≤ ∑ x : TorusSite m, (v (x + stepY m) - v x) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        unfold torusDirichletEnergy; rw [Finset.sum_add_distrib]
        nlinarith [sq_nonneg (n1 : ℝ)]
      · have hn1p : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn1
        have hn2p : (0 : ℝ) < (n2 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn2
        have hweighted : ∀ a b : ℝ,
            (a + b) ^ 2 ≤ (((n1 : ℝ) + (n2 : ℝ)) / (n1 : ℝ)) * a ^ 2 +
              (((n1 : ℝ) + (n2 : ℝ)) / (n2 : ℝ)) * b ^ 2 := fun a b => by
          have hsq : 0 ≤ (Real.sqrt ((n2 : ℝ) / (n1 : ℝ)) * a -
              Real.sqrt ((n1 : ℝ) / (n2 : ℝ)) * b) ^ 2 := sq_nonneg _
          have h1 : (Real.sqrt ((n2 : ℝ) / (n1 : ℝ))) ^ 2 = (n2 : ℝ) / (n1 : ℝ) :=
            Real.sq_sqrt (by positivity)
          have h2 : (Real.sqrt ((n1 : ℝ) / (n2 : ℝ))) ^ 2 = (n1 : ℝ) / (n2 : ℝ) :=
            Real.sq_sqrt (by positivity)
          have h3 : Real.sqrt ((n2 : ℝ) / (n1 : ℝ)) * Real.sqrt ((n1 : ℝ) / (n2 : ℝ)) = 1 := by
            rw [← Real.sqrt_mul (by positivity)]
            have : (n2 : ℝ) / (n1 : ℝ) * ((n1 : ℝ) / (n2 : ℝ)) = 1 := by field_simp [hn1p.ne', hn2p.ne']
            rw [this, Real.sqrt_one]
          have hexp : (Real.sqrt ((n2 : ℝ) / (n1 : ℝ)) * a - Real.sqrt ((n1 : ℝ) / (n2 : ℝ)) * b) ^ 2 =
              ((n2 : ℝ) / (n1 : ℝ)) * a ^ 2 + ((n1 : ℝ) / (n2 : ℝ)) * b ^ 2 - 2 * a * b := by
            calc (Real.sqrt ((n2 : ℝ) / (n1 : ℝ)) * a - Real.sqrt ((n1 : ℝ) / (n2 : ℝ)) * b) ^ 2
                = (Real.sqrt ((n2 : ℝ) / (n1 : ℝ))) ^ 2 * a ^ 2 +
                  (Real.sqrt ((n1 : ℝ) / (n2 : ℝ))) ^ 2 * b ^ 2 -
                  2 * (Real.sqrt ((n2 : ℝ) / (n1 : ℝ)) * Real.sqrt ((n1 : ℝ) / (n2 : ℝ))) * a * b := by ring
              _ = ((n2 : ℝ) / (n1 : ℝ)) * a ^ 2 + ((n1 : ℝ) / (n2 : ℝ)) * b ^ 2 - 2 * a * b := by
                  rw [h1, h2, h3]; ring
          have hfrac1 : ((n1 : ℝ) + (n2 : ℝ)) / (n1 : ℝ) = 1 + (n2 : ℝ) / (n1 : ℝ) := by field_simp [hn1p.ne']
          have hfrac2 : ((n1 : ℝ) + (n2 : ℝ)) / (n2 : ℝ) = 1 + (n1 : ℝ) / (n2 : ℝ) := by
            field_simp [hn2p.ne']; ring
          rw [hfrac1, hfrac2]
          have hsum_sq : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
          linarith
        have hsum_step : (∑ x : TorusSite m, (v (x + (n1 • s1 + n2 • s2)) - v x) ^ 2) ≤
            (((n1 : ℝ) + (n2 : ℝ)) / (n1 : ℝ)) * (∑ x, (v (x + n1 • s1) - v x) ^ 2) +
            (((n1 : ℝ) + (n2 : ℝ)) / (n2 : ℝ)) * (∑ x, (v (x + n2 • s2) - v x) ^ 2) := by
          have hshift : ∑ x : TorusSite m, (v ((x + n1 • s1) + n2 • s2) - v (x + n1 • s1)) ^ 2 =
              ∑ x : TorusSite m, (v (x + n2 • s2) - v x) ^ 2 :=
            Equiv.sum_comp (Equiv.addRight (n1 • s1)) (fun x => (v (x + n2 • s2) - v x) ^ 2)
          calc ∑ x, (v (x + (n1 • s1 + n2 • s2)) - v x) ^ 2
              ≤ ∑ x, ((((n1 : ℝ) + (n2 : ℝ)) / (n1 : ℝ)) * (v (x + n1 • s1) - v x) ^ 2 +
                  (((n1 : ℝ) + (n2 : ℝ)) / (n2 : ℝ)) * (v ((x + n1 • s1) + n2 • s2) - v (x + n1 • s1)) ^ 2) := by
                refine Finset.sum_le_sum fun x _ => ?_
                have heq : v (x + (n1 • s1 + n2 • s2)) - v x =
                    (v (x + n1 • s1) - v x) + (v ((x + n1 • s1) + n2 • s2) - v (x + n1 • s1)) := by
                  rw [← add_assoc]; ring
                rw [heq]; exact hweighted _ _
            _ = (((n1 : ℝ) + (n2 : ℝ)) / (n1 : ℝ)) * (∑ x, (v (x + n1 • s1) - v x) ^ 2) +
                (((n1 : ℝ) + (n2 : ℝ)) / (n2 : ℝ)) * (∑ x, (v (x + n2 • s2) - v x) ^ 2) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
        have hw1 := hwalk_dir s1 n1 v; rw [hs1_en] at hw1
        have hw2 := hwalk_dir s2 n2 v; rw [hs2_en] at hw2
        rw [hsplit_d, hlat]
        have hex_nn : 0 ≤ ∑ x : TorusSite m, (v (x + stepX m) - v x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hey_nn : 0 ≤ ∑ x : TorusSite m, (v (x + stepY m) - v x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hc1 : (((n1 : ℝ) + (n2 : ℝ)) / (n1 : ℝ)) * (n1 : ℝ) ^ 2 = ((n1 : ℝ) + (n2 : ℝ)) * (n1 : ℝ) := by
          field_simp [hn1p.ne']
        have hc2 : (((n1 : ℝ) + (n2 : ℝ)) / (n2 : ℝ)) * (n2 : ℝ) ^ 2 = ((n1 : ℝ) + (n2 : ℝ)) * (n2 : ℝ) := by
          field_simp [hn2p.ne']
        have hstep1 := mul_le_mul_of_nonneg_left hw1 (by positivity : 0 ≤ ((n1 : ℝ) + (n2 : ℝ)) / (n1 : ℝ))
        have hstep2 := mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ ((n1 : ℝ) + (n2 : ℝ)) / (n2 : ℝ))
        rw [← mul_assoc, hc1] at hstep1
        rw [← mul_assoc, hc2] at hstep2
        unfold torusDirichletEnergy; rw [Finset.sum_add_distrib]
        set Ex := ∑ x : TorusSite m, (v (x + stepX m) - v x) ^ 2
        set Ey := ∑ x : TorusSite m, (v (x + stepY m) - v x) ^ 2
        have hfin : ((n1 : ℝ) + (n2 : ℝ)) * (n1 : ℝ) * Ex + ((n1 : ℝ) + (n2 : ℝ)) * (n2 : ℝ) * Ey ≤
            ((n1 : ℝ) + (n2 : ℝ)) ^ 2 * (Ex + Ey) := by
          have hdiff : ((n1 : ℝ) + (n2 : ℝ)) ^ 2 * (Ex + Ey) -
              (((n1 : ℝ) + (n2 : ℝ)) * (n1 : ℝ) * Ex + ((n1 : ℝ) + (n2 : ℝ)) * (n2 : ℝ) * Ey) =
              ((n1 : ℝ) + (n2 : ℝ)) * ((n2 : ℝ) * Ex + (n1 : ℝ) * Ey) := by ring
          have hnn : 0 ≤ ((n1 : ℝ) + (n2 : ℝ)) * ((n2 : ℝ) * Ex + (n1 : ℝ) * Ey) := by positivity
          linarith
        linarith [hsum_step, hstep1, hstep2, hfin]
  -- Step 4: Bound `|∑ x, ∑ y, Am x y (v x - v y)^2|` via `∑' d, |A (0,0) d| * ∑ x, (v (x + mod d) - v x)^2`!
  rw [hquad_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum_le : |∑ x : TorusSite m, ∑ y : TorusSite m, Am x y * (v x - v y) ^ 2| ≤
      B * torusDirichletEnergy m v := by
    have hpt_x : ∀ x : TorusSite m,
        ∑ y : TorusSite m, |Am x y| * (v x - v y) ^ 2 ≤
          ∑' d : LatticeSite, |A (0, 0) d| * (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2 := by
      intro x
      have hsumm_d : Summable (fun d : LatticeSite =>
          |A (0, 0) d| * (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2) := by
        let Mv : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : TorusSite m => (v y - v x) ^ 2)
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_) (hA_abs.mul_right Mv)
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun y : TorusSite m => (v y - v x) ^ 2) (Finset.mem_univ _)) (abs_nonneg _)
      -- Shift `d ↦ z = d + liftSite x`, then split `z` via `torusLatticeEquiv m`!
      let sh : LatticeSite ≃ LatticeSite :=
        { toFun := fun d => latAdd d (liftSite x)
          invFun := fun z => (z.1 - (liftSite x).1, z.2 - (liftSite x).2)
          left_inv := fun ⟨a, b⟩ => by simp [latAdd]
          right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
      have hsumm_z : Summable (fun z : LatticeSite =>
          |A (liftSite x) z| * (v ((z.1 : ZMod m), (z.2 : ZMod m)) - v x) ^ 2) := by
        rw [← sh.summable_iff]
        refine hsumm_d.congr fun d => ?_
        change |A (0, 0) d| * (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2 =
          |A (liftSite x) (latAdd d (liftSite x))| *
            (v (((latAdd d (liftSite x)).1 : ZMod m), ((latAdd d (liftSite x)).2 : ZMod m)) - v x) ^ 2
        have htr : A (liftSite x) (latAdd d (liftSite x)) = A (0, 0) d := by
          have h := hA_trans (liftSite x) (0, 0) d
          simpa only [latAdd, zero_add] using h
        rw [htr]
        have hsite : (((latAdd d (liftSite x)).1 : ZMod m), ((latAdd d (liftSite x)).2 : ZMod m)) =
            x + ((d.1 : ZMod m), (d.2 : ZMod m)) := by
          ext <;> simp [latAdd, liftSite, add_comm]
        rw [hsite]
      have htsum_clean : (∑' d : LatticeSite, |A (0, 0) d| * (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2) =
          ∑ y : TorusSite m, (∑' k : LatticeSite, |A (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))|) *
            (v x - v y) ^ 2 := by
        have h1 : (∑' d : LatticeSite, |A (0, 0) d| * (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2) =
            ∑' z : LatticeSite, |A (liftSite x) z| * (v ((z.1 : ZMod m), (z.2 : ZMod m)) - v x) ^ 2 := by
          rw [← sh.tsum_eq (fun z => |A (liftSite x) z| * (v ((z.1 : ZMod m), (z.2 : ZMod m)) - v x) ^ 2)]
          congr 1; ext d
          change |A (0, 0) d| * (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2 =
            |A (liftSite x) (latAdd d (liftSite x))| *
              (v (((latAdd d (liftSite x)).1 : ZMod m), ((latAdd d (liftSite x)).2 : ZMod m)) - v x) ^ 2
          have htr : A (liftSite x) (latAdd d (liftSite x)) = A (0, 0) d := by
            have h := hA_trans (liftSite x) (0, 0) d
            simpa only [latAdd, zero_add] using h
          rw [htr]
          have hsite : (((latAdd d (liftSite x)).1 : ZMod m), ((latAdd d (liftSite x)).2 : ZMod m)) =
              x + ((d.1 : ZMod m), (d.2 : ZMod m)) := by
            ext <;> simp [latAdd, liftSite, add_comm]
          rw [hsite]
        rw [h1, tsum_lattice_eq_torus_sum (n := m) _ hsumm_z]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hmod : ∀ k : LatticeSite,
            ((((latAdd (liftSite y) (latScale (m : ℤ) k)).1 : ℤ) : ZMod m),
             (((latAdd (liftSite y) (latScale (m : ℤ) k)).2 : ℤ) : ZMod m)) = y := fun k => by
          ext <;> simp [latAdd, liftSite, latScale]
        simp_rw [hmod, tsum_mul_right, show (v y - v x) ^ 2 = (v x - v y) ^ 2 by ring]
      rw [htsum_clean]
      refine Finset.sum_le_sum fun y _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hky : Summable (fun k : LatticeSite => |A (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))|) := by
        have hA_x : Summable (fun z : LatticeSite => |A (liftSite x) z|) := by
          rw [← sh.summable_iff]
          refine hA_abs.congr fun d => ?_
          change |A (0, 0) d| = |A (liftSite x) (latAdd d (liftSite x))|
          have htr : A (liftSite x) (latAdd d (liftSite x)) = A (0, 0) d := by
            have h := hA_trans (liftSite x) (0, 0) d
            simpa only [latAdd, zero_add] using h
          rw [htr]
        exact ((torusLatticeEquiv m).summable_iff.mpr hA_x).prod_factor y
      exact abs_tsum_le_of_abs_summable hky
    have hsumm_d_x : ∀ x : TorusSite m, Summable (fun d : LatticeSite =>
        |A (0, 0) d| * (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2) := by
      intro x
      let Mv : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y : TorusSite m => (v y - v x) ^ 2)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_) (hA_abs.mul_right Mv)
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun y : TorusSite m => (v y - v x) ^ 2) (Finset.mem_univ _)) (abs_nonneg _)
    calc |∑ x : TorusSite m, ∑ y : TorusSite m, Am x y * (v x - v y) ^ 2|
        ≤ ∑ x : TorusSite m, |∑ y : TorusSite m, Am x y * (v x - v y) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : TorusSite m, ∑ y : TorusSite m, |Am x y| * (v x - v y) ^ 2 := by
          refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun y _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (v x - v y))]
      _ ≤ ∑ x : TorusSite m, ∑' d : LatticeSite,
            |A (0, 0) d| * (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2 :=
          Finset.sum_le_sum fun x _ => hpt_x x
      _ = ∑' d : LatticeSite, |A (0, 0) d| *
            ∑ x : TorusSite m, (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2 := by
          rw [← Summable.tsum_finsetSum (fun x _ => hsumm_d_x x)]
          congr 1; ext d; rw [Finset.mul_sum]
      _ ≤ ∑' d : LatticeSite, (|A (0, 0) d| * latDist (0, 0) d ^ 2) * torusDirichletEnergy m v := by
          have hsL := summable_sum (fun x (_ : x ∈ (Finset.univ : Finset (TorusSite m))) => hsumm_d_x x)
          have hsL' : Summable (fun d : LatticeSite => |A (0, 0) d| *
              ∑ x : TorusSite m, (v (x + ((d.1 : ZMod m), (d.2 : ZMod m))) - v x) ^ 2) :=
            hsL.congr fun d => (Finset.mul_sum _ _ _).symm
          refine hsL'.tsum_le_tsum (fun d => ?_) (hA_sq.mul_right _)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hdisp d) (abs_nonneg _)
      _ = (∑' d : LatticeSite, |A (0, 0) d| * latDist (0, 0) d ^ 2) * torusDirichletEnergy m v := tsum_mul_right
      _ ≤ B * torusDirichletEnergy m v :=
          mul_le_mul_of_nonneg_right hA_sq_le (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-- **Uniform-in-`h` Kinetic Coercivity & Upper Equivalence of `torusK fam h m` with `torusDirichletEnergy`:**
for ANY `L ≥ 6` (`[NeZero L]`) and `fam : ScalarBlockOperatorFamily smoothL5Profile1D L` satisfying
`fam.C_hist / (fam.m_op ^ 2 * L) ≤ 1 / 1350` (a condition depending ONLY on the `L`-independent
constants `fam.m_op` and `fam.C_hist`!):
for EVERY history `h : ℕ`, EVERY torus size `m ≥ 1`, and EVERY scalar field `v : TorusSite m → ℝ`:
`(1 / 1350) * torusDirichletEnergy m v ≤ ∑ x, ∑ y, v x * torusK fam h m x y * v y ≤ (famKExpConst fam / fam.m_op ^ 2) * torusDirichletEnergy m v`! -/
public theorem torusK_uniform_coercive_and_upper {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (v : TorusSite m → ℝ) :
    (1 / 1350 : ℝ) * torusDirichletEnergy m v ≤
      (∑ x : TorusSite m, ∑ y : TorusSite m, v x * torusK fam h m x y * v y) ∧
    (∑ x : TorusSite m, ∑ y : TorusSite m, v x * torusK fam h m x y * v y) ≤
      (famKExpConst fam / fam.m_op ^ 2) * torusDirichletEnergy m v := by
  have hDir_nn : 0 ≤ torusDirichletEnergy m v :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Upper bound for all `h`
  have hupper : (∑ x : TorusSite m, ∑ y : TorusSite m, v x * torusK fam h m x y * v y) ≤
      (famKExpConst fam / fam.m_op ^ 2) * torusDirichletEnergy m v := by
    have hsq_le : ∀ d : LatticeSite,
        |fam.K h (0, 0) d| * latDist (0, 0) d ^ 2 ≤
          (2 / fam.m_op ^ 2) * (|fam.K h (0, 0) d| * Real.exp (fam.m_op * latDist (0, 0) d)) := fun d => by
      have h1 := sq_le_two_div_sq_mul_exp fam.hm_op (latDist_nonneg (0, 0) d)
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (fam.K h (0, 0) d))
      linarith
    have hsq_summ : Summable (fun d : LatticeSite => |fam.K h (0, 0) d| * latDist (0, 0) d ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hsq_le
        ((fam_K_exp_tsum fam h (0, 0)).1.mul_left _)
    have hsq_tsum : ∑' d : LatticeSite, |fam.K h (0, 0) d| * latDist (0, 0) d ^ 2 ≤
        (2 / fam.m_op ^ 2) * famKExpConst fam := by
      calc ∑' d, |fam.K h (0, 0) d| * latDist (0, 0) d ^ 2
          ≤ ∑' d, (2 / fam.m_op ^ 2) * (|fam.K h (0, 0) d| * Real.exp (fam.m_op * latDist (0, 0) d)) :=
            hsq_summ.tsum_le_tsum hsq_le ((fam_K_exp_tsum fam h (0, 0)).1.mul_left _)
        _ = (2 / fam.m_op ^ 2) * ∑' d, |fam.K h (0, 0) d| * Real.exp (fam.m_op * latDist (0, 0) d) :=
            tsum_mul_left
        _ ≤ (2 / fam.m_op ^ 2) * famKExpConst fam :=
            mul_le_mul_of_nonneg_left (fam_K_exp_tsum fam h (0, 0)).2 (by positivity)
    have hbd := symm_zero_row_quad_le_dirichlet (fam.K h) ((2 / fam.m_op ^ 2) * famKExpConst fam)
      (fam.K_symm h) (fam_trans_inv hL fam h).1 (fam_K_abs_summable fam h (0, 0))
      (fam_K_row_sum_zero hL fam h (0, 0)) hsq_summ hsq_tsum m v
    have hcoef : ((2 / fam.m_op ^ 2) * famKExpConst fam) / 2 = famKExpConst fam / fam.m_op ^ 2 := by ring
    rw [hcoef] at hbd
    exact (le_abs_self _).trans hbd
  refine ⟨?_, hupper⟩
  cases h with
  | zero =>
    rw [torusK_zero_quad fam m v]
    nlinarith
  | succ h' =>
    have h1_ge : 1 ≤ h' + 1 := Nat.succ_pos h'
    let D : LatticeSite → LatticeSite → ℝ := fun x y => fam.K (h' + 1) x y - fam.K 1 x y
    have hD_exp : Summable (fun d : LatticeSite => |D (0, 0) d| * Real.exp (fam.m_op * latDist (0, 0) d)) ∧
        ∑' d : LatticeSite, |D (0, 0) d| * Real.exp (fam.m_op * latDist (0, 0) d) ≤
          fam.C_hist / (L : ℝ) := by
      have hfin : ∀ S : Finset LatticeSite,
          ∑ d ∈ S, |D (0, 0) d| * Real.exp (fam.m_op * latDist (0, 0) d) ≤ fam.C_hist / (L : ℝ) := by
        intro S
        have hbd := (fam.history_diff_bounds 1 (h' + 1) h1_ge).2 (0, 0) S
        have hz : (L : ℝ) ^ (-((1 : ℕ) : ℤ)) = ((L : ℝ))⁻¹ := by simp
        rw [hz, ← div_eq_mul_inv] at hbd
        simpa only [D, latDist] using hbd
      exact ⟨summable_of_sum_le (fun _ => by positivity) hfin,
        Real.tsum_le_of_sum_le (fun _ => by positivity) hfin⟩
    have hD_abs : Summable (fun d : LatticeSite => |D (0, 0) d|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun d => le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg (0, 0) d)))) hD_exp.1
    have hD_sq_le_pt : ∀ d : LatticeSite,
        |D (0, 0) d| * latDist (0, 0) d ^ 2 ≤
          (2 / fam.m_op ^ 2) * (|D (0, 0) d| * Real.exp (fam.m_op * latDist (0, 0) d)) := fun d => by
      have h1 := sq_le_two_div_sq_mul_exp fam.hm_op (latDist_nonneg (0, 0) d)
      linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (D (0, 0) d))]
    have hD_sq_summ : Summable (fun d : LatticeSite => |D (0, 0) d| * latDist (0, 0) d ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hD_sq_le_pt (hD_exp.1.mul_left _)
    have hD_sq_tsum : ∑' d : LatticeSite, |D (0, 0) d| * latDist (0, 0) d ^ 2 ≤
        (2 / fam.m_op ^ 2) * (fam.C_hist / (L : ℝ)) := by
      calc ∑' d, |D (0, 0) d| * latDist (0, 0) d ^ 2
          ≤ ∑' d, (2 / fam.m_op ^ 2) * (|D (0, 0) d| * Real.exp (fam.m_op * latDist (0, 0) d)) :=
            hD_sq_summ.tsum_le_tsum hD_sq_le_pt (hD_exp.1.mul_left _)
        _ = (2 / fam.m_op ^ 2) * ∑' d, |D (0, 0) d| * Real.exp (fam.m_op * latDist (0, 0) d) :=
            tsum_mul_left
        _ ≤ (2 / fam.m_op ^ 2) * (fam.C_hist / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hD_exp.2 (by positivity)
    have hD_row0 : ∑' d : LatticeSite, D (0, 0) d = 0 := by
      dsimp only [D]
      rw [Summable.tsum_sub (Summable.of_abs (fam_K_abs_summable fam (h' + 1) (0, 0)))
        (Summable.of_abs (fam_K_abs_summable fam 1 (0, 0))),
        fam_K_row_sum_zero hL fam (h' + 1) (0, 0), fam_K_row_sum_zero hL fam 1 (0, 0), sub_self]
    have hD_bd := symm_zero_row_quad_le_dirichlet D ((2 / fam.m_op ^ 2) * (fam.C_hist / (L : ℝ)))
      (fun x y => by dsimp only [D]; rw [fam.K_symm (h' + 1), fam.K_symm 1])
      (fun a x y => by dsimp only [D]; rw [(fam_trans_inv hL fam (h' + 1)).1, (fam_trans_inv hL fam 1).1])
      hD_abs hD_row0 hD_sq_summ hD_sq_tsum m v
    have hDm_eq : ∀ x y : TorusSite m,
        (∑' k : LatticeSite, D (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))) =
        torusK fam (h' + 1) m x y - torusK fam 1 m x y := fun x y => by
      dsimp only [D, torusK]
      exact Summable.tsum_sub (Summable.of_abs (torusK_summable fam (h' + 1) m x y))
        (Summable.of_abs (torusK_summable fam 1 m x y))
    have hquad_diff : (∑ x : TorusSite m, ∑ y : TorusSite m,
          v x * (∑' k : LatticeSite, D (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))) * v y) =
        (∑ x, ∑ y, v x * torusK fam (h' + 1) m x y * v y) -
        (∑ x, ∑ y, v x * torusK fam 1 m x y * v y) := by
      simp_rw [hDm_eq, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hD_bd' : |∑ x : TorusSite m, ∑ y : TorusSite m,
          v x * (∑' k : LatticeSite, D (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))) * v y| ≤
        (2 / fam.m_op ^ 2) * (fam.C_hist / (L : ℝ)) / 2 * torusDirichletEnergy m v := hD_bd
    rw [hquad_diff] at hD_bd'
    have hcoef : ((2 / fam.m_op ^ 2) * (fam.C_hist / (L : ℝ))) / 2 =
        fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) := by ring
    rw [hcoef] at hD_bd'
    have hK1 := torusK_one_lower_bound hL fam m v
    have hdiff_le : (∑ x, ∑ y, v x * torusK fam 1 m x y * v y) -
        (∑ x, ∑ y, v x * torusK fam (h' + 1) m x y * v y) ≤
        (1 / 1350 : ℝ) * torusDirichletEnergy m v := by
      have h1 := (abs_le.mp hD_bd').1
      have h2 := mul_le_mul_of_nonneg_right hL_hist hDir_nn
      linarith
    linarith

/-! ### 7. Exact Finite-Torus Conditional Inverse `(K_h + Q^* Q) * C_h = I` & Poincaré Covariance Bounds -/

/-- Auxiliary fact 1 for `torus_KC_plus_QstarQC_eq_I`: infinite-lattice `C K + P Q = I`. -/
private lemma fam_CK_plus_PQ_eq_I {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (a b : LatticeSite) :
    (∑' z : LatticeSite, fam.C_ker h a z * fam.K h z b) +
    (∑' w : LatticeSite, fam.P h a w * blockAvgKernel smoothL5Profile1D L w b) =
      if a = b then 1 else 0 := by
  have hLpos : 0 < L := by omega
  have h1 := fam.KC_plus_QstarQC_eq_I h b a
  have hCK : (∑' z : LatticeSite, fam.C_ker h a z * fam.K h z b) =
      ∑' z : LatticeSite, fam.K h b z * fam.C_ker h z a := by
    congr 1; ext z; rw [fam.C_symm h a z, fam.K_symm h z b]; ring
  have hPQ : (∑' w : LatticeSite, fam.P h a w * blockAvgKernel smoothL5Profile1D L w b) =
      ∑' z : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w b *
          blockAvgKernel smoothL5Profile1D L w z) * fam.C_ker h z a := by
    have hL_eval : (∑' w : LatticeSite, fam.P h a w * blockAvgKernel smoothL5Profile1D L w b) =
        fam.P h a (coarseOfFine L b) * blockAvgKernel smoothL5Profile1D L (coarseOfFine L b) b := by
      rw [tsum_eq_single (coarseOfFine L b) fun w hw => by
        rw [blockAvgKernel_eq_zero_of_ne_coarse _ hLpos w b hw, mul_zero]]
    have hR_eval : (∑' z : LatticeSite,
          (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w b *
            blockAvgKernel smoothL5Profile1D L w z) * fam.C_ker h z a) =
        blockAvgKernel smoothL5Profile1D L (coarseOfFine L b) b *
          ∑' z : LatticeSite, fam.C_ker h a z *
            blockAvgKernel smoothL5Profile1D L (coarseOfFine L b) z := by
      have hpt : (fun z : LatticeSite =>
          (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w b *
            blockAvgKernel smoothL5Profile1D L w z) * fam.C_ker h z a) =
          fun z => blockAvgKernel smoothL5Profile1D L (coarseOfFine L b) b *
            (fam.C_ker h a z * blockAvgKernel smoothL5Profile1D L (coarseOfFine L b) z) := by
        ext z
        rw [tsum_blockAvgKernel_coarse_mul smoothL5Profile1D hLpos b _, fam.C_symm h z a]; ring
      rw [hpt, tsum_mul_left]
    rw [hL_eval, hR_eval, ← fam_P_eq_C_Qstar hL fam h a (coarseOfFine L b), mul_comm]
  rw [hCK, hPQ, h1]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- Auxiliary fact 2 for `torus_KC_plus_QstarQC_eq_I`: absolute product summability for periodizing `C * K`. -/
private lemma fam_CK_period_abs_summable {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (a b : LatticeSite) :
    Summable (fun p : LatticeSite × LatticeSite =>
      |fam.C_ker h a p.1 * fam.K h p.1 (latAdd b (latScale ((m * L : ℕ) : ℤ) p.2))|) := by
  have hrow : ∀ z : LatticeSite,
      Summable (fun k : LatticeSite =>
        |fam.C_ker h a z * fam.K h z (latAdd b (latScale ((m * L : ℕ) : ℤ) k))|) ∧
      ∑' k : LatticeSite,
        |fam.C_ker h a z * fam.K h z (latAdd b (latScale ((m * L : ℕ) : ℤ) k))| ≤
        |fam.C_ker h a z| * famKExpConst fam := by
    intro z
    have hK_all := fam_K_abs_summable fam h z
    let f_inj : LatticeSite → LatticeSite := fun k => latAdd b (latScale ((m * L : ℕ) : ℤ) k)
    have hinj : Function.Injective f_inj := by
      intro k1 k2 heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [f_inj, latAdd, latScale] at h1 h2
      have hmL : (0 : ℤ) < ((m * L : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_pos (NeZero.pos m) (NeZero.pos L))
      exact Prod.ext (by nlinarith) (by nlinarith)
    have hs : Summable (fun k : LatticeSite => |fam.K h z (f_inj k)|) :=
      hK_all.comp_injective hinj
    have hts : ∑' k : LatticeSite, |fam.K h z (f_inj k)| ≤ famKExpConst fam :=
      (hs.tsum_le_tsum_of_inj f_inj hinj (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hK_all).trans
        (fam_K_abs_tsum_le fam h z)
    refine ⟨by simpa only [abs_mul] using hs.mul_left |fam.C_ker h a z|, ?_⟩
    simp_rw [abs_mul, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hts (abs_nonneg _)
  exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    ⟨fun z => (hrow z).1,
     Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
      (fun z => (hrow z).2) ((fam_C_abs_summable fam h a).mul_right (famKExpConst fam))⟩

/-- Auxiliary fact 3 for `torus_KC_plus_QstarQC_eq_I`: absolute product summability for periodizing `P * Q`. -/
private lemma fam_PQ_period_abs_summable {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (a b : LatticeSite) :
    Summable (fun p : LatticeSite × LatticeSite =>
      |fam.P h a p.1 * blockAvgKernel smoothL5Profile1D L p.1 (latAdd b (latScale ((m * L : ℕ) : ℤ) p.2))|) := by
  have hrow : ∀ w : LatticeSite,
      Summable (fun k : LatticeSite =>
        |fam.P h a w * blockAvgKernel smoothL5Profile1D L w (latAdd b (latScale ((m * L : ℕ) : ℤ) k))|) ∧
      ∑' k : LatticeSite,
        |fam.P h a w * blockAvgKernel smoothL5Profile1D L w (latAdd b (latScale ((m * L : ℕ) : ℤ) k))| ≤
        |fam.P h a w| := by
    intro w
    let f_inj : LatticeSite → LatticeSite := fun k => latAdd b (latScale ((m * L : ℕ) : ℤ) k)
    have hinj : Function.Injective f_inj := by
      intro k1 k2 heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [f_inj, latAdd, latScale] at h1 h2
      have hmL : (0 : ℤ) < ((m * L : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_pos (NeZero.pos m) (NeZero.pos L))
      exact Prod.ext (by nlinarith) (by nlinarith)
    have hQ_all : Summable (fun z : LatticeSite => |blockAvgKernel smoothL5Profile1D L w z|) :=
      summable_of_ne_finset_zero (s := fineBlockFinset L w) fun z hz => by
        rw [blockAvgKernel_eq_zero_of_not_mem _ L w z hz, abs_zero]
    have hQ_tsum : ∑' z : LatticeSite, |blockAvgKernel smoothL5Profile1D L w z| = 1 := by
      rw [tsum_eq_sum (s := fineBlockFinset L w) (fun z hz => by
        rw [blockAvgKernel_eq_zero_of_not_mem _ L w z hz, abs_zero])]
      have hnn : ∀ z ∈ fineBlockFinset L w, 0 ≤ blockAvgKernel smoothL5Profile1D L w z := fun z hz => by
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hz
        unfold blockAvgKernel
        have hc : (L : ℤ) * w.1 ≤ z.1 ∧ z.1 < (L : ℤ) * w.1 + (L : ℤ) ∧
            (L : ℤ) * w.2 ≤ z.2 ∧ z.2 < (L : ℤ) * w.2 + (L : ℤ) := ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
        simp only [hc]
        rw [blockAvgWeight_smoothL5Profile1D_eq hL
            (⟨Int.toNat (z.1 - (L : ℤ) * w.1), by omega⟩, ⟨Int.toNat (z.2 - (L : ℤ) * w.2), by omega⟩)]
        exact smoothL5BumpWeight_nonneg L hL _
      rw [Finset.sum_congr rfl fun z hz => abs_of_nonneg (hnn z hz)]
      exact blockAvgKernel_sum_fine_eq_one hL w
    have hs : Summable (fun k : LatticeSite => |blockAvgKernel smoothL5Profile1D L w (f_inj k)|) :=
      hQ_all.comp_injective hinj
    have hts : ∑' k : LatticeSite, |blockAvgKernel smoothL5Profile1D L w (f_inj k)| ≤ 1 := by
      rw [← hQ_tsum]
      exact hs.tsum_le_tsum_of_inj f_inj hinj (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hQ_all
    refine ⟨by simpa only [abs_mul] using hs.mul_left |fam.P h a w|, ?_⟩
    simp_rw [abs_mul, tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hts (abs_nonneg _)).trans (by rw [mul_one])
  exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    ⟨fun w => (hrow w).1,
     Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
      (fun w => (hrow w).2) (fam_P_abs_summable fam h a)⟩

/-- Auxiliary fact 4a: periodized Kronecker delta `∑' k, δ_{lift y, lift x + n k} = δ_{y, x}`. -/
private lemma torus_tsum_ite_eq_delta {n : ℕ} [NeZero n] (y x : TorusSite n) :
    (∑' k : LatticeSite,
      if liftSite y = latAdd (liftSite x) (latScale (n : ℤ) k) then (1 : ℝ) else 0) =
      if y = x then 1 else 0 := by
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
    · simp [latAdd, latScale]
    · intro k hk
      have hne : liftSite y ≠ latAdd (liftSite y) (latScale (n : ℤ) k) := by
        intro heq
        have h1 : (liftSite y).1 = (liftSite y).1 + (n : ℤ) * k.1 := congrArg Prod.fst heq
        have h2 : (liftSite y).2 = (liftSite y).2 + (n : ℤ) * k.2 := congrArg Prod.snd heq
        have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
        have hk1 : k.1 = 0 := by
          have : (n : ℤ) * k.1 = 0 := by omega
          exact (mul_eq_zero.mp this).resolve_left hn.ne'
        have hk2 : k.2 = 0 := by
          have : (n : ℤ) * k.2 = 0 := by omega
          exact (mul_eq_zero.mp this).resolve_left hn.ne'
        exact hk (Prod.ext hk1 hk2)
      simp [hne]
  · simp only [hyx, ↓reduceIte]
    have h0 : ∀ k : LatticeSite,
        (if liftSite y = latAdd (liftSite x) (latScale (n : ℤ) k) then (1 : ℝ) else 0) = 0 := by
      intro k
      have hne : liftSite y ≠ latAdd (liftSite x) (latScale (n : ℤ) k) := by
        intro heq
        apply hyx
        have h1 := congrArg (fun a : ℤ => (a : ZMod n)) (congrArg Prod.fst heq)
        have h2 := congrArg (fun a : ℤ => (a : ZMod n)) (congrArg Prod.snd heq)
        dsimp only [liftSite, latAdd, latScale] at h1 h2
        push_cast at h1 h2
        simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at h1 h2
        exact Prod.ext h1 h2
      simp [hne]
    simp_rw [h0, tsum_zero]

/-- Auxiliary fact 4b: periodized left inverse `C K + P Q = I`. -/
private lemma torus_CK_plus_PQ_eq_I {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (y x : TorusSite (m * L)) :
    (∑ z : TorusSite (m * L), torusC fam h m y z * torusK fam h (m * L) z x) +
    (∑ w : TorusSite m, torusP fam h m y w * torusQ smoothL5Profile1D L m w x) =
      if y = x then 1 else 0 := by
  have hCK_abs := fam_CK_period_abs_summable fam h m (liftSite y) (liftSite x)
  have hPQ_abs := fam_PQ_period_abs_summable hL fam h m (liftSite y) (liftSite x)
  have hK_per : ∀ (k z z' : LatticeSite),
      fam.K h (latAdd z (latScale ((m * L : ℕ) : ℤ) k)) (latAdd z' (latScale ((m * L : ℕ) : ℤ) k)) = fam.K h z z' :=
    fun k z z' => (fam_trans_inv hL fam h).1 (latScale ((m * L : ℕ) : ℤ) k) z z'
  have hQ_per : ∀ (k w z' : LatticeSite),
      blockAvgKernel smoothL5Profile1D L (latAdd w (latScale (m : ℤ) k))
        (latAdd z' (latScale ((m * L : ℕ) : ℤ) k)) = blockAvgKernel smoothL5Profile1D L w z' := by
    intro k w z'
    have hsc : latScale ((m * L : ℕ) : ℤ) k = latScale (L : ℤ) (latScale (m : ℤ) k) := by
      ext <;> simp [latScale] <;> ring
    rw [hsc]; exact blockAvgKernel_shift _ L w z' (latScale (m : ℤ) k)
  have hCK_per : (∑ z : TorusSite (m * L), torusC fam h m y z * torusK fam h (m * L) z x) =
      ∑' k : LatticeSite, ∑' z : LatticeSite,
        fam.C_ker h (liftSite y) z * fam.K h z (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k)) :=
    periodized_comp_eq (n₁ := m * L) (n₂ := m * L)
      (fam.C_ker h) (fam.K h) hK_per (liftSite y) (liftSite x) hCK_abs
  have hPQ_per : (∑ w : TorusSite m, torusP fam h m y w * torusQ smoothL5Profile1D L m w x) =
      ∑' k : LatticeSite, ∑' w : LatticeSite,
        fam.P h (liftSite y) w * blockAvgKernel smoothL5Profile1D L w
          (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k)) :=
    periodized_comp_eq (n₁ := m) (n₂ := m * L)
      (fam.P h) (blockAvgKernel smoothL5Profile1D L) hQ_per (liftSite y) (liftSite x) hPQ_abs
  have hsum1 : Summable (fun k : LatticeSite => ∑' z : LatticeSite,
      fam.C_ker h (liftSite y) z * fam.K h z (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k))) :=
    summable_tsum_fst_of_abs (f := fun p : LatticeSite × LatticeSite =>
      fam.C_ker h (liftSite y) p.2 * fam.K h p.2 (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) p.1)))
      hCK_abs.prod_symm
  have hsum2 : Summable (fun k : LatticeSite => ∑' w : LatticeSite,
      fam.P h (liftSite y) w * blockAvgKernel smoothL5Profile1D L w
        (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k))) :=
    summable_tsum_fst_of_abs (f := fun p : LatticeSite × LatticeSite =>
      fam.P h (liftSite y) p.2 * blockAvgKernel smoothL5Profile1D L p.2
        (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) p.1)))
      hPQ_abs.prod_symm
  rw [hCK_per, hPQ_per, ← Summable.tsum_add hsum1 hsum2]
  have hpt : (fun k : LatticeSite =>
      (∑' z : LatticeSite, fam.C_ker h (liftSite y) z *
          fam.K h z (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k))) +
      (∑' w : LatticeSite, fam.P h (liftSite y) w *
          blockAvgKernel smoothL5Profile1D L w (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k)))) =
      fun k => if liftSite y = latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k) then 1 else 0 :=
    funext fun k => fam_CK_plus_PQ_eq_I hL fam h (liftSite y) (latAdd (liftSite x) (latScale ((m * L : ℕ) : ℤ) k))
  rw [hpt]
  exact torus_tsum_ite_eq_delta y x

/-- Exact finite-torus conditional-covariance inverse identity `(K_h + Q^* Q) * C_h = I`
proved via `C K + P Q = I` periodization + `torus_P_eq_C_Qstar` + symmetry! -/
public theorem torus_KC_plus_QstarQC_eq_I {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (x y : TorusSite (m * L)) :
    (∑ z : TorusSite (m * L), torusK fam h (m * L) x z * torusC fam h m z y) +
      (∑ z : TorusSite (m * L),
        (∑ w : TorusSite m, torusQ smoothL5Profile1D L m w x * torusQ smoothL5Profile1D L m w z) *
          torusC fam h m z y) =
      if x = y then 1 else 0 := by
  have h1 : (∑ z : TorusSite (m * L), torusK fam h (m * L) x z * torusC fam h m z y) =
      ∑ z : TorusSite (m * L), torusC fam h m y z * torusK fam h (m * L) z x := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [torusK_symm hL fam h (m * L) x z, torusC_symm hL fam h m z y]; ring
  have h2 : (∑ z : TorusSite (m * L),
        (∑ w : TorusSite m, torusQ smoothL5Profile1D L m w x * torusQ smoothL5Profile1D L m w z) *
          torusC fam h m z y) =
      ∑ w : TorusSite m, torusP fam h m y w * torusQ smoothL5Profile1D L m w x := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [torus_P_eq_C_Qstar hL fam h m y w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [torusC_symm hL fam h m z y]; ring
  rw [h1, h2, torus_CK_plus_PQ_eq_I hL fam h m y x]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

/-- **Uniform-in-`h` and Uniform-in-`m` Conditional Precision Positive Definiteness:**
for EVERY `L ≥ 6` (`fam.C_hist / (fam.m_op ^ 2 * L) ≤ 1 / 1350`), EVERY `h ≥ 0`, EVERY `m ≥ 1`,
and EVERY fine scalar field `u : TorusSite (m * L) → ℝ`:
`∑ x, u x ^ 2 ≤ 1215000 * L ^ 2 * (⟨u, K_h u⟩ + ‖Q u‖²)`! -/
public theorem torus_cond_prec_posDef {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (u : TorusSite (m * L) → ℝ) :
    (∑ x : TorusSite (m * L), (u x) ^ 2) ≤
      1215000 * (L : ℝ) ^ 2 *
        ((∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L), u x * torusK fam h (m * L) x y * u y) +
         (∑ Y : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2)) := by
  have hL1 : 1 ≤ L := by omega
  have hblk_poinc : ∀ Y : TorusSite m,
      (∑ p : Fin L × Fin L, (u (torusBlockProdEquiv m L (Y, p))) ^ 2) ≤
      900 * (L : ℝ) ^ 2 *
        ((∑ p : Fin L × Fin L,
            ((u (torusBlockProdEquiv m L (Y, p) + stepX (m * L)) - u (torusBlockProdEquiv m L (Y, p))) ^ 2 +
             (u (torusBlockProdEquiv m L (Y, p) + stepY (m * L)) - u (torusBlockProdEquiv m L (Y, p))) ^ 2)) +
         (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2) := by
    intro Y
    let uY : Fin L × Fin L → ℝ := fun p => u (torusBlockProdEquiv m L (Y, p))
    have hp := scalar_block_poincare hL1 (smoothL5BumpWeight L) (smoothL5BumpWeight_nonneg L hL)
      (smoothL5BumpWeight_sum L hL) 225 (by norm_num) (smoothL5BumpWeight_le L hL) uY
    have hmax : max (4 * (225 : ℝ)) 2 = 900 := by norm_num
    rw [hmax] at hp
    have havg : (∑ p : Fin L × Fin L, smoothL5BumpWeight L p * uY p) =
        ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x :=
      (torusQ_apply_eq hL m Y u).symm
    have hgrad : blockScalarSqGrad uY ≤ ∑ p : Fin L × Fin L,
        ((u (torusBlockProdEquiv m L (Y, p) + stepX (m * L)) - u (torusBlockProdEquiv m L (Y, p))) ^ 2 +
         (u (torusBlockProdEquiv m L (Y, p) + stepY (m * L)) - u (torusBlockProdEquiv m L (Y, p))) ^ 2) := by
      unfold blockScalarSqGrad
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [Fintype.sum_prod_type]
        have hstep_x : ∀ (k : Fin (L - 1)) (j : Fin L),
            torusBlockProdEquiv m L (Y, (⟨k.1 + 1, by omega⟩, j)) =
              torusBlockProdEquiv m L (Y, (⟨k.1, by omega⟩, j)) + stepX (m * L) := by
          intro k j; ext <;> simp [torusBlockProdEquiv, stepX, Nat.cast_add, add_assoc]
        have h1 : (∑ k : Fin (L - 1), ∑ j : Fin L, (uY (⟨k.1 + 1, by omega⟩, j) - uY (⟨k.1, by omega⟩, j)) ^ 2) =
            ∑ i ∈ (Finset.univ : Finset (Fin L)).filter (fun i : Fin L => i.1 < L - 1),
              ∑ j : Fin L, (u (torusBlockProdEquiv m L (Y, (i, j)) + stepX (m * L)) -
                u (torusBlockProdEquiv m L (Y, (i, j)))) ^ 2 := by
          refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin L)) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
          · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (fun a : Fin L => a.1) heq)
          · intro i hi
            have hlt : i.1 < L - 1 := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _
            refine Finset.sum_congr rfl fun j _ => by dsimp only [uY]; rw [hstep_x k j]
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
      · rw [Fintype.sum_prod_type]
        have hstep_y : ∀ (i : Fin L) (k : Fin (L - 1)),
            torusBlockProdEquiv m L (Y, (i, ⟨k.1 + 1, by omega⟩)) =
              torusBlockProdEquiv m L (Y, (i, ⟨k.1, by omega⟩)) + stepY (m * L) := by
          intro i k; ext <;> simp [torusBlockProdEquiv, stepY, Nat.cast_add, add_assoc]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (∑ k : Fin (L - 1), (uY (i, ⟨k.1 + 1, by omega⟩) - uY (i, ⟨k.1, by omega⟩)) ^ 2) =
            ∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j : Fin L => j.1 < L - 1),
              (u (torusBlockProdEquiv m L (Y, (i, j)) + stepY (m * L)) -
                u (torusBlockProdEquiv m L (Y, (i, j)))) ^ 2 := by
          refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin L)) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
          · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (fun a : Fin L => a.1) heq)
          · intro j hj
            have hlt : j.1 < L - 1 := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _; dsimp only [uY]; rw [hstep_y i k]
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    rw [havg] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (add_le_add hgrad le_rfl) (by positivity))
  have hsum_eq : (∑ x : TorusSite (m * L), (u x) ^ 2) =
      ∑ Y : TorusSite m, ∑ p : Fin L × Fin L, (u (torusBlockProdEquiv m L (Y, p))) ^ 2 := by
    rw [← Equiv.sum_comp (torusBlockProdEquiv m L) (fun x => (u x) ^ 2), Fintype.sum_prod_type]
  have hdir_eq : torusDirichletEnergy (m * L) u =
      ∑ Y : TorusSite m, ∑ p : Fin L × Fin L,
        ((u (torusBlockProdEquiv m L (Y, p) + stepX (m * L)) - u (torusBlockProdEquiv m L (Y, p))) ^ 2 +
         (u (torusBlockProdEquiv m L (Y, p) + stepY (m * L)) - u (torusBlockProdEquiv m L (Y, p))) ^ 2) := by
    unfold torusDirichletEnergy
    rw [← Equiv.sum_comp (torusBlockProdEquiv m L) (fun x =>
      (u (x + stepX (m * L)) - u x) ^ 2 + (u (x + stepY (m * L)) - u x) ^ 2), Fintype.sum_prod_type]
  have htot : (∑ x : TorusSite (m * L), (u x) ^ 2) ≤
      900 * (L : ℝ) ^ 2 *
        (torusDirichletEnergy (m * L) u +
         ∑ Y : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2) := by
    rw [hsum_eq, hdir_eq]
    calc ∑ Y : TorusSite m, ∑ p : Fin L × Fin L, (u (torusBlockProdEquiv m L (Y, p))) ^ 2
        ≤ ∑ Y : TorusSite m, 900 * (L : ℝ) ^ 2 * _ := Finset.sum_le_sum fun Y _ => hblk_poinc Y
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hcoerc := (torusK_uniform_coercive_and_upper hL fam hL_hist h (m * L) u).1
  have hobs_nn : 0 ≤ ∑ Y : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep : torusDirichletEnergy (m * L) u +
        ∑ Y : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2 ≤
      1350 * ((∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L), u x * torusK fam h (m * L) x y * u y) +
        ∑ Y : TorusSite m, (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u x) ^ 2) := by
    linarith
  calc ∑ x : TorusSite (m * L), (u x) ^ 2
      ≤ 900 * (L : ℝ) ^ 2 * (1350 * _) := htot.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
    _ = 1215000 * (L : ℝ) ^ 2 * _ := by ring

/-- **Uniform-in-`s` Pinned Top-Layer Precision Lower Bound (`‖v‖² ≤ 5400 m⁴ ⟨v, K_s v⟩`):**
for EVERY `L ≥ 6` (`fam.C_hist / (fam.m_op ^ 2 * L) ≤ 1 / 1350`), EVERY depth `s : ℕ`, EVERY
`m ≥ 1`, and EVERY pinned top-layer field `v : TorusSite m → ℝ` (`v 0 = 0`):
`∑ Y, (v Y)^2 ≤ 5400 * m^4 * ⟨v, torusK fam s m v⟩`! -/
public theorem torus_pinned_K_lower {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (s m : ℕ) [NeZero m] (v : TorusSite m → ℝ) (hv0 : v 0 = 0) :
    (∑ Y : TorusSite m, (v Y) ^ 2) ≤
      5400 * (m : ℝ) ^ 4 *
        (∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam s m Y Z * v Z) := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  let eFin : Fin m × Fin m ≃ TorusSite m :=
    { toFun := fun p => ((p.1.1 : ZMod m), (p.2.1 : ZMod m))
      invFun := fun Y => (⟨Y.1.val, Y.1.val_lt⟩, ⟨Y.2.val, Y.2.val_lt⟩)
      left_inv := fun ⟨p1, p2⟩ => Prod.ext (Fin.ext (ZMod.val_natCast_of_lt p1.2))
        (Fin.ext (ZMod.val_natCast_of_lt p2.2))
      right_inv := fun ⟨Y1, Y2⟩ => Prod.ext (ZMod.natCast_zmod_val Y1) (ZMod.natCast_zmod_val Y2) }
  let p0 : Fin m × Fin m := (⟨0, hm1⟩, ⟨0, hm1⟩)
  let b_pin : Fin m × Fin m → ℝ := fun p => if p = p0 then 1 else 0
  have hb_nn : ∀ p, 0 ≤ b_pin p := fun p => by dsimp only [b_pin]; split_ifs <;> norm_num
  have hb_sum : ∑ p : Fin m × Fin m, b_pin p = 1 := by
    dsimp only [b_pin]; rw [Finset.sum_eq_single p0] <;> simp
  have hb_upper : ∀ p, b_pin p ≤ (m : ℝ) ^ 2 / (m : ℝ) ^ 2 := fun p => by
    rw [div_self (pow_ne_zero 2 hm_pos.ne')]; dsimp only [b_pin]; split_ifs <;> norm_num
  have hp := scalar_block_poincare hm1 b_pin hb_nn hb_sum ((m : ℝ) ^ 2) (by positivity) hb_upper
    (fun p => v (eFin p))
  have hmax : max (4 * (m : ℝ) ^ 2) 2 = 4 * (m : ℝ) ^ 2 := max_eq_left (by nlinarith)
  have havg0 : (∑ p : Fin m × Fin m, b_pin p * v (eFin p)) = 0 := by
    dsimp only [b_pin]
    rw [Finset.sum_eq_single p0]
    · simp only [↓reduceIte, one_mul]
      have hp0_eq : eFin p0 = 0 := Prod.ext (by simp [eFin, p0]) (by simp [eFin, p0])
      rw [hp0_eq, hv0]
    · intro p _ hp0; simp [hp0]
    · intro h; exact absurd (Finset.mem_univ p0) h
  rw [hmax, havg0, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hp
  have hgrad : blockScalarSqGrad (fun p => v (eFin p)) ≤ torusDirichletEnergy m v := by
    unfold blockScalarSqGrad torusDirichletEnergy
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← Equiv.sum_comp eFin (fun Y => (v (Y + stepX m) - v Y) ^ 2), Fintype.sum_prod_type]
      have h1 : (∑ k : Fin (m - 1), ∑ j : Fin m, (v (eFin (⟨k.1 + 1, by omega⟩, j)) - v (eFin (⟨k.1, by omega⟩, j))) ^ 2) =
          ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.1 < m - 1),
            ∑ j : Fin m, (v (eFin (i, j) + stepX m) - v (eFin (i, j))) ^ 2 := by
        refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
        · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (fun a : Fin m => a.1) heq)
        · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro k _
          refine Finset.sum_congr rfl fun j _ => ?_
          have hst : eFin (⟨k.1 + 1, by omega⟩, j) = eFin (⟨k.1, by omega⟩, j) + stepX m := by
            ext <;> simp [eFin, stepX, Nat.cast_add]
          rw [hst]
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rw [← Equiv.sum_comp eFin (fun Y => (v (Y + stepY m) - v Y) ^ 2), Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : (∑ k : Fin (m - 1), (v (eFin (i, ⟨k.1 + 1, by omega⟩)) - v (eFin (i, ⟨k.1, by omega⟩))) ^ 2) =
          ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j.1 < m - 1),
            (v (eFin (i, j) + stepY m) - v (eFin (i, j))) ^ 2 := by
        refine Finset.sum_bij (fun k _ => (⟨k.1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
        · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (fun a : Fin m => a.1) heq)
        · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro k _
          have hst : eFin (i, ⟨k.1 + 1, by omega⟩) = eFin (i, ⟨k.1, by omega⟩) + stepY m := by
            ext <;> simp [eFin, stepY, Nat.cast_add]
          rw [hst]
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hcoerc := (torusK_uniform_coercive_and_upper hL fam hL_hist s m v).1
  rw [← Equiv.sum_comp eFin (fun Y => (v Y) ^ 2)]
  calc ∑ p : Fin m × Fin m, (v (eFin p)) ^ 2
      ≤ 4 * (m : ℝ) ^ 2 * (m : ℝ) ^ 2 * torusDirichletEnergy m v :=
        hp.trans (mul_le_mul_of_nonneg_left hgrad (by positivity))
    _ ≤ 4 * (m : ℝ) ^ 2 * (m : ℝ) ^ 2 *
          (1350 * ∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam s m Y Z * v Z) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 5400 * (m : ℝ) ^ 4 *
          (∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam s m Y Z * v Z) := by ring

/-! ### 8. Single Unified Dyadic `L = 2^q` Selection for History, Appendix B, Physical Kernel & Seven Closure Bounds -/

/-- **Unified Single-`L` Selector (`v1.tex:915–932`):**
constructs ONE dyadic `L = 2^q ≥ 16`, ONE `ScalarBlockOperatorFamily smoothL5Profile1D L`, and
ONE attached `smoothL5GroupObsSpec` (`smoothL5PhysicalKernelForL`) simultaneously satisfying:
1. `fam.C_hist / (fam.m_op ^ 2 * L) ≤ 1 / 1350` (uniform-in-`h` coercivity of `torusK fam h m`!),
2. `C_B / L ≤ η` and `L⁻¹ ≤ η` with BOTH Appendix B contraction bounds at `fam.P h`,
3. `C_sub / L ≤ 1 / 4`, `C_mask / L ≤ c_seed / 4`, and ALL SEVEN `common_P_and_L_closure_30B`
   inequalities at that EXACT SAME `L`,
4. `smoothL5PhysicalKernelForL` (Borel measurability, exact weight equality, `G_eff`-equivariance,
   and two-site edge-marginal factorization) at that EXACT SAME `L`! -/
public theorem exists_single_dyadic_L_for_all_30B
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (S4 : SharpO4ClusterBlockInputs)
    {η C_sub C_mask c_seed d0 R_star δ_obs : ℝ}
    (hη : 0 < η) (hCsub : 0 ≤ C_sub) (hCmask : 0 ≤ C_mask) (hcs : 0 < c_seed)
    (hd0 : 0 ≤ d0) (hd0_lt : d0 < 1 / 2) (hR : 0 < R_star)
    (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM)
    (D k_der : ℕ) :
    let P : ℝ := max 2 ((2 * D + 1 : ℕ) : ℝ)
    ∃ (q : ℕ) (hq4 : 4 ≤ q) (C_B : ℝ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D (2 ^ q)),
      0 < C_B ∧
      let L : ℕ := 2 ^ q
      haveI : NeZero L := ⟨pow_ne_zero q (by norm_num)⟩
      fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 ∧
      C_B / (L : ℝ) ≤ η ∧
      (L : ℝ)⁻¹ ≤ η ∧
      C_sub / (L : ℝ) ≤ 1 / 4 ∧
      C_mask / (L : ℝ) ≤ c_seed / 4 ∧
      -- Appendix B contraction bounds on `fam.P h` at this exact `L`
      (∀ (h n : ℕ), 3 ≤ n → n ≤ 6 →
        ∀ (O : LatticeSite) (S_o : Finset LatticeSite)
          (S_r : LatticeSite → Finset (Fin n → LatticeSite))
          (coeff : LatticeSite → (Fin n → LatticeSite) → ℝ) (A_norm : ℝ),
          0 ≤ A_norm →
          (∀ o ∈ S_o, (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
            (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1)) →
          (∀ o ∈ S_o, ∑ r ∈ S_r o, |coeff o r| * pathWeight (fam.m_op / 2) (pathParam r) ≤ A_norm) →
          ∀ (S_z : Finset (Fin n → LatticeSite)),
            ∑ z ∈ S_z,
              |∑ o ∈ S_o, ∑ r ∈ S_r o, coeff o r *
                ∏ i : Fin n, substKerDiff (fam.P h) o (r i) (z i)| *
                pathWeight (fam.m_op / 2) (pathParam (fun i => ((z i).1 - O.1, (z i).2 - O.2))) ≤
              C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm) ∧
      (∀ (h : ℕ) (O : LatticeSite) (S_o : Finset LatticeSite)
        (S_rs : LatticeSite → Finset (LatticeSite × LatticeSite))
        (coeff : LatticeSite → LatticeSite × LatticeSite → ℝ) (A2_norm : ℝ),
        0 ≤ A2_norm →
        (∀ o ∈ S_o, (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
          (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1)) →
        (∀ o ∈ S_o, ∑ rs ∈ S_rs o,
          |coeff o rs| *
            (pathWeight (fam.m_op / 2) (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) +
             (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * pathWeight (fam.m_op / 2) 3) ≤ A2_norm) →
        ∀ (S_z : Finset (LatticeSite × LatticeSite)),
          ∑ zz ∈ S_z,
            |∑ o ∈ S_o, ∑ rs ∈ S_rs o, coeff o rs *
              ((1 / 8 : ℝ) * ∑ g : Fin 8,
                  substKerDiff (fam.P h) o (squareSym g rs.1) zz.1 *
                  substKerDiff (fam.P h) o (squareSym g rs.2) zz.2 -
                ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
                  (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
                    substKerDiff (fam.P h) o e zz.1 * substKerDiff (fam.P h) o e zz.2)| *
              (pathWeight (fam.m_op / 2) (1 + ((|zz.1.1 - O.1| + |zz.1.2 - O.2| +
                  |zz.2.1 - O.1| + |zz.2.2 - O.2| : ℤ) : ℝ)) +
               (|((zz.1.1 - O.1) * (zz.2.1 - O.1) +
                  (zz.1.2 - O.2) * (zz.2.2 - O.2) : ℤ)| : ℝ) * pathWeight (fam.m_op / 2) 3) ≤
            (C_B / (L : ℝ)) * A2_norm) ∧
      -- Physical `smoothL5` kernel attached at this exact `L`
      (let hL6 : 6 ≤ L := by
         have h16 : 16 ≤ 2 ^ q := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq4)
         dsimp only [L]; omega
       let spec := smoothL5GroupObsSpec M hM L hL6 δ_obs hδ_pos hδ_le
       ∃ _hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
           spec.proj (blockMatrixMean M spec cfg)),
         ∀ p : Fin L × Fin L, spec.b_wt p = blockAvgWeight smoothL5Profile1D L p.1.val p.2.val) ∧
      -- All seven `common_P_and_L_closure_30B` inequalities with the original `C_sub` at this exact `L`
      (∀ {γ C_L C_tail C_hess C_reg C_old C_comp c_comp C_fail c_fail
          C_p C_e c_L B' C_prot C_D c_M C_load : ℝ},
        0 < γ → 0 < C_L → 0 ≤ C_tail → 0 ≤ C_hess →
        0 ≤ C_reg → 0 ≤ C_old → 0 ≤ C_comp → 0 < c_comp →
        0 ≤ C_fail → 0 < c_fail →
        1 ≤ C_p → 0 < C_e → 0 < c_L → 0 ≤ B' →
        0 ≤ C_prot → 0 ≤ C_D → 0 < c_M → 0 ≤ C_load →
        ∃ H₀ : ℝ, max 8 (γ + 8) ≤ H₀ ∧ Real.exp (2 * P) < H₀ ∧
          ∀ H_j b o₁ : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j → o₁ ≤ 1 / 4 →
            let Hprev : ℝ := H_j - γ
            let M_win : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
            let p_j : ℝ := (Real.log H_j) ^ P
            let g : ℝ := b ^ (-(1 / 2 : ℝ))
            let t : ℝ := terminalCutoff P H_j
            let T : ℝ := H_j ^ (-(0.49 : ℝ))
            ((C_sub / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) + C_tail * g ^ (4.6 : ℝ) ≤
                Hprev ^ (-(2.05 : ℝ)) ∧
              ∀ Δ : ℝ, |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) →
                |Δ| ≤ C_hess * H_j ^ (-(1.05 : ℝ))) ∧
            Real.exp (-(p_j ^ (3 / 10 : ℝ))) ≤ Real.exp (-(((Real.log Hprev) ^ P) ^ (1 / 4 : ℝ))) ∧
            (let η_reg := C_reg * g * M_win ^ D * p_j ^ D
             let η_old := C_old * M_win ^ D * H_j ^ (-(2.05 : ℝ))
             let compTerm : ℕ → ℝ := fun s =>
               (C_comp * M_win ^ D) ^ (s + 1) * Real.exp (-c_comp * p_j ^ 2 * ((s + 1 : ℕ) : ℝ))
             let η_fail := C_fail * M_win ^ D * Real.exp (-c_fail * p_j ^ 2 / M_win ^ D)
             let pathTerm : ℕ → ℝ := fun r =>
               (C_p * M_win ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
                 (C_e * Real.exp (-c_L * M_win * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)
             Summable compTerm ∧ Summable pathTerm ∧
             C_L * M_win ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail +
               (∑' r : ℕ, pathTerm r)) < 1 / 4) ∧
            (C_prot * (M_win ^ D) ^ k_der * g ^ (-(k_der : ℝ)) *
                Real.exp (-c_fail * p_j ^ 2 / M_win ^ D) ≤
              Real.exp (-(c_fail / 2) * p_j ^ 2 / M_win ^ D)) ∧
            (C_D * M_win ^ D / p_j ^ 2 ≤ 1 / 4) ∧
            (C_L * M_win ^ D * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M_win)) ≤
              (c_seed / 4) * t ^ 2) ∧
            (∀ (m : ℕ) [NeZero m] (x₀ : TorusSite m),
              let R_pad := maskReadingRadius M t R_star
              let adj : TorusBond m → TorusBond m → Prop := fun a b => endpointMinDist m a b ≤ 2 * R_pad
              letI : DecidablePred (fun C : Finset (TorusBond m) =>
                C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C) := Classical.decPred _
              (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
                  C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
                Real.exp (C_load * (C.card : ℝ)) *
                  Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ))) ≤
              Real.exp (-(p_j ^ (1 / 4 : ℝ))))) := by
  intro P
  rcases S4.sharpO4_scalar_operators smoothL5Profile1D with
    ⟨L₀_op, hL₀_op, m_op, C0, C1, C2, C_M, C_hist, hm_op, hC0, hC1, hC2, hC_M, hC_hist, _, _, _, hfam_all⟩
  rcases S4.sharpO4_appB_linear_substitution m_op C1 C2 (m_op / 2) hm_op hC1 hC2
      (half_pos hm_op) le_rfl with
    ⟨L₀_B, C_B, hL₀_B, hCB_pos, hAppB⟩
  let R_req : ℝ := max (max (16 : ℝ) (max (L₀_op : ℝ) (L₀_B : ℝ)))
    (max (max (C_B / η) (1 / η)) (1350 * C_hist / m_op ^ 2))
  let C_sub_star : ℝ := max C_sub (R_req / 4)
  have hCsub_star : 0 ≤ C_sub_star := le_trans hCsub (le_max_left _ _)
  obtain ⟨q, hq4, hL_sub_star, hL_mask, hseven⟩ :=
    common_P_and_L_closure_30B M hCsub_star hCmask hcs hd0 hd0_lt hR D k_der
  let L : ℕ := 2 ^ q
  have hL16 : 16 ≤ L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq4)
  have hL6 : 6 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hR_le_L : R_req ≤ (L : ℝ) := by
    have h1 : R_req / 4 ≤ C_sub_star := le_max_right _ _
    have h2 : C_sub_star ≤ (L : ℝ) / 4 := by
      have := (div_le_iff₀ hL_pos).mp hL_sub_star; linarith
    linarith
  have hL_op : L₀_op ≤ L := by
    have h1 : (L₀_op : ℝ) ≤ (L : ℝ) :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hR_le_L
    exact_mod_cast h1
  have hL_B : L₀_B ≤ L := by
    have h1 : (L₀_B : ℝ) ≤ (L : ℝ) :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hR_le_L
    exact_mod_cast h1
  rcases hfam_all L hL_op ⟨q, rfl⟩ with ⟨fam, hm_eq, _, hC1_eq, hC2_eq, _, hChist_eq, _⟩
  have hhist_le : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 := by
    rw [hm_eq, hChist_eq]
    have h1 : 1350 * C_hist / m_op ^ 2 ≤ (L : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hR_le_L
    have h2 : 1350 * C_hist ≤ m_op ^ 2 * (L : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hm_op)).mp h1; linarith
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hm_op) hL_pos) (by norm_num : (0 : ℝ) < 1350)]
    linarith
  have hCB_div : C_B / (L : ℝ) ≤ η := by
    have h1 : C_B / η ≤ (L : ℝ) :=
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR_le_L
    rw [div_le_iff₀ hL_pos]
    have := (div_le_iff₀ hη).mp h1; linarith
  have hinv_le : (L : ℝ)⁻¹ ≤ η := by
    have h1 : 1 / η ≤ (L : ℝ) :=
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR_le_L
    rw [inv_eq_one_div, div_le_iff₀ hL_pos]
    have := (div_le_iff₀ hη).mp h1; linarith
  have hL_sub : C_sub / (L : ℝ) ≤ 1 / 4 :=
    (div_le_div_of_nonneg_right (le_max_left C_sub (R_req / 4)) hL_pos.le).trans hL_sub_star
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hproj_meas, hbwt_eq, _, _⟩ := smoothL5PhysicalKernelForL M hM L hL6 δ_obs hδ_pos hδ_le
  refine ⟨q, hq4, C_B, fam, hCB_pos, hhist_le, hCB_div, hinv_le, hL_sub, hL_mask, ?_, ?_,
    ⟨hproj_meas, hbwt_eq⟩, ?_⟩
  · intro h
    have hB5 : SatisfiesAppB5 L m_op C1 C2 (fam.P h) := by
      rw [← hm_eq, ← hC1_eq, ← hC2_eq]; exact fam.P_satisfiesAppB5 h
    rw [hm_eq]; exact (hAppB L hL_B (fam.P h) hB5).1
  · intro h
    have hB5 : SatisfiesAppB5 L m_op C1 C2 (fam.P h) := by
      rw [← hm_eq, ← hC1_eq, ← hC2_eq]; exact fam.P_satisfiesAppB5 h
    rw [hm_eq]; exact (hAppB L hL_B (fam.P h) hB5).2
  · intro γ C_L C_tail C_hess C_reg C_old C_comp c_comp C_fail c_fail
      C_p C_e c_L B' C_prot C_D c_M C_load
      hγ hCL hCt hCh hCreg hCold hCcomp hccomp hCfail hcfail
      hCp hCe hcL hB' hCprot hCD hcM hCload
    obtain ⟨H₀, hH0_lo, hH0_exp, h7⟩ := hseven hγ hCL hCt hCh hCreg hCold hCcomp hccomp hCfail hcfail
      hCp hCe hcL hB' hCprot hCD hcM hCload
    refine ⟨H₀, hH0_lo, hH0_exp, fun H_j b o₁ hHj hb_lo hb_hi ho₁ => ?_⟩
    obtain ⟨⟨h1a, h1b⟩, h2, h3, h4, h5, h6, h7'⟩ := h7 H_j b o₁ hHj hb_lo hb_hi ho₁
    have hHj_pos : 0 < H_j := lt_of_lt_of_le (by norm_num)
      ((le_max_left 8 (γ + 8)).trans (hH0_lo.trans hHj))
    have hsub_mono : (C_sub / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) ≤
        (C_sub_star / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hL_pos.le) le_rfl)
        (Real.rpow_nonneg hHj_pos.le _)
    exact ⟨⟨by linarith, h1b⟩, h2, h3, h4, h5, h6, fun m _ x₀ => by
      refine le_trans ?_ (h7' m x₀)
      refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
      ext C; dsimp only [P]; simp⟩

end PCMMassGap

