-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasStatRep30B
import Mathlib

/-!
# Section 3, the gas of one step: rows far from the seeds do not see the pattern

`v1.tex` lines 1023-1050. A row farther than `8 R` from the seeds reads only selected rows, exterior sites, and
windows that do not meet the frozen sites.

* `stat_winCov_far`: the window covariance far from the seeds is that of the empty pattern.
* `stat_row_far`: the row at the prediction is that of the empty pattern.
* `stat_bond_free`: the output bonds that it reads are no seeds.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Window inverses in terms of the ambient type -/

/-- Inverse matrices under a renaming of the indices, for any instances. -/
lemma stat_inv_equiv {A A' : Type*} {_ : Fintype A} {_ : Fintype A'} {_ : DecidableEq A} {_ : DecidableEq A'}
    (e : A ≃ A') (N' : Matrix A A ℝ) (N : Matrix A' A' ℝ) (h : ∀ a b, N' a b = N (e a) (e b)) (a b : A) :
    N'⁻¹ a b = N⁻¹ (e a) (e b) := by
  have h1 : N' = N.submatrix e e := by ext a b; exact h a b
  rw [h1, Matrix.inv_submatrix_equiv]
  rfl

/-- Entry of the inverse of the principal submatrix on `W`, zero off `W`. -/
noncomputable def statWin {A : Type*} (B : A → A → ℝ) (W : Finset A) (y x : A) : ℝ :=
  if h : y ∈ W ∧ x ∈ W then (Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1)⁻¹ ⟨y, h.1⟩ ⟨x, h.2⟩ else 0

lemma stat_pwin {A : Type*} (p : A → Prop) [Fintype {z // p z}] [DecidableEq {z // p z}] (B : A → A → ℝ)
    (Win : {z // p z} → Finset {z // p z}) (W : Finset A) (y x : {z // p z})
    (hm : ∀ z, z ∈ Win x ↔ z.1 ∈ W) (hW : ∀ a ∈ W, p a) :
    principalWindowInvMat (fun a b => B a.1 b.1) Win y x = statWin B W y.1 x.1 := by
  unfold principalWindowInvMat statWin
  by_cases h1 : y.1 ∈ W
  · by_cases h2 : x.1 ∈ W
    · rw [dite_eq_left ((hm y).2 h1), dite_eq_left ((hm x).2 h2), dite_eq_left ⟨h1, h2⟩]
      let e : {z // z ∈ Win x} ≃ {z // z ∈ W} :=
        { toFun := fun a => ⟨a.1.1, (hm a.1).1 a.2⟩
          invFun := fun a => ⟨⟨a.1, hW _ a.2⟩, (hm _).2 a.2⟩
          left_inv := fun a => rfl
          right_inv := fun a => rfl }
      exact stat_inv_equiv e (Matrix.of fun a b : {z // z ∈ Win x} => B a.1.1 b.1.1)
        (Matrix.of fun a b : {z // z ∈ W} => B a.1 b.1) (fun a b => rfl) ⟨y, (hm y).2 h1⟩ ⟨x, (hm x).2 h2⟩
    · rw [dite_eq_left ((hm y).2 h1), dite_eq_right (fun h => h2 ((hm x).1 h)), dite_eq_right (fun h => h2 h.2)]
  · rw [dite_eq_right (fun h => h1 ((hm y).1 h)), dite_eq_right (fun h => h1 h.1)]

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- If the window of `x` does not meet the holes, the window inverse does not see them. -/
lemma stat_extend_win (Hole : Finset (TorusSite (m * 𝒟.L))) (r : ℝ) (y x : TorusSite (m * 𝒟.L))
    (hfar : ∀ z, torusL1Dist (m * 𝒟.L) x z ≤ r → z ∉ Hole) (hr : 0 ≤ r) :
    𝒟.extend m Hole (principalWindowInvMat (fun a b => 𝒟.prec m a.1 b.1) (holeExtWindow m 𝒟.L Hole r)) y x =
      statWin (𝒟.prec m) (Finset.univ.filter fun z => torusL1Dist (m * 𝒟.L) x z ≤ r) y x := by
  have hmem : ∀ z, z ∈ holeExteriorSites m 𝒟.L Hole ↔ z ∉ Hole := fun z => by simp [holeExteriorSites]
  have hx : x ∈ holeExteriorSites m 𝒟.L Hole := (hmem x).2 (hfar x (by rw [torusL1Dist_self]; exact hr))
  unfold extend
  simp only [Matrix.of_apply]
  by_cases hy : y ∈ holeExteriorSites m 𝒟.L Hole
  · rw [dite_eq_left hy, dite_eq_left hx]
    refine stat_pwin (fun z => z ∈ holeExteriorSites m 𝒟.L Hole) (𝒟.prec m) _ _ ⟨y, hy⟩ ⟨x, hx⟩ (fun z => ?_)
      fun a ha => (hmem a).2 (hfar a (Finset.mem_filter.1 ha).2)
    simp only [holeExtWindow, Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [dite_eq_right hy]
    unfold statWin
    rw [dite_eq_right]
    rintro ⟨h1, -⟩
    exact hy ((hmem y).2 (hfar y (Finset.mem_filter.1 h1).2))

/-! ### 2. Distances to the seeds -/

variable {𝒟} {m} {Pt : Finset (Seed m 𝒟.L)}

lemma stat_near_step {k k' : ℝ} (hk : k + 1 ≤ k') {x y : TorusSite (m * 𝒟.L)}
    (hxy : torusL1Dist (m * 𝒟.L) x y ≤ 𝒟.R) (h : 𝒟.near m Pt k {y}) : 𝒟.near m Pt k' {x} := by
  obtain ⟨s, hs, y', hy', z, hz, hd⟩ := h
  rw [Finset.mem_singleton] at hy'
  subst hy'
  refine ⟨s, hs, x, Finset.mem_singleton_self x, z, hz, ?_⟩
  have h1 := torusL1Dist_tri (m * 𝒟.L) x y' z
  have h2 := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) 𝒟.R)
  linarith

lemma stat_near_mono {k k' : ℝ} (hk : k ≤ k') {B : Finset (TorusSite (m * 𝒟.L))} (h : 𝒟.near m Pt k B) :
    𝒟.near m Pt k' B := by
  obtain ⟨s, hs, y, hy, z, hz, hd⟩ := h
  exact ⟨s, hs, y, hy, z, hz, hd.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))⟩

/-- A site read by a row is close to its cell. -/
lemma stat_rowMat_cell (hL : 6 ≤ 𝒟.L) {i : Row m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (h : 𝒟.rowMat m i x ≠ 0) :
    ∃ x₀ ∈ rowCell i, torusL1Dist (m * 𝒟.L) x x₀ ≤ kernelRange 𝒟.R := by
  rcases i with f | o
  · have h1 := 𝒟.rowMat_fine m (f := f) (y := x)
    split_ifs at h1 with h2
    · exact ⟨_, Finset.mem_singleton_self _, by rw [torusL1Dist_eq_cast]; exact_mod_cast h2⟩
    · exact absurd (abs_nonpos_iff.mp h1) h
  · refine ⟨x, ?_, by rw [torusL1Dist_self]; exact Nat.cast_nonneg _⟩
    have h1 := 𝒟.torusQ_le_one m hL (coarseTurn m o.1 o.2) x
    split_ifs at h1 with h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm⟩
    · refine absurd ?_ h
      change -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x) = 0
      rw [abs_nonpos_iff.mp h1]; ring

/-- Diameter of a cell. -/
lemma stat_cell_diam {i : Row m 𝒟.L} {x y : TorusSite (m * 𝒟.L)} (hx : x ∈ rowCell i) (hy : y ∈ rowCell i) :
    torusL1Dist (m * 𝒟.L) x y ≤ 2 * 𝒟.L := by
  rcases i with f | o
  · rw [rowCell, Finset.mem_singleton] at hx hy
    rw [hx, hy, torusL1Dist_self]; positivity
  · rw [rowCell, blockSites, Finset.mem_filter] at hx hy
    obtain ⟨p, hp⟩ := exists_blockPt x
    obtain ⟨p', hp'⟩ := exists_blockPt y
    rw [hp, hp', hx.2, hy.2]
    exact torusL1Dist_blockPt _ p p'

/-! ### 3. The covariance and the rows far from the seeds -/

section Far

variable (hL : 6 ≤ 𝒟.L) (hR : 2 * (kernelRange 𝒟.R : ℝ) + 2 * 𝒟.L ≤ 𝒟.R)

include hR in
/-- The window covariance far from the seeds. -/
lemma stat_winCov_far {x : TorusSite (m * 𝒟.L)} (hx : ¬𝒟.near m Pt 5 {x}) (y : TorusSite (m * 𝒟.L)) :
    𝒟.winCov m Pt x y = 𝒟.winCov m ∅ x y := by
  have hr0 : (0 : ℝ) ≤ kernelRange 𝒟.R := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  by_cases hxy : torusL1Dist (m * 𝒟.L) x y ≤ kernelRange 𝒟.R
  · have hy : ¬𝒟.near m Pt 4 {y} := fun h => hx (stat_near_step (by norm_num) (by linarith) h)
    have hfar : ∀ a, ¬𝒟.near m Pt 4 {a} → ∀ z, torusL1Dist (m * 𝒟.L) a z ≤ kernelRange 𝒟.R → z ∉ 𝒟.hole m Pt := by
      intro a ha z hz h
      exact ha (stat_near_step (by norm_num) (by linarith) (Finset.mem_filter.mp h).2)
    have hempty : ∀ a z, torusL1Dist (m * 𝒟.L) a z ≤ kernelRange 𝒟.R → z ∉ 𝒟.hole m (∅ : Finset (Seed m 𝒟.L)) :=
      fun a z _ => by rw [𝒟.hole_empty m]; exact Finset.notMem_empty z
    have hform : ∀ Q : Finset (Seed m 𝒟.L), 𝒟.winCov m Q x y = 1 / 2 * (
        𝒟.extend m (𝒟.hole m Q) (principalWindowInvMat (fun a b => 𝒟.prec m a.1 b.1)
          (holeExtWindow m 𝒟.L (𝒟.hole m Q) (kernelRange 𝒟.R : ℝ))) x y +
        𝒟.extend m (𝒟.hole m Q) (principalWindowInvMat (fun a b => 𝒟.prec m a.1 b.1)
          (holeExtWindow m 𝒟.L (𝒟.hole m Q) (kernelRange 𝒟.R : ℝ))) y x) := fun Q => by
      unfold winCov extend
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      by_cases hx : x ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Q) <;>
        by_cases hy : y ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Q) <;> simp [hx, hy]
    have hx4 : ¬𝒟.near m Pt 4 {x} := fun h => hx (stat_near_mono (by norm_num) h)
    rw [hform, hform, stat_extend_win 𝒟 m _ _ x y (hfar y hy) hr0, stat_extend_win 𝒟 m _ _ y x (hfar x hx4) hr0,
      stat_extend_win 𝒟 m _ _ x y (hempty y) hr0, stat_extend_win 𝒟 m _ _ y x (hempty x) hr0]
  · have h1 : ∀ Q : Finset (Seed m 𝒟.L), 𝒟.winCov m Q x y = 0 := fun Q => by
      by_contra h; exact hxy (𝒟.winCov_supp m h)
    rw [h1, h1]

include hL hR in
/-- A row that reads a site far from the seeds is selected and reads no frozen site. -/
lemma stat_row_free {y : TorusSite (m * 𝒟.L)} (hy : ¬𝒟.near m Pt 4 {y}) {p : Row m 𝒟.L} (hp : 𝒟.rowMat m p y ≠ 0) :
    𝒟.selRow m Pt p ∧ ∀ (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (a : Fin M.dim),
      𝒟.linRow m (𝒟.holeAngle m Pt V u) p a = 0 := by
  have hr0 : (0 : ℝ) ≤ kernelRange 𝒟.R := Nat.cast_nonneg _
  obtain ⟨x₀, hx₀, hd⟩ := stat_rowMat_cell hL hp
  constructor
  · rintro s hs ⟨z, hz, w, hw, hzw⟩
    have h1 := stat_cell_diam hx₀ hz
    have h2 := torusL1Dist_tri (m * 𝒟.L) y x₀ z
    exact hy (stat_near_step (k := 5 / 2) (y := z) (by norm_num) (by linarith)
      ⟨s, hs, z, Finset.mem_singleton_self z, w, hw, hzw⟩)
  · intro V u a
    rw [spin_linRow_eq]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : 𝒟.rowMat m p z = 0
    · rw [hz, zero_mul]
    · obtain ⟨z₀, hz₀, hd'⟩ := stat_rowMat_cell hL hz
      have h1 := stat_cell_diam hx₀ hz₀
      have h2 := torusL1Dist_tri (m * 𝒟.L) y x₀ z₀
      have h3 := torusL1Dist_tri (m * 𝒟.L) y z₀ z
      rw [torusL1Dist_symm (m * 𝒟.L) z₀ z] at h3
      have h4 : z ∉ 𝒟.hole m Pt := fun h => hy (stat_near_step (by norm_num) (by linarith) (Finset.mem_filter.mp h).2)
      unfold holeAngle
      rw [ite_eq_right h4, mul_zero]

/-- The prediction as a sum over all rows. -/
lemma stat_mean_sum (Q : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) : 𝒟.mean m Q V u x a = ∑ p, 𝒟.meanCoef m Q x p *
      if 𝒟.selRow m Q p.2 then 𝒟.affRow m V p.2 a + 𝒟.linRow m (𝒟.holeAngle m Q V u) p.2 a else 0 := by
  rw [mean_eq, Finset.sum_filter_of_ne (p := fun p => 𝒟.meanCoef m Q x p ≠ 0) fun p _ h h0 =>
    h (by rw [h0, zero_mul])]

include hL hR in
/-- The prediction far from the seeds. -/
lemma stat_mean_far {x : TorusSite (m * 𝒟.L)} (hx : ¬𝒟.near m Pt 5 {x}) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (a : Fin M.dim) : 𝒟.mean m Pt V u x a = 𝒟.mean m ∅ V u x a := by
  have hr0 : (0 : ℝ) ≤ kernelRange 𝒟.R := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  rw [stat_mean_sum, stat_mean_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : 𝒟.meanCoef m Pt x p = 𝒟.meanCoef m ∅ x p := by unfold meanCoef; rw [stat_winCov_far hR hx]
  rw [h1]
  by_cases h2 : 𝒟.meanCoef m ∅ x p = 0
  · rw [h2, zero_mul, zero_mul]
  have h3 : 𝒟.winCov m ∅ x p.1 ≠ 0 := fun h0 => h2 (by unfold meanCoef; rw [h0]; ring)
  have h4 : 𝒟.rowMat m p.2 p.1 ≠ 0 := fun h0 => h2 (by unfold meanCoef; rw [h0]; ring)
  have h5 := 𝒟.winCov_supp m h3
  have hy : ¬𝒟.near m Pt 4 {p.1} := fun h => hx (stat_near_step (by norm_num) (by linarith) h)
  have hy0 : ¬𝒟.near m (∅ : Finset (Seed m 𝒟.L)) 4 {p.1} := fun ⟨s, hs, _⟩ => Finset.notMem_empty s hs
  obtain ⟨e1, e2⟩ := stat_row_free hL hR hy h4
  obtain ⟨e3, e4⟩ := stat_row_free hL hR hy0 h4
  rw [ite_eq_left e1, ite_eq_left e3, e2, e4]

include hL hR in
/-- **A row at the prediction farther than `8 R` from the seeds is that of the empty pattern.** -/
theorem stat_row_far {i : Row m 𝒟.L} (hi : ¬𝒟.near m Pt 8 (rowCell i)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) : 𝒟.statRow m Pt V u i = 𝒟.statRow m ∅ V u i := by
  have hr0 : (0 : ℝ) ≤ kernelRange 𝒟.R := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  have hx : ∀ x, 𝒟.rowMat m i x ≠ 0 → ¬𝒟.near m Pt 7 {x} := by
    rintro x hx h
    obtain ⟨x₀, hx₀, hd⟩ := stat_rowMat_cell hL hx
    rw [torusL1Dist_symm] at hd
    obtain ⟨s, hs, y, hy, z, hz, hyz⟩ := stat_near_step (k := 7) (k' := 8) (x := x₀) (by norm_num) (by linarith) h
    rw [Finset.mem_singleton] at hy
    subst hy
    exact hi ⟨s, hs, y, hx₀, z, hz, hyz⟩
  have hsel : 𝒟.selRow m Pt i := fun s hs ⟨y, hy, z, hz, hd⟩ => hi ⟨s, hs, y, hy, z, hz,
    hd.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))⟩
  have hsel0 : 𝒟.selRow m ∅ i := fun s hs => absurd hs (Finset.notMem_empty s)
  have hhole : ∀ (Q : Finset (Seed m 𝒟.L)) (a : Fin M.dim), (∀ x, 𝒟.rowMat m i x ≠ 0 → ¬𝒟.near m Q 7 {x}) →
      𝒟.linRow m (𝒟.holeAngle m Q V u) i a = 0 := fun Q a hQ => by
    rw [spin_linRow_eq]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : 𝒟.rowMat m i z = 0
    · rw [hz, zero_mul]
    · have h4 : z ∉ 𝒟.hole m Q := fun h => hQ z hz (stat_near_mono (by norm_num) (Finset.mem_filter.mp h).2)
      unfold holeAngle
      rw [ite_eq_right h4, mul_zero]
  funext a
  unfold statRow
  rw [ite_eq_left hsel, ite_eq_left hsel0, hhole Pt a hx, hhole ∅ a fun x _ ⟨s, hs, _⟩ => Finset.notMem_empty s hs,
    spin_linRow_eq, spin_linRow_eq]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  by_cases h : 𝒟.rowMat m i x = 0
  · rw [h, zero_mul, zero_mul]
  · rw [stat_mean_far hL hR fun h' => hx x h (stat_near_mono (by norm_num) h')]

end Far

/-- The output bonds that a row far from the seeds reads are no seeds. -/
lemma stat_bond_free (hR : 5 * (kernelRange 𝒟.R : ℝ) + 11 * 𝒟.L ≤ 8 * 𝒟.R) {i : Row m 𝒟.L}
    (hi : ¬𝒟.near m Pt 8 (rowCell i)) {z : TorusSite m} (hz : torusSiteDist m z (refRow i) ≤ 𝒟.statRange) (d : Bool) :
    (.inr (.inr (z, d)) : Seed m 𝒟.L) ∉ Pt := by
  intro hmem
  obtain ⟨x, hx⟩ := 𝒟.exists_rowCell m i
  refine hi ⟨_, hmem, x, hx, blockCorner m 𝒟.L z, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOf_corner (m := m) (L := 𝒟.L) z⟩)
  · have h1 := torusL1Dist_corner (m := m) (L := 𝒟.L) x
    rw [𝒟.block_rowCell m hx] at h1
    have h2 := torusL1Dist_corner_corner (m := m) (L := 𝒟.L) (refRow i) z
    have h3 := torusL1Dist_triangle (m * 𝒟.L) x (blockCorner m 𝒟.L (refRow i)) (blockCorner m 𝒟.L z)
    have h4 : torusL1Dist m (refRow i) z ≤ (𝒟.statRange : ℝ) := by
      rw [torusL1Dist_symm, torusL1Dist_eq_cast]; exact_mod_cast hz
    have h5 : 𝒟.L * 𝒟.statRange ≤ 5 * kernelRange 𝒟.R + 9 * 𝒟.L := by
      have h6 := Nat.mul_div_le (kernelRange 𝒟.R) 𝒟.L
      unfold statRange
      nlinarith
    have h5' : (𝒟.L : ℝ) * 𝒟.statRange ≤ 5 * kernelRange 𝒟.R + 9 * 𝒟.L := by exact_mod_cast h5
    have h6 : (𝒟.L : ℝ) * torusL1Dist m (refRow i) z ≤ 𝒟.L * 𝒟.statRange :=
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    linarith

end GasData

end PCMMassGap
