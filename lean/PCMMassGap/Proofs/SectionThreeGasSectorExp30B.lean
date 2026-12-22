-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorSquare30B
public import PCMMassGap.Proofs.SectionThreeGasSectorDefault30B
public import PCMMassGap.Proofs.SectionThreeReserveIdent30B
import Mathlib

/-!
# Sector identity: the exponents

`v1.tex` lines 1023-1066, `[SharpO4, (5.15), (5.19), (5.31), Appendix C.1]`. On a full sector the rows are the rows owned by the core, the
vertices and defects of the free rows, the stationary squares, the linear term and the quadratic form. The regular
part of the input density is the sum of its terms with the gates of the letters.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] {Pt : Finset (Seed m 𝒟.L)}
  {V : TorusConfig M m} {tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L} {q : TorusConfig M (m * 𝒟.L)}

/-- Two forms of one condition give the same value. -/
lemma sec_ite_eq {p p' : Prop} {i : Decidable p} {j : Decidable p'} (hp : p ↔ p') {a b a' b' : ℝ}
    (ha : a = a') (hb : b = b') : @ite ℝ p i a b = @ite ℝ p' j a' b' := by
  subst ha hb
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (hp.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hp.2 h')]

/-- A sum over a condition and its complement. -/
lemma sec_sum_split {ι : Type*} [Fintype ι] (p : ι → Prop) (F : ι → ℝ) :
    ∑ i, F i = (∑ i, if p i then F i else 0) + ∑ i, if p i then 0 else F i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- A row reads sites near its cell only. -/
lemma sec_rowMat_supp (h : 𝒟.SecOK) {i : Row m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (hx : 𝒟.rowMat m i x ≠ 0) :
    ∃ z ∈ rowCell i, torusL1Dist (m * 𝒟.L) x z ≤ (kernelRange 𝒟.R : ℝ) := by
  rcases i with f | o
  · simp only [rowMat] at hx
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
    by_cases hyx : fineTurn m 𝒟.L f.1 y = x
    · rw [ite_eq_left hyx] at hy
      refine ⟨fineTurn m 𝒟.L f.1 f.2.2, Finset.mem_singleton_self _, ?_⟩
      rw [← hyx, torusL1Dist_fineTurn, torusL1Dist_symm]
      exact 𝒟.model.kerX_supp m SecOK.cut_iff hy
    · exact absurd (ite_eq_right hyx) hy
  · simp only [rowMat] at hx
    have hQ : torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x ≠ 0 := fun h0 => hx (by rw [h0]; ring)
    rw [torusQ_eq_sum h.hL] at hQ
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQ
    have hpx : blockPt m 𝒟.L (coarseTurn m o.1 o.2) p = x := by
      by_contra hc
      exact hp (by rw [ite_eq_right hc, mul_zero])
    refine ⟨x, ?_, by rw [torusL1Dist_self]; exact Nat.cast_nonneg _⟩
    rw [← hpx]
    exact blockPt_mem_blockSites _ _

/-- Rows away from the seeds do not read frozen angles. -/
lemma sec_linRow_hole (h : 𝒟.SecOK) (u : TorusConfig M (m * 𝒟.L)) {i : Row m 𝒟.L}
    (hi : ¬𝒟.near m Pt 5 (rowCell i)) (a : Fin M.dim) : 𝒟.linRow m (𝒟.holeAngle m Pt V u) i a = 0 := by
  rw [sec_linRow_eq]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hk : 𝒟.rowMat m i x = 0
  · rw [hk, zero_mul]
  · have hx : x ∉ 𝒟.hole m Pt := fun hh => hi (by
      obtain ⟨z, hz, hd⟩ := sec_rowMat_supp h hk
      have hn : 𝒟.near m Pt 3 {x} := (Finset.mem_filter.1 hh).2
      have hR := h.R_ge
      have hr := SecOK.range_le (𝒟 := 𝒟)
      have hL := h.L_pos
      obtain ⟨s, hs, y, hy, w, hw, hyw⟩ := (sec_near_site.1 hn).step hd (ρ' := 5 * 𝒟.R) (by linarith)
      rw [Finset.mem_singleton] at hy
      exact ⟨s, hs, z, hz, w, hw, hy ▸ hyw⟩)
    have h0 : 𝒟.holeAngle m Pt V u x a = 0 := by unfold holeAngle; exact ite_eq_right hx
    rw [h0, mul_zero]

/-- Rows farther than `5 R` from the seeds are selected. -/
lemma sec_sel_of_far {r : ℝ} (hr : 5 / 2 ≤ r) {i : Row m 𝒟.L} (hi : ¬𝒟.near m Pt r (rowCell i)) :
    𝒟.selRow m Pt i := fun s hs hn => hi (sec_near_mono hr ⟨s, hs, hn⟩)

/-- **The rows of a full sector.** -/
theorem sec_rows_exponent (h : 𝒟.SecOK) {u : TorusConfig M (m * 𝒟.L)} {Z : Field M m 𝒟.L}
    (hg : 𝒟.SecGood m Pt V tag (𝒟.spins m Pt V u Z)) :
    𝒟.b * 𝒟.secRows m V tag (𝒟.spins m Pt V u Z) =
      𝒟.b * (𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V (𝒟.spins m Pt V u Z) tag Pt -
          𝒟.model.selectedSquares m 𝒟.R V (𝒟.ang m Pt V u Z) Pt Pt) +
        𝒟.b / 2 * (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then
          ∑ a, 𝒟.statRow m Pt V u i a ^ 2 else 0) +
        (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 5 (rowCell i) then 0 else
          𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) (.inl i)) +
        (∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
          𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) (.inr (.inl E))) +
        (∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
          𝒟.defectAt m 𝒟.t' V (𝒟.spins m Pt V u Z) tag E) +
        (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then 0 else
          𝒟.vertexAt m V (𝒟.mean m Pt V u) (𝒟.ang m Pt V u Z) (𝒟.spins m Pt V u Z) (.inr (.inr (.inl i)))) +
        (∑ x, Real.sqrt 𝒟.b * ∑ a, Z (x, a) *
          if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt V u) x a) +
        1 / 2 * ∑ x, ∑ y, 𝒟.quadMat m Pt x y * ∑ a, Z (x, a) * Z (y, a) := by
  set q := 𝒟.spins m Pt V u Z with hq
  set ξ := 𝒟.ang m Pt V u Z with hξ
  set μ := 𝒟.mean m Pt V u with hμ
  -- the affine square of one row
  let sq : Row m 𝒟.L → ℝ := fun i => ∑ a, (𝒟.linRow m ξ i a + 𝒟.affRow m V i a) ^ 2
  have hsquare := sec_gauss_square (Pt := Pt) (V := V) h.b_pos u Z
  have hsel : ∑ i, ∑ a, (if 𝒟.selRow m Pt i then (𝒟.linRow m ξ i a + 𝒟.affRow m V i a) ^ 2 else 0) =
      ∑ i, if 𝒟.selRow m Pt i then sq i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [sq]
  rw [← hξ, hsel] at hsquare
  -- the selected squares of the core and the squares of the free rows
  have hsplit : 𝒟.b / 2 * (∑ i, if 𝒟.selRow m Pt i then sq i else 0) =
      𝒟.b * 𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt +
        ∑ i, if 𝒟.near m Pt 5 (rowCell i) then 0 else 𝒟.b / 2 * sq i := by
    have h1 : 𝒟.model.selectedSquares m 𝒟.R V ξ Pt Pt =
        ∑ i : Row m 𝒟.L, if 𝒟.near m Pt 5 (rowCell i) ∧ 𝒟.selRow m Pt i then sq i / 2 else 0 := by
      rw [Fintype.sum_sum_type]
      unfold StepModel.selectedSquares
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ => sec_ite_eq Iff.rfl rfl rfl)
        (Finset.sum_congr rfl fun o _ => sec_ite_eq Iff.rfl rfl rfl)
    rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hn : 𝒟.near m Pt 5 (rowCell i)
    · by_cases hs : 𝒟.selRow m Pt i
      · rw [ite_eq_left hs, ite_eq_left ⟨hn, hs⟩, ite_eq_left hn]; ring
      · rw [ite_eq_right hs, ite_eq_right (fun hc => hs hc.2), ite_eq_left hn]; ring
    · rw [ite_eq_left (sec_sel_of_far (by norm_num) hn), ite_eq_right (fun hc => hn hc.1), ite_eq_right hn]; ring
  -- free fine and observation rows
  have hfree : (∑ f : FineRow m 𝒟.L, if 𝒟.near m Pt 5 (rowCell (.inl f : Row m 𝒟.L)) then 0 else
        𝒟.b * 𝒟.model.rowF m 𝒟.d0 𝒟.t 𝒟.t' V q f) +
      (∑ o : ObsRow m, if 𝒟.near m Pt 5 (rowCell (.inr o : Row m 𝒟.L)) then 0 else
        𝒟.b * 𝒟.model.rowB m 𝒟.t' V q tag o) =
      (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 5 (rowCell i) then 0 else 𝒟.vertexAt m V μ ξ q (.inl i)) +
        ∑ i, if 𝒟.near m Pt 5 (rowCell i) then 0 else 𝒟.b / 2 * sq i := by
    rw [← Finset.sum_add_distrib, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hn : 𝒟.near m Pt 5 (rowCell (.inl f : Row m 𝒟.L))
      · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn, add_zero]
      · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, hg.rowF_eq h hn]
        change _ = 𝒟.b / 2 * (_ - sq (.inl f)) + _
        ring
    · refine Finset.sum_congr rfl fun o _ => ?_
      by_cases hn : 𝒟.near m Pt 5 (rowCell (.inr o : Row m 𝒟.L))
      · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn, add_zero]
      · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, hg.rowB_eq h hn]
        change _ = 𝒟.b / 2 * (_ - sq (.inr o)) + _
        ring
  -- free coarse rows
  have hcoarse : (∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
        𝒟.b * (𝒟.model.rowC m 𝒟.d0 𝒟.t' V E + 𝒟.model.rowU m 𝒟.t' V q tag E + 𝒟.model.rowN m 𝒟.t' V E)) =
      (∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
        𝒟.vertexAt m V μ ξ q (.inr (.inl E))) +
      ∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
        𝒟.defectAt m 𝒟.t' V q tag E := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun E _ => ?_
    split_ifs
    · simp
    · unfold defectAt vertexAt
      ring
  -- the rows owned by the core
  have hrows : 𝒟.b * 𝒟.secRows m V tag q = 𝒟.b * 𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V q tag Pt +
      ((∑ f : FineRow m 𝒟.L, if 𝒟.near m Pt 5 (rowCell (.inl f : Row m 𝒟.L)) then 0 else
        𝒟.b * 𝒟.model.rowF m 𝒟.d0 𝒟.t 𝒟.t' V q f) +
      (∑ o : ObsRow m, if 𝒟.near m Pt 5 (rowCell (.inr o : Row m 𝒟.L)) then 0 else
        𝒟.b * 𝒟.model.rowB m 𝒟.t' V q tag o)) +
      ∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then 0 else
        𝒟.b * (𝒟.model.rowC m 𝒟.d0 𝒟.t' V E + 𝒟.model.rowU m 𝒟.t' V q tag E + 𝒟.model.rowN m 𝒟.t' V E) := by
    have h1 : 𝒟.model.assignedRows m 𝒟.d0 𝒟.t 𝒟.t' 𝒟.R V q tag Pt =
        (∑ f : FineRow m 𝒟.L, if 𝒟.near m Pt 5 (rowCell (.inl f : Row m 𝒟.L)) then
          𝒟.model.rowF m 𝒟.d0 𝒟.t 𝒟.t' V q f else 0) +
        (∑ o : ObsRow m, if 𝒟.near m Pt 5 (rowCell (.inr o : Row m 𝒟.L)) then
          𝒟.model.rowB m 𝒟.t' V q tag o else 0) +
        ∑ E : CoarseRow m, if 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)) then
          𝒟.model.rowC m 𝒟.d0 𝒟.t' V E + 𝒟.model.rowU m 𝒟.t' V q tag E + 𝒟.model.rowN m 𝒟.t' V E else 0 := by
      unfold StepModel.assignedRows
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun f _ => sec_ite_eq Iff.rfl rfl rfl)
        (Finset.sum_congr rfl fun o _ => sec_ite_eq Iff.rfl rfl rfl))
        (Finset.sum_congr rfl fun E _ => sec_ite_eq Iff.rfl rfl rfl)
    have h2 : ∀ {ι : Type} [Fintype ι] (p : ι → Prop) (F : ι → ℝ),
        𝒟.b * ∑ i, F i = 𝒟.b * (∑ i, if p i then F i else 0) + ∑ i, if p i then 0 else 𝒟.b * F i := by
      intro ι _ p F
      rw [sec_sum_split p F, mul_add]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    unfold secRows
    rw [h1, mul_add, mul_add, h2 (fun f => 𝒟.near m Pt 5 (rowCell (.inl f : Row m 𝒟.L))),
      h2 (fun o => 𝒟.near m Pt 5 (rowCell (.inr o : Row m 𝒟.L))),
      h2 (fun E : CoarseRow m => 𝒟.near m Pt 5 (blockSites m 𝒟.L (coarseTurn m E.1 E.2.2)))]
    ring
  -- the stationary squares
  have hstat : 𝒟.b / 2 * (∑ i, ∑ a, 𝒟.statRow m Pt V u i a ^ 2) =
      𝒟.b / 2 * (∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then ∑ a, 𝒟.statRow m Pt V u i a ^ 2 else 0) +
      ∑ i : Row m 𝒟.L, if 𝒟.near m Pt 8 (rowCell i) then 0 else
        𝒟.vertexAt m V μ ξ q (.inr (.inr (.inl i))) := by
    rw [sec_sum_split (fun i : Row m 𝒟.L => 𝒟.near m Pt 8 (rowCell i)), mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hn : 𝒟.near m Pt 8 (rowCell i)
    · rw [ite_eq_left hn, ite_eq_left hn, mul_zero]
    · rw [ite_eq_right hn, ite_eq_right hn]
      have h1 : ∀ a, 𝒟.statRow m Pt V u i a = 𝒟.linRow m μ i a + 𝒟.affRow m V i a := by
        intro a
        unfold statRow
        rw [ite_eq_left (sec_sel_of_far (by norm_num) hn),
          sec_linRow_hole h u (fun hc => hn (sec_near_mono (by norm_num) hc))]
        ring
      simp_rw [h1]
      rcases i with f | o <;> rfl
  rw [hrows, hfree, hcoarse]
  linarith [hsquare, hsplit, hstat]

/-! ### The regular part -/

lemma sec_chordCut_one {t r : ℝ} (ht : 0 < t) (hr0 : 0 ≤ r) (hr : r ≤ t / 2) : chordCut t r = 1 := by
  unfold chordCut
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : r ^ 2 / t ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- Bonds of an unfolded configuration are bonds on the torus. -/
lemma sec_latBondChord (n : ℕ) [NeZero n] (q : TorusConfig M n) (x : TorusSite n) (e : LatticeBond) :
    latBondChord M (anchoredCfg q x) e = torusBondChord M n q (x + projTorus n e.1, e.2) := by
  rcases e with ⟨z, d⟩
  unfold latBondChord anchoredCfg latBondTip torusBondChord torusEdgeChord
  cases d
  · simp only [Bool.false_eq_true, ite_false]
    congr 2
    rw [add_assoc]; congr 1
    ext <;> simp [projTorus, stepX]
  · simp only [ite_true]
    congr 2
    rw [add_assoc]; congr 1
    ext <;> simp [projTorus, stepY]

/-- On a full sector the gate of a lattice graph is its hard mask. -/
lemma sec_latGate (h : 𝒟.SecOK) (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2)
    (x : TorusSite (m * 𝒟.L)) (X : Finset LatticeSite) :
    𝒟.latGate m Pt q x X = if GoodOn M 𝒟.t X (anchoredCfg q x) then 1 else 0 := by
  unfold latGate
  by_cases hs : ∃ e : LatticeBond, e.1 ∈ X ∧ latBondTip e ∈ X ∧ 𝒟.inSeed m Pt (x + projTorus (m * 𝒟.L) e.1, e.2)
  · exact ite_eq_left hs
  · rw [ite_eq_right hs]
    have h1 : ∀ e : LatticeBond, e.1 ∈ X → latBondTip e ∈ X → latBondChord M (anchoredCfg q x) e ≤ 𝒟.t / 2 := by
      intro e h1 h2
      rw [sec_latBondChord]
      exact hg _ fun hc => hs ⟨e, h1, h2, hc⟩
    rw [ite_eq_left (show GoodOn M 𝒟.t X (anchoredCfg q x) from fun e h2 h3 =>
      (h1 e h2 h3).trans (by linarith [h.t_pos]))]
    unfold latCut
    refine Finset.prod_eq_one fun e he => ?_
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he
    exact sec_chordCut_one h.t_pos (Real.sqrt_nonneg _) (h1 e (Finset.mem_product.1 h2).1 h3)

/-- On a full sector the gate of a graph on the torus is its hard mask. -/
lemma sec_torGate (h : 𝒟.SecOK) (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2)
    (X : Finset (TorusSite (m * 𝒟.L))) :
    𝒟.torGate m Pt q X = if GoodOnTorus M (m * 𝒟.L) 𝒟.t X q then 1 else 0 := by
  unfold torGate
  by_cases hs : ∃ e : TorusBond (m * 𝒟.L), bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X ∧ 𝒟.inSeed m Pt e
  · exact ite_eq_left hs
  · rw [ite_eq_right hs]
    have h1 : ∀ e : TorusBond (m * 𝒟.L), bondEnd1 e ∈ X → bondEnd2 e ∈ X →
        torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2 := fun e h1 h2 => hg _ fun hc => hs ⟨e, h1, h2, hc⟩
    rw [ite_eq_left (show GoodOnTorus M (m * 𝒟.L) 𝒟.t X q from fun e h2 h3 =>
      (h1 e h2 h3).trans (by linarith [h.t_pos]))]
    unfold torCut
    refine Finset.prod_eq_one fun e he => ?_
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 he
    exact sec_chordCut_one h.t_pos (Real.sqrt_nonneg _) (h1 e h2 h3)

/-- On a full sector the gate of an input tail is its mask. -/
lemma sec_inTail (h : 𝒟.SecOK) (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2)
    (f : FineRow m 𝒟.L) (J : Finset (TorusSite (m * 𝒟.L))) (far : Bool) :
    𝒟.inTailAt m Pt q f J far = 𝒟.secInTail m q f J far := by
  have hiff : (2 ≤ (f.2.1 : ℕ) ∧ ((∃ e, 𝒟.inSeed m Pt e ∧
      SeedWithin m 𝒟.L 𝒟.R {fineTurn m 𝒟.L f.1 f.2.2} (.inl e)) → 𝒟.model.fineMask m 𝒟.t q f)) ↔
      (2 ≤ (f.2.1 : ℕ) ∧ 𝒟.model.fineMask m 𝒟.t q f) := by
    refine and_congr_right fun _ => ⟨fun himp => ?_, fun hm _ => hm⟩
    by_cases hs : ∃ e, 𝒟.inSeed m Pt e ∧ SeedWithin m 𝒟.L 𝒟.R {fineTurn m 𝒟.L f.1 f.2.2} (.inl e)
    · exact himp hs
    · exact SecGood.fine_mask h hg hs
  unfold inTailAt secInTail
  by_cases hc : 2 ≤ (f.2.1 : ℕ) ∧ 𝒟.model.fineMask m 𝒟.t q f
  · rw [ite_eq_left hc, ite_eq_left (hiff.2 hc)]
  · rw [ite_eq_right hc, ite_eq_right fun hc' => hc (hiff.1 hc')]

/-- Away from the seeds the list masks hold up to the path length `R`. -/
lemma sec_list_vertex (h : 𝒟.SecOK) (hg : ∀ e, ¬𝒟.inSeed m Pt e → torusBondChord M (m * 𝒟.L) q e ≤ 𝒟.t / 2)
    (μ ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) {x : TorusSite (m * 𝒟.L)} (hx : ¬𝒟.near m Pt 14 {x}) :
    𝒟.vertexAt m V μ ξ q (.inr (.inr (.inr (.inl x)))) = 𝒟.secList m q x := by
  have hmask : 𝒟.model.listCut = ballMask M 𝒟.t 𝒟.R (anchoredCfg q x) := by
    funext p
    refine propext ⟨fun hp => ⟨hp, fun e h1 h2 => ?_⟩, fun hp => hp.1⟩
    have hp' : p ≤ 𝒟.R := hp
    rw [sec_latBondChord]
    refine (hg _ (sec_not_seed fun hn => hx ?_)).trans (by linarith [h.t_pos])
    have hrad : listMaskRad 𝒟.R p ≤ 8 * 𝒟.R := by
      unfold listMaskRad
      have : ⌈p⌉₊ ≤ 𝒟.R := Nat.ceil_le.2 hp'
      omega
    have h3 : |e.1.1| + |e.1.2| ≤ ((listMaskRad 𝒟.R p : ℕ) : ℤ) := (mem_latticeBall_iff _ _).1 h1
    have h4 := torusSiteDist_proj_le (n := m * 𝒟.L) x e.1 (0, 0)
    have h5 : x + projTorus (m * 𝒟.L) (0, 0) = x := by
      have : projTorus (m * 𝒟.L) (0, 0) = 0 := by ext <;> simp [projTorus]
      rw [this, add_zero]
    rw [h5] at h4
    have h6 : latDistNat e.1 (0, 0) ≤ 8 * 𝒟.R := by
      refine le_trans ?_ hrad
      rw [← latDistNat_le_iff]
      simpa using h3
    have h7 : torusL1Dist (m * 𝒟.L) (x + projTorus (m * 𝒟.L) e.1) x ≤ 8 * 𝒟.R := by
      rw [torusL1Dist_eq_cast]; exact_mod_cast h4.trans h6
    exact sec_near_site.2 (hn.step h7 (by linarith [h.R_pos]))
  unfold vertexAt secList
  rw [hmask]

end GasData

end PCMMassGap
