-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.TransverseBoundNoise
public import PCMMassGap.Proofs.ConcreteCellHigherDerivs29
public import PCMMassGap.Proofs.ConcreteHessianOrder1AndRes29

/-!
# Bounds on one small cell in terms of scalar cell functions

`CellBd f N O` says that on the cell `c` the pair of scalar functions `f` is bounded by `N c`, and
that its oscillation and its lattice increments (multiplied by the cell side `R`) are bounded by
`O c`. All bounds of the row 29 files that are used in the transverse estimate are restated for
fields `f · A`, with one constant depending on the group only and one factor `Q ^ 3`, where
`Q = (1 + β d) (1 + log (2 + R))`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- A staggered norm of a field with one colour and scalar coefficients. -/
lemma stag_scalar_le {N : ℕ} (R : ℕ) (g₁ g₂ : LatticeSite → ℝ) (A : Matrix (Fin N) (Fin N) ℂ)
    {V D : ℝ} (hV : 0 ≤ V) (hD : 0 ≤ D)
    (h1 : ∀ p ∈ cellHorizEdges R, |g₁ p| ≤ V) (h2 : ∀ p ∈ cellVertEdges R, |g₂ p| ≤ V)
    (h3 : ∀ p ∈ validGridNeighbors (cellHorizEdges R) (1, 0), (R : ℝ) * |g₁ (p.1 + 1, p.2) - g₁ p| ≤ D)
    (h4 : ∀ p ∈ validGridNeighbors (cellHorizEdges R) (0, 1), (R : ℝ) * |g₁ (p.1, p.2 + 1) - g₁ p| ≤ D)
    (h5 : ∀ p ∈ validGridNeighbors (cellVertEdges R) (1, 0), (R : ℝ) * |g₂ (p.1 + 1, p.2) - g₂ p| ≤ D)
    (h6 : ∀ p ∈ validGridNeighbors (cellVertEdges R) (0, 1), (R : ℝ) * |g₂ (p.1, p.2 + 1) - g₂ p| ≤ D) :
    staggeredCellC1Norm R (fun p => ((g₁ p : ℝ) : ℂ) • A) (fun p => ((g₂ p : ℝ) : ℂ) • A) ≤
      Real.sqrt (frobNormSq A) * (2 * V + 4 * D) := by
  have hA := Real.sqrt_nonneg (frobNormSq A)
  have hsc : ∀ r : ℝ, Real.sqrt (frobNormSq (((r : ℝ) : ℂ) • A)) = |r| * Real.sqrt (frobNormSq A) := by
    intro r
    have hsq : frobNormSq (((r : ℝ) : ℂ) • A) = r ^ 2 * frobNormSq A := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  have hsub : ∀ r s : ℝ, ((r : ℝ) : ℂ) • A - ((s : ℝ) : ℂ) • A = (((r - s : ℝ) : ℝ) : ℂ) • A := by
    intro r s; rw [← sub_smul, Complex.ofReal_sub]
  have hsup : ∀ (s : Finset LatticeSite) (f : LatticeSite → ℝ) (B : ℝ), 0 ≤ B → (∀ a ∈ s, f a ≤ B) →
      finsetSupNonneg s f ≤ B := fun s f B hB hf => by
    unfold finsetSupNonneg; split_ifs with hne
    · exact max_le hB (Finset.sup'_le hne _ hf)
    · exact hB
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hval : ∀ (s : Finset LatticeSite) (g : LatticeSite → ℝ), (∀ p ∈ s, |g p| ≤ V) →
      finsetSupNonneg s (fun p => Real.sqrt (frobNormSq (((g p : ℝ) : ℂ) • A))) ≤
        V * Real.sqrt (frobNormSq A) := fun s g hg =>
    hsup _ _ _ (mul_nonneg hV hA) fun p hp => by
      rw [hsc]; exact mul_le_mul_of_nonneg_right (hg p hp) hA
  have hdif : ∀ (s : Finset LatticeSite) (g g' : LatticeSite → ℝ),
      (∀ p ∈ s, (R : ℝ) * |g' p - g p| ≤ D) →
      (R : ℝ) * finsetSupNonneg s
        (fun p => Real.sqrt (frobNormSq (((g' p : ℝ) : ℂ) • A - ((g p : ℝ) : ℂ) • A))) ≤
        D * Real.sqrt (frobNormSq A) := by
    intro s g g' hg
    rcases eq_or_lt_of_le hR0 with h0 | hpos
    · rw [← h0, zero_mul]; exact mul_nonneg hD hA
    · rw [← le_div_iff₀' hpos]
      refine hsup _ _ _ (by positivity) fun p hp => ?_
      rw [hsub, hsc, le_div_iff₀' hpos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg p hp) hA
  have e1 := hval _ g₁ h1
  have e2 := hval _ g₂ h2
  have e3 := hdif _ g₁ (fun p => g₁ (p.1 + 1, p.2)) h3
  have e4 := hdif _ g₁ (fun p => g₁ (p.1, p.2 + 1)) h4
  have e5 := hdif _ g₂ (fun p => g₂ (p.1 + 1, p.2)) h5
  have e6 := hdif _ g₂ (fun p => g₂ (p.1, p.2 + 1)) h6
  unfold staggeredCellC1Norm
  rw [mul_add, mul_add, mul_add]
  linarith

namespace TBCell

variable {M : PCMGroupRep} (X : TBCell M)

/-- Bounds of a pair of scalar functions on the small cells: size `N c`, oscillation and scaled
lattice increments `O c`. -/
structure CellBd (f : Fin 2 → ℝ → ℝ → ℝ) (N O : Fin X.L × Fin X.L → ℝ) : Prop where
  N0 : ∀ c, 0 ≤ N c
  O0 : ∀ c, 0 ≤ O c
  val : ∀ c μ (x y : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    |f μ ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L)| ≤ N c
  osc : ∀ c μ (x y : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    |f μ ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L) -
      f μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ))| ≤ O c
  stepx : ∀ c μ (x y : ℝ), 0 ≤ x → x + 1 / X.R ≤ 1 → 0 ≤ y → y ≤ 1 →
    (X.R : ℝ) * |f μ ((c.1.1 : ℝ) / (X.L : ℝ) + (x + 1 / X.R) / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L) -
      f μ ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L)| ≤ O c
  stepy : ∀ c μ (x y : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ y → y + 1 / X.R ≤ 1 →
    (X.R : ℝ) * |f μ ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + (y + 1 / X.R) / X.L) -
      f μ ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L)| ≤ O c

lemma CellBd.corner {X : TBCell M} {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin X.L × Fin X.L → ℝ}
    (h : X.CellBd f N O) (c : Fin X.L × Fin X.L) (μ : Fin 2) :
    |f μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ))| ≤ N c := by
  have := h.val c μ 0 0 le_rfl zero_le_one le_rfl zero_le_one
  simpa using this

/-- Products of cell bounded functions. -/
lemma CellBd.mul {X : TBCell M} {f g : Fin 2 → ℝ → ℝ → ℝ} {N O N' O' : Fin X.L × Fin X.L → ℝ}
    (hf : X.CellBd f N O) (hg : X.CellBd g N' O') :
    X.CellBd (fun μ x y => f μ x y * g μ x y) (fun c => N c * N' c)
      (fun c => O c * N' c + N c * O' c) := by
  have hR := X.R_pos
  have hstep : ∀ a b a' b' N O N' O' : ℝ, |b| ≤ N → |a'| ≤ N' →
      (X.R : ℝ) * |a - b| ≤ O → (X.R : ℝ) * |a' - b'| ≤ O' →
      (X.R : ℝ) * |a * a' - b * b'| ≤ O * N' + N * O' := by
    intro a b a' b' N O N' O' hb ha' h1 h2
    have e : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
    have h3 := abs_add_le ((a - b) * a') (b * (a' - b'))
    rw [abs_mul, abs_mul] at h3
    have h0 : 0 ≤ (X.R : ℝ) * |a - b| := by positivity
    have h0' : 0 ≤ (X.R : ℝ) * |a' - b'| := by positivity
    have hN0 : 0 ≤ N := (abs_nonneg _).trans hb
    have h4 : (X.R : ℝ) * |a - b| * |a'| ≤ O * N' :=
      mul_le_mul h1 ha' (abs_nonneg _) (h0.trans h1)
    have h5 : |b| * ((X.R : ℝ) * |a' - b'|) ≤ N * O' := mul_le_mul hb h2 h0' hN0
    rw [e]
    calc (X.R : ℝ) * |(a - b) * a' + b * (a' - b')|
        ≤ (X.R : ℝ) * (|a - b| * |a'| + |b| * |a' - b'|) := mul_le_mul_of_nonneg_left h3 hR.le
      _ = (X.R : ℝ) * |a - b| * |a'| + |b| * ((X.R : ℝ) * |a' - b'|) := by ring
      _ ≤ _ := add_le_add h4 h5
  refine ⟨fun c => mul_nonneg (hf.N0 c) (hg.N0 c), fun c => add_nonneg (mul_nonneg (hf.O0 c) (hg.N0 c))
    (mul_nonneg (hf.N0 c) (hg.O0 c)), ?_, ?_, ?_, ?_⟩
  · intro c μ x y hx hx1 hy hy1
    rw [abs_mul]
    exact mul_le_mul (hf.val c μ x y hx hx1 hy hy1) (hg.val c μ x y hx hx1 hy hy1) (abs_nonneg _) (hf.N0 c)
  · intro c μ x y hx hx1 hy hy1
    have h1 := hf.osc c μ x y hx hx1 hy hy1
    have h2 := hg.osc c μ x y hx hx1 hy hy1
    have h3 := hf.corner c μ
    have h4 := hg.val c μ x y hx hx1 hy hy1
    set a := f μ ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L)
    set b := f μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ))
    set a' := g μ ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L)
    set b' := g μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ))
    have e : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul h1 h4 (abs_nonneg _) (hf.O0 c))
      (mul_le_mul h3 h2 (abs_nonneg _) (hf.N0 c))
  · intro c μ x y hx hx1 hy hy1
    have hR0 : (0 : ℝ) ≤ 1 / X.R := by positivity
    exact hstep _ _ _ _ _ _ _ _ (hf.val c μ x y hx (by linarith) hy hy1)
      (hg.val c μ (x + 1 / X.R) y (by linarith) hx1 hy hy1)
      (hf.stepx c μ x y hx hx1 hy hy1) (hg.stepx c μ x y hx hx1 hy hy1)
  · intro c μ x y hx hx1 hy hy1
    have hR0 : (0 : ℝ) ≤ 1 / X.R := by positivity
    exact hstep _ _ _ _ _ _ _ _ (hf.val c μ x y hx hx1 hy (by linarith))
      (hg.val c μ x (y + 1 / X.R) hx hx1 (by linarith) hy1)
      (hf.stepy c μ x y hx hx1 hy hy1) (hg.stepy c μ x y hx hx1 hy hy1)

/-- Horizontal midpoints of the cell `c` in cell coordinates. -/
lemma mid_eq₁ (c : Fin X.L × Fin X.L) (q : LatticeSite) :
    (((subcellShiftSite X.R c q).1 : ℝ) + 1 / 2) / (X.S : ℝ) =
        (c.1.1 : ℝ) / (X.L : ℝ) + (((q.1 : ℝ) + 1 / 2) / X.R) / X.L ∧
      ((subcellShiftSite X.R c q).2 : ℝ) / (X.S : ℝ) =
        (c.2.1 : ℝ) / (X.L : ℝ) + ((q.2 : ℝ) / X.R) / X.L := by
  have hR := X.R_pos.ne'; have hL := X.L_pos.ne'
  rw [X.S_cast]
  constructor <;> · simp only [subcellShiftSite]; push_cast; field_simp; try ring

/-- Vertical midpoints of the cell `c` in cell coordinates. -/
lemma mid_eq₂ (c : Fin X.L × Fin X.L) (q : LatticeSite) :
    ((subcellShiftSite X.R c q).1 : ℝ) / (X.S : ℝ) =
        (c.1.1 : ℝ) / (X.L : ℝ) + ((q.1 : ℝ) / X.R) / X.L ∧
      (((subcellShiftSite X.R c q).2 : ℝ) + 1 / 2) / (X.S : ℝ) =
        (c.2.1 : ℝ) / (X.L : ℝ) + (((q.2 : ℝ) + 1 / 2) / X.R) / X.L := by
  have hR := X.R_pos.ne'; have hL := X.L_pos.ne'
  rw [X.S_cast]
  constructor <;> · simp only [subcellShiftSite]; push_cast; field_simp; try ring

private lemma half_mem {R : ℕ} (hR : (0 : ℝ) < R) {k : ℤ} (h0 : 0 ≤ k) (h1 : k < R) :
    0 ≤ ((k : ℝ) + 1 / 2) / R ∧ ((k : ℝ) + 1 / 2) / R ≤ 1 := by
  have h0' : (0 : ℝ) ≤ k := by exact_mod_cast h0
  have h1' : (k : ℝ) + 1 ≤ R := by exact_mod_cast h1
  exact ⟨by positivity, (div_le_one hR).mpr (by linarith)⟩

private lemma int_mem {R : ℕ} (hR : (0 : ℝ) < R) {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ R) :
    0 ≤ (k : ℝ) / R ∧ (k : ℝ) / R ≤ 1 := by
  have h0' : (0 : ℝ) ≤ k := by exact_mod_cast h0
  have h1' : (k : ℝ) ≤ R := by exact_mod_cast h1
  exact ⟨by positivity, (div_le_one hR).mpr h1'⟩

/-- The staggered norm of a field `(g - r) · A` on one cell, where `r` is a constant per direction. -/
private lemma stag_aux {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin X.L × Fin X.L → ℝ}
    (hf : X.CellBd f N O) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (c : Fin X.L × Fin X.L)
    (r : Fin 2 → ℝ) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ μ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      |f μ ((c.1.1 : ℝ) / (X.L : ℝ) + x / X.L) ((c.2.1 : ℝ) / (X.L : ℝ) + y / X.L) - r μ| ≤ V) :
    staggeredCellC1Norm X.R
      (fun q => ((f 0 ((((subcellShiftSite X.R c q).1 : ℝ) + 1 / 2) / (X.S : ℝ))
        (((subcellShiftSite X.R c q).2 : ℝ) / (X.S : ℝ)) - r 0 : ℝ) : ℂ) • A)
      (fun q => ((f 1 (((subcellShiftSite X.R c q).1 : ℝ) / (X.S : ℝ))
        ((((subcellShiftSite X.R c q).2 : ℝ) + 1 / 2) / (X.S : ℝ)) - r 1 : ℝ) : ℂ) • A) ≤
      Real.sqrt (frobNormSq A) * (2 * V + 4 * O c) := by
  have hR := X.R_pos
  have hsh : ∀ t : ℝ, (t + 1) / (X.R : ℝ) = t / X.R + 1 / X.R := fun t => add_div _ _ _
  refine stag_scalar_le X.R _ _ A hV0 (hf.O0 c) ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_Ico] at h1; rw [Finset.mem_Icc] at h2
    have e1 := half_mem hR h1.1 h1.2
    have e2 := int_mem hR h2.1 h2.2
    rw [(X.mid_eq₁ c p).1, (X.mid_eq₁ c p).2]
    exact hV 0 _ _ e1.1 e1.2 e2.1 e2.2
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ico] at h2
    have e1 := int_mem hR h1.1 h1.2
    have e2 := half_mem hR h2.1 h2.2
    rw [(X.mid_eq₂ c p).1, (X.mid_eq₂ c p).2]
    exact hV 1 _ _ e1.1 e1.2 e2.1 e2.2
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
    obtain ⟨h1', _⟩ := Finset.mem_product.mp hp2
    rw [Finset.mem_Ico] at h1 h1'; rw [Finset.mem_Icc] at h2
    have e1 := half_mem hR h1.1 h1.2
    have e1' := half_mem hR h1'.1 h1'.2
    have e2 := int_mem hR h2.1 h2.2
    rw [sub_sub_sub_cancel_right, (X.mid_eq₁ c p).1, (X.mid_eq₁ c p).2,
      (X.mid_eq₁ c (p.1 + 1, p.2)).1, (X.mid_eq₁ c (p.1 + 1, p.2)).2]
    have e3 : (((p.1 + 1 : ℤ) : ℝ) + 1 / 2) / (X.R : ℝ) = ((p.1 : ℝ) + 1 / 2) / X.R + 1 / X.R := by
      push_cast; rw [← hsh]; ring
    simp only at e1' ⊢
    rw [e3] at e1' ⊢
    exact hf.stepx c 0 _ _ e1.1 e1'.2 e2.1 e2.2
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
    obtain ⟨_, h2'⟩ := Finset.mem_product.mp hp2
    rw [Finset.mem_Ico] at h1; rw [Finset.mem_Icc] at h2 h2'
    have e1 := half_mem hR h1.1 h1.2
    have e2 := int_mem hR h2.1 h2.2
    have e2' := int_mem hR h2'.1 h2'.2
    rw [sub_sub_sub_cancel_right, (X.mid_eq₁ c p).1, (X.mid_eq₁ c p).2,
      (X.mid_eq₁ c (p.1, p.2 + 1)).1, (X.mid_eq₁ c (p.1, p.2 + 1)).2]
    have e3 : ((p.2 + 1 : ℤ) : ℝ) / (X.R : ℝ) = (p.2 : ℝ) / X.R + 1 / X.R := by
      push_cast; rw [← hsh]
    simp only at e2' ⊢
    rw [e3] at e2' ⊢
    exact hf.stepy c 0 _ _ e1.1 e1.2 e2.1 e2'.2
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
    obtain ⟨h1', _⟩ := Finset.mem_product.mp hp2
    rw [Finset.mem_Icc] at h1 h1'; rw [Finset.mem_Ico] at h2
    have e1 := int_mem hR h1.1 h1.2
    have e1' := int_mem hR h1'.1 h1'.2
    have e2 := half_mem hR h2.1 h2.2
    rw [sub_sub_sub_cancel_right, (X.mid_eq₂ c p).1, (X.mid_eq₂ c p).2,
      (X.mid_eq₂ c (p.1 + 1, p.2)).1, (X.mid_eq₂ c (p.1 + 1, p.2)).2]
    have e3 : ((p.1 + 1 : ℤ) : ℝ) / (X.R : ℝ) = (p.1 : ℝ) / X.R + 1 / X.R := by
      push_cast; rw [← hsh]
    simp only at e1' ⊢
    rw [e3] at e1' ⊢
    exact hf.stepx c 1 _ _ e1.1 e1'.2 e2.1 e2.2
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
    obtain ⟨_, h2'⟩ := Finset.mem_product.mp hp2
    rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ico] at h2 h2'
    have e1 := int_mem hR h1.1 h1.2
    have e2 := half_mem hR h2.1 h2.2
    have e2' := half_mem hR h2'.1 h2'.2
    rw [sub_sub_sub_cancel_right, (X.mid_eq₂ c p).1, (X.mid_eq₂ c p).2,
      (X.mid_eq₂ c (p.1, p.2 + 1)).1, (X.mid_eq₂ c (p.1, p.2 + 1)).2]
    have e3 : (((p.2 + 1 : ℤ) : ℝ) + 1 / 2) / (X.R : ℝ) = ((p.2 : ℝ) + 1 / 2) / X.R + 1 / X.R := by
      push_cast; rw [← hsh]; ring
    simp only at e2' ⊢
    rw [e3] at e2' ⊢
    exact hf.stepy c 1 _ _ e1.1 e1.2 e2.1 e2'.2

/-- The staggered norm of the field `f · A` on one cell. -/
lemma stag_le {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin X.L × Fin X.L → ℝ}
    (hf : X.CellBd f N O) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (c : Fin X.L × Fin X.L) :
    staggeredCellC1Norm X.R (fun q => X.edge₁ A (f 0) (subcellShiftSite X.R c q))
      (fun q => X.edge₂ A (f 1) (subcellShiftSite X.R c q)) ≤
      Real.sqrt (frobNormSq A) * (2 * N c + 4 * O c) := by
  have h := X.stag_aux hf A c (fun _ => 0) (hf.N0 c) fun μ x y hx hx1 hy hy1 => by
    rw [sub_zero]; exact hf.val c μ x y hx hx1 hy hy1
  simp only [sub_zero] at h
  exact h

/-- The colour `A` is recovered from its coordinates at a corner. -/
lemma linComb_anc {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie)
    (f : Fin 2 → ℝ → ℝ → ℝ) (c : Fin X.L × Fin X.L) :
    linCombPair X.T (X.anc A f c) =
      (((f 0 ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) : ℝ) : ℂ) • A,
       ((f 1 ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)) : ℝ) : ℂ) • A) := by
  have hexp : A = ∑ b : Fin M.dim, ((frobInner (X.T b) A : ℝ) : ℂ) • X.T b := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨a, rfl⟩
      symm; rw [Finset.sum_eq_single a]
      · simp [X.horth a a]
      · intro b _ hba; simp [X.horth b a, hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · symm; refine Finset.sum_eq_zero fun a _ => ?_
      have hz : frobInner (X.T a) 0 = 0 := by unfold frobInner; simp
      simp [hz]
    · intro Y Z _ _ hY hZ
      have hadd : ∀ b, frobInner (X.T b) (Y + Z) = frobInner (X.T b) Y + frobInner (X.T b) Z := by
        intro b; unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      simp_rw [hadd]
      push_cast
      simp_rw [add_smul, Finset.sum_add_distrib]
      rw [← hY, ← hZ]
    · intro r Y _ hY
      have hsm : ∀ b, frobInner (X.T b) (r • Y) = r * frobInner (X.T b) Y := by
        intro b
        have : r • Y = ((r : ℝ) : ℂ) • Y := rfl
        rw [this]; unfold frobInner
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      simp_rw [hsm]
      push_cast
      simp_rw [mul_smul, ← Finset.smul_sum]
      rw [← hY]; rfl
  unfold linCombPair anc
  refine Prod.ext ?_ ?_
  · dsimp only
    conv_rhs => rw [hexp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast; rw [mul_smul]
  · dsimp only
    conv_rhs => rw [hexp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast; rw [mul_smul]

/-- The staggered norm of the oscillation of `f · A` on one cell. -/
lemma stag_sub_le {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin X.L × Fin X.L → ℝ}
    (hf : X.CellBd f N O) {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie)
    (c : Fin X.L × Fin X.L) :
    staggeredCellC1Norm X.R
      (fun q => X.edge₁ A (f 0) (subcellShiftSite X.R c q) - (linCombPair X.T (X.anc A f c)).1)
      (fun q => X.edge₂ A (f 1) (subcellShiftSite X.R c q) - (linCombPair X.T (X.anc A f c)).2) ≤
      Real.sqrt (frobNormSq A) * (6 * O c) := by
  have h := X.stag_aux hf A c
    (fun μ => f μ ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ))) (hf.O0 c)
    fun μ x y hx hx1 hy hy1 => hf.osc c μ x y hx hx1 hy hy1
  rw [X.linComb_anc hA f c]
  have hsub : ∀ r s : ℝ, ((r : ℝ) : ℂ) • A - ((s : ℝ) : ℂ) • A = (((r - s : ℝ) : ℝ) : ℂ) • A := by
    intro r s; rw [← sub_smul, Complex.ofReal_sub]
  simp only [edge₁, edge₂, hsub]
  refine h.trans (le_of_eq (by ring))

/-- The staggered norm of the corner value of `f · A`. -/
lemma stag_const_le {f : Fin 2 → ℝ → ℝ → ℝ} {N O : Fin X.L × Fin X.L → ℝ}
    (hf : X.CellBd f N O) {A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : A ∈ X.lie)
    (c : Fin X.L × Fin X.L) :
    staggeredCellC1Norm X.R (fun _ => (linCombPair X.T (X.anc A f c)).1)
      (fun _ => (linCombPair X.T (X.anc A f c)).2) ≤ Real.sqrt (frobNormSq A) * (2 * N c) := by
  rw [X.linComb_anc hA f c]
  have h := stag_scalar_le X.R
    (fun _ => f 0 ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ)))
    (fun _ => f 1 ((c.1.1 : ℝ) / (X.L : ℝ)) ((c.2.1 : ℝ) / (X.L : ℝ))) A (hf.N0 c) le_rfl
    (fun _ _ => hf.corner c 0) (fun _ _ => hf.corner c 1)
    (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
  simpa using h

end TBCell

end PCMMassGap
