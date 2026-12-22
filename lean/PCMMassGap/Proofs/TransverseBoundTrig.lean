-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import PCMMassGap.Proofs.TransverseBoundWeight
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval

/-!
# Fourier expansion of the cutoff and sampling bounds on cells

* `tbPsi_mul_tbMode`: the product of `ψ` with a real Fourier mode is a combination of real modes
  whose frequencies are shifted by at most `9 m`, with absolute coefficient sum at most `4`
  (TeX lines 341 to 343).
* `tbSum_majorant`: a trigonometric sum of band at most `κ L` is bounded on every cell of side
  `1 / L` by a cell function, and its oscillation on the cell by a second one, and both are square
  summable over the cells with the Parseval bound (the sampling bound used in TeX lines 521 to 534).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- The phase `2π n · z`. -/
noncomputable def tbArg (n : ℤ × ℤ) (x y : ℝ) : ℝ :=
  2 * Real.pi * ((n.1 : ℝ) * x + (n.2 : ℝ) * y)

/-- The two real modes `cos (2π n · z)` (for `false`) and `sin (2π n · z)` (for `true`). -/
noncomputable def tbMode (σ : Bool) (n : ℤ × ℤ) (x y : ℝ) : ℝ :=
  if σ then Real.sin (tbArg n x y) else Real.cos (tbArg n x y)

/-- The cutoff `ψ(z) = ∏_μ (1 - cos^{2m} (π z_μ))`. -/
noncomputable def tbPsi (m : ℕ) (x y : ℝ) : ℝ :=
  (1 - Real.cos (Real.pi * x) ^ (2 * m)) * (1 - Real.cos (Real.pi * y) ^ (2 * m))

public lemma cutoffChiReal_eq_tbPsi_sq (m : ℕ) (x y : ℝ) :
    cutoffChiReal m x y = tbPsi m x y ^ 2 := rfl

public lemma tbArg_add_left (n s : ℤ × ℤ) (x y : ℝ) :
    tbArg (n + s) x y = tbArg n x y + tbArg s x y := by
  unfold tbArg; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

public lemma tbArg_neg_left (n : ℤ × ℤ) (x y : ℝ) : tbArg (-n) x y = -tbArg n x y := by
  unfold tbArg; simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring

public lemma tbArg_add_right (n : ℤ × ℤ) (x y x' y' : ℝ) :
    tbArg n (x + x') (y + y') = tbArg n x y + tbArg n x' y' := by
  unfold tbArg; ring

public lemma abs_tbMode_le_one (σ : Bool) (n : ℤ × ℤ) (x y : ℝ) : |tbMode σ n x y| ≤ 1 := by
  unfold tbMode; split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

public lemma tbPsi_nonneg_le_one (m : ℕ) (x y : ℝ) : 0 ≤ tbPsi m x y ∧ tbPsi m x y ≤ 1 := by
  have h : ∀ t : ℝ, 0 ≤ 1 - Real.cos t ^ (2 * m) ∧ 1 - Real.cos t ^ (2 * m) ≤ 1 := by
    intro t
    have h0 : 0 ≤ Real.cos t ^ (2 * m) := by rw [pow_mul]; positivity
    have h1 : Real.cos t ^ (2 * m) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one t)
    exact ⟨by linarith, by linarith⟩
  have hx := h (Real.pi * x)
  have hy := h (Real.pi * y)
  exact ⟨mul_nonneg hx.1 hy.1, (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩

/-! ### The Fourier expansion of the cutoff -/

/-- The one-dimensional Fourier coefficients of `1 - cos^{2m} (π t)`. -/
noncomputable def tbA (m j : ℕ) : ℝ :=
  (if j = m then 1 else 0) - (Nat.choose (2 * m) j : ℝ) / (2 : ℝ) ^ (2 * m)

private lemma one_sub_cos_pow_fourier (m : ℕ) (t : ℝ) :
    1 - Real.cos (Real.pi * t) ^ (2 * m) =
      ∑ j ∈ Finset.range (2 * m + 1), tbA m j * Real.cos (2 * Real.pi * (((j : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
  rw [cos_even_pow_fourier]
  have h1 : (1 : ℝ) = ∑ j ∈ Finset.range (2 * m + 1),
      (if j = m then 1 else 0) * Real.cos (2 * Real.pi * (((j : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  conv_lhs => rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : ((2 * (j : ℤ) - 2 * (m : ℤ)) : ℝ) * (Real.pi * t) =
      2 * Real.pi * (((j : ℤ) - (m : ℤ) : ℤ) : ℝ) * t := by push_cast; ring
  unfold tbA
  rw [harg]; ring

private lemma sum_abs_tbA_le (m : ℕ) : ∑ j ∈ Finset.range (2 * m + 1), |tbA m j| ≤ 2 := by
  obtain ⟨h0, h1⟩ := cos_even_pow_fourier_weights m
  calc ∑ j ∈ Finset.range (2 * m + 1), |tbA m j|
      ≤ ∑ j ∈ Finset.range (2 * m + 1),
          ((if j = m then 1 else 0) + (Nat.choose (2 * m) j : ℝ) / (2 : ℝ) ^ (2 * m)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold tbA
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (h0 j), abs_of_nonneg (by split_ifs <;> norm_num)]
    _ = 1 + 1 := by
        rw [Finset.sum_add_distrib, h1, Finset.sum_ite_eq']
        simp; omega
    _ = 2 := by norm_num

/-- Index set of the expansion of `ψ` times a mode. -/
def tbIdx (m : ℕ) : Finset ((ℕ × ℕ) × (Bool × Bool)) :=
  (Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1)) ×ˢ Finset.univ

/-- Coefficients of the expansion of `ψ` times a mode. -/
noncomputable def tbCoef (m : ℕ) (i : (ℕ × ℕ) × (Bool × Bool)) : ℝ :=
  tbA m i.1.1 * tbA m i.1.2 / 4

/-- Frequency shifts of the expansion of `ψ` times a mode. -/
def tbShift (m : ℕ) (i : (ℕ × ℕ) × (Bool × Bool)) : ℤ × ℤ :=
  let a : ℤ := (i.1.1 : ℤ) - m
  let b : ℤ := (i.1.2 : ℤ) - m
  let v : ℤ × ℤ := (a, if i.2.1 then b else -b)
  if i.2.2 then v else -v

public lemma sum_abs_tbCoef_le (m : ℕ) : ∑ i ∈ tbIdx m, |tbCoef m i| ≤ 4 := by
  unfold tbIdx tbCoef
  rw [Finset.sum_product]
  have h : ∀ x ∈ Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1),
      ∑ _y : Bool × Bool, |tbA m x.1 * tbA m x.2 / 4| = |tbA m x.1| * |tbA m x.2| := by
    intro x _
    rw [Finset.sum_const, Finset.card_univ, abs_div, abs_mul]
    simp only [Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; push_cast; ring
  rw [Finset.sum_congr rfl h, Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2 := sum_abs_tbA_le m
  have h0 : 0 ≤ ∑ j ∈ Finset.range (2 * m + 1), |tbA m j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith

public lemma norm2Pi_tbShift_le (m : ℕ) {i : (ℕ × ℕ) × (Bool × Bool)} (hi : i ∈ tbIdx m) :
    norm2Pi (tbShift m i) ≤ 9 * m := by
  obtain ⟨h1, _⟩ := Finset.mem_product.mp hi
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp h1
  have ha' : |((i.1.1 : ℤ) - m : ℤ)| ≤ m := by
    have := Finset.mem_range.mp ha; rw [abs_le]; constructor <;> omega
  have hb' : |((i.1.2 : ℤ) - m : ℤ)| ≤ m := by
    have := Finset.mem_range.mp hb; rw [abs_le]; constructor <;> omega
  have ha2 : (((i.1.1 : ℤ) - m : ℤ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2; exact_mod_cast ha'
  have hb2 : (((i.1.2 : ℤ) - m : ℤ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2; exact_mod_cast hb'
  have hsq : ((tbShift m i).1 : ℝ) ^ 2 + ((tbShift m i).2 : ℝ) ^ 2 =
      (((i.1.1 : ℤ) - m : ℤ) : ℝ) ^ 2 + (((i.1.2 : ℤ) - m : ℤ) : ℝ) ^ 2 := by
    unfold tbShift
    rcases i with ⟨⟨j, j'⟩, ⟨s, t⟩⟩
    cases s <;> cases t <;> simp <;> ring
  unfold norm2Pi
  rw [hsq]
  have hs : Real.sqrt ((((i.1.1 : ℤ) - m : ℤ) : ℝ) ^ 2 + (((i.1.2 : ℤ) - m : ℤ) : ℝ) ^ 2) ≤
      1.42 * m := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1.42 * m)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg (m : ℝ)]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h0 := Real.sqrt_nonneg ((((i.1.1 : ℤ) - m : ℤ) : ℝ) ^ 2 + (((i.1.2 : ℤ) - m : ℤ) : ℝ) ^ 2)
  have h1 := mul_le_mul (by linarith : 2 * Real.pi ≤ 2 * 3.15) hs h0 (by norm_num)
  refine h1.trans ?_
  nlinarith

/-- `ψ` times a real mode, as a combination of real modes with shifted frequencies. -/
public theorem tbPsi_mul_tbMode (m : ℕ) (σ : Bool) (n : ℤ × ℤ) (x y : ℝ) :
    tbPsi m x y * tbMode σ n x y =
      ∑ i ∈ tbIdx m, tbCoef m i * tbMode σ (n + tbShift m i) x y := by
  have hprod : tbPsi m x y =
      ∑ q ∈ Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1),
        tbA m q.1 * tbA m q.2 *
          (Real.cos (2 * Real.pi * (((q.1 : ℤ) - (m : ℤ) : ℤ) : ℝ) * x) *
            Real.cos (2 * Real.pi * (((q.2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * y)) := by
    unfold tbPsi
    rw [one_sub_cos_pow_fourier m x, one_sub_cos_pow_fourier m y, Finset.sum_mul_sum,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  rw [hprod, Finset.sum_mul]
  unfold tbIdx
  conv_rhs => rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, tbCoef]
  have e1 : tbArg (n + tbShift m (q, (true, true))) x y =
      tbArg n x y + (2 * Real.pi * (((q.1 : ℤ) - (m : ℤ) : ℤ) : ℝ) * x +
        2 * Real.pi * (((q.2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * y) := by
    rw [tbArg_add_left]; unfold tbShift tbArg; simp; ring
  have e2 : tbArg (n + tbShift m (q, (true, false))) x y =
      tbArg n x y - (2 * Real.pi * (((q.1 : ℤ) - (m : ℤ) : ℤ) : ℝ) * x +
        2 * Real.pi * (((q.2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * y) := by
    rw [tbArg_add_left]; unfold tbShift tbArg; simp; ring
  have e3 : tbArg (n + tbShift m (q, (false, true))) x y =
      tbArg n x y + (2 * Real.pi * (((q.1 : ℤ) - (m : ℤ) : ℤ) : ℝ) * x -
        2 * Real.pi * (((q.2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * y) := by
    rw [tbArg_add_left]; unfold tbShift tbArg; simp; ring
  have e4 : tbArg (n + tbShift m (q, (false, false))) x y =
      tbArg n x y - (2 * Real.pi * (((q.1 : ℤ) - (m : ℤ) : ℤ) : ℝ) * x -
        2 * Real.pi * (((q.2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * y) := by
    rw [tbArg_add_left]; unfold tbShift tbArg; simp; ring
  unfold tbMode
  rw [e1, e2, e3, e4]
  set A := 2 * Real.pi * (((q.1 : ℤ) - (m : ℤ) : ℤ) : ℝ) * x
  set B := 2 * Real.pi * (((q.2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * y
  cases σ
  · simp only [Bool.false_eq_true, ite_false, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    ring
  · simp only [ite_true, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    ring

/-! ### Trigonometric sums and their sampling bound -/

/-- The real trigonometric sum `∑_{n ∈ D, σ} a n σ · mode σ (n + s)`. -/
noncomputable def tbSum (D : Finset (ℤ × ℤ)) (s : ℤ × ℤ) (a : ℤ × ℤ → Bool → ℝ) (x y : ℝ) : ℝ :=
  ∑ n ∈ D, ∑ σ : Bool, a n σ * tbMode σ (n + s) x y

/-- The complex unit mode on the corners of the `L × L` cells. -/
private noncomputable def cornerExp (L : ℕ) (k : ℤ × ℤ) (c : Fin L × Fin L) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * (c.1 : ℕ) + (k.2 : ℂ) * (c.2 : ℕ)) / (L : ℂ))

private lemma cornerExp_mul_conj (L : ℕ) (k l : ℤ × ℤ) (c : Fin L × Fin L) :
    cornerExp L k c * (starRingEnd ℂ) (cornerExp L l c) = cornerExp L (k - l) c := by
  unfold cornerExp
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
    Complex.conj_natCast, map_intCast, Prod.fst_sub, Prod.snd_sub]
  push_cast; ring

private lemma abs_coord_le_of_norm2Pi {k : ℤ × ℤ} {X : ℝ} (h : norm2Pi k ≤ X) :
    2 * Real.pi * |(k.1 : ℝ)| ≤ X ∧ 2 * Real.pi * |(k.2 : ℝ)| ≤ X := by
  unfold norm2Pi at h
  have h1 : |(k.1 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (k.2 : ℝ)])
  have h2 : |(k.2 : ℝ)| ≤ Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (k.1 : ℝ)])
  have hpi := Real.pi_pos
  exact ⟨(mul_le_mul_of_nonneg_left h1 (by positivity)).trans h,
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h⟩

public lemma two_pi_abs_coord_le (k : ℤ × ℤ) :
    2 * Real.pi * |(k.1 : ℝ)| ≤ norm2Pi k ∧ 2 * Real.pi * |(k.2 : ℝ)| ≤ norm2Pi k :=
  abs_coord_le_of_norm2Pi le_rfl

private lemma corner_parseval {L : ℕ} (hL : 1 ≤ L) (D : Finset (ℤ × ℤ)) (s : ℤ × ℤ)
    (hD : ∀ n ∈ D, norm2Pi (n + s) ≤ L) (β : ℤ × ℤ → ℂ) :
    ∑ c : Fin L × Fin L, ‖∑ n ∈ D, β n * cornerExp L (n + s) c‖ ^ 2 =
      (L : ℝ) ^ 2 * ∑ n ∈ D, ‖β n‖ ^ 2 := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hC : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have horth : ∀ n ∈ D, ∀ l ∈ D,
      ∑ c : Fin L × Fin L, cornerExp L (n + s) c * (starRingEnd ℂ) (cornerExp L (l + s) c) =
        if n = l then (L : ℂ) ^ 2 else 0 := by
    intro n hn l hl
    simp_rw [cornerExp_mul_conj]
    have hsum := sum_grid_exp_two_pi_I (S := L) (by omega) (n + s - (l + s))
    have heq : n + s - (l + s) = n - l := by abel
    unfold cornerExp
    rw [hsum, heq]
    by_cases hnl : n = l
    · subst hnl; simp
    · rw [ite_eq_right hnl, ite_eq_right]
      rintro ⟨h1, h2⟩
      have hn' := abs_coord_le_of_norm2Pi (hD n hn)
      have hl' := abs_coord_le_of_norm2Pi (hD l hl)
      have hpi := Real.pi_gt_three
      have key : ∀ a b : ℤ, 2 * Real.pi * |(a : ℝ)| ≤ L → 2 * Real.pi * |(b : ℝ)| ≤ L →
          (L : ℤ) ∣ a - b → a = b := by
        intro a b ha hb hdvd
        have h3 : |((a - b : ℤ) : ℝ)| < L := by
          push_cast
          have ha6 : 6 * |(a : ℝ)| ≤ L := by nlinarith [abs_nonneg (a : ℝ)]
          have hb6 : 6 * |(b : ℝ)| ≤ L := by nlinarith [abs_nonneg (b : ℝ)]
          have := abs_sub (a : ℝ) (b : ℝ)
          linarith
        have h4 : |a - b| < (L : ℤ) := by exact_mod_cast h3
        have := Int.eq_zero_of_abs_lt_dvd hdvd h4
        omega
      apply hnl
      have e1 : n.1 + s.1 = l.1 + s.1 := key _ _ (by simpa using hn'.1) (by simpa using hl'.1) (by
        have : n.1 + s.1 - (l.1 + s.1) = (n - l).1 := by simp
        rw [this]; exact h1)
      have e2 : n.2 + s.2 = l.2 + s.2 := key _ _ (by simpa using hn'.2) (by simpa using hl'.2) (by
        have : n.2 + s.2 - (l.2 + s.2) = (n - l).2 := by simp
        rw [this]; exact h2)
      exact Prod.ext (by omega) (by omega)
  have hmain : ((∑ c : Fin L × Fin L, ‖∑ n ∈ D, β n * cornerExp L (n + s) c‖ ^ 2 : ℝ) : ℂ) =
      (((L : ℝ) ^ 2 * ∑ n ∈ D, ‖β n‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hexp : ∀ c : Fin L × Fin L, ((‖∑ n ∈ D, β n * cornerExp L (n + s) c‖ : ℂ)) ^ 2 =
        ∑ n ∈ D, ∑ l ∈ D, (β n * (starRingEnd ℂ) (β l)) *
          (cornerExp L (n + s) c * (starRingEnd ℂ) (cornerExp L (l + s) c)) := by
      intro c
      have := hC (∑ n ∈ D, β n * cornerExp L (n + s) c)
      push_cast at this
      rw [this, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single n]
    · rw [horth n hn n hn, ite_eq_left rfl]
      have := hC (β n)
      push_cast at this
      rw [this]; ring
    · intro l hl hne
      rw [horth n hn l hl, ite_eq_right (Ne.symm hne), mul_zero]
    · intro h; exact absurd hn h
  exact_mod_cast hmain

private lemma cornerExp_mul_exp {L : ℕ} (hLp : (0 : ℝ) < L) (k : ℤ × ℤ) (c : Fin L × Fin L) (x y : ℝ) :
    cornerExp L k c *
      (Complex.exp (Complex.I * x * ((2 * Real.pi * (k.1 : ℝ) / L : ℝ) : ℂ)) *
        Complex.exp (Complex.I * y * ((2 * Real.pi * (k.2 : ℝ) / L : ℝ) : ℂ))) =
      Complex.exp ((tbArg k ((c.1 : ℕ) / (L : ℝ) + x / L) ((c.2 : ℕ) / (L : ℝ) + y / L) : ℝ) *
        Complex.I) := by
  have hne : (L : ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
  unfold cornerExp tbArg
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma hasSum_exp_mul_exp (z w : ℂ) :
    HasSum (fun q : ℕ × ℕ => (z ^ q.1 / (q.1.factorial : ℂ)) * (w ^ q.2 / (q.2.factorial : ℂ)))
      (Complex.exp z * Complex.exp w) := by
  let f : ℕ → ℂ := fun k => z ^ k / (k.factorial : ℂ)
  let g : ℕ → ℂ := fun k => w ^ k / (k.factorial : ℂ)
  have h1 : HasSum f (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
  have h2 : HasSum g (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) w
  have hs1 : Summable fun k => ‖f k‖ := NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) z
  have hs2 : Summable fun k => ‖g k‖ := NormedSpace.norm_expSeries_div_summable (𝔸 := ℂ) w
  have h3 : Summable fun q : ℕ × ℕ => f q.1 * g q.2 := summable_mul_of_summable_norm hs1 hs2
  exact HasSum.mul (f := f) (g := g) h1 h2 h3

private lemma hasSum_sum_exp_mul_exp (D : Finset (ℤ × ℤ)) (β : ℤ × ℤ → ℂ) (θ φ : ℤ × ℤ → ℝ)
    (x y : ℝ) :
    HasSum (fun q : ℕ × ℕ => (((1 / (q.1.factorial : ℂ)) * (Complex.I * x) ^ q.1) *
        ((1 / (q.2.factorial : ℂ)) * (Complex.I * y) ^ q.2)) *
          ∑ n ∈ D, β n * ((θ n ^ q.1 * φ n ^ q.2 : ℝ) : ℂ))
      (∑ n ∈ D, β n * (Complex.exp (Complex.I * x * θ n) * Complex.exp (Complex.I * y * φ n))) := by
  have h := hasSum_sum (s := D) fun n _ =>
    (hasSum_exp_mul_exp (Complex.I * x * θ n) (Complex.I * y * φ n)).mul_left (β n)
  have he : (fun q : ℕ × ℕ => (((1 / (q.1.factorial : ℂ)) * (Complex.I * x) ^ q.1) *
        ((1 / (q.2.factorial : ℂ)) * (Complex.I * y) ^ q.2)) *
          ∑ n ∈ D, β n * ((θ n ^ q.1 * φ n ^ q.2 : ℝ) : ℂ)) =
      fun q : ℕ × ℕ => ∑ n ∈ D, β n * (((Complex.I * x * θ n) ^ q.1 / (q.1.factorial : ℂ)) *
        ((Complex.I * y * φ n) ^ q.2 / (q.2.factorial : ℂ))) := by
    funext q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    rw [mul_pow (Complex.I * (x : ℂ)), mul_pow (Complex.I * (y : ℂ))]
    ring
  rw [he]
  exact h

private lemma re_coef_mul_exp (p q t : ℝ) :
    (((p : ℂ) - Complex.I * (q : ℂ)) * Complex.exp ((t : ℂ) * Complex.I)).re =
      q * Real.sin t + p * Real.cos t := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp; ring

/-- The sampling bound. A trigonometric sum of band at most `κ L`, `κ ≤ 1`, and its oscillation on
the cells of side `1 / L` are bounded by cell functions with the Parseval square sums. -/
public theorem tbSum_majorant {L : ℕ} (hL : 1 ≤ L) (D : Finset (ℤ × ℤ)) (s : ℤ × ℤ)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hD : ∀ n ∈ D, norm2Pi (n + s) ≤ κ * L)
    (a : ℤ × ℤ → Bool → ℝ) :
    ∃ A Ao : Fin L × Fin L → ℝ, (∀ c, 0 ≤ A c) ∧ (∀ c, 0 ≤ Ao c) ∧
      (∀ c x y, |x| ≤ 1 → |y| ≤ 1 →
        |tbSum D s a ((c.1 : ℕ) / (L : ℝ) + x / L) ((c.2 : ℕ) / (L : ℝ) + y / L)| ≤ A c) ∧
      (∀ c x y, |x| ≤ 1 → |y| ≤ 1 →
        |tbSum D s a ((c.1 : ℕ) / (L : ℝ) + x / L) ((c.2 : ℕ) / (L : ℝ) + y / L) -
          tbSum D s a ((c.1 : ℕ) / (L : ℝ)) ((c.2 : ℕ) / (L : ℝ))| ≤ Ao c) ∧
      ∑ c, A c ^ 2 ≤ 64 * (L : ℝ) ^ 2 * ∑ n ∈ D, ∑ σ : Bool, a n σ ^ 2 ∧
      ∑ c, Ao c ^ 2 ≤ 64 * κ ^ 2 * (L : ℝ) ^ 2 * ∑ n ∈ D, ∑ σ : Bool, a n σ ^ 2 := by
  classical
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hpi := Real.pi_pos
  -- notation
  let b : ℤ × ℤ → ℂ := fun n => (a n false : ℂ) - Complex.I * (a n true : ℂ)
  let θ : ℤ × ℤ → ℝ := fun n => 2 * Real.pi * ((n + s).1 : ℝ) / L
  let φ : ℤ × ℤ → ℝ := fun n => 2 * Real.pi * ((n + s).2 : ℝ) / L
  have hθ : ∀ n ∈ D, |θ n| ≤ κ := fun n hn => by
    have h := (abs_coord_le_of_norm2Pi (hD n hn)).1
    dsimp only [θ]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hLp,
      div_le_iff₀ hLp]
    exact h
  have hφ : ∀ n ∈ D, |φ n| ≤ κ := fun n hn => by
    have h := (abs_coord_le_of_norm2Pi (hD n hn)).2
    dsimp only [φ]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hLp,
      div_le_iff₀ hLp]
    exact h
  have hb_norm : ∀ n, ‖b n‖ ^ 2 = ∑ σ : Bool, a n σ ^ 2 := fun n => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [b]; ring
  set Z : ℝ := ∑ n ∈ D, ∑ σ : Bool, a n σ ^ 2 with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the cell vectors of the Taylor expansion
  let P : ℕ × ℕ → Fin L × Fin L → ℂ := fun q c =>
    ∑ n ∈ D, (b n * ((θ n ^ q.1 * φ n ^ q.2 : ℝ) : ℂ)) * cornerExp L (n + s) c
  let V : ℕ × ℕ → EuclideanSpace ℝ (Fin L × Fin L) := fun q => WithLp.toLp 2 fun c => ‖P q c‖
  have hD1 : ∀ n ∈ D, norm2Pi (n + s) ≤ L := fun n hn =>
    (hD n hn).trans (by nlinarith)
  have hVnorm : ∀ (q : ℕ × ℕ) (ρ : ℝ), 0 ≤ ρ → (∀ n ∈ D, |θ n ^ q.1 * φ n ^ q.2| ≤ ρ) →
      ‖V q‖ ≤ ρ * (L * Real.sqrt Z) := by
    intro q ρ hρ hbd
    have hsq : ‖V q‖ ^ 2 ≤ (ρ * (L * Real.sqrt Z)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ c, ‖V q c‖ ^ 2 = ∑ c, ‖P q c‖ ^ 2 :=
        Finset.sum_congr rfl fun c _ => by simp [V]
      rw [h1]
      have h2 := corner_parseval hL D s hD1 (fun n => b n * ((θ n ^ q.1 * φ n ^ q.2 : ℝ) : ℂ))
      dsimp only [P]
      rw [h2]
      have h3 : ∑ n ∈ D, ‖b n * ((θ n ^ q.1 * φ n ^ q.2 : ℝ) : ℂ)‖ ^ 2 ≤ ρ ^ 2 * Z := by
        rw [hZ, Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        rw [norm_mul, mul_pow, hb_norm, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbd n hn) 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc (L : ℝ) ^ 2 * ∑ n ∈ D, ‖b n * ((θ n ^ q.1 * φ n ^ q.2 : ℝ) : ℂ)‖ ^ 2
          ≤ (L : ℝ) ^ 2 * (ρ ^ 2 * Z) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (ρ * (L * Real.sqrt Z)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hZ0]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have hpow1 : ∀ q : ℕ × ℕ, ∀ n ∈ D, |θ n ^ q.1 * φ n ^ q.2| ≤ 1 := by
    intro q n hn
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) ((hθ n hn).trans hκ1))
      (pow_le_one₀ (abs_nonneg _) ((hφ n hn).trans hκ1)) (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hpowκ : ∀ q : ℕ × ℕ, q ≠ (0, 0) → ∀ n ∈ D, |θ n ^ q.1 * φ n ^ q.2| ≤ κ := by
    intro q hq n hn
    have h1 := (hθ n hn).trans hκ1
    have h2 := (hφ n hn).trans hκ1
    rw [abs_mul, abs_pow, abs_pow]
    by_cases hp : q.1 = 0
    · have hq2 : q.2 ≠ 0 := fun h => hq (Prod.ext hp h)
      rw [hp, pow_zero, one_mul]
      exact (pow_le_of_le_one (abs_nonneg _) h2 hq2).trans (hφ n hn)
    · calc |θ n| ^ q.1 * |φ n| ^ q.2 ≤ |θ n| ^ q.1 * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) h2) (by positivity)
        _ = |θ n| ^ q.1 := mul_one _
        _ ≤ κ := (pow_le_of_le_one (abs_nonneg _) h1 hp).trans (hθ n hn)
  -- the exponential weights
  let g : ℕ × ℕ → ℝ := fun q => (1 / (q.1.factorial : ℝ)) * (1 / (q.2.factorial : ℝ))
  have hg0 : ∀ q, 0 ≤ g q := fun q => by dsimp only [g]; positivity
  have hgsum : HasSum g (Real.exp 1 * Real.exp 1) := by
    have h1 : HasSum (fun k : ℕ => 1 / (k.factorial : ℝ)) (Real.exp 1) := by
      have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (1 : ℝ)
      simpa [Real.exp_eq_exp_ℝ] using this
    exact h1.mul h1 (h1.summable.mul_of_nonneg h1.summable (fun _ => by positivity)
      (fun _ => by positivity))
  let V0 : ℕ × ℕ → EuclideanSpace ℝ (Fin L × Fin L) := fun q => if q = (0, 0) then 0 else V q
  have hNA : ∀ q, ‖g q • V q‖ ≤ g q * (L * Real.sqrt Z) := fun q => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg0 q)]
    have := hVnorm q 1 zero_le_one (hpow1 q)
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (hg0 q)
  have hNO : ∀ q, ‖g q • V0 q‖ ≤ g q * (κ * (L * Real.sqrt Z)) := fun q => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg0 q)]
    refine mul_le_mul_of_nonneg_left ?_ (hg0 q)
    dsimp only [V0]
    split_ifs with h
    · rw [norm_zero]; positivity
    · exact hVnorm q κ hκ0 (hpowκ q h)
  have hSA : Summable fun q => g q • V q :=
    Summable.of_norm_bounded (hgsum.summable.mul_right _) hNA
  have hSO : Summable fun q => g q • V0 q :=
    Summable.of_norm_bounded (hgsum.summable.mul_right _) hNO
  let Avec := ∑' q, g q • V q
  let Ovec := ∑' q, g q • V0 q
  have hAcoord : ∀ c, HasSum (fun q => g q * ‖P q c‖) (Avec c) := fun c => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) c).hasSum hSA.hasSum
    simpa [V, Avec] using this
  have hOcoord : ∀ c, HasSum (fun q => if q = (0, 0) then 0 else g q * ‖P q c‖) (Ovec c) := fun c => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) c).hasSum hSO.hasSum
    refine (this.congr_fun fun q => ?_)
    simp only [V0]
    split_ifs with h
    · simp
    · simp [V]
  -- the expansion of the sum on a cell
  have hexpand : ∀ (c : Fin L × Fin L) (x y : ℝ),
      HasSum (fun q : ℕ × ℕ => (((1 / (q.1.factorial : ℂ)) * (Complex.I * x) ^ q.1) *
          ((1 / (q.2.factorial : ℂ)) * (Complex.I * y) ^ q.2)) * P q c)
        (∑ n ∈ D, b n * cornerExp L (n + s) c *
          (Complex.exp (Complex.I * x * θ n) * Complex.exp (Complex.I * y * φ n))) := by
    intro c x y
    have h := hasSum_sum_exp_mul_exp D (fun n => b n * cornerExp L (n + s) c) θ φ x y
    have hP : ∀ q : ℕ × ℕ, P q c =
        ∑ n ∈ D, (b n * cornerExp L (n + s) c) * ((θ n ^ q.1 * φ n ^ q.2 : ℝ) : ℂ) := fun q =>
      Finset.sum_congr rfl fun n _ => by ring
    simp only [hP]
    exact h
  have hreal : ∀ (c : Fin L × Fin L) (x y : ℝ),
      tbSum D s a ((c.1 : ℕ) / (L : ℝ) + x / L) ((c.2 : ℕ) / (L : ℝ) + y / L) =
      (∑ n ∈ D, b n * cornerExp L (n + s) c *
        (Complex.exp (Complex.I * x * θ n) * Complex.exp (Complex.I * y * φ n))).re := by
    intro c x y
    unfold tbSum
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc, cornerExp_mul_exp hLp (n + s) c x y, re_coef_mul_exp, Fintype.sum_bool]
    simp [tbMode]
  have hcoef_le : ∀ (q : ℕ × ℕ) (c : Fin L × Fin L) (x y : ℝ), |x| ≤ 1 → |y| ≤ 1 →
      ‖(((1 / (q.1.factorial : ℂ)) * (Complex.I * x) ^ q.1) *
          ((1 / (q.2.factorial : ℂ)) * (Complex.I * y) ^ q.2)) * P q c‖ ≤ g q * ‖P q c‖ := by
    intro q c x y hx hy
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hx' : ‖(Complex.I * x) ^ q.1‖ ≤ 1 := by
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact pow_le_one₀ (norm_nonneg _) hx
    have hy' : ‖(Complex.I * y) ^ q.2‖ ≤ 1 := by
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact pow_le_one₀ (norm_nonneg _) hy
    rw [norm_mul, norm_mul, norm_mul]
    have e1 : ‖(1 / (q.1.factorial : ℂ))‖ = 1 / (q.1.factorial : ℝ) := by simp
    have e2 : ‖(1 / (q.2.factorial : ℂ))‖ = 1 / (q.2.factorial : ℝ) := by simp
    rw [e1, e2]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact mul_le_of_le_one_right (by positivity) hx'
    · exact mul_le_of_le_one_right (by positivity) hy'
  have he4 : (Real.exp 1 * Real.exp 1) ^ 2 ≤ 64 := by
    have h1 : Real.exp 1 ≤ 2.72 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have h0 := Real.exp_pos 1
    have h2 : Real.exp 1 * Real.exp 1 ≤ 2.72 * 2.72 := mul_le_mul h1 h1 h0.le (by norm_num)
    calc _ ≤ (2.72 * 2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ 64 := by norm_num
  have hAnorm : ‖Avec‖ ≤ Real.exp 1 * Real.exp 1 * (L * Real.sqrt Z) :=
    tsum_of_norm_bounded (hgsum.mul_right _) hNA
  have hOnorm : ‖Ovec‖ ≤ Real.exp 1 * Real.exp 1 * (κ * (L * Real.sqrt Z)) :=
    tsum_of_norm_bounded (hgsum.mul_right _) hNO
  refine ⟨fun c => Avec c, fun c => Ovec c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun c => (hAcoord c).nonneg fun q => mul_nonneg (hg0 q) (norm_nonneg _)
  · exact fun c => (hOcoord c).nonneg fun q => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hg0 q) (norm_nonneg _)
  · intro c x y hx hy
    rw [hreal c x y]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← (hexpand c x y).tsum_eq]
    exact tsum_of_norm_bounded (hAcoord c) fun q => hcoef_le q c x y hx hy
  · intro c x y hx hy
    have h0 := hreal c 0 0
    simp only [zero_div, add_zero] at h0
    have hsub := hasSum_ite_sub_hasSum (hexpand c x y) (0, 0)
    have hval : (((1 / (((0, 0) : ℕ × ℕ).1.factorial : ℂ)) * (Complex.I * x) ^ ((0, 0) : ℕ × ℕ).1) *
          ((1 / (((0, 0) : ℕ × ℕ).2.factorial : ℂ)) * (Complex.I * y) ^ ((0, 0) : ℕ × ℕ).2)) * P (0, 0) c =
        ∑ n ∈ D, b n * cornerExp L (n + s) c *
          (Complex.exp (Complex.I * (0 : ℝ) * θ n) * Complex.exp (Complex.I * (0 : ℝ) * φ n)) := by
      simp [P]
    rw [hval] at hsub
    rw [hreal c x y, h0, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← hsub.tsum_eq]
    refine tsum_of_norm_bounded (hOcoord c) fun q => ?_
    split_ifs with h
    · simp
    · exact hcoef_le q c x y hx hy
  · have h1 : ∑ c, Avec c ^ 2 = ‖Avec‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [h1]
    calc ‖Avec‖ ^ 2 ≤ (Real.exp 1 * Real.exp 1 * (L * Real.sqrt Z)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hAnorm 2
      _ = (Real.exp 1 * Real.exp 1) ^ 2 * ((L : ℝ) ^ 2 * Z) := by
          rw [mul_pow, mul_pow (L : ℝ), Real.sq_sqrt hZ0]
      _ ≤ 64 * ((L : ℝ) ^ 2 * Z) := mul_le_mul_of_nonneg_right he4 (by positivity)
      _ = _ := by ring
  · have h1 : ∑ c, Ovec c ^ 2 = ‖Ovec‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [h1]
    calc ‖Ovec‖ ^ 2 ≤ (Real.exp 1 * Real.exp 1 * (κ * (L * Real.sqrt Z))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hOnorm 2
      _ = (Real.exp 1 * Real.exp 1) ^ 2 * (κ ^ 2 * (L : ℝ) ^ 2 * Z) := by
          rw [mul_pow, mul_pow κ, mul_pow (L : ℝ), Real.sq_sqrt hZ0]; ring
      _ ≤ 64 * (κ ^ 2 * (L : ℝ) ^ 2 * Z) := mul_le_mul_of_nonneg_right he4 (by positivity)
      _ = _ := by ring

end PCMMassGap
