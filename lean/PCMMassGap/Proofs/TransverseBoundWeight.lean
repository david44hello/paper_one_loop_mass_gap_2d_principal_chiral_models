-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import PCMMassGap.Defs.PinnedCellExternalDefs
public import PCMMassGap.Proofs.ConcretePhysicalLattice29

/-!
# The frequency weight in the transverse current estimate

TeX lines 302 to 308 use a weight `w` on the lattice `2π ℤ²` with five properties: its sum is at
most `C (1 + log L)`, the convolution `w * w` is at most `C T w`, `(M + |k|) √(w k) ≤ C`,
`w k ≥ c (M + |k|)⁻²` up to the cutoff, and shifts of size at most `M` change it by a bounded factor.
Here we use `w k = (M + |k|)⁻² exp (-|k| / H)`. It has all these properties by direct estimates, and
it is exponentially small far beyond `H`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- The weight `(M + |2π n|)⁻² exp (-|2π n| / H)`. -/
noncomputable def tbW (Mc H : ℝ) (n : ℤ × ℤ) : ℝ :=
  (Mc + norm2Pi n)⁻¹ ^ 2 * Real.exp (-(norm2Pi n / H))

public lemma norm2Pi_nonneg (n : ℤ × ℤ) : 0 ≤ norm2Pi n := by unfold norm2Pi; positivity

public lemma norm2Pi_add_le' (a b : ℤ × ℤ) : norm2Pi (a + b) ≤ norm2Pi a + norm2Pi b :=
  norm2Pi_add_le a b

public lemma norm2Pi_neg' (a : ℤ × ℤ) : norm2Pi (-a) = norm2Pi a := norm2Pi_neg a

public lemma norm2Pi_sub_le' (a b : ℤ × ℤ) : norm2Pi (a - b) ≤ norm2Pi a + norm2Pi b := by
  rw [sub_eq_add_neg, ← norm2Pi_neg' b]; exact norm2Pi_add_le' a (-b)

public lemma mem_disk_iff {R : ℝ} (hR : 0 ≤ R) {q : ℤ × ℤ} :
    q ∈ intFreqDisk2Pi R ↔ norm2Pi q ≤ R :=
  ⟨fun h => (Finset.mem_filter.mp h).2, mem_intFreqDisk2Pi_of_norm2Pi_le hR⟩

public lemma tbW_pos {Mc H : ℝ} (hM : 1 ≤ Mc) (n : ℤ × ℤ) : 0 < tbW Mc H n := by
  have := norm2Pi_nonneg n
  unfold tbW; positivity

/-- The third property: `(M + |k|)² w k ≤ 1`. -/
public lemma tbW_mul_sq_le_one {Mc H : ℝ} (hM : 1 ≤ Mc) (hH : 0 < H) (n : ℤ × ℤ) :
    (Mc + norm2Pi n) ^ 2 * tbW Mc H n ≤ 1 := by
  have h0 := norm2Pi_nonneg n
  have hne : (Mc + norm2Pi n) ≠ 0 := by positivity
  unfold tbW
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul]
  exact Real.exp_le_one_iff.mpr (by have : 0 ≤ norm2Pi n / H := by positivity
                                    linarith)

public lemma tbW_le_inv_sq {Mc H : ℝ} (hM : 1 ≤ Mc) (hH : 0 < H) (n : ℤ × ℤ) :
    tbW Mc H n ≤ (Mc + norm2Pi n)⁻¹ ^ 2 := by
  have h0 := norm2Pi_nonneg n
  unfold tbW
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  have : 0 ≤ norm2Pi n / H := by positivity
  linarith

/-- The fourth property: `(M + |k|)⁻² ≤ 3 w k` for `|k| ≤ H`. -/
public lemma inv_sq_le_tbW {Mc H : ℝ} (hM : 1 ≤ Mc) (hH : 0 < H) {n : ℤ × ℤ}
    (hn : norm2Pi n ≤ H) : (Mc + norm2Pi n)⁻¹ ^ 2 ≤ 3 * tbW Mc H n := by
  have h0 := norm2Pi_nonneg n
  have hx : norm2Pi n / H ≤ 1 := (div_le_one hH).mpr hn
  have he : 1 ≤ 3 * Real.exp (-(norm2Pi n / H)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(norm2Pi n / H)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) ≤ 3 * Real.exp (-1) := by
      rw [Real.exp_neg]
      have h3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      have h4 : 0 < Real.exp 1 := Real.exp_pos 1
      rw [← div_eq_mul_inv, le_div_iff₀ h4]; linarith
    linarith
  unfold tbW
  have hnn : 0 ≤ (Mc + norm2Pi n)⁻¹ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left he hnn]

/-- The shift property: a shift of size at most `M` changes the weight by at most a factor `12`. -/
public lemma tbW_shift_le {Mc H : ℝ} (hM : 1 ≤ Mc) (hMH : Mc ≤ H) (n s : ℤ × ℤ)
    (hs : norm2Pi s ≤ Mc) : tbW Mc H n ≤ 12 * tbW Mc H (n + s) := by
  have h0 := norm2Pi_nonneg n
  have h1 := norm2Pi_nonneg (n + s)
  have hs0 := norm2Pi_nonneg s
  have hH : 0 < H := by linarith
  have htri := norm2Pi_add_le' n s
  have hA : (Mc + norm2Pi n)⁻¹ ^ 2 ≤ 4 * (Mc + norm2Pi (n + s))⁻¹ ^ 2 := by
    have h2 : Mc + norm2Pi (n + s) ≤ 2 * (Mc + norm2Pi n) := by linarith
    have h3 : (2 * (Mc + norm2Pi n))⁻¹ ≤ (Mc + norm2Pi (n + s))⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : (Mc + norm2Pi n)⁻¹ = 2 * (2 * (Mc + norm2Pi n))⁻¹ := by
      rw [mul_inv]; ring
    rw [h4, mul_pow]
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    linarith
  have hE : Real.exp (-(norm2Pi n / H)) ≤ 3 * Real.exp (-(norm2Pi (n + s) / H)) := by
    have h2 : norm2Pi (n + s) / H ≤ norm2Pi n / H + 1 := by
      rw [div_add_one hH.ne']; exact div_le_div_of_nonneg_right (by linarith) hH.le
    have h3 : Real.exp (-(norm2Pi n / H)) ≤ Real.exp (1 + -(norm2Pi (n + s) / H)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at h3
    have h5 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    exact h3.trans (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
  unfold tbW
  calc (Mc + norm2Pi n)⁻¹ ^ 2 * Real.exp (-(norm2Pi n / H))
      ≤ (4 * (Mc + norm2Pi (n + s))⁻¹ ^ 2) * (3 * Real.exp (-(norm2Pi (n + s) / H))) :=
        mul_le_mul hA hE (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Pointwise form of the second property. -/
public lemma tbW_mul_le {Mc H : ℝ} (hM : 1 ≤ Mc) (hH : 0 < H) (n l : ℤ × ℤ) :
    tbW Mc H n * tbW Mc H l ≤
      4 * ((Mc + norm2Pi n)⁻¹ ^ 2 + (Mc + norm2Pi l)⁻¹ ^ 2) * tbW Mc H (n + l) := by
  have hn := norm2Pi_nonneg n
  have hl := norm2Pi_nonneg l
  have hs := norm2Pi_nonneg (n + l)
  have htri := norm2Pi_add_le' n l
  have hE : Real.exp (-(norm2Pi n / H)) * Real.exp (-(norm2Pi l / H)) ≤
      Real.exp (-(norm2Pi (n + l) / H)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : norm2Pi (n + l) / H ≤ norm2Pi n / H + norm2Pi l / H := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hH.le
    linarith
  set a := (Mc + norm2Pi n)⁻¹ with ha
  set c := (Mc + norm2Pi l)⁻¹ with hc
  set s := (Mc + norm2Pi (n + l))⁻¹ with hsd
  have ha0 : 0 < a := by positivity
  have hc0 : 0 < c := by positivity
  have hs0 : 0 < s := by positivity
  -- the larger of the two frequencies is at least half of the sum
  have hkey : a ^ 2 * c ^ 2 ≤ 4 * (a ^ 2 + c ^ 2) * s ^ 2 := by
    rcases le_total (norm2Pi l) (norm2Pi n) with hle | hle
    · have h2 : Mc + norm2Pi (n + l) ≤ 2 * (Mc + norm2Pi n) := by linarith
      have h3 : a ≤ 2 * s := by
        rw [ha, hsd, inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
        linarith
      have h4 : a ^ 2 ≤ 4 * s ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg c), mul_nonneg (sq_nonneg a) (sq_nonneg s)]
    · have h2 : Mc + norm2Pi (n + l) ≤ 2 * (Mc + norm2Pi l) := by linarith
      have h3 : c ≤ 2 * s := by
        rw [hc, hsd, inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
        linarith
      have h4 : c ^ 2 ≤ 4 * s ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg a), mul_nonneg (sq_nonneg c) (sq_nonneg s)]
  unfold tbW
  rw [← ha, ← hc, ← hsd]
  calc a ^ 2 * Real.exp (-(norm2Pi n / H)) * (c ^ 2 * Real.exp (-(norm2Pi l / H)))
      = (a ^ 2 * c ^ 2) * (Real.exp (-(norm2Pi n / H)) * Real.exp (-(norm2Pi l / H))) := by ring
    _ ≤ (4 * (a ^ 2 + c ^ 2) * s ^ 2) * Real.exp (-(norm2Pi (n + l) / H)) :=
        mul_le_mul hkey hE (by positivity) (by positivity)
    _ = _ := by ring

/-- The second property, summed against a nonnegative function of the total frequency. -/
public lemma tbW_conv_sum_le {Mc H : ℝ} (hM : 1 ≤ Mc) (hH : 0 < H)
    (D D₂ : Finset (ℤ × ℤ)) (hD : ∀ n ∈ D, ∀ l ∈ D, n + l ∈ D₂)
    (q : ℤ × ℤ → ℝ) (hq : ∀ N, 0 ≤ q N) :
    ∑ n ∈ D, ∑ l ∈ D, tbW Mc H n * tbW Mc H l * q (n + l) ≤
      8 * (∑ n ∈ D, (Mc + norm2Pi n)⁻¹ ^ 2) * ∑ N ∈ D₂, tbW Mc H N * q N := by
  have hshift : ∀ n ∈ D, ∑ l ∈ D, tbW Mc H (n + l) * q (n + l) ≤ ∑ N ∈ D₂, tbW Mc H N * q N := by
    intro n hn
    have hinj : Set.InjOn (fun l => n + l) (D : Set (ℤ × ℤ)) := fun a _ b _ h => add_left_cancel h
    rw [← Finset.sum_image (f := fun N => tbW Mc H N * q N) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ =>
      mul_nonneg (tbW_pos hM N).le (hq N)
    intro N hN
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hN
    exact hD n hn l hl
  have hA : ∑ n ∈ D, ∑ l ∈ D, tbW Mc H n * tbW Mc H l * q (n + l) ≤
      ∑ n ∈ D, ∑ l ∈ D, (4 * (Mc + norm2Pi n)⁻¹ ^ 2 * (tbW Mc H (n + l) * q (n + l)) +
        4 * (Mc + norm2Pi l)⁻¹ ^ 2 * (tbW Mc H (n + l) * q (n + l))) := by
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun l _ => ?_
    have h := mul_le_mul_of_nonneg_right (tbW_mul_le hM hH n l) (hq (n + l))
    calc _ ≤ _ := h
      _ = _ := by ring
  have h1 : ∑ n ∈ D, ∑ l ∈ D, 4 * (Mc + norm2Pi n)⁻¹ ^ 2 * (tbW Mc H (n + l) * q (n + l)) ≤
      4 * (∑ n ∈ D, (Mc + norm2Pi n)⁻¹ ^ 2) * ∑ N ∈ D₂, tbW Mc H N * q N := by
    calc _ ≤ ∑ n ∈ D, 4 * (Mc + norm2Pi n)⁻¹ ^ 2 * ∑ N ∈ D₂, tbW Mc H N * q N := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hshift n hn) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h2 : ∑ n ∈ D, ∑ l ∈ D, 4 * (Mc + norm2Pi l)⁻¹ ^ 2 * (tbW Mc H (n + l) * q (n + l)) ≤
      4 * (∑ n ∈ D, (Mc + norm2Pi n)⁻¹ ^ 2) * ∑ N ∈ D₂, tbW Mc H N * q N := by
    rw [Finset.sum_comm]
    simp_rw [fun a b : ℤ × ℤ => add_comm a b]
    exact h1
  refine hA.trans ?_
  simp_rw [Finset.sum_add_distrib]
  linarith

/-- Far beyond the cutoff `H` the weight is exponentially small. -/
public lemma tbW_tail_le {Mc H K : ℝ} (hM : 1 ≤ Mc) (hH : 0 < H) {n : ℤ × ℤ}
    (hn : K ≤ norm2Pi n) : tbW Mc H n ≤ Real.exp (-(K / H)) := by
  have h0 := norm2Pi_nonneg n
  have h1 : (Mc + norm2Pi n)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by linarith))
  have h2 : Real.exp (-(norm2Pi n / H)) ≤ Real.exp (-(K / H)) :=
    Real.exp_le_exp.mpr (by have := div_le_div_of_nonneg_right hn hH.le; linarith)
  unfold tbW
  calc _ ≤ 1 * Real.exp (-(K / H)) := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
    _ = _ := one_mul _

private lemma disk_erase_subset_shells {R : ℝ} :
    (intFreqDisk2Pi R).erase (0, 0) ⊆
      (Finset.Icc 1 (Nat.floor (R / (2 * Real.pi)))).biUnion intShell := by
  intro q hq
  have hne : q ≠ (0, 0) := (Finset.mem_erase.mp hq).1
  have hle : norm2Pi q ≤ R := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
  obtain ⟨hr1, hmem, hlow⟩ := mem_intShell_of_ne_zero hne
  refine Finset.mem_biUnion.mpr ⟨(max |q.1| |q.2|).toNat, Finset.mem_Icc.mpr ⟨hr1, ?_⟩, hmem⟩
  exact Nat.le_floor ((le_div_iff₀' (by positivity : 0 < 2 * Real.pi)).mpr (hlow.trans hle))

private lemma shells_disjoint (N : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) intShell := by
  intro r₁ _ r₂ _ hne
  refine Finset.disjoint_left.mpr fun q h1 h2 => hne ?_
  have e1 := (Finset.mem_filter.mp h1).2
  have e2 := (Finset.mem_filter.mp h2).2
  exact_mod_cast e1.symm.trans e2

/-- The first property: the sum of `(M + |k|)⁻²` over `|k| ≤ K` is at most `2 (1 + log K)`. -/
public lemma sum_inv_sq_disk_le {Mc K : ℝ} (hM : 1 ≤ Mc) (hK : 1 ≤ K) :
    ∑ n ∈ intFreqDisk2Pi K, (Mc + norm2Pi n)⁻¹ ^ 2 ≤ 2 * (1 + Real.log K) := by
  have h0mem : ((0, 0) : ℤ × ℤ) ∈ intFreqDisk2Pi K :=
    (mem_disk_iff (by linarith)).mpr (by unfold norm2Pi; simp; linarith)
  rw [← Finset.add_sum_erase _ _ h0mem]
  have hz : (Mc + norm2Pi (0, 0))⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (by have := norm2Pi_nonneg (0, 0); positivity)
      (inv_le_one_of_one_le₀ (by have := norm2Pi_nonneg (0, 0); linarith))
  set N : ℕ := Nat.floor (K / (2 * Real.pi)) with hN
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hsum : ∑ n ∈ (intFreqDisk2Pi K).erase (0, 0), (Mc + norm2Pi n)⁻¹ ^ 2 ≤
      ∑ r ∈ Finset.Icc 1 N, (12 * (r : ℝ)) * (2 * Real.pi * (r : ℝ))⁻¹ ^ 2 := by
    calc _ ≤ ∑ n ∈ (Finset.Icc 1 N).biUnion intShell, (Mc + norm2Pi n)⁻¹ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg disk_erase_subset_shells fun q _ _ => by positivity
      _ = ∑ r ∈ Finset.Icc 1 N, ∑ n ∈ intShell r, (Mc + norm2Pi n)⁻¹ ^ 2 :=
          Finset.sum_biUnion (shells_disjoint N)
      _ ≤ _ := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
          calc ∑ n ∈ intShell r, (Mc + norm2Pi n)⁻¹ ^ 2
              ≤ ∑ _n ∈ intShell r, (2 * Real.pi * (r : ℝ))⁻¹ ^ 2 := by
                refine Finset.sum_le_sum fun n hn => pow_le_pow_left₀ ?_ (inv_anti₀ (by positivity) ?_) 2
                · have := norm2Pi_nonneg n; positivity
                · have := (norm2Pi_bounds_on_intShell hn).1; linarith
            _ = ((intShell r).card : ℝ) * (2 * Real.pi * (r : ℝ))⁻¹ ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast intShell_card_le hr1) (by positivity)
  have hharm : ∑ r ∈ Finset.Icc 1 N, (12 * (r : ℝ)) * (2 * Real.pi * (r : ℝ))⁻¹ ^ 2 ≤
      1 + Real.log K := by
    have hterm : ∀ r ∈ Finset.Icc 1 N,
        (12 * (r : ℝ)) * (2 * Real.pi * (r : ℝ))⁻¹ ^ 2 ≤ (r : ℝ)⁻¹ := by
      intro r hr
      have hrp : (0 : ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      have he : (12 * (r : ℝ)) * (2 * Real.pi * (r : ℝ))⁻¹ ^ 2 = (3 / Real.pi ^ 2) * (r : ℝ)⁻¹ := by
        field_simp; ring
      rw [he]
      refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr ?_)
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    have hh : ∑ r ∈ Finset.Icc 1 N, ((r : ℝ))⁻¹ = ((harmonic N : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    rw [hh]
    refine (harmonic_le_one_add_log N).trans ?_
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]; simp; exact hlogK
    · have hle : (N : ℝ) ≤ K := by
        have h1 : (N : ℝ) ≤ K / (2 * Real.pi) := Nat.floor_le (by positivity)
        have h2 : K / (2 * Real.pi) ≤ K := div_le_self (by linarith) (by linarith)
        linarith
      have := Real.log_le_log (by exact_mod_cast h0) hle
      linarith
  linarith

/-- The sum of `(M + |k|)⁻¹` over `|k| ≤ K` is at most `4 K`. -/
public lemma sum_inv_disk_le {Mc K : ℝ} (hM : 1 ≤ Mc) (hK : 1 ≤ K) :
    ∑ n ∈ intFreqDisk2Pi K, (Mc + norm2Pi n)⁻¹ ≤ 4 * K := by
  have h0mem : ((0, 0) : ℤ × ℤ) ∈ intFreqDisk2Pi K :=
    (mem_disk_iff (by linarith)).mpr (by unfold norm2Pi; simp; linarith)
  rw [← Finset.add_sum_erase _ _ h0mem]
  have hz : (Mc + norm2Pi (0, 0))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by have := norm2Pi_nonneg (0, 0); linarith)
  have hsum : ∑ n ∈ (intFreqDisk2Pi K).erase (0, 0), (Mc + norm2Pi n)⁻¹ ≤
      ∑ n ∈ (intFreqDisk2Pi K).erase (0, 0), (norm2Pi n)⁻¹ := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hne : n ≠ (0, 0) := (Finset.mem_erase.mp hn).1
    obtain ⟨hr1, _, hlow⟩ := mem_intShell_of_ne_zero hne
    have hpos : 0 < norm2Pi n := lt_of_lt_of_le (by
      have : (0 : ℝ) < ((max |n.1| |n.2|).toNat : ℝ) := by exact_mod_cast hr1
      positivity) hlow
    exact inv_anti₀ hpos (by linarith)
  have := disk_inv_norm_sum_le_29 (R := K) (by linarith)
  linarith

/-- The number of frequencies `|k| ≤ K` is at most `8 K²` if `1 ≤ K`. -/
public lemma card_disk_le {K : ℝ} (hK : 1 ≤ K) :
    ((intFreqDisk2Pi K).card : ℝ) ≤ 8 * K ^ 2 := by
  have h := sum_inv_disk_le (Mc := 1) le_rfl hK
  have h2 : ((intFreqDisk2Pi K).card : ℝ) * (2 * K)⁻¹ ≤ ∑ n ∈ intFreqDisk2Pi K, (1 + norm2Pi n)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => inv_anti₀ ?_ ?_
    · have := norm2Pi_nonneg n; positivity
    · have := (mem_disk_iff (by linarith)).mp hn; linarith
  have h3 := h2.trans h
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)] at h3
  nlinarith

end PCMMassGap
