-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsBump

/-!
# Block operators, step 1, part 0b: smoothness of the block weights

The `N`-th difference of the sampled bump with step `1 / L` is of size `L ^ (-N)`. This gives the smoothness of the kernel of the block average
and the decay of its symbol in `L |k|` (`[SharpO4, (A.1)]`), also at complex momentum.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-! ### Differences of a smooth function -/

/-- The difference with step `s`. -/
def dl (s : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun t => f (t - s) - f t

lemma dl_iter_bound (N : ℕ) : ∀ (f : ℝ → ℝ) (M : ℝ), ContDiff ℝ (⊤ : ℕ∞) f → (∀ t, |iteratedDeriv N f t| ≤ M) →
    ∀ s t, |((dl s)^[N] f) t| ≤ M * |s| ^ N := by
  induction N with
  | zero => intro f M _ h s t; simpa using h t
  | succ N ih =>
    intro f M hf h s t
    rw [Function.iterate_succ_apply]
    have hg : ContDiff ℝ (⊤ : ℕ∞) (dl s f) := (hf.comp (contDiff_id.sub contDiff_const)).sub hf
    have hN : ∀ {g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ N g := fun hg => hg.of_le (by exact_mod_cast le_top)
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t => f (t - s)) := hf.comp (contDiff_id.sub contDiff_const)
    have h1 : ∀ t, |iteratedDeriv N (dl s f) t| ≤ M * |s| := fun t => by
      have h2 : iteratedDeriv N (dl s f) t = iteratedDeriv N f (t - s) - iteratedDeriv N f t := by
        have h3 : dl s f = (fun t => f (t - s)) - f := rfl
        rw [h3, iteratedDeriv_sub (hN hs).contDiffAt (hN hf).contDiffAt, iteratedDeriv_comp_sub_const]
      have hd : ∀ x ∈ Set.univ, DifferentiableAt ℝ (iteratedDeriv N f) x := fun x _ =>
        (hf.differentiable_iteratedDeriv N (by exact_mod_cast WithTop.coe_lt_top N)).differentiableAt
      have h4 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := iteratedDeriv N f) (C := M) (s := Set.univ) (x := t) (y := t - s) hd
        (fun x _ => by rw [← iteratedDeriv_succ]; exact h x) convex_univ (Set.mem_univ _) (Set.mem_univ _)
      rw [h2]
      simpa using h4
    refine (ih (dl s f) (M * |s|) hg h1 s t).trans (le_of_eq ?_)
    rw [pow_succ]; ring

lemma dl_iter_support (N : ℕ) {f : ℝ → ℝ} {R : ℝ} (hf : ∀ t, R ≤ |t| → f t = 0) (s : ℝ) :
    ∀ t, R + N * |s| ≤ |t| → ((dl s)^[N] f) t = 0 := by
  induction N with
  | zero => intro t ht; simpa using hf t (by simpa using ht)
  | succ N ih =>
    intro t ht
    push_cast at ht
    rw [Function.iterate_succ_apply', dl, ih t (by linarith [abs_nonneg s]), sub_zero]
    refine ih _ ?_
    have := abs_sub_abs_le_abs_sub t (t - s)
    rw [sub_sub_cancel] at this
    linarith

variable (prof : SmoothL5Profile1D)

/-- The bounds of all differences of the bump. -/
lemma phi_dl (N : ℕ) : ∃ M ≥ 0, ∀ s t, |((dl s)^[N] prof.φ) t| ≤ M * |s| ^ N := by
  have hcs : HasCompactSupport prof.φ := HasCompactSupport.intro (K := Set.Icc (-1 : ℝ) 1) isCompact_Icc fun t ht =>
    prof.vanish_outside t (by
      by_contra h
      push Not at h
      exact ht ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩)
  have h1 : HasCompactSupport (iteratedDeriv N prof.φ) := by
    have h2 := hcs.iteratedFDeriv (𝕜 := ℝ) N
    refine h2.mono' ?_
    intro t ht
    refine subset_tsupport _ ?_
    rw [Function.mem_support] at ht ⊢
    intro h3
    apply ht
    rw [iteratedDeriv_eq_iteratedFDeriv, h3]; simp
  have h2 : Continuous (iteratedDeriv N prof.φ) := prof.smooth.continuous_iteratedDeriv N (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := h2.bounded_above_of_compact_support h1
  exact ⟨M, (norm_nonneg _).trans (hM 0), dl_iter_bound N _ M prof.smooth hM⟩

/-! ### The kernel of the block average -/

/-- The sampled bump on the integers. -/
noncomputable def wz (L : ℕ) (N : ℕ) (n : ℤ) : ℝ := ((dl (1 / L))^[N] prof.φ) (((n : ℝ) - blockCenterOffset L) / L)

variable {prof} {L : ℕ}

lemma wz_succ (hL : L ≠ 0) (N : ℕ) (n : ℤ) : wz prof L (N + 1) n = wz prof L N (n - 1) - wz prof L N n := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have h : ((n : ℝ) - blockCenterOffset L) / L - 1 / L = (((n - 1 : ℤ) : ℝ) - blockCenterOffset L) / L := by push_cast; ring
  rw [wz, Function.iterate_succ_apply', dl, h, wz, wz]

lemma wz_support (hL : 1 ≤ L) (N : ℕ) {n : ℤ} (h : wz prof L N n ≠ 0) : |(n : ℝ) - blockCenterOffset L| ≤ L / 5 + N := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra h1
  push Not at h1
  refine h (dl_iter_support N prof.vanish_outside _ _ ?_)
  rw [abs_of_pos (by positivity : 0 < 1 / (L : ℝ)), abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
  field_simp; linarith

lemma wz_nat (r : ℕ) : wz prof L 0 r = blockWeight1D prof L r := by simp [wz, blockWeight1D]

lemma wz_zero_off (hL : 1 ≤ L) {n : ℤ} (h : n < 0 ∨ (L : ℤ) ≤ n) : wz prof L 0 n = 0 := by
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  by_contra h1
  have h2 := wz_support hL 0 h1
  have h3 : blockCenterOffset L = ((L : ℝ) - 1) / 2 := rfl
  rw [abs_le] at h2
  push_cast at h2
  rcases h with h | h
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [h2.1]
  · have : (L : ℝ) ≤ n := by exact_mod_cast h
    linarith [h2.2]

lemma bk_eq (hL : 1 ≤ L) (x : LatticeSite) : bk prof L x = wz prof L 0 x.1 * wz prof L 0 x.2 / bsum prof L ^ 2 := by
  have h0 : ∑ s₁ ∈ Finset.range L, ∑ s₂ ∈ Finset.range L, blockWeight1D prof L s₁ * blockWeight1D prof L s₂ = bsum prof L ^ 2 := by
    rw [sq, bsum, Finset.sum_mul_sum]
  change blockAvgKernel prof L 0 x = _
  simp only [blockAvgKernel, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add, sub_zero]
  split_ifs with h
  · obtain ⟨a1, a2, a3, a4⟩ := h
    rw [blockAvgWeight, h0, ← wz_nat, ← wz_nat, Int.toNat_of_nonneg a1, Int.toNat_of_nonneg a3]
  · by_cases h1 : x.1 < 0 ∨ (L : ℤ) ≤ x.1
    · rw [wz_zero_off hL h1]; simp
    · have h2 : x.2 < 0 ∨ (L : ℤ) ≤ x.2 := by
        push Not at h1
        by_contra h3
        push Not at h3
        exact h ⟨h1.1, h1.2, h3.1, h3.2⟩
      rw [wz_zero_off hL h2]; simp

lemma dd_bk (hL : 1 ≤ L) (i k : ℕ) (x : LatticeSite) :
    (dd 0 ^ i * dd 1 ^ k * bk prof L) x = wz prof L i x.1 * wz prof L k x.2 / bsum prof L ^ 2 := by
  have hL0 : L ≠ 0 := by omega
  induction i generalizing x with
  | zero =>
    induction k generalizing x with
    | zero => rw [pow_zero, pow_zero, one_mul, one_mul, bk_eq hL]
    | succ k ih =>
      rw [show dd 0 ^ 0 * dd 1 ^ (k + 1) * bk prof L = dd 1 * (dd 0 ^ 0 * dd 1 ^ k * bk prof L) by ring, dd_mul_apply, ih, ih, wz_succ hL0]
      simp only [Prod.fst_sub, Prod.snd_sub, unitAxisStep, sub_zero]
      ring
  | succ i ih =>
    rw [show dd 0 ^ (i + 1) * dd 1 ^ k * bk prof L = dd 0 * (dd 0 ^ i * dd 1 ^ k * bk prof L) by ring, dd_mul_apply, ih, ih, wz_succ hL0]
    simp only [Prod.fst_sub, Prod.snd_sub, unitAxisStep, sub_zero]
    ring

/-- The kernel of the block average is smooth on the scale `L` and of size `L ^ (-2)`. -/
lemma bk_sm (prof : SmoothL5Profile1D) : ∃ C, ∀ L : ℕ, 10 ≤ L → Sm L 3 2 1 C (bk prof L) := by
  obtain ⟨c, hc, hb⟩ := bsum_lower prof
  choose M hM0 hM using phi_dl prof
  let M' : ℝ := M 0 + M 1 + M 2 + M 3
  have hM' : ∀ i ≤ 3, M i ≤ M' := fun i hi => by
    have := hM0 0; have := hM0 1; have := hM0 2; have := hM0 3
    simp only [M']
    interval_cases i <;> linarith
  have hM'0 : 0 ≤ M' := (hM0 0).trans (hM' 0 (by norm_num))
  refine ⟨M' * M' / c ^ 2 * Real.exp 2, fun L hL i k hik x => ?_⟩
  have hL10 : (10 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hS := hb L hL
  rw [dd_bk (by omega)]
  by_cases h0 : wz prof L i x.1 * wz prof L k x.2 = 0
  · rw [h0, zero_div, abs_zero]; positivity
  have h1 := wz_support (by omega) i (left_ne_zero_of_mul h0)
  have h2 := wz_support (by omega) k (right_ne_zero_of_mul h0)
  have hw : ∀ (N : ℕ) (n : ℤ), N ≤ 3 → |wz prof L N n| ≤ M' * (1 / (L : ℝ)) ^ N := fun N n hN => by
    have := hM N (1 / L) (((n : ℝ) - blockCenterOffset L) / L)
    rw [abs_of_pos (by positivity : 0 < 1 / (L : ℝ))] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hM' N hN) (by positivity))
  have hn : nrm x ≤ 2 * L := by
    have h3 : blockCenterOffset L = ((L : ℝ) - 1) / 2 := rfl
    have key : ∀ (n : ℤ) (N : ℕ), N ≤ 3 → |(n : ℝ) - blockCenterOffset L| ≤ L / 5 + N → |(n : ℝ)| ≤ L := fun n N hN h => by
      have hN' : (N : ℝ) ≤ 3 := by exact_mod_cast hN
      have := abs_add_le ((n : ℝ) - blockCenterOffset L) (blockCenterOffset L)
      rw [sub_add_cancel, abs_of_nonneg (by rw [h3]; linarith : 0 ≤ blockCenterOffset L)] at this
      linarith
    have := key _ i (by omega) h1
    have := key _ k (by omega) h2
    unfold nrm; linarith
  have h3 : 1 ≤ Real.exp 2 * Real.exp (-(1 / L * nrm x)) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : 1 / (L : ℝ) * nrm x ≤ 2 := by rw [one_div_mul_eq_div, div_le_iff₀ hL0]; exact hn
    linarith
  have h4 : |wz prof L i x.1 * wz prof L k x.2| ≤ M' * M' * (1 / (L : ℝ)) ^ (i + k) := by
    rw [abs_mul, pow_add]
    calc _ ≤ (M' * (1 / (L : ℝ)) ^ i) * (M' * (1 / (L : ℝ)) ^ k) :=
          mul_le_mul (hw i _ (by omega)) (hw k _ (by omega)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h5 : (c * L) ^ 2 ≤ bsum prof L ^ 2 := pow_le_pow_left₀ (by positivity) hS 2
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ bsum prof L ^ 2)]
  have h6 : (1 / (L : ℝ)) ^ (2 + i + k) = (1 / (L : ℝ)) ^ (i + k) * (1 / (L : ℝ) ^ 2) := by
    rw [show 2 + i + k = i + k + 2 by ring, pow_add, one_div_pow (L : ℝ) 2]
  calc _ ≤ M' * M' * (1 / (L : ℝ)) ^ (i + k) / (c * L) ^ 2 := div_le_div₀ (by positivity) h4 (by positivity) h5
    _ = M' * M' / c ^ 2 * (1 / (L : ℝ)) ^ (2 + i + k) * 1 := by
        rw [h6]; field_simp
    _ ≤ M' * M' / c ^ 2 * (1 / (L : ℝ)) ^ (2 + i + k) * (Real.exp 2 * Real.exp (-(1 / L * nrm x))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-! ### Decay of the symbol of the bump -/

/-- Multiplication by `exp (i z) - 1` is a difference of the weights. -/
lemma sum_wz (hL : 1 ≤ L) (z : ℂ) (N : ℕ) :
    (Summable fun n : ℤ => (wz prof L N n : ℂ) * Complex.exp (Complex.I * z * n)) ∧
      ∑' n : ℤ, (wz prof L N n : ℂ) * Complex.exp (Complex.I * z * n) =
        (Complex.exp (Complex.I * z) - 1) ^ N * ∑' n : ℤ, (wz prof L 0 n : ℂ) * Complex.exp (Complex.I * z * n) := by
  have hs : ∀ N, Summable fun n : ℤ => (wz prof L N n : ℂ) * Complex.exp (Complex.I * z * n) := fun N => by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(L + N : ℤ)) (2 * L + N)) fun n hn => ?_
    have h0 : wz prof L N n = 0 := by
      by_contra h
      have h1 := wz_support hL N h
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      have h3 : blockCenterOffset L = ((L : ℝ) - 1) / 2 := rfl
      rw [h3, abs_le] at h1
      refine hn (Finset.mem_Icc.2 ⟨?_, ?_⟩)
      · have : -((L : ℝ) + N) ≤ n := by linarith [h1.1]
        exact_mod_cast this
      · have : (n : ℝ) ≤ 2 * L + N := by linarith [h1.2]
        exact_mod_cast this
    rw [h0]; simp
  refine ⟨hs N, ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∑' n : ℤ, (wz prof L N (n - 1) : ℂ) * Complex.exp (Complex.I * z * n) =
        Complex.exp (Complex.I * z) * ∑' n : ℤ, (wz prof L N n : ℂ) * Complex.exp (Complex.I * z * n) := by
      rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
      refine tsum_congr fun n => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [show Complex.I * z * ((n + 1 : ℤ) : ℂ) = Complex.I * z + Complex.I * z * n by push_cast; ring, Complex.exp_add]; ring
    have h2 : Summable fun n : ℤ => (wz prof L N (n - 1) : ℂ) * Complex.exp (Complex.I * z * n) := by
      have h3 := ((Equiv.subRight (1 : ℤ)).summable_iff.2 (hs N)).mul_left (Complex.exp (Complex.I * z))
      refine h3.congr fun n => ?_
      simp only [Function.comp_apply, Equiv.subRight_apply]
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    calc _ = ∑' n : ℤ, ((wz prof L N (n - 1) : ℂ) * Complex.exp (Complex.I * z * n) - (wz prof L N n : ℂ) * Complex.exp (Complex.I * z * n)) :=
          tsum_congr fun n => by rw [wz_succ (by omega)]; push_cast; ring
      _ = (Complex.exp (Complex.I * z) - 1) * ∑' n : ℤ, (wz prof L N n : ℂ) * Complex.exp (Complex.I * z * n) := by
          rw [h2.tsum_sub (hs N), h1]; ring
      _ = _ := by rw [ih]; ring

/-- **Decay of the symbol of the bump**, `[SharpO4, (A.1)]`. -/
lemma bZ_decay (prof : SmoothL5Profile1D) (N : ℕ) : ∃ C ≥ 0, ∀ L : ℕ, 10 ≤ L → ∀ z : ℂ, |z.im| ≤ 1 / L →
    ‖bZ prof L z‖ * dZ z ^ N ≤ C * (1 / (L : ℝ)) ^ N := by
  obtain ⟨c, hc, hb⟩ := bsum_lower prof
  obtain ⟨M, hM0, hM⟩ := phi_dl prof N
  refine ⟨(5 + 2 * N) * M / c * Real.exp (3 + N), by positivity, fun L hL z hz => ?_⟩
  have hL10 : (10 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hS := hb L hL
  have hSpos : 0 < bsum prof L := bsum_pos hL
  have hco : blockCenterOffset L = ((L : ℝ) - 1) / 2 := rfl
  set T := ∑' n : ℤ, (wz prof L 0 n : ℂ) * Complex.exp (Complex.I * z * n) with hT
  have h1 : bZ prof L z = Complex.exp (-(Complex.I * z * blockCenterOffset L)) * (T / bsum prof L) := by
    have h2 : T = ∑ r ∈ Finset.range L, (blockWeight1D prof L r : ℂ) * Complex.exp (Complex.I * z * r) := by
      have h3 : T = ∑ n ∈ (Finset.range L).map ⟨(fun r : ℕ => (r : ℤ)), Nat.cast_injective⟩, (wz prof L 0 n : ℂ) * Complex.exp (Complex.I * z * n) := by
        refine tsum_eq_sum fun n hn => ?_
        have h4 : n < 0 ∨ (L : ℤ) ≤ n := by
          by_contra h5
          push Not at h5
          refine hn (Finset.mem_map.2 ⟨n.toNat, Finset.mem_range.2 (by omega), ?_⟩)
          exact Int.toNat_of_nonneg h5.1
        rw [wz_zero_off (by omega) h4]; simp
      rw [h3, Finset.sum_map]
      exact Finset.sum_congr rfl fun r _ => by simp only [Function.Embedding.coeFn_mk]; rw [wz_nat]; push_cast; rfl
    rw [bZ_eq_exp, h2, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [nw, show Complex.I * z * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ) = -(Complex.I * z * blockCenterOffset L) + Complex.I * z * r by
      push_cast; ring, Complex.exp_add]
    push_cast; ring
  have h2 : ‖Complex.exp (-(Complex.I * z * blockCenterOffset L))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have : (-(Complex.I * z * (blockCenterOffset L : ℂ))).re = z.im * blockCenterOffset L := by simp
    rw [this]
    have h3 : z.im ≤ 1 / L := (le_abs_self _).trans hz
    have h4 : 0 ≤ blockCenterOffset L := by rw [hco]; linarith
    calc z.im * blockCenterOffset L ≤ 1 / L * blockCenterOffset L := mul_le_mul_of_nonneg_right h3 h4
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one hL0, hco]; linarith
  have h3 : ‖T‖ * dZ z ^ N ≤ (5 + 2 * N) * L * (M * (1 / (L : ℝ)) ^ N * Real.exp (2 + N)) := by
    obtain ⟨a1, a2⟩ := sum_wz (prof := prof) (by omega : 1 ≤ L) z N
    have h4 : ‖T‖ * dZ z ^ N = ‖∑' n : ℤ, (wz prof L N n : ℂ) * Complex.exp (Complex.I * z * n)‖ := by
      rw [a2, norm_mul, norm_pow, mul_comm]; rfl
    have h5 : ∀ n : ℤ, wz prof L N n ≠ 0 → |(n : ℝ)| ≤ 2 * L + N := fun n hn => by
      have := wz_support (by omega) N hn
      rw [hco, abs_le] at this
      rw [abs_le]; constructor <;> linarith [this.1, this.2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have h6 : ∑' n : ℤ, (wz prof L N n : ℂ) * Complex.exp (Complex.I * z * n) =
        ∑ n ∈ Finset.Icc (-(2 * L + N : ℤ)) (2 * L + N), (wz prof L N n : ℂ) * Complex.exp (Complex.I * z * n) := by
      refine tsum_eq_sum fun n hn => ?_
      have h0 : wz prof L N n = 0 := by
        by_contra h
        have h7 := abs_le.1 (h5 n h)
        exact hn (Finset.mem_Icc.2 ⟨by exact_mod_cast h7.1, by exact_mod_cast h7.2⟩)
      rw [h0]; simp
    rw [h4, h6]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _n ∈ Finset.Icc (-(2 * L + N : ℤ)) (2 * L + N), M * (1 / (L : ℝ)) ^ N * Real.exp (2 + N) := Finset.sum_le_sum fun n hn => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have h7 := hM (1 / L) (((n : ℝ) - blockCenterOffset L) / L)
          rw [abs_of_pos (by positivity : 0 < 1 / (L : ℝ))] at h7
          refine mul_le_mul h7 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          have h8 : (Complex.I * z * (n : ℂ)).re = -(z.im * n) := by
            rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal]; simp
          rw [h8]
          have h9 : |(n : ℝ)| ≤ 2 * L + N := by
            have := Finset.mem_Icc.1 hn
            rw [abs_le]; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
          calc -(z.im * n) ≤ |z.im| * |(n : ℝ)| := by rw [← abs_mul]; exact neg_le_abs _
            _ ≤ 1 / L * (2 * L + N) := mul_le_mul hz h9 (abs_nonneg _) (by positivity)
            _ = 2 + N / L := by field_simp
            _ ≤ 2 + N := by linarith [div_le_self (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hL1]
      _ = (4 * L + 2 * N + 1) * (M * (1 / (L : ℝ)) ^ N * Real.exp (2 + N)) := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          congr 1
          have : ((2 * L + N + 1 - -(2 * L + N : ℤ)).toNat : ℤ) = 4 * L + 2 * N + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
          exact_mod_cast this
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [h1, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSpos]
  have hd := dZ_nonneg z
  calc _ = ‖Complex.exp (-(Complex.I * z * blockCenterOffset L))‖ * ((‖T‖ * dZ z ^ N) / bsum prof L) := by ring
    _ ≤ Real.exp 1 * ((5 + 2 * N) * L * (M * (1 / (L : ℝ)) ^ N * Real.exp (2 + N)) / (c * L)) :=
        mul_le_mul h2 (div_le_div₀ (by positivity) h3 (by positivity) hS) (by positivity) (Real.exp_pos _).le
    _ = (5 + 2 * N) * M / c * (Real.exp 1 * Real.exp (2 + N)) * (1 / (L : ℝ)) ^ N := by field_simp
    _ = _ := by rw [← Real.exp_add]; congr 3; ring

end BKer

end PCMMassGap
