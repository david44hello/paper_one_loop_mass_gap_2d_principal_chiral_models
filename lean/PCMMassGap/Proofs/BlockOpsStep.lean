-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsStepB

/-!
# Block operators, step 1d: invariance and contraction (`[SharpO4, (4.1) and Lemma A.1]`)

The class `KClass` (holomorphic on a fixed strip, `K = D + O(|p|⁴)`, bounded below at real momenta) is invariant under the recursion with fixed
constants, and the recursion contracts the distance `sup |K - K'| / |p|⁴` by `C / L²`. So neither the closed formula `(4.5)` nor the sums
over shells `(A.3), (A.4)` are needed.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {prof : SmoothL5Profile1D}

/-- Lower bound of `|d|²` for the momenta outside the principal cell. -/
lemma dZ_off {L : ℕ} (hL : 1 ≤ L) {w : ℂ} (h : |w.im| ≤ 1) (h1 : |w.re| ≤ Real.pi) (h2 : Real.pi / L ≤ |w.re|) :
    1 / (2 * (L : ℝ) ^ 2) ≤ dZ w ^ 2 := by
  have hpi := Real.pi_pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h3 : Real.cos w.re ≤ 1 - 2 / Real.pi ^ 2 * (Real.pi / L) ^ 2 := by
    refine (Real.cos_le_one_sub_mul_cos_sq h1).trans ?_
    have := pow_le_pow_left₀ (by positivity) h2 2
    rw [sq_abs] at this
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 / Real.pi ^ 2 by positivity)
    linarith
  have h4 : 2 / Real.pi ^ 2 * (Real.pi / L) ^ 2 = 2 * (1 / (L : ℝ) ^ 2) := by field_simp
  have h5 : 1 / 3 ≤ Real.exp (-w.im) := by
    have h8 : Real.exp w.im * Real.exp (-w.im) = 1 := by rw [← Real.exp_add]; simp
    have h9 := exp_le_three (t := w.im) ((le_abs_self _).trans h)
    nlinarith [Real.exp_pos (-w.im)]
  have h6 : 0 < 1 / (L : ℝ) ^ 2 := by positivity
  have h7 : 1 / (2 * (L : ℝ) ^ 2) = 1 / 2 * (1 / (L : ℝ) ^ 2) := by field_simp
  rw [h7, dZ_sq]
  rw [h4] at h3
  nlinarith [sq_nonneg (1 - Real.exp (-w.im)), mul_le_mul h5 (by linarith : 2 * (1 / (L : ℝ) ^ 2) ≤ 1 - Real.cos w.re) (by positivity) (Real.exp_pos _).le]

lemma lapR_per (p : ℝ × ℝ) (k1 k2 : ℤ) : lapR (p.1 + 2 * Real.pi * k1, p.2 + 2 * Real.pi * k2) = lapR p := by
  have h : ∀ (x : ℝ) (k : ℤ), Real.cos (x + 2 * Real.pi * k) = Real.cos x := fun x k => by
    rw [mul_comm]; exact Real.cos_add_int_mul_two_pi x k
  simp only [lapR, h]

/-- The absolute bound of the denominator. -/
noncomputable def cF (A : ℝ) : ℝ := 83521 + 1421 * (1 + 9 * A)

/-- The absolute constant of the expansion. -/
noncomputable def cN (A : ℝ) : ℝ := 20000 * (250669 + 2352 * (1 + 9 * A))

namespace Ctx

variable {δ CZ c A : ℝ} {L : ℕ} {K K' : ℂ × ℂ → ℂ}

/-- **Invariance.** -/
lemma step_class (X : Ctx prof δ CZ c A L K) (hδA : δ * cF A ≤ 1 / 1280) (hN : cN A ≤ CZ) (hc : c ≤ 1 / (5 * cF A)) :
    KClass δ CZ c (stepZ prof L K) where
  per1 := step_per1 X.Lne X.hK
  per2 := step_per2 X.Lne X.hK
  even1 := step_even1 X.Lne X.hK
  even2 := step_even2 X.Lne X.hK
  conj := step_conj X.hK
  diff z hz := by
    have hpi := Real.pi_pos
    obtain ⟨k1, hk1⟩ := exists_red z.1.re
    obtain ⟨k2, hk2⟩ := exists_red z.2.re
    have e : ∀ (w : ℂ) (k : ℤ), (w + 2 * Real.pi * k).re = w.re + 2 * Real.pi * k ∧ (w + 2 * Real.pi * k).im = w.im := fun w k => by
      rw [show w + 2 * Real.pi * k = w + ((2 * Real.pi * k : ℝ) : ℂ) by push_cast; ring]
      simp
    refine (diffAt_of_per (step_per1 X.Lne X.hK) (step_per2 X.Lne X.hK) k1 k2 ?_).differentiableWithinAt
    refine X.step_diffAt_cell hδA ⟨?_, ?_⟩ ?_ ?_
    · rw [(e _ _).2]; exact hz.1
    · rw [(e _ _).2]; exact hz.2
    · rw [(e _ _).1]; linarith
    · rw [(e _ _).1]; linarith
  near := strip_of_cell (P := fun z => ‖stepZ prof L K z - lapZ z‖ ≤ CZ * rr z ^ 2)
    (fun z => by simp only [step_per1 X.Lne X.hK, lapZ_per1, rr_per1]) (fun z => by simp only [step_per2 X.Lne X.hK, lapZ_per2, rr_per2])
    fun z _ hc' => (X.step_near hδA (hc'.mono (by linarith) le_rfl)).trans (mul_le_mul_of_nonneg_right hN (by positivity))
  lower p := by
    obtain ⟨k1, hk1⟩ := exists_red p.1
    obtain ⟨k2, hk2⟩ := exists_red p.2
    have h1 := X.step_lower_cell (p := (p.1 + 2 * Real.pi * k1, p.2 + 2 * Real.pi * k2)) hk1 hk2
    rw [lapR_per] at h1
    have h2 := per_int (step_per1 X.Lne X.hK) (step_per2 X.Lne X.hK) k1 k2 ((p.1 : ℂ), (p.2 : ℂ)) (G := stepZ prof L K)
    push_cast at h1
    simp only at h2
    rw [h2] at h1
    exact (mul_le_mul_of_nonneg_right hc (lapR_nonneg p)).trans h1

variable (X : Ctx prof δ CZ c A L K) (X' : Ctx prof δ CZ c A L K') {N : ℝ} (hN : 0 ≤ N)
  (hd : ∀ z ∈ strip δ, ‖K z - K' z‖ ≤ N * rr z ^ 2)

include X X' hN hd

/-! ### Differences on the cell -/

lemma Sig_diff {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) :
    ‖SigZ prof L K z - SigZ prof L K' z‖ ≤ 16 * A * N / c ^ 2 * (1 / (L : ℝ) ^ 2) := by
  have hL0 := X.L0
  have hc := X.hc
  have h1 : ∀ l ∈ (box L).erase (0, 0), ‖betaZ prof L (ali L z l) / K (ali L z l) - betaZ prof L (ali L z l) / K' (ali L z l)‖ ≤
      ‖betaZ prof L (ali L z l)‖ * (16 * N / c ^ 2) := fun l hl => by
    obtain ⟨hl0, hl⟩ := Finset.mem_erase.1 hl
    obtain ⟨a1, a2, a3, a4, _⟩ := X.alias_bounds hz hl hl0
    obtain ⟨_, _, b3, b4, _⟩ := X'.alias_bounds hz hl hl0
    set w := ali L z l
    have e : betaZ prof L w / K w - betaZ prof L w / K' w = betaZ prof L w * ((K' w - K w) / (K w * K' w)) := by field_simp
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_div, norm_mul, norm_sub_rev]
    have h2 : c / 4 * rr w * (c / 4 * rr w) ≤ ‖K w‖ * ‖K' w‖ := mul_le_mul a3 b3 (by positivity) (norm_nonneg _)
    calc _ ≤ N * rr w ^ 2 / (c / 4 * rr w * (c / 4 * rr w)) := div_le_div₀ (by positivity) (hd w a1) (by positivity) h2
      _ = _ := by field_simp; norm_num
  have h2 : ∑ l ∈ (box L).erase (0, 0), ‖betaZ prof L (ali L z l)‖ ≤ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _).trans
      (X.sum z (hz.2.1.trans (by norm_num)) (hz.2.2.trans (by norm_num)))
  have h3 := (norm_sum_le _ _).trans (Finset.sum_le_sum h1)
  rw [← Finset.sum_mul] at h3
  rw [SigZ, SigZ, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have h4 : ‖(1 / (L : ℂ) ^ 2)‖ = 1 / (L : ℝ) ^ 2 := by simp
  rw [h4, mul_comm]
  refine mul_le_mul_of_nonneg_right (h3.trans ?_) (by positivity)
  calc _ ≤ A * (16 * N / c ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

lemma dv_diff {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) :
    ‖K (dv L z) - K' (dv L z)‖ ≤ N * (256 * ns z ^ 2 / (L : ℝ) ^ 4) := by
  have hw := X.mem_strip (X.dv_small hz.2.1 hz.2.2).1 (X.dv_small hz.2.1 hz.2.2).2
  refine (hd _ hw).trans (mul_le_mul_of_nonneg_left ?_ hN)
  have h2 := pow_le_pow_left₀ (rr_nonneg _) (X.K_dv hz).2 2
  refine h2.trans (le_of_eq ?_)
  have := X.L0
  field_simp; ring

/-- **Contraction on the cell.** -/
lemma step_diff_cell (hδA : δ * cF A ≤ 1 / 1280) {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 4) δ z) :
    ‖stepZ prof L K z - stepZ prof L K' z‖ ≤ 640000 * (21381376 + 38416 * A / c ^ 2) / (L : ℝ) ^ 2 * N * rr z ^ 2 := by
  have hA := X.hA
  have hL0 := X.L0
  have hc := X.hc
  have hz' : Cell (Real.pi + 1 / 2) (1 / 10) z := hz.mono (by linarith) (X.hδ1.trans (by norm_num))
  have hn := ns_nonneg z
  have hF := X.F_lower hδA hz
  have hF' := X'.F_lower hδA hz
  have hF0 : FZ prof L K z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hF)
  have hF0' : FZ prof L K' z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hF')
  have d1 := dv_diff X X' hN hd hz'
  have d2 := Sig_diff X X' hN hd hz'
  have k1 := (X.K_dv hz').1
  have k2 := (X'.K_dv hz').1
  have b1 := (X.beta_near hz').1
  set u := K (dv L z)
  set u' := K' (dv L z)
  set S := SigZ prof L K z
  set S' := SigZ prof L K' z
  set β := betaZ prof L (dv L z)
  have e : stepZ prof L K z - stepZ prof L K' z =
      ((L : ℂ) ^ 2 * (u - u') * β + ((L : ℂ) ^ 2 * u) * ((L : ℂ) ^ 2 * u') * (S' - S)) / (FZ prof L K z * FZ prof L K' z) := by
    rw [X.step_eq hz, X'.step_eq hz, div_sub_div _ _ hF0 hF0']
    congr 1
    simp only [FZ]; ring
  have t1 : ‖(L : ℂ) ^ 2 * (u - u') * β‖ ≤ (L : ℝ) ^ 2 * (N * (256 * ns z ^ 2 / (L : ℝ) ^ 4)) * 83521 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left d1 (by positivity)) b1 (norm_nonneg _) (by positivity)
  have t2 : ‖((L : ℂ) ^ 2 * u) * ((L : ℂ) ^ 2 * u') * (S' - S)‖ ≤ (49 * ns z) * (49 * ns z) * (16 * A * N / c ^ 2 * (1 / (L : ℝ) ^ 2)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_sub_rev S' S]
    exact mul_le_mul (mul_le_mul k1 k2 (by positivity) (by positivity)) d2 (norm_nonneg _) (by positivity)
  have hns : ns z ^ 2 ≤ 625 * rr z ^ 2 := by
    have h1 := ns_le_rr z (hz'.2.1.trans (by norm_num)) (hz'.2.2.trans (by norm_num)) hz'.1.1 hz'.1.2
    have h2 := pow_le_pow_left₀ hn h1 2
    linarith [show (25 * rr z) ^ 2 = 625 * rr z ^ 2 by ring]
  have hFF : 1 / 1024 ≤ ‖FZ prof L K z‖ * ‖FZ prof L K' z‖ := by
    have := mul_le_mul hF hF' (by norm_num) (norm_nonneg _)
    linarith
  rw [e, norm_div, norm_mul, div_le_iff₀ (by linarith)]
  have hB : 0 ≤ (21381376 + 38416 * A / c ^ 2) / (L : ℝ) ^ 2 * N := by positivity
  calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add t1 t2)
    _ = (21381376 + 38416 * A / c ^ 2) / (L : ℝ) ^ 2 * N * ns z ^ 2 := by field_simp; ring
    _ ≤ (21381376 + 38416 * A / c ^ 2) / (L : ℝ) ^ 2 * N * (625 * rr z ^ 2) := mul_le_mul_of_nonneg_left hns hB
    _ = 640000 * (21381376 + 38416 * A / c ^ 2) / (L : ℝ) ^ 2 * N * rr z ^ 2 * (1 / 1024) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFF (by positivity)

lemma F_diff {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) :
    ‖FZ prof L K z - FZ prof L K' z‖ ≤ (215296 * (1 + 9 * A) + 22736 * A / c ^ 2) * N := by
  have hA := X.hA
  have hL0 := X.L0
  have hc := X.hc
  have hL2 : 1 / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith [X.Lten])
  have hn := ns_nonneg z
  have n3 := (cell_norm hz).2.2
  have d1 := dv_diff X X' hN hd hz
  have d2 := Sig_diff X X' hN hd hz
  have k2 := (X'.K_dv hz).1
  have hS : ‖(1 : ℂ) + SigZ prof L K z‖ ≤ 1 + 9 * A := (norm_add_le _ _).trans (by rw [norm_one]; linarith [X.Sig_bound hz])
  have e : FZ prof L K z - FZ prof L K' z = (L : ℂ) ^ 2 * (K (dv L z) - K' (dv L z)) * (1 + SigZ prof L K z) +
      (L : ℂ) ^ 2 * K' (dv L z) * (SigZ prof L K z - SigZ prof L K' z) := by simp only [FZ]; ring
  have hn2 : ns z ^ 2 ≤ 841 := by nlinarith
  have t1 : ‖(L : ℂ) ^ 2 * (K (dv L z) - K' (dv L z)) * (1 + SigZ prof L K z)‖ ≤ 215296 * N * (1 + 9 * A) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul ?_ hS (norm_nonneg _) (by positivity)
    calc _ ≤ (L : ℝ) ^ 2 * (N * (256 * ns z ^ 2 / (L : ℝ) ^ 4)) := mul_le_mul_of_nonneg_left d1 (by positivity)
      _ = 256 * N * ns z ^ 2 * (1 / (L : ℝ) ^ 2) := by field_simp
      _ ≤ 256 * N * 841 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hn2 (by positivity)) hL2 (by positivity) (by positivity)
      _ = _ := by ring
  have t2 : ‖(L : ℂ) ^ 2 * K' (dv L z) * (SigZ prof L K z - SigZ prof L K' z)‖ ≤ 1421 * (16 * A * N / c ^ 2 * 1) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul (by linarith) (d2.trans (mul_le_mul_of_nonneg_left hL2 (by positivity))) (norm_nonneg _) (by norm_num)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  ring

omit X' hN hd

/-! ### The quotient -/

lemma rat_per1 (z : ℂ × ℂ) : ratZ prof L K (z.1 + 2 * Real.pi, z.2) = ratZ prof L K z := by
  have h := per_int (step_per1 (prof := prof) X.Lne X.hK) (step_per2 X.Lne X.hK) L 0 (L * z.1, L * z.2)
  have e : ((L : ℂ) * z.1 + 2 * Real.pi * (L : ℤ), (L : ℂ) * z.2 + 2 * Real.pi * (0 : ℤ)) = ((L : ℂ) * (z.1 + 2 * Real.pi), (L : ℂ) * z.2) := by
    ext <;> push_cast <;> ring
  rw [e] at h
  simp only [ratZ, X.hK.per1, betaZ_per1, h]

lemma rat_per2 (z : ℂ × ℂ) : ratZ prof L K (z.1, z.2 + 2 * Real.pi) = ratZ prof L K z := by
  have h := per_int (step_per1 (prof := prof) X.Lne X.hK) (step_per2 X.Lne X.hK) 0 L (L * z.1, L * z.2)
  have e : ((L : ℂ) * z.1 + 2 * Real.pi * (0 : ℤ), (L : ℂ) * z.2 + 2 * Real.pi * (L : ℤ)) = ((L : ℂ) * z.1, (L : ℂ) * (z.2 + 2 * Real.pi)) := by
    ext <;> push_cast <;> ring
  rw [e] at h
  simp only [ratZ, X.hK.per2, betaZ_per2, h]

/-- The quotient near zero momentum. -/
lemma rat_principal {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 4) δ (L * z.1, L * z.2)) (hδA : δ * cF A ≤ 1 / 1280) :
    ratZ prof L K z = (L : ℂ) ^ 2 / FZ prof L K (L * z.1, L * z.2) := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast X.Lne
  have e : dv L ((L : ℂ) * z.1, (L : ℂ) * z.2) = z := by ext <;> simp only [dv] <;> field_simp
  have hF0 : FZ prof L K (L * z.1, L * z.2) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (X.F_lower hδA hz))
  by_cases h : K z = 0
  · rw [ratZ, ite_eq_left h, FZ, e, h, mul_zero, zero_mul, add_zero]
  · rw [ratZ, ite_eq_right h, X.step_eq hz, e]; field_simp

lemma scale_im {z : ℂ × ℂ} (hz : z ∈ strip (δ / L)) : ((L : ℂ) * z.1, (L : ℂ) * z.2) ∈ strip δ := by
  have hL0 := X.L0
  have key : ∀ w : ℂ, |w.im| < δ / L → |((L : ℂ) * w).im| < δ := fun w hw => by
    rw [show (L : ℂ) * w = ((L : ℝ) : ℂ) * w by push_cast; rfl, Complex.im_ofReal_mul, abs_mul, abs_of_pos hL0]
    rw [lt_div_iff₀ hL0] at hw; linarith
  exact ⟨key _ hz.1, key _ hz.2⟩

lemma im_small {z : ℂ × ℂ} (hz : z ∈ strip (δ / L)) : |z.1.im| ≤ 1 / (10 * L) ∧ |z.2.im| ≤ 1 / (10 * L) := by
  have hL0 := X.L0
  have h : δ / L ≤ 1 / (10 * L) := by
    rw [div_le_div_iff₀ hL0 (by positivity)]; nlinarith [X.hδ1]
  exact ⟨hz.1.le.trans h, hz.2.le.trans h⟩

/-- Outside the principal cell the precision is of order `L⁻²` at least. -/
lemma rat_off {z : ℂ × ℂ} (hz : z ∈ strip (δ / L)) (h1 : |z.1.re| ≤ Real.pi) (h2 : |z.2.re| ≤ Real.pi)
    (h : Real.pi / L ≤ |z.1.re| ∨ Real.pi / L ≤ |z.2.re|) : z ∈ strip δ ∧ K z ≠ 0 ∧ 1 / ‖K z‖ ≤ 8 * (L : ℝ) ^ 2 / c ∧ 0 < rr z ∧ c / 4 * rr z ≤ ‖K z‖ := by
  have hL0 := X.L0
  have hc := X.hc
  obtain ⟨i1, i2⟩ := X.im_small hz
  have hle : 1 / (10 * (L : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [X.Lten]
  have hL1 : 1 ≤ L := by have := X.hL.ten; omega
  have h3 : 1 / (2 * (L : ℝ) ^ 2) ≤ rr z := by
    rcases h with h | h
    · have := dZ_off hL1 (i1.trans hle) h1 h
      unfold rr; linarith [sq_nonneg (dZ z.2)]
    · have := dZ_off hL1 (i2.trans hle) h2 h
      unfold rr; linarith [sq_nonneg (dZ z.1)]
  have h4 := (X.off i1 i2 h3).1
  have h5 : c / (8 * (L : ℝ) ^ 2) ≤ ‖K z‖ := by
    refine le_trans ?_ h4
    calc c / (8 * (L : ℝ) ^ 2) = c / 4 * (1 / (2 * (L : ℝ) ^ 2)) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : 0 < ‖K z‖ := lt_of_lt_of_le (by positivity) h5
  refine ⟨X.mem_strip i1 i2, norm_pos_iff.1 h6, ?_, lt_of_lt_of_le (by positivity) h3, h4⟩
  have h7 := one_div_le_one_div_of_le (by positivity) h5
  rwa [one_div_div] at h7

/-- The momenta of the fundamental cell are principal or off. -/
lemma cases_cell {z : ℂ × ℂ} (hz : z ∈ strip (δ / L)) (ε : ℝ) (hε : 0 ≤ ε) :
    (|((L : ℂ) * z.1).re| ≤ Real.pi + ε ∧ |((L : ℂ) * z.2).re| ≤ Real.pi + ε ∧ Cell (Real.pi + ε) δ (L * z.1, L * z.2)) ∨
      (Real.pi / L < |z.1.re| ∨ Real.pi / L < |z.2.re|) := by
  have hL0 := X.L0
  have key : ∀ w : ℂ, |((L : ℂ) * w).re| = L * |w.re| := fun w => by
    rw [show (L : ℂ) * w = ((L : ℝ) : ℂ) * w by push_cast; rfl, Complex.re_ofReal_mul, abs_mul, abs_of_pos hL0]
  have him := X.scale_im hz
  by_cases h1 : |z.1.re| ≤ Real.pi / L
  · by_cases h2 : |z.2.re| ≤ Real.pi / L
    · left
      rw [le_div_iff₀ hL0] at h1 h2
      have a1 : |((L : ℂ) * z.1).re| ≤ Real.pi + ε := by rw [key]; linarith
      have a2 : |((L : ℂ) * z.2).re| ≤ Real.pi + ε := by rw [key]; linarith
      exact ⟨a1, a2, ⟨a1, a2⟩, him.1.le, him.2.le⟩
    · push Not at h2; exact Or.inr (Or.inr h2)
  · push Not at h1; exact Or.inr (Or.inl h1)

/-- Bound of the quotient. -/
lemma rat_bound (hδA : δ * cF A ≤ 1 / 1280) (hN' : cN A ≤ CZ) (hc' : c ≤ 1 / (5 * cF A)) :
    ∀ z ∈ strip (δ / L), ‖ratZ prof L K z‖ ≤ (32 + (96 + 1024 * CZ) * 8 / c) * (L : ℝ) ^ 2 := by
  have hc := X.hc
  have hCZ := X.hCZ
  have hS := X.step_class hδA hN' hc'
  refine strip_of_cell (P := fun z => ‖ratZ prof L K z‖ ≤ (32 + (96 + 1024 * CZ) * 8 / c) * (L : ℝ) ^ 2)
    (fun z => by simp only [X.rat_per1]) (fun z => by simp only [X.rat_per2]) fun z hz hcell => ?_
  rcases X.cases_cell hz (1 / 4) (by norm_num) with ⟨_, _, h⟩ | h
  · rw [X.rat_principal h hδA, norm_div, norm_pow, Complex.norm_natCast]
    have hF := X.F_lower hδA h
    have h0 : 0 ≤ (96 + 1024 * CZ) * 8 / c * (L : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ (by linarith)]
    have h1 : 0 ≤ (32 + (96 + 1024 * CZ) * 8 / c) * (L : ℝ) ^ 2 := by positivity
    calc (L : ℝ) ^ 2 = 32 * (L : ℝ) ^ 2 * (1 / 32) := by ring
      _ ≤ (32 + (96 + 1024 * CZ) * 8 / c) * (L : ℝ) ^ 2 * (1 / 32) := by rw [add_mul]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hF h1
  · obtain ⟨_, h2, h3, _⟩ := X.rat_off hz hcell.1.1 hcell.1.2 (h.imp le_of_lt le_of_lt)
    have XS : Ctx prof δ CZ c A L (stepZ prof L K) := { X with hK := hS }
    have h4 := XS.K_bound' (X.scale_im hz)
    rw [ratZ, ite_eq_right h2, norm_div, div_eq_mul_one_div]
    calc _ ≤ (96 + 1024 * CZ) * (8 * (L : ℝ) ^ 2 / c) := mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = (96 + 1024 * CZ) * 8 / c * (L : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Holomorphy of the quotient. -/
lemma rat_diff (hδA : δ * cF A ≤ 1 / 1280) (hN' : cN A ≤ CZ) (hc' : c ≤ 1 / (5 * cF A)) :
    DifferentiableOn ℂ (ratZ prof L K) (strip (δ / L)) := fun z0 hz0 => by
  have hpi := Real.pi_pos
  have hL0 := X.L0
  have hS := X.step_class hδA hN' hc'
  obtain ⟨k1, hk1⟩ := exists_red z0.1.re
  obtain ⟨k2, hk2⟩ := exists_red z0.2.re
  have e : ∀ (w : ℂ) (k : ℤ), (w + 2 * Real.pi * k).re = w.re + 2 * Real.pi * k ∧ (w + 2 * Real.pi * k).im = w.im := fun w k => by
    rw [show w + 2 * Real.pi * k = w + ((2 * Real.pi * k : ℝ) : ℂ) by push_cast; ring]
    simp
  refine (diffAt_of_per X.rat_per1 X.rat_per2 k1 k2 ?_).differentiableWithinAt
  set z : ℂ × ℂ := (z0.1 + 2 * Real.pi * k1, z0.2 + 2 * Real.pi * k2)
  have hz : z ∈ strip (δ / L) := ⟨by rw [(e _ _).2]; exact hz0.1, by rw [(e _ _).2]; exact hz0.2⟩
  have hr1 : |z.1.re| ≤ Real.pi := by rw [(e _ _).1]; exact hk1
  have hr2 : |z.2.re| ≤ Real.pi := by rw [(e _ _).1]; exact hk2
  have hsc : DifferentiableAt ℂ (fun w : ℂ × ℂ => ((L : ℂ) * w.1, (L : ℂ) * w.2)) z := by fun_prop
  rcases X.cases_cell hz 0 le_rfl with ⟨a1, a2, _⟩ | h
  · have hU : {w : ℂ × ℂ | |((L : ℂ) * w.1).re| < Real.pi + 1 / 4} ∩ {w | |((L : ℂ) * w.2).re| < Real.pi + 1 / 4} ∩ strip (δ / L) ∈ nhds z :=
      (((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))).inter (isOpen_strip _)).mem_nhds
        ⟨⟨by simp only [Set.mem_setOf_eq]; linarith, by simp only [Set.mem_setOf_eq]; linarith⟩, hz⟩
    have heq : ratZ prof L K =ᶠ[nhds z] fun w => (L : ℂ) ^ 2 / FZ prof L K (L * w.1, L * w.2) := by
      filter_upwards [hU] with w hw
      exact X.rat_principal ⟨⟨hw.1.1.le, hw.1.2.le⟩, (X.scale_im hw.2).1.le, (X.scale_im hw.2).2.le⟩ hδA
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    have hc1 : Cell (Real.pi + 1 / 4) δ ((L : ℂ) * z.1, (L : ℂ) * z.2) :=
      ⟨⟨by simp only; linarith, by simp only; linarith⟩, (X.scale_im hz).1.le, (X.scale_im hz).2.le⟩
    have hF0 : FZ prof L K (L * z.1, L * z.2) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (X.F_lower hδA hc1))
    exact diffAt_div (differentiableAt_const _) (DifferentiableAt.comp z (f := fun w : ℂ × ℂ => ((L : ℂ) * w.1, (L : ℂ) * w.2))
      (X.F_diffAt (hc1.mono (by linarith) (X.hδ1.trans (by norm_num)))) hsc) hF0
  · obtain ⟨h1, h2, _⟩ := X.rat_off hz hr1 hr2 (h.imp le_of_lt le_of_lt)
    have hKd := X.K_diffAt h1
    have hne : ∀ᶠ w in nhds z, K w ≠ 0 := hKd.continuousAt.eventually_ne h2
    have heq : ratZ prof L K =ᶠ[nhds z] fun w => stepZ prof L K (L * w.1, L * w.2) / K w := by
      filter_upwards [hne] with w hw
      rw [ratZ, ite_eq_right hw]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    have hs := X.scale_im hz
    exact diffAt_div (DifferentiableAt.comp z (f := fun w : ℂ × ℂ => ((L : ℂ) * w.1, (L : ℂ) * w.2))
      ((hS.diff _ hs).differentiableAt ((isOpen_strip δ).mem_nhds hs)) hsc) hKd h2

include X' hN hd

/-- Difference of the quotients. -/
lemma rat_diff_bound (hδA : δ * cF A ≤ 1 / 1280) (hN' : cN A ≤ CZ) (hc' : c ≤ 1 / (5 * cF A)) :
    ∀ z ∈ strip (δ / L), ‖ratZ prof L K z - ratZ prof L K' z‖ ≤
      (1024 * (215296 * (1 + 9 * A) + 22736 * A / c ^ 2) + 640000 * (21381376 + 38416 * A / c ^ 2) * 1024 * 8 / c +
        (96 + 1024 * CZ) * 16 / c ^ 2) * (L : ℝ) ^ 2 * N := by
  have hA := X.hA
  have hc := X.hc
  have hCZ := X.hCZ
  have hL0 := X.L0
  have hL2 : 1 ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by linarith [X.Lten])
  have hS' := X'.step_class hδA hN' hc'
  set B1 := 215296 * (1 + 9 * A) + 22736 * A / c ^ 2 with hB1
  set B2 := 640000 * (21381376 + 38416 * A / c ^ 2) with hB2
  have p1 : 0 ≤ B1 := by positivity
  have p2 : 0 ≤ B2 := by positivity
  have hstep : ∀ z ∈ strip δ, ‖stepZ prof L K z - stepZ prof L K' z‖ ≤ B2 / (L : ℝ) ^ 2 * N * rr z ^ 2 :=
    strip_of_cell (P := fun z => ‖stepZ prof L K z - stepZ prof L K' z‖ ≤ B2 / (L : ℝ) ^ 2 * N * rr z ^ 2)
      (fun z => by simp only [step_per1 X.Lne X.hK, step_per1 X'.Lne X'.hK, rr_per1])
      (fun z => by simp only [step_per2 X.Lne X.hK, step_per2 X'.Lne X'.hK, rr_per2])
      fun z _ hc1 => step_diff_cell X X' hN hd hδA (hc1.mono (by linarith) le_rfl)
  refine strip_of_cell (P := fun z => ‖ratZ prof L K z - ratZ prof L K' z‖ ≤ (1024 * B1 + B2 * 1024 * 8 / c + (96 + 1024 * CZ) * 16 / c ^ 2) * (L : ℝ) ^ 2 * N)
    (fun z => by simp only [X.rat_per1, X'.rat_per1]) (fun z => by simp only [X.rat_per2, X'.rat_per2]) fun z hz hcell => ?_
  have q2 : 0 ≤ B2 * 1024 * 8 / c * (L : ℝ) ^ 2 * N := by positivity
  have q3 : 0 ≤ (96 + 1024 * CZ) * 16 / c ^ 2 * (L : ℝ) ^ 2 * N := by positivity
  have q1 : 0 ≤ 1024 * B1 * (L : ℝ) ^ 2 * N := by positivity
  rcases X.cases_cell hz (1 / 4) (by norm_num) with ⟨_, _, h⟩ | h
  · have hF := X.F_lower hδA h
    have hF' := X'.F_lower hδA h
    have hF0 : FZ prof L K (L * z.1, L * z.2) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hF)
    have hF0' : FZ prof L K' (L * z.1, L * z.2) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hF')
    have h1 := F_diff X X' hN hd (h.mono (by linarith) (X.hδ1.trans (by norm_num)))
    have hFF : 1 / 1024 ≤ ‖FZ prof L K (L * z.1, L * z.2)‖ * ‖FZ prof L K' (L * z.1, L * z.2)‖ := by
      have := mul_le_mul hF hF' (by norm_num) (norm_nonneg _)
      linarith
    have e : (L : ℂ) ^ 2 / FZ prof L K (L * z.1, L * z.2) - (L : ℂ) ^ 2 / FZ prof L K' (L * z.1, L * z.2) =
        (L : ℂ) ^ 2 * (FZ prof L K' (L * z.1, L * z.2) - FZ prof L K (L * z.1, L * z.2)) /
          (FZ prof L K (L * z.1, L * z.2) * FZ prof L K' (L * z.1, L * z.2)) := by field_simp
    rw [X.rat_principal h hδA, X'.rat_principal h hδA, e, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_sub_rev]
    have h2 : (L : ℝ) ^ 2 * ‖FZ prof L K (L * z.1, L * z.2) - FZ prof L K' (L * z.1, L * z.2)‖ /
        (‖FZ prof L K (L * z.1, L * z.2)‖ * ‖FZ prof L K' (L * z.1, L * z.2)‖) ≤ 1024 * B1 * (L : ℝ) ^ 2 * N := by
      rw [div_le_iff₀ (by linarith)]
      calc _ ≤ (L : ℝ) ^ 2 * (B1 * N) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1024 * B1 * (L : ℝ) ^ 2 * N * (1 / 1024) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hFF q1
    refine h2.trans ?_
    calc _ ≤ 1024 * B1 * (L : ℝ) ^ 2 * N + B2 * 1024 * 8 / c * (L : ℝ) ^ 2 * N + (96 + 1024 * CZ) * 16 / c ^ 2 * (L : ℝ) ^ 2 * N := by linarith
      _ = _ := by ring
  · obtain ⟨m1, h2, h3, h5, h6⟩ := X.rat_off hz hcell.1.1 hcell.1.2 (h.imp le_of_lt le_of_lt)
    obtain ⟨_, h2', _, _, h6'⟩ := X'.rat_off hz hcell.1.1 hcell.1.2 (h.imp le_of_lt le_of_lt)
    have XS' : Ctx prof δ CZ c A L (stepZ prof L K') := { X' with hK := hS' }
    have hsc := X.scale_im hz
    have h4 := XS'.K_bound' hsc
    have h7 := hstep _ hsc
    have h8 : rr ((L : ℂ) * z.1, (L : ℂ) * z.2) ^ 2 ≤ 1024 := by
      have := rr_le ((L : ℂ) * z.1, (L : ℂ) * z.2) (by linarith [hsc.1, X.hδ1]) (by linarith [hsc.2, X.hδ1])
      have := rr_nonneg ((L : ℂ) * z.1, (L : ℂ) * z.2)
      nlinarith
    have h9 : ‖stepZ prof L K (L * z.1, L * z.2) - stepZ prof L K' (L * z.1, L * z.2)‖ ≤ B2 * N * 1024 := by
      refine h7.trans (mul_le_mul (mul_le_mul_of_nonneg_right (div_le_self p2 hL2) hN) h8 (by positivity) (by positivity))
    have h10 : ‖K z - K' z‖ / (‖K z‖ * ‖K' z‖) ≤ 16 * N / c ^ 2 := by
      have h11 : c / 4 * rr z * (c / 4 * rr z) ≤ ‖K z‖ * ‖K' z‖ := mul_le_mul h6 h6' (by positivity) (norm_nonneg _)
      calc _ ≤ N * rr z ^ 2 / (c / 4 * rr z * (c / 4 * rr z)) := div_le_div₀ (by positivity) (hd z m1) (by positivity) h11
        _ = _ := by field_simp; norm_num
    have e : stepZ prof L K (L * z.1, L * z.2) / K z - stepZ prof L K' (L * z.1, L * z.2) / K' z =
        (stepZ prof L K (L * z.1, L * z.2) - stepZ prof L K' (L * z.1, L * z.2)) * (1 / K z) +
          stepZ prof L K' (L * z.1, L * z.2) * (-((K z - K' z) / (K z * K' z))) := by field_simp; ring
    rw [ratZ, ratZ, ite_eq_right h2, ite_eq_right h2', e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_div, norm_div, norm_mul, norm_one]
    have t1 : ‖stepZ prof L K (L * z.1, L * z.2) - stepZ prof L K' (L * z.1, L * z.2)‖ * (1 / ‖K z‖) ≤ B2 * N * 1024 * (8 * (L : ℝ) ^ 2 / c) :=
      mul_le_mul h9 h3 (by positivity) (by positivity)
    have t2 : ‖stepZ prof L K' (L * z.1, L * z.2)‖ * (‖K z - K' z‖ / (‖K z‖ * ‖K' z‖)) ≤ (96 + 1024 * CZ) * (16 * N / c ^ 2) :=
      mul_le_mul h4 h10 (by positivity) (by positivity)
    have t3 : (96 + 1024 * CZ) * (16 * N / c ^ 2) ≤ (96 + 1024 * CZ) * 16 / c ^ 2 * (L : ℝ) ^ 2 * N := by
      have h0 : 0 ≤ (96 + 1024 * CZ) * (16 * N / c ^ 2) := by positivity
      calc _ ≤ (96 + 1024 * CZ) * (16 * N / c ^ 2) * (L : ℝ) ^ 2 := le_mul_of_one_le_right h0 hL2
        _ = _ := by ring
    calc _ ≤ B2 * N * 1024 * (8 * (L : ℝ) ^ 2 / c) + (96 + 1024 * CZ) * 16 / c ^ 2 * (L : ℝ) ^ 2 * N := add_le_add t1 (t2.trans t3)
      _ = B2 * 1024 * 8 / c * (L : ℝ) ^ 2 * N + (96 + 1024 * CZ) * 16 / c ^ 2 * (L : ℝ) ^ 2 * N := by ring
      _ ≤ 1024 * B1 * (L : ℝ) ^ 2 * N + (B2 * 1024 * 8 / c * (L : ℝ) ^ 2 * N + (96 + 1024 * CZ) * 16 / c ^ 2 * (L : ℝ) ^ 2 * N) := by linarith
      _ = _ := by ring

end Ctx

lemma lapZ_class {δ CZ c : ℝ} (hCZ : 0 ≤ CZ) (hc : c ≤ 1) : KClass δ CZ c lapZ where
  per1 := lapZ_per1
  per2 := lapZ_per2
  even1 z := by simp only [lapZ, Complex.cos_neg]
  even2 z := by simp only [lapZ, Complex.cos_neg]
  conj z := by simp only [lapZ, Complex.cos_conj, map_add, map_sub, map_mul, map_ofNat]
  diff := by unfold lapZ; fun_prop
  near z _ := by rw [sub_self, norm_zero]; positivity
  lower p := by
    rw [lapZ_ofReal, Complex.ofReal_re]
    exact mul_le_of_le_one_left (lapR_nonneg p) hc

/-- **Invariance and contraction**, and the bounds of the quotient. -/
theorem exists_step (prof : SmoothL5Profile1D) : ∃ δ CZ c C4 : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < CZ ∧ 0 < c ∧ 0 < C4 ∧ KClass δ CZ c lapZ ∧
    ∀ᶠ L : ℕ in atTop,
      (∀ K, KClass δ CZ c K → KClass δ CZ c (stepZ prof L K)) ∧
      (∀ K K', KClass δ CZ c K → KClass δ CZ c K' → ∀ N : ℝ, 0 ≤ N → (∀ z ∈ strip δ, ‖K z - K' z‖ ≤ N * rr z ^ 2) →
        (∀ z ∈ strip δ, ‖stepZ prof L K z - stepZ prof L K' z‖ ≤ C4 / (L : ℝ) ^ 2 * N * rr z ^ 2) ∧
        ∀ z ∈ strip (δ / L), ‖ratZ prof L K z - ratZ prof L K' z‖ ≤ C4 * (L : ℝ) ^ 2 * N) ∧
      ∀ K, KClass δ CZ c K → DifferentiableOn ℂ (ratZ prof L K) (strip (δ / L)) ∧
        ∀ z ∈ strip (δ / L), ‖ratZ prof L K z‖ ≤ C4 * (L : ℝ) ^ 2 := by
  obtain ⟨A, hA, hsum⟩ := sum_betaZ_alias prof
  have hF1 : 1 ≤ cF A := by unfold cF; nlinarith
  have hF : 0 < cF A := by linarith
  have hCZ : 0 < cN A := by unfold cN; positivity
  set δ : ℝ := 1 / (1280 * cF A) with hδdef
  set c : ℝ := 1 / (5 * cF A) with hcdef
  have hδ : 0 < δ := by positivity
  have hc : 0 < c := by positivity
  have hδA : δ * cF A ≤ 1 / 1280 := le_of_eq (by rw [hδdef]; field_simp)
  have hδ1 : δ ≤ 1 / 20 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one (by positivity)]; linarith
  set B1 := 215296 * (1 + 9 * A) + 22736 * A / c ^ 2 with hB1
  set B2 := 640000 * (21381376 + 38416 * A / c ^ 2) with hB2
  set C4 := B2 + (1024 * B1 + B2 * 1024 * 8 / c + (96 + 1024 * cN A) * 16 / c ^ 2) + (32 + (96 + 1024 * cN A) * 8 / c) with hC4
  have p1 : 0 ≤ B1 := by positivity
  have p2 : 0 ≤ B2 := by positivity
  have p3 : 0 ≤ 1024 * B1 + B2 * 1024 * 8 / c + (96 + 1024 * cN A) * 16 / c ^ 2 := by positivity
  have p4 : 0 < 32 + (96 + 1024 * cN A) * 8 / c := by positivity
  refine ⟨δ, cN A, c, C4, hδ, by linarith, hCZ, hc, by positivity, lapZ_class hCZ.le hc1, ?_⟩
  filter_upwards [eventually_large hδ hCZ hc] with L hL
  have hX : ∀ {K}, KClass δ (cN A) c K → Ctx prof δ (cN A) c A L K := fun hK =>
    ⟨hK, hL, hδ, hδ1, hCZ, hc, hc1, hA, fun z h1 h2 => hsum L hL.ten z h1 h2⟩
  have hL2 : 0 ≤ (L : ℝ) ^ 2 := by positivity
  refine ⟨fun K hK => (hX hK).step_class hδA le_rfl le_rfl, fun K K' hK hK' N hN hd => ⟨?_, fun z hz => ?_⟩, fun K hK =>
    ⟨(hX hK).rat_diff hδA le_rfl le_rfl, fun z hz => ?_⟩⟩
  · refine strip_of_cell (P := fun z => ‖stepZ prof L K z - stepZ prof L K' z‖ ≤ C4 / (L : ℝ) ^ 2 * N * rr z ^ 2)
      (fun z => by simp only [step_per1 (hX hK).Lne hK, step_per1 (hX hK).Lne hK', rr_per1])
      (fun z => by simp only [step_per2 (hX hK).Lne hK, step_per2 (hX hK).Lne hK', rr_per2]) fun z _ hcell => ?_
    refine ((hX hK).step_diff_cell (hX hK') hN hd hδA (hcell.mono (by linarith) le_rfl)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hL2) hN) (by positivity)
    linarith
  · refine ((hX hK).rat_diff_bound (hX hK') hN hd hδA le_rfl le_rfl z hz).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hL2) hN
  · refine ((hX hK).rat_bound hδA le_rfl le_rfl z hz).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hL2

end BKer

end PCMMassGap
