-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsSmooth

/-!
# Block operators, step 1e: kernels with the symbol `b(-z) G(z)` (`[SharpO4, (4.3)]`)

If `G` is holomorphic and bounded by `B` on the strip of width `δ / L`, then the kernel of `b(-z) G(z)` is of size `B / L²`, it decays on the scale
`L`, and each of up to three differences gains `1 / L`. The decay of `b` in `L |z|` makes the integral over the momenta converge.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {prof : SmoothL5Profile1D} {L : ℕ}

/-- One factor of the symbol of `Q*`: `∑ b_r exp (-i z r)`. -/
noncomputable def tZ (prof : SmoothL5Profile1D) (L : ℕ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range L, (nw prof L r : ℂ) * Complex.exp (-(Complex.I * z * r))

lemma tZ_eq (z : ℂ) : tZ prof L z = Complex.exp (-(Complex.I * z * blockCenterOffset L)) * bZ prof L z := by
  rw [← bZ_neg, bZ_eq_exp, Finset.mul_sum, tZ]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

lemma tZ_per (z : ℂ) : tZ prof L (z + 2 * Real.pi) = tZ prof L z := by
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : Complex.exp (-(Complex.I * (2 * Real.pi) * r)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨-r, by push_cast; ring⟩
  rw [show -(Complex.I * (z + 2 * Real.pi) * r) = -(Complex.I * z * r) + -(Complex.I * (2 * Real.pi) * r) by ring, Complex.exp_add, h, mul_one]

lemma tZ_real (z : ℂ) : tZ prof L (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (tZ prof L z) := by
  rw [tZ, tZ, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  simp

lemma tZ_diff : Differentiable ℂ (tZ prof L) := by unfold tZ; fun_prop

lemma tZ_bound (hL : 1 ≤ L) {z : ℂ} (hz : |z.im| ≤ 1 / L) : ‖tZ prof L z‖ ≤ 3 * ‖bZ prof L z‖ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hco : blockCenterOffset L = ((L : ℝ) - 1) / 2 := rfl
  rw [tZ_eq, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Complex.norm_exp]
  refine exp_le_three ?_
  have : (-(Complex.I * z * (blockCenterOffset L : ℂ))).re = z.im * blockCenterOffset L := by simp
  rw [this]
  have h4 : 0 ≤ blockCenterOffset L := by rw [hco]; linarith
  calc z.im * blockCenterOffset L ≤ 1 / L * blockCenterOffset L := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hz) h4
    _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one hL0, hco]; linarith

/-- The symbol of `Q*`. -/
lemma sym_star_bk (hL : 10 ≤ L) (p : ℝ × ℝ) : sym (star (bk prof L)) p = tZ prof L p.1 * tZ prof L p.2 := by
  have h1 : sym (bk prof L) p = ∑ l ∈ Finset.range L ×ˢ Finset.range L, ((nw prof L l.1 * nw prof L l.2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((p.1 * l.1 + p.2 * l.2 : ℝ) : ℂ)) := by
    let e : ℕ × ℕ ↪ LatticeSite := ⟨fun l => ((l.1 : ℤ), (l.2 : ℤ)), fun a b h => by
      simp only [Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2⟩
    have h2 : sym (bk prof L) p = ∑ x ∈ (Finset.range L ×ˢ Finset.range L).map e, (bk prof L x : ℂ) * chr p x := by
      refine tsum_eq_sum fun x hx => ?_
      have h0 : bk prof L x = 0 := by
        rw [bk_eq (by omega)]
        by_cases a1 : x.1 < 0 ∨ (L : ℤ) ≤ x.1
        · rw [wz_zero_off (by omega) a1]; simp
        · by_cases a2 : x.2 < 0 ∨ (L : ℤ) ≤ x.2
          · rw [wz_zero_off (by omega) a2]; simp
          · push Not at a1 a2
            refine absurd (Finset.mem_map.2 ⟨(x.1.toNat, x.2.toNat), ?_, ?_⟩) hx
            · simp only [Finset.mem_product, Finset.mem_range]; omega
            · exact Prod.ext (Int.toNat_of_nonneg a1.1) (Int.toNat_of_nonneg a2.1)
      rw [h0]; simp
    rw [h2, Finset.sum_map]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : bk prof L (e l) = nw prof L l.1 * nw prof L l.2 := by
      rw [bk_eq (by omega)]
      change wz prof L 0 ((l.1 : ℕ) : ℤ) * wz prof L 0 ((l.2 : ℕ) : ℤ) / _ = _
      rw [wz_nat, wz_nat, nw, nw]; ring
    rw [h3]; congr 1
  rw [sym_star, h1, map_sum, tZ, tZ, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  push_cast; congr 2; ring

/-- `|b(z)|² = b(z) b(-z)` at real momenta. -/
lemma sym_bk_mul (hL : 10 ≤ L) (p : ℝ × ℝ) : sym (bk prof L) p * sym (star (bk prof L)) p = betaZ prof L ((p.1 : ℂ), (p.2 : ℂ)) := by
  have h0 : sym (bk prof L) p = (starRingEnd ℂ) (tZ prof L p.1) * (starRingEnd ℂ) (tZ prof L p.2) := by
    rw [← map_mul, ← sym_star_bk hL, sym_star, Complex.conj_conj]
  have key : ∀ t : ℝ, (starRingEnd ℂ) (tZ prof L t) * tZ prof L t = bZ prof L t ^ 2 := fun t => by
    have h1 := bZ_conj (prof := prof) (L := L) (t : ℂ)
    rw [Complex.conj_ofReal] at h1
    rw [tZ_eq, map_mul, ← h1, ← Complex.exp_conj]
    have h2 : (starRingEnd ℂ) (-(Complex.I * t * blockCenterOffset L)) = Complex.I * t * blockCenterOffset L := by
      simp [Complex.conj_ofReal]
    rw [h2, mul_mul_mul_comm, ← Complex.exp_add]; simp; ring
  rw [h0, sym_star_bk hL, betaZ, ← key, ← key]; ring

/-! ### The mean over the momenta -/

lemma integral_dec {b : ℝ} (hb : 0 < b) : ∫ t in (-Real.pi)..Real.pi, 1 / (1 + b * |t|) ^ 2 ≤ 2 / b := by
  have hpi := Real.pi_pos
  have hc : Continuous fun t : ℝ => 1 / (1 + b * |t|) ^ 2 := by
    refine continuous_const.div (by fun_prop) fun t => ?_
    have : 0 < 1 + b * |t| := by positivity
    positivity
  have h1 : ∫ t in (0 : ℝ)..Real.pi, 1 / (1 + b * |t|) ^ 2 ≤ 1 / b := by
    have h2 : ∀ t ∈ Set.uIcc 0 Real.pi, HasDerivAt (fun t : ℝ => t / (1 + b * t)) (1 / (1 + b * |t|) ^ 2) t := fun t ht => by
      rw [Set.uIcc_of_le hpi.le] at ht
      have h3 : 1 + b * t ≠ 0 := by have := ht.1; positivity
      have h4 : HasDerivAt (fun t : ℝ => t / (1 + b * t)) ((1 * (1 + b * t) - t * (b * 1)) / (1 + b * t) ^ 2) t :=
        (hasDerivAt_id' t).div (((hasDerivAt_id' t).const_mul b).const_add 1) h3
      have h5 : 1 * (1 + b * t) - t * (b * 1) = 1 := by ring
      rw [h5] at h4
      rw [abs_of_nonneg ht.1]; exact h4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (hc.intervalIntegrable _ _)]
    simp only [zero_div, sub_zero]
    rw [div_le_div_iff₀ (by positivity) hb]; nlinarith
  have h3 : ∫ t in (-Real.pi)..0, 1 / (1 + b * |t|) ^ 2 = ∫ t in (0 : ℝ)..Real.pi, 1 / (1 + b * |t|) ^ 2 := by
    have h4 := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) fun t : ℝ => 1 / (1 + b * |t|) ^ 2
    simp only [abs_neg, neg_zero] at h4
    exact h4.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), h3]
  calc _ ≤ 1 / b + 1 / b := add_le_add h1 h1
    _ = _ := by ring

/-- The decreasing majorant of the symbol on a shifted line. -/
noncomputable def maj (L : ℕ) (e t : ℝ) : ℝ := 1 / (1 + L * dZ ((t : ℂ) + e * Complex.I)) ^ 2

lemma maj_continuous (e : ℝ) : Continuous (maj L e) := by
  unfold maj
  refine continuous_const.div ?_ fun t => ?_
  · unfold dZ; fun_prop
  · have : 0 < 1 + L * dZ ((t : ℂ) + e * Complex.I) := by have := dZ_nonneg ((t : ℂ) + e * Complex.I); positivity
    positivity

lemma mean_maj (hL : 1 ≤ L) {e : ℝ} (he : |e| ≤ 1) : meanP (maj L e) ≤ 2 / L := by
  have hpi := Real.pi_gt_three
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : ∫ t in (-Real.pi)..Real.pi, maj L e t ≤ ∫ t in (-Real.pi)..Real.pi, 1 / (1 + L / 5 * |t|) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) ((maj_continuous e).intervalIntegrable _ _) ?_ fun t ht => ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.div (by fun_prop) fun t => ?_
      have : 0 < 1 + L / 5 * |t| := by positivity
      positivity
    · have h2 : ‖(t : ℂ) + e * Complex.I‖ ^ 2 ≤ 25 * dZ ((t : ℂ) + e * Complex.I) ^ 2 := by
        refine norm_sq_le_dZ _ (by simpa using he) ?_
        have : |t| ≤ Real.pi := abs_le.2 ht
        have h3 : ((t : ℂ) + e * Complex.I).re = t := by simp
        rw [h3]; linarith
      have h3 : |t| ≤ 5 * dZ ((t : ℂ) + e * Complex.I) := by
        have h4 := Complex.abs_re_le_norm ((t : ℂ) + e * Complex.I)
        have h5 : ((t : ℂ) + e * Complex.I).re = t := by simp
        rw [h5] at h4
        refine h4.trans (abs_le_of_sq_le_sq' ?_ (by have := dZ_nonneg ((t : ℂ) + e * Complex.I); positivity)).2
        linarith
      unfold maj
      refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (L : ℝ) / 5)
      linarith
  have h2 := h1.trans (integral_dec (by positivity : 0 < (L : ℝ) / 5))
  unfold meanP
  calc _ ≤ (2 * Real.pi)⁻¹ * (2 / (L / 5)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 5 / Real.pi * (1 / L) := by field_simp
    _ ≤ 2 * (1 / L) := mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; linarith) (by positivity)
    _ = _ := by ring

lemma meanP_const_mul (c : ℝ) (g : ℝ → ℝ) : meanP (fun t => c * g t) = c * meanP g := by
  rw [meanP, meanP, intervalIntegral.integral_const_mul]; ring

/-- One factor of the symbol with up to three differences. -/
lemma factor_bound (prof : SmoothL5Profile1D) : ∃ C ≥ 0, ∀ L : ℕ, 10 ≤ L → ∀ i ≤ 3, ∀ z : ℂ, |z.im| ≤ 1 / L →
    ‖tZ prof L z‖ * dZ z ^ i ≤ C * (1 / (L : ℝ)) ^ i * (1 / (1 + L * dZ z) ^ 2) := by
  choose D hD0 hD using bZ_decay prof
  let D' : ℝ := D 0 + D 1 + D 2 + D 3 + D 4 + D 5
  have hD' : ∀ i ≤ 5, D i ≤ D' := fun i hi => by
    have := hD0 0; have := hD0 1; have := hD0 2; have := hD0 3; have := hD0 4; have := hD0 5
    simp only [D']
    interval_cases i <;> linarith
  have hD'0 : 0 ≤ D' := (hD0 0).trans (hD' 0 (by norm_num))
  refine ⟨12 * D', by positivity, fun L hL i hi z hz => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hd := dZ_nonneg z
  have hb := norm_nonneg (bZ prof L z)
  set q : ℝ := 1 / L with hq
  have hq0 : 0 < q := by positivity
  have h1 : ‖bZ prof L z‖ * dZ z ^ i ≤ D' * q ^ i := (hD i L hL z hz).trans (mul_le_mul_of_nonneg_right (hD' i (by omega)) (by positivity))
  have h2 : ‖bZ prof L z‖ * dZ z ^ (i + 2) ≤ D' * q ^ (i + 2) :=
    (hD (i + 2) L hL z hz).trans (mul_le_mul_of_nonneg_right (hD' (i + 2) (by omega)) (by positivity))
  have h3 : ‖bZ prof L z‖ * dZ z ^ i * (1 + L * dZ z) ^ 2 ≤ 4 * D' * q ^ i := by
    have h4 : (1 + L * dZ z) ^ 2 ≤ 2 + 2 * ((L : ℝ) ^ 2 * dZ z ^ 2) := by nlinarith [sq_nonneg (1 - L * dZ z)]
    have h5 : (L : ℝ) ^ 2 * (D' * q ^ (i + 2)) = D' * q ^ i := by rw [pow_add, hq]; field_simp
    calc _ ≤ ‖bZ prof L z‖ * dZ z ^ i * (2 + 2 * ((L : ℝ) ^ 2 * dZ z ^ 2)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * (‖bZ prof L z‖ * dZ z ^ i) + 2 * ((L : ℝ) ^ 2 * (‖bZ prof L z‖ * dZ z ^ (i + 2))) := by ring
      _ ≤ 2 * (D' * q ^ i) + 2 * ((L : ℝ) ^ 2 * (D' * q ^ (i + 2))) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num))
      _ = _ := by rw [h5]; ring
  have h6 : 0 < (1 + L * dZ z) ^ 2 := by positivity
  rw [mul_one_div, le_div_iff₀ h6]
  calc _ ≤ 3 * ‖bZ prof L z‖ * dZ z ^ i * (1 + L * dZ z) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (tZ_bound (by omega) hz) (by positivity)) h6.le
    _ = 3 * (‖bZ prof L z‖ * dZ z ^ i * (1 + L * dZ z) ^ 2) := by ring
    _ ≤ 3 * (4 * D' * q ^ i) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = _ := by ring

/-- **Kernels with the symbol `b(-z) G(z)`.** -/
theorem exists_pi_kernel (prof : SmoothL5Profile1D) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ C ≥ 0, ∀ L : ℕ, 10 ≤ L → ∀ B ≥ 0, ∀ G : ℂ × ℂ → ℂ,
    DifferentiableOn ℂ G (strip (δ / L)) → (∀ z, G (z.1 + 2 * Real.pi, z.2) = G z) → (∀ z, G (z.1, z.2 + 2 * Real.pi) = G z) →
    (∀ z ∈ strip (δ / L), G (-(starRingEnd ℂ) z.1, -(starRingEnd ℂ) z.2) = (starRingEnd ℂ) (G z)) → (∀ z ∈ strip (δ / L), ‖G z‖ ≤ B) →
    ∃ f : BKer, (∀ p : ℝ × ℝ, sym f p = tZ prof L p.1 * tZ prof L p.2 * G (p.1, p.2)) ∧
      ∀ i k : ℕ, i + k ≤ 3 → Pt (δ / 2 / L) (C * (B / (L : ℝ) ^ 2) * (1 / (L : ℝ)) ^ (i + k)) (dd 0 ^ i * dd 1 ^ k * f) := by
  obtain ⟨C, hC, hfac⟩ := factor_bound prof
  refine ⟨(2 * C) ^ 2, by positivity, fun L hL B hB G hG g1 g2 gr gB => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hw : 0 < δ / L := by positivity
  have hle : δ / L ≤ 1 / L := div_le_div_of_nonneg_right hδ1 hL0.le
  let F : ℕ → ℕ → ℂ × ℂ → ℂ := fun i k z =>
    (Complex.exp (Complex.I * z.1) - 1) ^ i * (Complex.exp (Complex.I * z.2) - 1) ^ k * (tZ prof L z.1 * tZ prof L z.2 * G z)
  have e1 : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨1, by push_cast; ring⟩
  have key : ∀ i k, ∃ f : BKer, (∀ p : ℝ × ℝ, sym f p = F i k (p.1, p.2)) ∧ (i + k ≤ 3 →
      Pt (δ / 2 / L) ((2 * C) ^ 2 * (B / (L : ℝ) ^ 2) * (1 / (L : ℝ)) ^ (i + k)) f) := fun i k => by
    have hF : DifferentiableOn ℂ (F i k) (strip (δ / L)) := by
      have h1 : Differentiable ℂ fun z : ℂ × ℂ => tZ prof L z.1 := tZ_diff.comp differentiable_fst
      have h2 : Differentiable ℂ fun z : ℂ × ℂ => tZ prof L z.2 := tZ_diff.comp differentiable_snd
      have h3 : Differentiable ℂ fun z : ℂ × ℂ => (Complex.exp (Complex.I * z.1) - 1) ^ i * (Complex.exp (Complex.I * z.2) - 1) ^ k := by fun_prop
      exact h3.differentiableOn.mul ((h1.mul h2).differentiableOn.mul hG)
    obtain ⟨f, hf, hb⟩ := exists_kernel_of_strip hw hF (fun z => by simp only [F, g1 z, tZ_per]; rw [mul_add, Complex.exp_add, e1, mul_one])
      (fun z => by simp only [F, g2 z, tZ_per]; rw [mul_add Complex.I z.2, Complex.exp_add, e1, mul_one]) fun z hz => by
        have h3 : ∀ w : ℂ, Complex.exp (Complex.I * -(starRingEnd ℂ) w) - 1 = (starRingEnd ℂ) (Complex.exp (Complex.I * w) - 1) := fun w => by
          rw [map_sub, map_one, ← Complex.exp_conj]; congr 2; simp
        simp only [F, gr z hz, tZ_real, h3, map_mul, map_pow]
    refine ⟨f, hf, fun hik x => ?_⟩
    have hs : ∀ n : ℤ, ∃ e : ℝ, |e| < δ / L ∧ e * n = -(δ / 2 / L * |(n : ℝ)|) := fun n => by
      have h0 : δ / 2 / L < δ / L := div_lt_div_of_pos_right (by linarith) hL0
      rcases abs_cases (n : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨-(δ / 2 / L), by rwa [abs_neg, abs_of_pos (by positivity)], by rw [h]; ring⟩
      · exact ⟨δ / 2 / L, by rwa [abs_of_pos (by positivity)], by rw [h]; ring⟩
    obtain ⟨u, hu, h3⟩ := hs x.1
    obtain ⟨v, hv, h4⟩ := hs x.2
    have h5 := hb (u, v) hu hv (fun t => C * (1 / (L : ℝ)) ^ i * B * maj L u t) (fun t => C * (1 / (L : ℝ)) ^ k * maj L v t)
      (continuous_const.mul (maj_continuous u)) (continuous_const.mul (maj_continuous v)) (fun p => by
        have hz := shiftZ_mem (η := (u, v)) hu hv p
        have a1 := hfac L hL i (by omega) (shiftZ p (u, v)).1 (hz.1.le.trans hle)
        have a2 := hfac L hL k (by omega) (shiftZ p (u, v)).2 (hz.2.le.trans hle)
        have a3 := gB _ hz
        have hn1 : 0 ≤ C * (1 / (L : ℝ)) ^ i * (1 / (1 + L * dZ (shiftZ p (u, v)).1) ^ 2) := (by positivity)
        have hn2 : 0 ≤ C * (1 / (L : ℝ)) ^ k * (1 / (1 + L * dZ (shiftZ p (u, v)).2) ^ 2) := (by positivity)
        have h6 : ‖F i k (shiftZ p (u, v))‖ = (‖tZ prof L (shiftZ p (u, v)).1‖ * dZ (shiftZ p (u, v)).1 ^ i) *
            (‖tZ prof L (shiftZ p (u, v)).2‖ * dZ (shiftZ p (u, v)).2 ^ k) * ‖G (shiftZ p (u, v))‖ := by
          simp only [F, norm_mul, norm_pow, dZ]; ring
        rw [h6]
        refine (mul_le_mul (mul_le_mul a1 a2 (by have := dZ_nonneg (shiftZ p (u, v)).2; positivity) hn1) a3 (norm_nonneg _)
          (mul_nonneg hn1 hn2)).trans (le_of_eq ?_)
        simp only [maj, shiftZ]; ring) x
    rw [meanP_const_mul, meanP_const_mul] at h5
    have m1 := mean_maj (L := L) (by omega) (e := u) (hu.le.trans (hle.trans (by rw [div_le_one hL0]; exact hL1)))
    have m2 := mean_maj (L := L) (by omega) (e := v) (hv.le.trans (hle.trans (by rw [div_le_one hL0]; exact hL1)))
    have m0 : ∀ e, 0 ≤ meanP (maj L e) := fun e => by
      have hpi := Real.pi_pos
      unfold meanP
      refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun t _ => ?_)
      unfold maj; positivity
    simp only [h3, h4] at h5
    rw [show -(δ / 2 / L * |(x.1 : ℝ)|) + -(δ / 2 / L * |(x.2 : ℝ)|) = -(δ / 2 / L * nrm x) by simp only [nrm]; ring] at h5
    refine h5.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc _ ≤ C * (1 / (L : ℝ)) ^ i * B * (2 / L) * (C * (1 / (L : ℝ)) ^ k * (2 / L)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left m1 (by positivity)) (mul_le_mul_of_nonneg_left m2 (by positivity))
            (mul_nonneg (by positivity) (m0 v)) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  obtain ⟨f, hf, _⟩ := key 0 0
  refine ⟨f, fun p => by rw [hf]; simp [F], fun i k hik => ?_⟩
  obtain ⟨g, hg, hb⟩ := key i k
  have h1 : dd 0 ^ i * dd 1 ^ k * f = g := sym_ext fun p => by
    rw [sym_mul, sym_mul, sym_pow, sym_pow, sym_dd, sym_dd, hf, hg]
    simp [F]
  rw [h1]
  exact hb hik

end BKer

end PCMMassGap
