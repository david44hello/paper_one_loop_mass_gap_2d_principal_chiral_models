-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsPos
public import PCMMassGap.Proofs.BlockOpsDiv

/-!
# Block operators, step 2: the edge operator (`[SharpO4, Lemma A.1]`)

`K` is even in both coordinates, so `K = u₀ f₀ + u₁ f₁` with `u_i = |d_i|²`. The edge operator is `b = diag (f₀, f₁) + λ₀ c* c`, with determinant
`f₀ f₁ + λ₀ K`. At depth zero `b = 1`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

variable {prof : SmoothL5Profile1D} {K π : ℕ → ℕ → BKer}

/-! ### Sums in the second direction -/

lemma od_ax_sum {a C : ℝ} {f : BKer} (h : Bd a C f) (ha : 0 ≤ a) (S : Finset LatticeSite) :
    ∑ x ∈ S, |if x.2 = 0 then ∑' n : ℤ, f (x.1, n) else 0| * Real.exp (a * nrm x) ≤ C := by
  classical
  have hs := h.summable
  have hs1 : ∀ m : ℤ, Summable fun n : ℤ => |f (m, n)| * Real.exp (a * nrm (m, n)) := fun m => hs.prod_factor m
  have hf : ∀ m : ℤ, Summable fun n : ℤ => |f (m, n)| := fun m => f.summ.prod_factor m
  let G : ℤ → ℝ := fun m => ∑' n : ℤ, |f (m, n)| * Real.exp (a * nrm (m, n))
  have hG0 : ∀ m, 0 ≤ G m := fun m => tsum_nonneg fun n => by positivity
  have h1 : ∀ x ∈ S, |if x.2 = 0 then ∑' n : ℤ, f (x.1, n) else 0| * Real.exp (a * nrm x) ≤ if x.2 = 0 then G x.1 else 0 := by
    intro x _
    split_ifs with h0
    · have h2 : |∑' n : ℤ, f (x.1, n)| ≤ ∑' n : ℤ, |f (x.1, n)| :=
        (Real.norm_eq_abs _).symm.le.trans (tsum_of_norm_bounded (hf x.1).hasSum fun n => (Real.norm_eq_abs _).le)
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
      rw [← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun n => ?_) ((hf x.1).mul_right _) (hs1 x.1)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha)) (abs_nonneg _)
      simp only [nrm, h0, Int.cast_zero, abs_zero]
      linarith [abs_nonneg (n : ℝ)]
    · simp
  have hinj : Set.InjOn Prod.fst (S.filter fun x : LatticeSite => x.2 = 0 : Set LatticeSite) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact Prod.ext hxy (hx.2.trans hy.2.symm)
  calc _ ≤ ∑ x ∈ S, if x.2 = 0 then G x.1 else 0 := Finset.sum_le_sum h1
    _ = ∑ x ∈ S.filter fun x : LatticeSite => x.2 = 0, G x.1 := (Finset.sum_filter _ _).symm
    _ = ∑ m ∈ (S.filter fun x : LatticeSite => x.2 = 0).image Prod.fst, G m := (Finset.sum_image hinj).symm
    _ ≤ ∑' m, G m := hs.prod.sum_le_tsum _ fun m _ => hG0 m
    _ = ∑' x : LatticeSite, |f x| * Real.exp (a * nrm x) := hs.tsum_prod.symm
    _ ≤ C := h.tsum_le

lemma od_bd_zero (f : BKer) : Bd 0 (∑' x, |f x|) f := fun S => by
  simpa using f.summ.sum_le_tsum S fun _ _ => abs_nonneg _

/-- The sums of a kernel in the second direction, placed on the first axis. -/
noncomputable def od_ax (f : BKer) : BKer where
  val x := if x.2 = 0 then ∑' n : ℤ, f (x.1, n) else 0
  summ := summable_of_sum_le (c := ∑' x, |f x|) (fun _ => abs_nonneg _) fun S => by
    simpa using od_ax_sum (od_bd_zero f) le_rfl S

lemma od_ax_apply (f : BKer) (x : LatticeSite) : od_ax f x = if x.2 = 0 then ∑' n : ℤ, f (x.1, n) else 0 := rfl

lemma od_summable_row (f : BKer) (m : ℤ) : Summable fun n : ℤ => f (m, n) := f.summable.prod_factor m

lemma od_ax_sub (f g : BKer) : od_ax (f - g) = od_ax f - od_ax g := by
  ext x
  rw [sub_apply, od_ax_apply, od_ax_apply, od_ax_apply]
  split_ifs
  · rw [← (od_summable_row f x.1).tsum_sub (od_summable_row g x.1)]
    exact tsum_congr fun n => sub_apply _ _ _
  · simp

lemma od_ax_bd {a C : ℝ} {f : BKer} (h : Bd a C f) (ha : 0 ≤ a) : Bd a C (od_ax f) := od_ax_sum h ha

lemma od_ax_ub {F : ℕ → ℕ → BKer} (h : UB F) : UB fun L h => od_ax (F L h) := by
  obtain ⟨a, ha, C, h⟩ := h
  refine ⟨a, ha, C, h.mono fun L h1 => ⟨fun n => od_ax_bd (h1.1 n) ha.le, fun n n' hn => ?_⟩⟩
  rw [← od_ax_sub]; exact od_ax_bd (h1.2 n n' hn) ha.le

lemma od_sym_zero (f : BKer) : sym f (0, 0) = ((∑' x, f x : ℝ) : ℂ) := by
  rw [sym_eq, Complex.ofReal_tsum]
  exact tsum_congr fun x => by simp [chr]

lemma od_lapR_zero : lapR (0, 0) = 0 := by simp [lapR]

/-- The diagonal coefficients. -/
theorem exists_diag (hK : PrecData prof K π) : ∃ f : Fin 2 → ℕ → ℕ → BKer, (∀ i, UB (f i)) ∧
    ∀ᶠ L in atTop, ∀ h, (∀ i, star (f i L h) = f i L h) ∧ K L h = ∑ i, star (dd i) * dd i * f i L h := by
  have hK0 : ∀ᶠ L in atTop, ∀ h, ∑' x, K L h x = 0 := by
    obtain ⟨C, hC⟩ := hK.K_near
    filter_upwards [hC] with L h1 h
    have h2 := h1 h (0, 0)
    rw [od_lapR_zero] at h2
    have h3 : sym (K L h) (0, 0) = 0 := norm_le_zero_iff.1 (by simpa using h2)
    rw [od_sym_zero] at h3
    exact_mod_cast h3
  have hev : ∀ᶠ L in atTop, ∀ h (x : LatticeSite), K L h (x.1, -x.2) = K L h x := by
    filter_upwards [hK.K_even, hK.K_star] with L h1 h2 h x
    have h3 := h1 h (x.1, -x.2)
    have h4 : star (K L h) x = K L h x := by rw [h2]
    rw [star_apply] at h4
    exact h3.symm.trans h4
  have hA := od_ax_ub hK.K_ub
  obtain ⟨G0, hG0, h0⟩ := exists_second_sum hA 0
    (by
      filter_upwards [hK.K_even] with L h1 h x
      rw [od_ax_apply, od_ax_apply]
      have e : ∀ n : ℤ, K L h (-x.1, n) = K L h (x.1, n) := fun n => h1 h (x.1, n)
      simp only [e])
    (Eventually.of_forall fun L h x => by rw [od_ax_apply, od_ax_apply]; simp only [neg_eq_zero])
    (by
      filter_upwards [hK0] with L h1 h x
      have h2 : ∀ j : ℤ, od_ax (K L h) (x + j • unitAxisStep 0) = if x.2 = 0 then ∑' n : ℤ, K L h (x.1 + j, n) else 0 := fun j => by
        rw [od_ax_apply]; simp [unitAxisStep]
      simp only [h2]
      split_ifs
      · have e : ∑' j : ℤ, ∑' n : ℤ, K L h (x.1 + j, n) = ∑' m : ℤ, ∑' n : ℤ, K L h (m, n) :=
          (Equiv.addLeft x.1).tsum_eq fun m : ℤ => ∑' n : ℤ, K L h (m, n)
        rw [e, ← h1 h]
        exact (K L h).summable.tsum_prod.symm
      · exact tsum_zero)
  obtain ⟨G1, hG1, h1⟩ := exists_second_sum (hK.K_ub.sub hA) 1
    (by
      filter_upwards [hK.K_even] with L h1 h x
      rw [sub_apply, sub_apply, od_ax_apply, od_ax_apply, h1 h x]
      have e : ∀ n : ℤ, K L h (-x.1, n) = K L h (x.1, n) := fun n => h1 h (x.1, n)
      simp only [e])
    (by
      filter_upwards [hev] with L h1 h x
      rw [sub_apply, sub_apply, od_ax_apply, od_ax_apply, h1 h x]; simp only [neg_eq_zero])
    (Eventually.of_forall fun L h x => by
      have h2 : ∀ j : ℤ, (K L h - od_ax (K L h)) (x + j • unitAxisStep 1) =
          K L h (x.1, x.2 + j) - if j = -x.2 then ∑' n : ℤ, K L h (x.1, n) else 0 := fun j => by
        rw [sub_apply, od_ax_apply]
        have h3 : x + j • unitAxisStep 1 = (x.1, x.2 + j) := by ext <;> simp [unitAxisStep]
        rw [h3]
        have h4 : x.2 + j = 0 ↔ j = -x.2 := by omega
        simp only [h4]
      simp only [h2]
      have h5 : Summable fun j : ℤ => K L h (x.1, x.2 + j) :=
        (Equiv.addLeft x.2).summable_iff.2 (od_summable_row (K L h) x.1)
      have e : ∑' j : ℤ, K L h (x.1, x.2 + j) = ∑' n : ℤ, K L h (x.1, n) :=
        (Equiv.addLeft x.2).tsum_eq fun n : ℤ => K L h (x.1, n)
      rw [h5.tsum_sub (summable_of_ne_finset_zero (s := {-x.2}) fun j hj => by simp [Finset.mem_singleton.not.1 hj]),
        tsum_ite_eq, e, sub_self])
  refine ⟨![G0, G1], Fin.forall_fin_two.2 ⟨hG0, hG1⟩, ?_⟩
  filter_upwards [h0, h1] with L h2 h3 h
  refine ⟨Fin.forall_fin_two.2 ⟨(h2 h).2, (h3 h).2⟩, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [(h2 h).1, (h3 h).1]; ring

lemma od_cos_lt {r : ℝ} (hr : 0 < r) (hr1 : r ≤ Real.pi) : 0 < 2 - 2 * Real.cos r := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hr1 hr
  rw [Real.cos_zero] at this
  linarith

/-- One coefficient near zero momentum: exact on its axis, Lipschitz away from it. -/
lemma od_near (hK : PrecData prof K π) {f : Fin 2 → ℕ → ℕ → BKer} (hf : ∀ i, UB (f i))
    (h : ∀ᶠ L in atTop, ∀ h, (∀ i, star (f i L h) = f i L h) ∧ K L h = ∑ i, star (dd i) * dd i * f i L h) (i : Fin 2) :
    ∃ r > 0, ∀ᶠ L in atTop, ∀ h (p : ℝ × ℝ), |p.1| ≤ r → |p.2| ≤ r → 1 / 2 ≤ (sym (f i L h) p).re := by
  obtain ⟨CK, hCK⟩ := hK.K_near
  obtain ⟨a, ha, C, hC⟩ := hf i
  set D : ℝ := |CK| + 3 * (|C| / a) + 1 with hD
  have hCa : 0 ≤ |C| / a := by positivity
  have hD1 : 1 ≤ D := by linarith [abs_nonneg CK]
  set r : ℝ := 1 / (2 * D) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
  have hrD : D * r = 1 / 2 := by rw [hr]; field_simp
  refine ⟨r, hr0, ?_⟩
  filter_upwards [h, hCK, hC] with L h1 h2 h3 h p hp1 hp2
  set q : ℝ × ℝ := if i = 0 then (r, 0) else (0, r) with hq
  set t : ℝ := 2 - 2 * Real.cos r with ht
  have ht0 : 0 < t := od_cos_lt hr0 (by linarith [Real.pi_gt_three])
  have ht1 : t ≤ r := by
    have := Real.one_sub_sq_div_two_le_cos (x := r)
    nlinarith
  have hl : lapR q = t := by
    rw [hq, ht]; split_ifs <;> simp [lapR]
  have hs : sym (K L h) q = (t : ℂ) * sym (f i L h) q := by
    rw [(h1 h).2, sym_sum, Fin.sum_univ_two, sym_mul (star (dd 0) * dd 0), sym_mul (star (dd 1) * dd 1),
      sym_star_dd_mul, sym_star_dd_mul]
    rw [hq, ht]
    fin_cases i <;> simp
  have h4 : ‖sym (f i L h) q - 1‖ ≤ |CK| * r := by
    have h5 := h2 h q
    rw [hl, hs, show (t : ℂ) * sym (f i L h) q - t = t * (sym (f i L h) q - 1) by ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht0] at h5
    have h6 : t * ‖sym (f i L h) q - 1‖ ≤ t * (|CK| * t) := by
      nlinarith [le_abs_self CK, mul_pos ht0 ht0]
    exact (le_of_mul_le_mul_left h6 ht0).trans (mul_le_mul_of_nonneg_left ht1 (abs_nonneg _))
  have h5 : ‖sym (f i L h) p - sym (f i L h) q‖ ≤ 3 * (|C| / a) * r := by
    refine (sym_lipschitz ha (h3.1 h) p q).trans ?_
    have h6 : |p.1 - q.1| + |p.2 - q.2| ≤ 3 * r := by
      rw [abs_le] at hp1 hp2
      rw [hq]
      split_ifs
      · have e1 : |p.1 - r| ≤ 2 * r := abs_le.2 ⟨by linarith, by linarith⟩
        have e2 : |p.2 - 0| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
        simp only; linarith
      · have e1 : |p.2 - r| ≤ 2 * r := abs_le.2 ⟨by linarith, by linarith⟩
        have e2 : |p.1 - 0| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
        simp only; linarith
    calc C / a * (|p.1 - q.1| + |p.2 - q.2|) ≤ |C| / a * (3 * r) :=
          mul_le_mul (div_le_div_of_nonneg_right (le_abs_self C) ha.le) h6 (by positivity) hCa
      _ = _ := by ring
  have h6 : ‖sym (f i L h) p - 1‖ ≤ 1 / 2 := by
    calc ‖sym (f i L h) p - 1‖ = ‖(sym (f i L h) p - sym (f i L h) q) + (sym (f i L h) q - 1)‖ := by congr 1; ring
      _ ≤ 3 * (|C| / a) * r + |CK| * r := (norm_add_le _ _).trans (add_le_add h5 h4)
      _ ≤ D * r := by rw [hD]; nlinarith
      _ = _ := hrD
  have h7 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h6)).1
  rw [Complex.sub_re, Complex.one_re] at h7
  linarith

/-- Both coefficients are close to one near zero momentum, uniformly. -/
theorem diag_near (hK : PrecData prof K π) {f : Fin 2 → ℕ → ℕ → BKer} (hf : ∀ i, UB (f i))
    (h : ∀ᶠ L in atTop, ∀ h, (∀ i, star (f i L h) = f i L h) ∧ K L h = ∑ i, star (dd i) * dd i * f i L h) :
    ∃ r > 0, ∀ᶠ L in atTop, ∀ h i (p : ℝ × ℝ), |p.1| ≤ r → |p.2| ≤ r → 1 / 2 ≤ (sym (f i L h) p).re := by
  obtain ⟨r0, hr0, h0⟩ := od_near hK hf h 0
  obtain ⟨r1, hr1, h1⟩ := od_near hK hf h 1
  refine ⟨min r0 r1, lt_min hr0 hr1, ?_⟩
  filter_upwards [h0, h1] with L h2 h3 h
  exact Fin.forall_fin_two.2 ⟨fun p hp hp' => h2 h p (hp.trans (min_le_left _ _)) (hp'.trans (min_le_left _ _)),
    fun p hp hp' => h3 h p (hp.trans (min_le_right _ _)) (hp'.trans (min_le_right _ _))⟩

lemma od_lapR_nonneg (p : ℝ × ℝ) : 0 ≤ lapR p := by
  unfold lapR; linarith [Real.cos_le_one p.1, Real.cos_le_one p.2]

lemma od_star_lap : star lap = lap := by
  simp only [lap, star_sum, star_mul, star_star]

/-- Every momentum has a representative in the cell `|p_k| ≤ π`. -/
lemma od_period (p : ℝ × ℝ) : ∃ p' : ℝ × ℝ, |p'.1| ≤ Real.pi ∧ |p'.2| ≤ Real.pi ∧ ∀ f : BKer, sym f p = sym f p' := by
  have h1 : ∀ s : ℝ, |s - 2 * Real.pi * round (s / (2 * Real.pi))| ≤ Real.pi := fun s => by
    have hpi := Real.pi_pos
    have h2 := abs_sub_round (s / (2 * Real.pi))
    have h3 : s - 2 * Real.pi * round (s / (2 * Real.pi)) = 2 * Real.pi * (s / (2 * Real.pi) - round (s / (2 * Real.pi))) := by
      field_simp
    rw [h3, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith
  refine ⟨(p.1 - 2 * Real.pi * round (p.1 / (2 * Real.pi)), p.2 - 2 * Real.pi * round (p.2 / (2 * Real.pi))), h1 _, h1 _, fun f => ?_⟩
  rw [sym_eq, sym_eq]
  refine tsum_congr fun x => ?_
  congr 1
  rw [chr, chr, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨round (p.1 / (2 * Real.pi)) * x.1 + round (p.2 / (2 * Real.pi)) * x.2, by push_cast; ring⟩

/-- The determinant and the trace are positive for a suitable constant. -/
theorem exists_det_pos (hK : PrecData prof K π) {f : Fin 2 → ℕ → ℕ → BKer} (hf : ∀ i, UB (f i))
    (h : ∀ᶠ L in atTop, ∀ h, (∀ i, star (f i L h) = f i L h) ∧ K L h = ∑ i, star (dd i) * dd i * f i L h) :
    ∃ lam0 : ℝ, 0 ≤ lam0 ∧ UPos (fun L h => f 0 L h * f 1 L h + cst lam0 * K L h) ∧
      UPos (fun L h => f 0 L h + f 1 L h + cst lam0 * lap) := by
  obtain ⟨r, hr, hnear⟩ := diag_near hK hf h
  obtain ⟨c, hc, hlow⟩ := hK.K_lower
  obtain ⟨a0, ha0, C0, hC0⟩ := hf 0
  obtain ⟨a1, ha1, C1, hC1⟩ := hf 1
  set r' : ℝ := min r Real.pi with hr'
  have hr0 : 0 < r' := lt_min hr Real.pi_pos
  set δ : ℝ := 2 - 2 * Real.cos r' with hδ
  have hδ0 : 0 < δ := od_cos_lt hr0 (min_le_right _ _)
  set A : ℝ := |C0| * |C1| + |C0| + |C1| + 1 with hA
  have hA0 : 0 < A := by positivity
  set lam0 : ℝ := A / (c * δ) + A / δ with hlam
  have hl0 : 0 ≤ lam0 := by positivity
  have hl1 : A ≤ lam0 * (c * δ) := by
    have e1 : A / (c * δ) * (c * δ) = A := by field_simp
    have e2 : 0 ≤ A / δ * (c * δ) := by positivity
    rw [hlam, add_mul]; linarith
  have hl2 : A ≤ lam0 * δ := by
    have e1 : A / δ * δ = A := by field_simp
    have e2 : 0 ≤ A / (c * δ) * δ := by positivity
    rw [hlam, add_mul]; linarith
  -- the two cases: near zero momentum, and the rest of the cell
  have key : ∀ᶠ L in atTop, ∀ h p, 0 ≤ lapR p ∧ c * lapR p ≤ (sym (K L h) p).re ∧
      ((1 / 2 ≤ (sym (f 0 L h) p).re ∧ 1 / 2 ≤ (sym (f 1 L h) p).re) ∨
        (δ ≤ lapR p ∧ |(sym (f 0 L h) p).re| ≤ |C0| ∧ |(sym (f 1 L h) p).re| ≤ |C1|)) := by
    filter_upwards [hnear, hlow, hC0, hC1] with L h1 h2 h3 h4 h p
    refine ⟨od_lapR_nonneg p, h2 h p, ?_⟩
    obtain ⟨p', hp1, hp2, hp⟩ := od_period p
    have hlap : lapR p = lapR p' := by
      have := hp lap
      rw [sym_lap, sym_lap] at this
      exact_mod_cast this
    by_cases h5 : |p'.1| ≤ r' ∧ |p'.2| ≤ r'
    · left
      rw [hp, hp]
      exact ⟨h1 h 0 p' (h5.1.trans (min_le_left _ _)) (h5.2.trans (min_le_left _ _)),
        h1 h 1 p' (h5.1.trans (min_le_left _ _)) (h5.2.trans (min_le_left _ _))⟩
    · right
      refine ⟨?_, (Complex.abs_re_le_norm _).trans ((norm_sym_le ((h3.1 h).mono ha0.le (le_abs_self _))) p),
        (Complex.abs_re_le_norm _).trans ((norm_sym_le ((h4.1 h).mono ha1.le (le_abs_self _))) p)⟩
      have hcos : ∀ s : ℝ, r' < |s| → |s| ≤ Real.pi → Real.cos s ≤ Real.cos r' := fun s hs hs' => by
        rw [← Real.cos_abs s]; exact Real.cos_le_cos_of_nonneg_of_le_pi hr0.le hs' hs.le
      rw [hlap, lapR, hδ]
      rcases not_and_or.1 h5 with h6 | h6
      · linarith [hcos _ (not_le.1 h6) hp1, Real.cos_le_one p'.2]
      · linarith [hcos _ (not_le.1 h6) hp2, Real.cos_le_one p'.1]
  have hre : ∀ (g : BKer) (p : ℝ × ℝ), (sym (cst lam0 * g) p).re = lam0 * (sym g p).re := fun g p => by
    rw [sym_mul, sym_cst, Complex.re_ofReal_mul]
  refine ⟨lam0, hl0, ⟨?_, 1 / 4, by norm_num, ?_⟩, ⟨?_, 1, one_pos, ?_⟩⟩
  · filter_upwards [h, hK.K_star] with L h1 h2 h
    rw [star_add, star_mul, star_mul, (h1 h).1 0, (h1 h).1 1, h2 h, star_cst]; ring
  · filter_upwards [h, key] with L h1 h2 h p
    obtain ⟨e1, e2, e3⟩ := h2 h p
    rw [sym_add, sym_mul, Complex.add_re, Complex.mul_re, sym_im_eq_zero ((h1 h).1 0), zero_mul, sub_zero, hre]
    have e4 : lam0 * (c * lapR p) ≤ lam0 * (sym (K L h) p).re := mul_le_mul_of_nonneg_left e2 hl0
    rcases e3 with ⟨e5, e6⟩ | ⟨e5, e6, e7⟩
    · have e8 : 0 ≤ lam0 * (c * lapR p) := by positivity
      nlinarith
    · have e8 : lam0 * (c * δ) ≤ lam0 * (c * lapR p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e5 hc.le) hl0
      have e9 : |(sym (f 0 L h) p).re * (sym (f 1 L h) p).re| ≤ |C0| * |C1| := by
        rw [abs_mul]; exact mul_le_mul e6 e7 (abs_nonneg _) (abs_nonneg _)
      have e10 := (abs_le.1 e9).1
      linarith [abs_nonneg C0, abs_nonneg C1]
  · filter_upwards [h] with L h1 h
    rw [star_add, star_add, star_mul, (h1 h).1 0, (h1 h).1 1, od_star_lap, star_cst]; ring
  · filter_upwards [key] with L h2 h p
    obtain ⟨e1, e2, e3⟩ := h2 h p
    rw [sym_add, sym_add, Complex.add_re, Complex.add_re, hre, sym_lap, Complex.ofReal_re]
    rcases e3 with ⟨e5, e6⟩ | ⟨e5, e6, e7⟩
    · have e8 : 0 ≤ lam0 * lapR p := by positivity
      linarith
    · have e8 : lam0 * δ ≤ lam0 * lapR p := mul_le_mul_of_nonneg_left e5 hl0
      have e9 : 0 ≤ |C0| * |C1| := by positivity
      linarith [(abs_le.1 e6).1, (abs_le.1 e7).1]

/-! ### The edge operator of positive depth as a matrix -/

/-- `diag (f₀, f₁) + lam c* c`. -/
noncomputable def od_edge (f0 f1 lam : BKer) : Matrix (Fin 2) (Fin 2) BKer :=
  !![f0 + lam * (star (dd 1) * dd 1), -(lam * (star (dd 1) * dd 0));
    -(lam * (star (dd 0) * dd 1)), f1 + lam * (star (dd 0) * dd 0)]

/-- The adjugate of `od_edge`. -/
noncomputable def od_adj (f0 f1 lam : BKer) : Matrix (Fin 2) (Fin 2) BKer :=
  !![f1 + lam * (star (dd 0) * dd 0), lam * (star (dd 1) * dd 0);
    lam * (star (dd 0) * dd 1), f0 + lam * (star (dd 1) * dd 1)]

variable {f0 f1 lam : BKer}

lemma od_edge_herm (h0 : star f0 = f0) (h1 : star f1 = f1) (hl : star lam = lam) : (od_edge f0 f1 lam)ᴴ = od_edge f0 f1 lam := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [od_edge, Matrix.conjTranspose_apply, h0, h1, hl] <;> ring

lemma od_adj_herm (h0 : star f0 = f0) (h1 : star f1 = f1) (hl : star lam = lam) : (od_adj f0 f1 lam)ᴴ = od_adj f0 f1 lam := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [od_adj, Matrix.conjTranspose_apply, h0, h1, hl] <;> ring

lemma od_edge_mul_adj (f0 f1 lam : BKer) : od_edge f0 f1 lam * od_adj f0 f1 lam =
    (f0 * f1 + lam * (star (dd 0) * dd 0 * f0 + star (dd 1) * dd 1 * f1)) • (1 : Matrix (Fin 2) (Fin 2) BKer) := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [od_edge, od_adj, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma od_adj_mul_edge (f0 f1 lam : BKer) : od_adj f0 f1 lam * od_edge f0 f1 lam =
    (f0 * f1 + lam * (star (dd 0) * dd 0 * f0 + star (dd 1) * dd 1 * f1)) • (1 : Matrix (Fin 2) (Fin 2) BKer) := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [od_edge, od_adj, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma od_Dm_apply (i : Fin 2) (j : Fin 1) : Dm i j = dd i := rfl

lemma od_edge_d (f0 f1 lam : BKer) (i : Fin 2) : (od_edge f0 f1 lam * Dm) i 0 = ![f0, f1] i * dd i := by
  fin_cases i <;> simp [od_edge, Dm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma od_div (f0 f1 lam : BKer) : Dmᴴ * (od_edge f0 f1 lam * Dm) =
    (star (dd 0) * dd 0 * f0 + star (dd 1) * dd 1 * f1) • (1 : Matrix (Fin 1) (Fin 1) BKer) := by
  ext1 i j
  fin_cases i; fin_cases j
  change (Dmᴴ * (od_edge f0 f1 lam * Dm)) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, od_edge_d, od_edge_d]
  simp only [Matrix.conjTranspose_apply, od_Dm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul]
  change _ = _ * (1 : Matrix (Fin 1) (Fin 1) BKer) 0 0
  rw [Matrix.one_apply_eq]; ring

/-- **The edge operator and its inverse.** -/
theorem exists_lift (hK : PrecData prof K π) : ∃ b β w, LiftData K b β w := by
  obtain ⟨f, hf, h⟩ := exists_diag hK
  obtain ⟨lam0, -, hdet, htr⟩ := exists_det_pos hK hf h
  have hdu : UB fun L h => f 0 L h * f 1 L h + cst lam0 * K L h := ((hf 0).mul (hf 1)).add ((UB.cst lam0).mul hK.K_ub)
  obtain ⟨g, hg, hinv⟩ := exists_inverse_ub hdu hdet
  have hu : ∀ i j, UB fun _ _ => cst lam0 * (star (dd i) * dd j) := fun i j => (UB.cst lam0).mul ((UB.dd i).star.mul (UB.dd j))
  have hone : ∀ i j : Fin 2, ∃ a > 0, ∃ C, Bd a C ((1 : Matrix (Fin 2) (Fin 2) BKer) i j) := fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    · exact ⟨1, one_pos, _, Bd.cst 1 1⟩
    · exact ⟨1, one_pos, _, Bd.zero 1⟩
  have hK' : ∀ᶠ L in atTop, ∀ h, K L h = star (dd 0) * dd 0 * f 0 L h + star (dd 1) * dd 1 * f 1 L h := by
    filter_upwards [h] with L h1 h
    rw [(h1 h).2, Fin.sum_univ_two]
  refine ⟨fun L h => if h = 0 then 1 else od_edge (f 0 L h) (f 1 L h) (cst lam0),
    fun L h => if h = 0 then 1 else g L h • od_adj (f 0 L h) (f 1 L h) (cst lam0),
    fun L h i => if h = 0 then 1 else f i L h, ?_⟩
  refine
    { b_ub := fun i j => ?_
      β_ub := fun i j => ?_
      w_ub := fun i => (hf i).zeroCase ⟨1, one_pos, _, Bd.cst 1 1⟩
      b_zero := fun L => by simp
      β_zero := fun L => by simp
      b_herm := ?_
      β_herm := ?_
      b_mul := ?_
      β_mul := ?_
      b_d := ?_
      div := ?_
      b_tr := ?_
      b_det := ?_ }
  · have h1 : UB fun L h => od_edge (f 0 L h) (f 1 L h) (cst lam0) i j := by
      fin_cases i <;> fin_cases j
      · exact (hf 0).add (hu 1 1)
      · exact (hu 1 0).neg
      · exact (hu 0 1).neg
      · exact (hf 1).add (hu 0 0)
    refine (h1.zeroCase (hone i j)).congr (Eventually.of_forall fun L h => ?_)
    split_ifs <;> rfl
  · have h1 : UB fun L h => (g L h • od_adj (f 0 L h) (f 1 L h) (cst lam0)) i j := by
      fin_cases i <;> fin_cases j
      · exact hg.mul ((hf 1).add (hu 0 0))
      · exact hg.mul (hu 1 0)
      · exact hg.mul (hu 0 1)
      · exact hg.mul ((hf 0).add (hu 1 1))
    refine (h1.zeroCase (hone i j)).congr (Eventually.of_forall fun L h => ?_)
    split_ifs <;> rfl
  · filter_upwards [h] with L h1 h
    split_ifs
    · exact Matrix.conjTranspose_one
    · exact od_edge_herm ((h1 h).1 0) ((h1 h).1 1) (star_cst _)
  · filter_upwards [h, hinv] with L h1 h2 h
    split_ifs
    · exact Matrix.conjTranspose_one
    · rw [Matrix.conjTranspose_smul, (h2 h).2, od_adj_herm ((h1 h).1 0) ((h1 h).1 1) (star_cst _)]
  · filter_upwards [hK', hinv] with L h1 h2 h
    split_ifs
    · exact one_mul _
    · rw [Matrix.mul_smul, od_edge_mul_adj, ← h1 h, smul_smul, mul_comm, (h2 h).1, one_smul]
  · filter_upwards [hK', hinv] with L h1 h2 h
    split_ifs
    · exact one_mul _
    · rw [Matrix.smul_mul, od_adj_mul_edge, ← h1 h, smul_smul, mul_comm, (h2 h).1, one_smul]
  · refine Eventually.of_forall fun L h i => ?_
    split_ifs
    · rw [Matrix.one_mul, one_mul]; rfl
    · fin_cases i
      · exact od_edge_d _ _ _ 0
      · exact od_edge_d _ _ _ 1
  · filter_upwards [hK'] with L h1 h
    split_ifs with h0
    · subst h0
      rw [hK.K_zero, Matrix.one_mul]
      ext1 i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Fin.sum_univ_two, Dm, lap]
    · rw [od_div, ← h1 h]
  · obtain ⟨c, hc, h1⟩ := htr.2
    refine ⟨min c 2, lt_min hc two_pos, ?_⟩
    filter_upwards [h1] with L h2 h p
    split_ifs
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      simp only [Matrix.one_apply_eq, sym_add, sym_one, Complex.add_re, Complex.one_re]; norm_num
    · refine (min_le_left _ _).trans ((h2 h p).trans (le_of_eq ?_))
      congr 2
      simp only [od_edge, lap, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · obtain ⟨c, hc, h1⟩ := hdet.2
    refine ⟨min c 1, lt_min hc one_pos, ?_⟩
    filter_upwards [h1, hK'] with L h2 h3 h p
    split_ifs
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      simp [sym_one]
    · refine (min_le_left _ _).trans ((h2 h p).trans (le_of_eq ?_))
      congr 2
      rw [h3 h]
      simp only [od_edge, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

end BKer

end PCMMassGap
