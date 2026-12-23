-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsData

/-!
# Block operators, tool 4, the engine: one-sided sums along a lattice axis

If all sums of a decaying kernel `f` along the direction `v = n e_k` vanish, then `f = g (sh v - 1)` with the one-sided sum `g`, and `g` decays at
the same rate. A quotient is unique, because a summable kernel that is invariant under a translation is zero. So every quotient has the bound,
and differences and the comparison of two depths need no further argument.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter

namespace BKer

variable {r C m : ℝ} {f g : BKer}

lemma ob_mul_sh_sub_one_apply (f : BKer) (v x : LatticeSite) : (f * (sh v - 1)) x = f (x - v) - f x := by
  rw [mul_comm, sub_mul, one_mul, sub_apply, sh_mul_apply]

lemma ob_line_injective {v : LatticeSite} (hv : v ≠ 0) (x : LatticeSite) : Function.Injective fun j : ℤ => x + j • v := by
  intro i j h
  have h1 : i • v = j • v := add_left_cancel h
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 h3
  by_cases h4 : v.1 = 0
  · have h5 : v.2 ≠ 0 := fun h5 => hv (Prod.ext h4 h5)
    exact mul_right_cancel₀ h5 h3
  · exact mul_right_cancel₀ h4 h2

/-- A summable kernel that is invariant under a translation vanishes. -/
lemma ob_eq_zero {f : BKer} {v : LatticeSite} (hv : v ≠ 0) (h : f * (sh v - 1) = 0) : f = 0 := by
  have h1 : Function.Periodic f.val v := fun x => by
    have h2 := ob_mul_sh_sub_one_apply f v (x + v)
    rw [h, zero_apply, add_sub_cancel_right] at h2
    linarith
  ext x
  have h3 : Summable fun j : ℤ => f (x + j • v) := f.summable.comp_injective (ob_line_injective hv x)
  have h4 : (fun j : ℤ => f (x + j • v)) = fun _ => f x := funext fun j => h1.zsmul j x
  rw [h4] at h3
  exact (summable_const_iff _).1 h3

lemma ob_cancel {f g : BKer} {v : LatticeSite} (hv : v ≠ 0) (h : f * (sh v - 1) = g * (sh v - 1)) : f = g :=
  sub_eq_zero.1 (ob_eq_zero hv (by rw [sub_mul, h, sub_self]))

lemma ob_abs_add {a b : ℝ} (h : 0 ≤ a * b) : |a + b| = |a| + |b| := by
  rcases mul_nonneg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (add_nonneg h1 h2)]
  · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (add_nonpos h1 h2)]; ring

/-- On one of the two half lines the norm grows linearly. -/
lemma ob_nrm_line (k : Fin 2) (n : ℤ) (x : LatticeSite) :
    (∀ j : ℤ, 1 ≤ j → nrm (x + j • (n • unitAxisStep k)) = nrm x + |(n : ℝ)| * |(j : ℝ)|) ∨
      (∀ j : ℤ, ¬1 ≤ j → nrm (x + j • (n • unitAxisStep k)) = nrm x + |(n : ℝ)| * |(j : ℝ)|) := by
  have key : ∀ j : ℤ, 0 ≤ ((if k = 0 then x.1 else x.2 : ℤ) : ℝ) * ((j : ℝ) * n) →
      nrm (x + j • (n • unitAxisStep k)) = nrm x + |(n : ℝ)| * |(j : ℝ)| := fun j hj => by
    fin_cases k
    · have h1 := ob_abs_add (a := (x.1 : ℝ)) (b := (j : ℝ) * n) (by simpa using hj)
      simp only [nrm, unitAxisStep, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
        add_zero, Int.cast_add, Int.cast_mul]
      rw [h1, abs_mul]; ring
    · have h1 := ob_abs_add (a := (x.2 : ℝ)) (b := (j : ℝ) * n) (by simpa using hj)
      simp only [nrm, unitAxisStep, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
        add_zero, Int.cast_add, Int.cast_mul]
      rw [h1, abs_mul]; ring
  rcases le_total 0 (((if k = 0 then x.1 else x.2 : ℤ) : ℝ) * n) with h | h
  · refine Or.inl fun j hj => key j ?_
    have h1 : (0 : ℝ) ≤ j := by exact_mod_cast (by omega : (0 : ℤ) ≤ j)
    calc (0 : ℝ) ≤ j * (((if k = 0 then x.1 else x.2 : ℤ) : ℝ) * n) := mul_nonneg h1 h
      _ = _ := by ring
  · refine Or.inr fun j hj => key j ?_
    have h1 : (j : ℝ) ≤ 0 := by exact_mod_cast (by omega : j ≤ (0 : ℤ))
    calc (0 : ℝ) ≤ j * (((if k = 0 then x.1 else x.2 : ℤ) : ℝ) * n) := mul_nonneg_of_nonpos_of_nonpos h1 h
      _ = _ := by ring

lemma ob_axis_ne {n : ℤ} (hn : n ≠ 0) (k : Fin 2) : n • unitAxisStep k ≠ 0 := by
  intro h
  fin_cases k
  · exact hn (by simpa [unitAxisStep] using congrArg Prod.fst h)
  · exact hn (by simpa [unitAxisStep] using congrArg Prod.snd h)

/-- **The engine.** If all sums along the axis direction `n e_k` vanish, then the kernel is a difference in this direction, with the same decay. -/
theorem ob_exists_div (hr : 0 < r) (hf : Pt r C f) (k : Fin 2) {n : ℤ} (hn : n ≠ 0)
    (hs : ∀ x, ∑' j : ℤ, f (x + j • (n • unitAxisStep k)) = 0) :
    ∃ g : BKer, g * (sh (n • unitAxisStep k) - 1) = f ∧ Pt r (C * (1 + 2 / (r * |(n : ℝ)|))) g := by
  have hv := ob_axis_ne hn k
  have hline := ob_nrm_line k n
  set v := n • unitAxisStep k with hvdef
  have hC := hf.nonneg
  have hn0 : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  have hq : 0 < r * |(n : ℝ)| := mul_pos hr hn0
  obtain ⟨hE1, hE2⟩ := summable_exp_int hq
  have hsum : ∀ x, Summable fun j : ℤ => f (x + j • v) := fun x => f.summable.comp_injective (ob_line_injective hv x)
  have hsumI : ∀ (p : ℤ → Prop) [DecidablePred p] x, Summable fun j : ℤ => if p j then f (x + j • v) else 0 := fun p _ x => by
    refine Summable.of_norm_bounded (hsum x).abs fun j => ?_
    split_ifs
    · exact le_rfl
    · simp
  let g0 : LatticeSite → ℝ := fun x => ∑' j : ℤ, if 1 ≤ j then f (x + j • v) else 0
  have hhalf : ∀ x, g0 x = -∑' j : ℤ, if ¬1 ≤ j then f (x + j • v) else 0 := fun x => by
    have h1 := (hsumI (fun j => 1 ≤ j) x).tsum_add (hsumI (fun j => ¬1 ≤ j) x)
    have h2 : ∑' j : ℤ, ((if 1 ≤ j then f (x + j • v) else 0) + if ¬1 ≤ j then f (x + j • v) else 0) = 0 := by
      refine (tsum_congr fun j => ?_).trans (hs x)
      by_cases hj : 1 ≤ j <;> simp [hj]
    rw [h2] at h1
    change (∑' j : ℤ, if 1 ≤ j then f (x + j • v) else 0) = _
    linarith
  have hhb : ∀ (p : ℤ → Prop) [DecidablePred p] x, (∀ j, p j → nrm (x + j • v) = nrm x + |(n : ℝ)| * |(j : ℝ)|) →
      |∑' j : ℤ, if p j then f (x + j • v) else 0| ≤ C * (1 + 2 / (r * |(n : ℝ)|)) * Real.exp (-(r * nrm x)) := fun p _ x hp => by
    have h1 : ∀ j : ℤ, ‖if p j then f (x + j • v) else 0‖ ≤
        C * Real.exp (-(r * nrm x)) * Real.exp (-(r * |(n : ℝ)| * |(j : ℝ)|)) := fun j => by
      split_ifs with hj
      · rw [Real.norm_eq_abs]
        refine (hf _).trans (le_of_eq ?_)
        rw [hp j hj, mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [norm_zero]; positivity
    refine (tsum_of_norm_bounded (hE1.mul_left _).hasSum h1).trans ?_
    rw [tsum_mul_left]
    calc _ ≤ C * Real.exp (-(r * nrm x)) * (1 + 2 / (r * |(n : ℝ)|)) := mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = _ := by ring
  have hb : ∀ x, |g0 x| ≤ C * (1 + 2 / (r * |(n : ℝ)|)) * Real.exp (-(r * nrm x)) := fun x => by
    rcases hline x with h | h
    · exact hhb (fun j => 1 ≤ j) x h
    · rw [hhalf x, abs_neg]; exact hhb (fun j => ¬1 ≤ j) x h
  refine ⟨⟨g0, Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb ((summable_exp hr).1.mul_left _)⟩, ?_, hb⟩
  ext x
  rw [ob_mul_sh_sub_one_apply]
  change g0 (x - v) - g0 x = f x
  have h1 : g0 (x - v) = ∑' j : ℤ, if 0 ≤ j then f (x + j • v) else 0 := by
    change (∑' j : ℤ, if 1 ≤ j then f (x - v + j • v) else 0) = _
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun j => ?_
    have h2 : x - v + (j + 1) • v = x + j • v := by rw [add_smul, one_smul]; abel
    simp only [Equiv.coe_addRight, h2, show 1 ≤ j + 1 ↔ 0 ≤ j by omega]
  rw [h1]
  change (∑' j : ℤ, if 0 ≤ j then f (x + j • v) else 0) - (∑' j : ℤ, if 1 ≤ j then f (x + j • v) else 0) = _
  rw [← (hsumI (fun j => 0 ≤ j) x).tsum_sub (hsumI (fun j => 1 ≤ j) x), tsum_eq_single 0]
  · simp
  · intro j hj
    by_cases h3 : 1 ≤ j
    · simp [h3, show 0 ≤ j by omega]
    · simp [h3, show ¬0 ≤ j by omega]

/-- The sums of a difference along its direction vanish. -/
lemma ob_line_sum_mul {v : LatticeSite} (hv : v ≠ 0) (g : BKer) (x : LatticeSite) : ∑' j : ℤ, (g * (sh v - 1)) (x + j • v) = 0 := by
  have h1 : Summable fun j : ℤ => g (x + j • v) := g.summable.comp_injective (ob_line_injective hv x)
  have h2 : Summable fun j : ℤ => g (x - v + j • v) := g.summable.comp_injective (ob_line_injective hv _)
  have h3 : ∀ j : ℤ, (g * (sh v - 1)) (x + j • v) = g (x - v + j • v) - g (x + j • v) := fun j => by
    rw [ob_mul_sh_sub_one_apply]; congr 2; abel
  simp only [h3]
  rw [h2.tsum_sub h1, sub_eq_zero, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun j => ?_
  simp only [Equiv.coe_addRight]
  congr 1; rw [add_smul, one_smul]; abel

/-- Every quotient by a difference along an axis has the bound of the one-sided sum. -/
theorem ob_pt_div (hr : 0 < r) (hf : Pt r C f) (k : Fin 2) {n : ℤ} (hn : n ≠ 0) (h : g * (sh (n • unitAxisStep k) - 1) = f) :
    Pt r (C * (1 + 2 / (r * |(n : ℝ)|))) g := by
  have hv := ob_axis_ne hn k
  obtain ⟨g', h1, h2⟩ := ob_exists_div hr hf k hn fun x => by rw [← h]; exact ob_line_sum_mul hv g x
  rwa [ob_cancel hv (h.trans h1.symm)]

/-- If `V₀ (sh v - 1) + V₁ (sh w - 1) = 0`, then the sums of `V₁` in the direction `v` vanish. -/
lemma ob_line_sum_zero {V0 V1 : BKer} {v w : LatticeSite} (hv : v ≠ 0)
    (hi : ∀ x : LatticeSite, Function.Injective fun p : ℤ × ℤ => x + p.1 • w + p.2 • v)
    (h : V0 * (sh v - 1) + V1 * (sh w - 1) = 0) (x : LatticeSite) : ∑' j : ℤ, V1 (x + j • v) = 0 := by
  have hs : ∀ x, Summable fun j : ℤ => V1 (x + j • v) := fun x => V1.summable.comp_injective (ob_line_injective hv x)
  have hp : Function.Periodic (fun x => ∑' j : ℤ, V1 (x + j • v)) w := fun x => by
    have h1 : ∀ j : ℤ, V1 (x + j • v) - V1 (x + w + j • v) = -(V0 * (sh v - 1)) (x + w + j • v) := fun j => by
      have h2 := congrArg (fun q : BKer => q (x + w + j • v)) h
      simp only [add_apply, zero_apply, ob_mul_sh_sub_one_apply V1] at h2
      rw [show x + w + j • v - w = x + j • v by abel] at h2
      linarith
    have h3 := (hs x).tsum_sub (hs (x + w))
    simp only [h1] at h3
    rw [tsum_neg, ob_line_sum_mul hv, neg_zero] at h3
    change ∑' j : ℤ, V1 (x + w + j • v) = ∑' j : ℤ, V1 (x + j • v)
    linarith
  have h4 : Summable fun p : ℤ × ℤ => V1 (x + p.1 • w + p.2 • v) := V1.summable.comp_injective (hi x)
  have h5 := h4.prod
  have h6 : (fun i : ℤ => ∑' j : ℤ, V1 (x + i • w + j • v)) = fun _ => ∑' j : ℤ, V1 (x + j • v) := funext fun i => hp.zsmul i x
  change Summable (fun i : ℤ => ∑' j : ℤ, V1 (x + i • w + j • v)) at h5
  rw [h6] at h5
  exact (summable_const_iff _).1 h5

/-- The syzygy of the two differences with step `n`, for one pair of kernels. -/
theorem ob_syzygy {V0 V1 : BKer} (hr : 0 < r) (hV : Pt r C V1) {n : ℤ} (hn : n ≠ 0)
    (h : V0 * (sh (n • unitAxisStep 0) - 1) + V1 * (sh (n • unitAxisStep 1) - 1) = 0) :
    ∃ ξ : BKer, V0 = -(ξ * (sh (n • unitAxisStep 1) - 1)) ∧ V1 = ξ * (sh (n • unitAxisStep 0) - 1) := by
  have hv := ob_axis_ne hn 0
  have hi : ∀ x : LatticeSite, Function.Injective fun p : ℤ × ℤ => x + p.1 • (n • unitAxisStep 1) + p.2 • (n • unitAxisStep 0) := by
    rintro x ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    simp [unitAxisStep, hn] at h1 h2
    exact Prod.ext h2 h1
  obtain ⟨ξ, h1, -⟩ := ob_exists_div hr hV 0 hn (ob_line_sum_zero hv hi h)
  refine ⟨ξ, ob_cancel hv ?_, h1.symm⟩
  rw [← h1] at h
  linear_combination h

/-! ### Families -/

lemma ob_choose {P : ℕ → ℕ → BKer → Prop} (h : ∀ᶠ L in atTop, ∀ h, ∃ g, P L h g) :
    ∃ g : ℕ → ℕ → BKer, ∀ᶠ L in atTop, ∀ h, P L h (g L h) := by
  classical
  refine ⟨fun L n => Classical.epsilon (P L n), h.mono fun L hL n => Classical.epsilon_spec (hL n)⟩

lemma ob_ub_div {F G : ℕ → ℕ → BKer} (hF : UB F) (k : Fin 2) {n : ℤ} (hn : n ≠ 0)
    (h : ∀ᶠ L in atTop, ∀ h, G L h * (sh (n • unitAxisStep k) - 1) = F L h) : UB G := by
  obtain ⟨a, ha, C, hF⟩ := hF
  refine ⟨a / 2, by positivity, C * (1 + 2 / (a * |(n : ℝ)|)) * expSum (a - a / 2), ?_⟩
  filter_upwards [hF, h] with L h1 h2
  have key : ∀ {A : ℝ} {f u : BKer}, Bd a A f → u * (sh (n • unitAxisStep k) - 1) = f →
      Bd (a / 2) (A * (1 + 2 / (a * |(n : ℝ)|)) * expSum (a - a / 2)) u := fun hf hu =>
    (ob_pt_div ha hf.toPt k hn hu).toBd (by linarith)
  refine ⟨fun i => key (h1.1 i) (h2 i), fun i i' hi => ?_⟩
  exact (key (h1.2 i i' hi) (by rw [sub_mul, h2, h2])).mono le_rfl (le_of_eq (by ring))

lemma ob_up_sh {L : ℕ} (hL : L ≠ 0) (v : LatticeSite) : up L (sh v) = sh (pos L v) := by
  ext x
  by_cases hx : ∃ y, pos L y = x
  · obtain ⟨y, rfl⟩ := hx
    rw [up_pos hL, sh_apply, sh_apply]
    have h : pos L y = pos L v ↔ y = v := (@pos_injective L ⟨hL⟩).eq_iff
    simp only [h]
  · have h : ∀ y, pos L y ≠ x := fun y hy => hx ⟨y, hy⟩
    rw [up_off hL _ h, sh_apply]
    simp [(h v).symm]

lemma ob_up_dd {L : ℕ} (hL : L ≠ 0) (k : Fin 2) : up L (dd k) = sh ((L : ℤ) • unitAxisStep k) - 1 := by
  rw [dd, map_sub, map_one, ob_up_sh hL]
  congr 2

lemma ob_star_dd (k : Fin 2) : star (dd k) = sh ((-1 : ℤ) • unitAxisStep k) - 1 := by
  simp [dd]

lemma ob_dd_eq (k : Fin 2) : dd k = -sh (unitAxisStep k) * star (dd k) := by
  have h : sh (unitAxisStep k) * sh (-unitAxisStep k) = 1 := by rw [sh_mul_sh, add_neg_cancel, sh_zero]
  simp only [dd, star_sub, star_sh, star_one]; linear_combination h

/-- Division by a coarse difference keeps the class. -/
lemma ob_us_div_up {j s : ℕ} {F G : ℕ → ℕ → BKer} (hF : US j s F) (k : Fin 2)
    (h : ∀ᶠ L in atTop, ∀ h, G L h * up L (dd k) = F L h) : US j s G := by
  obtain ⟨m, hm, C, hF⟩ := hF
  refine ⟨m, hm, C * (1 + 2 / m), ?_⟩
  filter_upwards [hF, h, eventually_ne_zero] with L h1 h2 hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have key : ∀ {A : ℝ} {f u : BKer}, Sm L j s m A f → u * up L (dd k) = f → Sm L j s m (A * (1 + 2 / m)) u := fun {A f u} hf hu i l hil => by
    have h3 := ob_pt_div (g := dd 0 ^ i * dd 1 ^ l * u) (div_pos hm hL0) (hf i l hil) k (n := (L : ℤ)) (by exact_mod_cast hL)
      (by rw [← ob_up_dd hL, mul_assoc, hu])
    refine h3.mono le_rfl (le_of_eq ?_)
    have h4 : m / L * |((L : ℤ) : ℝ)| = m := by
      rw [Int.cast_natCast, abs_of_pos hL0]; field_simp
    rw [h4]; ring
  refine ⟨fun i => key (h1.1 i) (h2 i), fun i i' hi => ?_⟩
  exact (key (h1.2 i i' hi) (by rw [sub_mul, h2, h2])).mono le_rfl (le_of_eq (by ring))

/-- A bound for the kernel and bounds for its two differences. -/
lemma ob_sm_of_dd {L j : ℕ} {u : BKer} (h : Pt (m / L) C u) (h0 : Sm L j 1 m C (dd 0 * u)) (h1 : Sm L j 1 m C (dd 1 * u)) :
    Sm L (j + 1) 0 m C u := fun i k hik => by
  rcases i with _ | i
  · rcases k with _ | k
    · simpa using h
    · have h2 := h1 0 k (by omega)
      rw [show 1 + 0 + k = 0 + 0 + (k + 1) by ring, show dd 0 ^ 0 * dd 1 ^ k * (dd 1 * u) = dd 0 ^ 0 * dd 1 ^ (k + 1) * u by ring] at h2
      exact h2
  · have h2 := h0 i k (by omega)
    rw [show 1 + i + k = 0 + (i + 1) + k by ring, show dd 0 ^ i * dd 1 ^ k * (dd 0 * u) = dd 0 ^ (i + 1) * dd 1 ^ k * u by ring] at h2
    exact h2

/-- Division by a fine difference: it costs a factor `L`, and one more difference is controlled. -/
lemma ob_us_div_star {j : ℕ} {F0 F1 G : ℕ → ℕ → BKer} (h0 : US j 1 F0) (h1 : US j 1 F1)
    (e0 : ∀ᶠ L in atTop, ∀ h, star (dd 0) * G L h = F0 L h) (e1 : ∀ᶠ L in atTop, ∀ h, star (dd 1) * G L h = F1 L h) : US (j + 1) 0 G := by
  obtain ⟨m, hm, C, h0⟩ := h0
  obtain ⟨m', hm', C', h1⟩ := h1
  set q := min m m' with hq
  have hq0 : 0 < q := lt_min hm hm'
  set B := max C C' with hB
  refine ⟨q, hq0, B * (1 + 2 / q) + Real.exp q * B, ?_⟩
  filter_upwards [h0, h1, e0, e1, eventually_ne_zero] with L h0 h1 e0 e1 hL
  have h0 := h0.mono (min_le_left m m') (le_max_left C C')
  have h1 := h1.mono (min_le_right m m') (le_max_right C C')
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
  have hL0 : (0 : ℝ) < L := by linarith
  have key : ∀ {A : ℝ} {f0 f1 u : BKer}, Sm L j 1 q A f0 → Sm L j 1 q A f1 → star (dd 0) * u = f0 → star (dd 1) * u = f1 →
      Sm L (j + 1) 0 q (A * (1 + 2 / q) + Real.exp q * A) u := fun {A f0 f1 u} hf0 hf1 hu0 hu1 => by
    have hA := hf0.nonneg hL
    have hsh : ∀ k, Bd q (Real.exp q) (-sh (unitAxisStep k)) := fun k => by
      have := (Bd.sh q (unitAxisStep k)).neg
      rwa [nrm_unit, mul_one] at this
    have hdd : ∀ {k : Fin 2} {f : BKer}, Sm L j 1 q A f → star (dd k) * u = f →
        Sm L j 1 q (A * (1 + 2 / q) + Real.exp q * A) (dd k * u) := fun {k f} hf hu => by
      rw [ob_dd_eq, mul_assoc, hu]
      refine (hf.mul_left (hsh k) hq0.le le_rfl hL).mono le_rfl ?_
      have : 0 ≤ A * (1 + 2 / q) := by positivity
      linarith
    refine ob_sm_of_dd ?_ (hdd hf0 hu0) (hdd hf1 hu1)
    have h3 := ob_pt_div (g := u) (div_pos hq0 hL0) hf0.pt 0 (n := -1) (by norm_num) (by rw [← ob_star_dd, mul_comm, hu0])
    refine h3.mono le_rfl ?_
    have h4 : A * (1 / (L : ℝ)) ^ 1 * (1 + 2 / (q / L * |((-1 : ℤ) : ℝ)|)) = A * (1 / L + 2 / q) := by
      push_cast
      rw [abs_neg, abs_one]; field_simp
    rw [h4]
    have h5 : 1 / (L : ℝ) ≤ 1 := (inv_nat_mem L).2
    have h6 : 0 ≤ Real.exp q * A := by positivity
    nlinarith
  refine ⟨fun i => key (h0.1 i) (h1.1 i) (e0 i) (e1 i), fun i i' hi => ?_⟩
  exact (key (h0.2 i i' hi) (h1.2 i i' hi) (by rw [mul_sub, e0, e0]) (by rw [mul_sub, e1, e1])).mono le_rfl (le_of_eq (by ring))

/-! ### The second sum -/

/-- The reflection of one coordinate. -/
def obR (k : Fin 2) (x : LatticeSite) : LatticeSite := if k = 0 then (-x.1, x.2) else (x.1, -x.2)

lemma obR_obR (k : Fin 2) (x : LatticeSite) : obR k (obR k x) = x := by
  fin_cases k <;> simp [obR]

lemma obR_sub (k : Fin 2) (x : LatticeSite) : obR k (x - unitAxisStep k) = obR k x + unitAxisStep k := by
  fin_cases k <;> ext <;> simp [obR, unitAxisStep] <;> ring

/-- The reflected point lies on the same line. -/
lemma obR_line (k : Fin 2) (x : LatticeSite) : ∃ i : ℤ, ∀ j : ℤ, obR k (x + j • unitAxisStep k) = x + (i - j) • unitAxisStep k := by
  refine ⟨if k = 0 then -2 * x.1 else -2 * x.2, fun j => ?_⟩
  fin_cases k <;> ext <;> simp [obR, unitAxisStep] <;> ring

/-- The first sum of an even kernel is odd around `-1/2`, so its sums vanish. -/
lemma ob_line_sum_odd {k : Fin 2} (he : ∀ x, f (obR k x) = f x) (h : g * (sh (unitAxisStep k) - 1) = f) (x : LatticeSite) :
    ∑' j : ℤ, g (x + j • unitAxisStep k) = 0 := by
  have hv : unitAxisStep k ≠ 0 := by simpa using ob_axis_ne one_ne_zero k
  have hg : ∀ y, g (y - unitAxisStep k) - g y = f y := fun y => by rw [← h, ob_mul_sh_sub_one_apply]
  let e : LatticeSite ≃ LatticeSite := ⟨obR k, obR k, obR_obR k, obR_obR k⟩
  let u : BKer := ⟨fun y => g (obR k y), e.summable_iff.2 g.summ⟩
  have hu : u + sh (unitAxisStep k) * g = 0 := by
    refine ob_eq_zero hv ?_
    ext y
    rw [ob_mul_sh_sub_one_apply]
    simp only [add_apply, sh_mul_apply, zero_apply]
    change g (obR k (y - unitAxisStep k)) + _ - (g (obR k y) + _) = 0
    have h1 := hg (obR k (y - unitAxisStep k))
    rw [he, obR_sub, add_sub_cancel_right] at h1
    have h2 := hg (y - unitAxisStep k)
    rw [obR_sub]; linarith
  have hodd : ∀ y, g (obR k y) = -g (y - unitAxisStep k) := fun y => by
    have h1 := congrArg (fun q : BKer => q y) hu
    simp only [add_apply, sh_mul_apply, zero_apply] at h1
    change g (obR k y) + _ = 0 at h1
    linarith
  obtain ⟨i, hi⟩ := obR_line k x
  have h1 : ∑' j : ℤ, g (x + j • unitAxisStep k) = ∑' j : ℤ, g (obR k (x + j • unitAxisStep k)) := by
    simp only [hi]
    exact ((Equiv.subLeft i).tsum_eq fun j : ℤ => g (x + j • unitAxisStep k)).symm
  have h2 : ∑' j : ℤ, g (x + j • unitAxisStep k - unitAxisStep k) = ∑' j : ℤ, g (x + j • unitAxisStep k) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun j => ?_
    simp only [Equiv.coe_addRight]
    congr 1; rw [add_smul, one_smul]; abel
  simp only [hodd] at h1
  rw [tsum_neg, h2] at h1
  linarith

/-- The second sum for one kernel. -/
theorem ob_second_sum (hr : 0 < r) (hf : Pt r C f) (k : Fin 2) (he : ∀ x, f (obR k x) = f x) (hst : star f = f)
    (hs : ∀ x, ∑' j : ℤ, f (x + j • unitAxisStep k) = 0) :
    ∃ g : BKer, star (dd k) * dd k * g = f ∧ star g = g := by
  have hv : unitAxisStep k ≠ 0 := by simpa using ob_axis_ne one_ne_zero k
  obtain ⟨g1, h1, h1b⟩ := ob_exists_div hr hf k one_ne_zero (by simpa using hs)
  rw [one_smul] at h1
  obtain ⟨g2, h2, -⟩ := ob_exists_div hr h1b k one_ne_zero (by simpa using ob_line_sum_odd he h1)
  rw [one_smul] at h2
  have hsh : sh (-unitAxisStep k) * sh (unitAxisStep k) = 1 := by rw [sh_mul_sh, neg_add_cancel, sh_zero]
  have hG : star (dd k) * dd k * (-sh (unitAxisStep k) * g2) = f := by
    rw [← h1, ← h2]
    simp only [dd, star_sub, star_sh, star_one]
    linear_combination (-(sh (unitAxisStep k) - 1) * g2) * hsh
  refine ⟨-sh (unitAxisStep k) * g2, hG, ?_⟩
  set G := -sh (unitAxisStep k) * g2 with hGdef
  have h3 : star (dd k) * dd k * star G = f := by
    have h4 : ∀ u : BKer, star (star (dd k) * dd k * u) = star (dd k) * dd k * star u := fun u => by
      rw [star_mul, star_mul, star_star]; ring
    rw [← h4, hG, hst]
  have h5 : ∀ {q : BKer}, star (dd k) * dd k * q = 0 → q = 0 := fun {q} hq => by
    have h6 : dd k * q = 0 := by
      refine ob_eq_zero (v := (-1 : ℤ) • unitAxisStep k) (ob_axis_ne (by norm_num) k) ?_
      rw [← ob_star_dd, ← hq]; ring
    refine ob_eq_zero hv ?_
    rw [← h6, dd]; ring
  exact sub_eq_zero.1 (h5 (by rw [mul_sub, h3, hG, sub_self]))

end BKer

end PCMMassGap
