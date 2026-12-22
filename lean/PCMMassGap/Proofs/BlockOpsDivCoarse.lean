-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsUnif

/-!
# Block operators, tool 4b: the division by coarse differences

The second division of `[SharpO4, Lemma A.2]`. If all sums of `γ` over the coarse lattice vanish, then `γ = H₀ d'₀ + H₁ d'₁`. The part
`χ(x₀) ∑_j γ(x + j L e₀)` of `γ`, with a spline `χ` on the scale `L` whose translates by `L` sum to one, has vanishing sums in the direction 1.
The rest has vanishing sums in the direction 0. Each part is divided by a one-sided sum.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter

namespace BKer

variable {L j s : ℕ} {m A C : ℝ} {f g γ ψ G G' : BKer}

/-! ### One coarse step -/

/-- The coarse step `L e_k` on the fine lattice. -/
def oc_vec (L : ℕ) (k : Fin 2) : LatticeSite := pos L (unitAxisStep k)

lemma oc_line0 (L : ℕ) (x : LatticeSite) (n : ℤ) : x + n • oc_vec L 0 = (x.1 + n * L, x.2) := by
  ext <;> simp [oc_vec, pos, unitAxisStep]

lemma oc_line1 (L : ℕ) (x : LatticeSite) (n : ℤ) : x + n • oc_vec L 1 = (x.1, x.2 + n * L) := by
  ext <;> simp [oc_vec, pos, unitAxisStep]

lemma oc_line_inj (hL : L ≠ 0) (k : Fin 2) (x : LatticeSite) : Function.Injective fun n : ℤ => x + n • oc_vec L k := by
  intro n n' h
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL
  fin_cases k
  · have h1 : x + n • oc_vec L 0 = x + n' • oc_vec L 0 := h
    rw [oc_line0, oc_line0, Prod.mk.injEq] at h1
    exact mul_right_cancel₀ hL' (add_left_cancel h1.1)
  · have h1 : x + n • oc_vec L 1 = x + n' • oc_vec L 1 := h
    rw [oc_line1, oc_line1, Prod.mk.injEq] at h1
    exact mul_right_cancel₀ hL' (add_left_cancel h1.2)

lemma oc_line_summable (hL : L ≠ 0) (g : BKer) (k : Fin 2) (x : LatticeSite) : Summable fun n : ℤ => g (x + n • oc_vec L k) :=
  g.summable.comp_injective (oc_line_inj hL k x)

/-- In one of the two directions of the line the norm grows without loss. -/
lemma oc_dir (L : ℕ) (k : Fin 2) (x : LatticeSite) :
    (∀ n : ℕ, nrm (x + (n : ℤ) • oc_vec L k) = nrm x + n * L) ∨ ∀ n : ℕ, nrm (x + (-(n : ℤ)) • oc_vec L k) = nrm x + n * L := by
  have key : ∀ t : ℤ, (∀ n : ℕ, |((t + (n : ℤ) * L : ℤ) : ℝ)| = |(t : ℝ)| + n * L) ∨
      ∀ n : ℕ, |((t + (-(n : ℤ)) * L : ℤ) : ℝ)| = |(t : ℝ)| + n * L := fun t => by
    rcases le_total 0 t with h | h
    · have h' : (0 : ℝ) ≤ t := by exact_mod_cast h
      refine Or.inl fun n => ?_
      push_cast
      rw [abs_of_nonneg h', abs_of_nonneg (by positivity)]
    · have h' : (t : ℝ) ≤ 0 := by exact_mod_cast h
      refine Or.inr fun n => ?_
      push_cast
      have h2 : (0 : ℝ) ≤ n * L := by positivity
      rw [abs_of_nonpos h', abs_of_nonpos (by linarith)]; ring
  fin_cases k
  · refine (key x.1).imp (fun h n => ?_) fun h n => ?_
    · change nrm (x + (n : ℤ) • oc_vec L 0) = _
      rw [oc_line0, nrm, nrm, h n]; ring
    · change nrm (x + (-(n : ℤ)) • oc_vec L 0) = _
      rw [oc_line0, nrm, nrm, h n]; ring
  · refine (key x.2).imp (fun h n => ?_) fun h n => ?_
    · change nrm (x + (n : ℤ) • oc_vec L 1) = _
      rw [oc_line1, nrm, nrm, h n]; ring
    · change nrm (x + (-(n : ℤ)) • oc_vec L 1) = _
      rw [oc_line1, nrm, nrm, h n]; ring

lemma oc_up_dd (hL : L ≠ 0) (k : Fin 2) : up L (dd k) = sh (oc_vec L k) - 1 := by
  rw [dd, map_sub, map_one]
  congr 1
  ext x
  have h := up_mul_apply hL (sh (unitAxisStep k)) 1 x
  rw [mul_one, tsum_eq_single (unitAxisStep k) (fun z hz => by simp [sh_apply, hz])] at h
  rw [h, sh_apply, sh_apply, one_apply, oc_vec]
  simp [sub_eq_zero]

lemma oc_mul_sh_sub (G : BKer) (v x : LatticeSite) : (G * (sh v - 1)) x = G (x - v) - G x := by
  rw [mul_comm, sub_mul, one_mul, sub_apply, sh_mul_apply]

/-- The division by a coarse difference is unique. -/
lemma oc_unique (hL : L ≠ 0) (k : Fin 2) (h : G * (sh (oc_vec L k) - 1) = G' * (sh (oc_vec L k) - 1)) : G = G' := by
  have h1 : ∀ x, (G - G') (x + oc_vec L k) = (G - G') x := fun x => by
    have h2 : (G - G') * (sh (oc_vec L k) - 1) = 0 := by rw [sub_mul, h, sub_self]
    have h3 := oc_mul_sh_sub (G - G') (oc_vec L k) (x + oc_vec L k)
    rw [h2, add_sub_cancel_right, zero_apply] at h3
    linarith
  have h2 : ∀ x (n : ℕ), (G - G') (x + (n : ℤ) • oc_vec L k) = (G - G') x := fun x n => by
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← h1 (x + (n : ℤ) • oc_vec L k)]; congr 1; push_cast; rw [add_smul, one_smul, add_assoc]
  refine sub_eq_zero.1 (BKer.ext (funext fun x => ?_))
  have h3 : Summable fun n : ℕ => (G - G') (x + (n : ℤ) • oc_vec L k) :=
    (oc_line_summable hL (G - G') k x).comp_injective Nat.cast_injective
  simp only [h2] at h3
  exact (summable_const_iff _).1 h3

/-- The one-sided sum along a coarse direction, without loss of the rate. -/
lemma oc_half_exists (hL : L ≠ 0) (hm : 0 < m) (hg : Pt (m / L) A g) (k : Fin 2)
    (h0 : ∀ x, ∑' n : ℤ, g (x + n • oc_vec L k) = 0) :
    ∃ G : BKer, G * (sh (oc_vec L k) - 1) = g ∧ Pt (m / L) (A * (1 - Real.exp (-m))⁻¹) G := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hA := hg.nonneg
  have hq : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hgeo := hasSum_geometric_of_lt_one (Real.exp_pos (-m)).le hq
  have aux : ∀ (x : LatticeSite) (y : ℕ → LatticeSite), (∀ n : ℕ, nrm x + n * L ≤ nrm (y n)) →
      |∑' n, g (y n)| ≤ A * (1 - Real.exp (-m))⁻¹ * Real.exp (-(m / L * nrm x)) := fun x y hy => by
    have h1 := hgeo.mul_left (A * Real.exp (-(m / L * nrm x)))
    rw [mul_right_comm]
    refine (Real.norm_eq_abs _).symm.le.trans (tsum_of_norm_bounded h1 fun n => ?_)
    rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    refine (hg _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)
    have h2 := mul_le_mul_of_nonneg_left (hy n) (by positivity : 0 ≤ m / L)
    have h3 : m / L * (nrm x + n * L) = m / L * nrm x + n * m := by field_simp
    linarith
  have hP : ∀ x, Summable fun n : ℕ => g (x + ((n : ℤ) + 1) • oc_vec L k) := fun x =>
    (oc_line_summable hL g k x).comp_injective (i := fun n : ℕ => (n : ℤ) + 1) fun a b hab => by
      have : (a : ℤ) + 1 = b + 1 := hab
      omega
  have hN : ∀ x, Summable fun n : ℕ => g (x + (-(n : ℤ)) • oc_vec L k) := fun x =>
    (oc_line_summable hL g k x).comp_injective (i := fun n : ℕ => -(n : ℤ)) fun a b hab => by
      have : -(a : ℤ) = -b := hab
      omega
  have hsplit : ∀ x, ∑' n : ℕ, g (x + ((n : ℤ) + 1) • oc_vec L k) = -∑' n : ℕ, g (x + (-(n : ℤ)) • oc_vec L k) := fun x => by
    have h1 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => g (x + (-n) • oc_vec L k)) (hN x).hasSum
      (by simpa only [neg_neg] using (hP x).hasSum)
    have h2 := (Equiv.neg ℤ).tsum_eq fun n : ℤ => g (x + n • oc_vec L k)
    simp only [Equiv.neg_apply] at h2
    rw [h0 x] at h2
    have h3 := h1.tsum_eq
    rw [h2] at h3
    linarith
  have hb : ∀ x, |∑' n : ℕ, g (x + ((n : ℤ) + 1) • oc_vec L k)| ≤
      A * (1 - Real.exp (-m))⁻¹ * Real.exp (-(m / L * nrm x)) := fun x => by
    rcases oc_dir L k x with h | h
    · refine aux x _ fun n => ?_
      have h1 := h (n + 1)
      push_cast at h1
      rw [h1]; nlinarith
    · rw [hsplit, abs_neg]
      exact aux x _ fun n => (h n).ge
  refine ⟨⟨fun x => ∑' n : ℕ, g (x + ((n : ℤ) + 1) • oc_vec L k), ?_⟩, ?_, hb⟩
  · exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb ((summable_exp (by positivity)).1.mul_left _)
  · ext x
    rw [oc_mul_sh_sub]
    change ∑' n : ℕ, g (x - oc_vec L k + ((n : ℤ) + 1) • oc_vec L k) - ∑' n : ℕ, g (x + ((n : ℤ) + 1) • oc_vec L k) = g x
    have h1 : ∀ n : ℕ, x - oc_vec L k + ((n : ℤ) + 1) • oc_vec L k = x + (n : ℤ) • oc_vec L k := fun n => by
      rw [add_smul, one_smul]; abel
    have h2 : Summable fun n : ℕ => g (x + (n : ℤ) • oc_vec L k) :=
      (oc_line_summable hL g k x).comp_injective Nat.cast_injective
    simp only [h1]
    rw [h2.tsum_eq_zero_add]
    simp

lemma oc_zero_dd (hL : L ≠ 0) {k : Fin 2} (h0 : ∀ x, ∑' n : ℤ, g (x + n • oc_vec L k) = 0) (l : Fin 2) :
    ∀ x, ∑' n : ℤ, (dd l * g) (x + n • oc_vec L k) = 0 := fun x => by
  have h1 : ∀ n : ℤ, (dd l * g) (x + n • oc_vec L k) = g (x - unitAxisStep l + n • oc_vec L k) - g (x + n • oc_vec L k) := fun n => by
    rw [dd_mul_apply]; congr 2; abel
  simp only [h1]
  rw [(oc_line_summable hL g k _).tsum_sub (oc_line_summable hL g k _), h0, h0, sub_zero]

lemma oc_zero_pow (hL : L ≠ 0) {k : Fin 2} (l : Fin 2) (i : ℕ) {g : BKer} (h0 : ∀ x, ∑' n : ℤ, g (x + n • oc_vec L k) = 0) :
    ∀ x, ∑' n : ℤ, (dd l ^ i * g) (x + n • oc_vec L k) = 0 := by
  induction i with
  | zero => simpa using h0
  | succ i ih => rw [pow_succ', mul_assoc]; exact oc_zero_dd hL ih l

/-- The one-sided sum keeps the class. -/
lemma oc_half_sm (hL : L ≠ 0) (hm : 0 < m) (hg : Sm L j s m C g) (k : Fin 2)
    (h0 : ∀ x, ∑' n : ℤ, g (x + n • oc_vec L k) = 0) (hG : G * (sh (oc_vec L k) - 1) = g) :
    Sm L j s m (C * (1 - Real.exp (-m))⁻¹) G := fun i l hil => by
  obtain ⟨G1, h1, h2⟩ := oc_half_exists hL hm (hg i l hil) k (by
    rw [mul_assoc]; exact oc_zero_pow hL 0 i (oc_zero_pow hL 1 l h0))
  have h3 : G1 = dd 0 ^ i * dd 1 ^ l * G := oc_unique hL k (by rw [h1, ← hG, mul_assoc _ G])
  rw [← h3]
  exact h2.mono le_rfl (le_of_eq (by ring))

/-- Division by one coarse difference for families. -/
theorem oc_div_dir {g : ℕ → ℕ → BKer} (hg : US j s g) (k : Fin 2)
    (h0 : ∀ᶠ L in atTop, ∀ h x, ∑' n : ℤ, g L h (x + n • oc_vec L k) = 0) :
    ∃ G, US j s G ∧ ∀ᶠ L in atTop, ∀ h, g L h = G L h * up L (dd k) := by
  obtain ⟨m, hm, C, hg⟩ := hg
  have key : ∀ L : ℕ, ∃ G : ℕ → BKer, (L ≠ 0 ∧ HSm L j s m C (g L) ∧ ∀ h x, ∑' n : ℤ, g L h (x + n • oc_vec L k) = 0) →
      HSm L j s m (C * (1 - Real.exp (-m))⁻¹) G ∧ ∀ h, g L h = G h * up L (dd k) := fun L => by
    by_cases hP : L ≠ 0 ∧ HSm L j s m C (g L) ∧ ∀ h x, ∑' n : ℤ, g L h (x + n • oc_vec L k) = 0
    · obtain ⟨hL, h1, h2⟩ := hP
      have h3 : ∀ h, ∃ G : BKer, G * (sh (oc_vec L k) - 1) = g L h := fun h =>
        (oc_half_exists hL hm (h1.1 h).pt k (h2 h)).imp fun _ hG => hG.1
      choose G hG using h3
      refine ⟨G, fun _ => ⟨⟨fun h => oc_half_sm hL hm (h1.1 h) k (h2 h) (hG h), fun h h' hh => ?_⟩, fun h => ?_⟩⟩
      · have h4 := oc_half_sm (G := G h' - G h) hL hm (h1.2 h h' hh) k (fun x => by
          simp only [sub_apply]
          rw [(oc_line_summable hL _ k x).tsum_sub (oc_line_summable hL _ k x), h2, h2, sub_zero]) (by rw [sub_mul, hG, hG])
        exact h4.mono le_rfl (le_of_eq (by ring))
      · rw [oc_up_dd hL, hG]
    · exact ⟨0, fun h => absurd h hP⟩
  choose G hG using key
  refine ⟨G, ⟨m, hm, C * (1 - Real.exp (-m))⁻¹, ?_⟩, ?_⟩
  · filter_upwards [hg, h0, eventually_ne_zero] with L h1 h2 h3 using (hG L ⟨h3, h1, h2⟩).1
  · filter_upwards [hg, h0, eventually_ne_zero] with L h1 h2 h3 using (hG L ⟨h3, h1, h2⟩).2

/-! ### Differences of functions of one variable -/

/-- The difference of a function of one variable, with the sign of `dd`. -/
def oc_df (F : ℤ → ℝ) : ℤ → ℝ := fun t => F (t - 1) - F t

lemma oc_df_add (n : ℕ) : ∀ F F' : ℤ → ℝ, oc_df^[n] (fun t => F t + F' t) = fun t => oc_df^[n] F t + oc_df^[n] F' t := by
  induction n with
  | zero => intro F F'; rfl
  | succ n ih =>
    intro F F'
    simp only [Function.iterate_succ_apply]
    rw [← ih]; congr 1; funext t; simp only [oc_df]; ring

lemma oc_df_smul (n : ℕ) (c : ℝ) : ∀ F : ℤ → ℝ, oc_df^[n] (fun t => c * F t) = fun t => c * oc_df^[n] F t := by
  induction n with
  | zero => intro F; rfl
  | succ n ih =>
    intro F
    simp only [Function.iterate_succ_apply]
    rw [← ih]; congr 1; funext t; simp only [oc_df]; ring

lemma oc_df_shift (n : ℕ) (a : ℤ) : ∀ F : ℤ → ℝ, oc_df^[n] (fun t => F (t - a)) = fun t => oc_df^[n] F (t - a) := by
  induction n with
  | zero => intro F; rfl
  | succ n ih =>
    intro F
    simp only [Function.iterate_succ_apply]
    rw [← ih]; congr 1; funext t; simp only [oc_df]; rw [show t - 1 - a = t - a - 1 by ring]

/-- Product rule: the weight of the first factor is read at the point, the second factor is bounded on the whole line. -/
lemma oc_leib {ε : ℝ} (t : ℤ) (n : ℕ) : ∀ (u w : ℤ → ℝ) (A B : ℝ), (∀ i ≤ n, |oc_df^[i] u t| ≤ A * ε ^ i) →
    (∀ i ≤ n, ∀ r, |oc_df^[i] w r| ≤ B * ε ^ i) → |oc_df^[n] (fun r => u r * w r) t| ≤ A * B * (2 * ε) ^ n := by
  induction n with
  | zero =>
    intro u w A B hu hw
    have h1 := hu 0 le_rfl
    have h2 := hw 0 le_rfl t
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one] at h1 h2 ⊢
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  | succ n ih =>
    intro u w A B hu hw
    have h1 : oc_df (fun r => u r * w r) = fun r => oc_df u r * w (r - 1) + u r * oc_df w r := by
      funext r; simp only [oc_df]; ring
    rw [Function.iterate_succ_apply, h1, oc_df_add]
    have h2 := ih (oc_df u) (fun r => w (r - 1)) (A * ε) B (fun i hi => by
      have := hu (i + 1) (by omega)
      rw [Function.iterate_succ_apply] at this
      exact this.trans (le_of_eq (by ring))) (fun i hi r => by
      rw [oc_df_shift]; exact hw i (by omega) _)
    have h3 := ih u (oc_df w) A (B * ε) (fun i hi => hu i (by omega)) (fun i hi r => by
      have := hw (i + 1) (by omega) r
      rw [Function.iterate_succ_apply] at this
      exact this.trans (le_of_eq (by ring)))
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans (le_of_eq (by ring)))

/-! ### The spline -/

/-- The indicator of `[0, L)`, averaged `n` times over blocks of length `L`. -/
noncomputable def oc_chi (L : ℕ) : ℕ → ℤ → ℝ
  | 0 => fun t => if 0 ≤ t ∧ t < L then 1 else 0
  | n + 1 => fun t => (1 / (L : ℝ)) * ∑ i ∈ Finset.range L, oc_chi L n (t - i)

lemma oc_chi_succ (L n : ℕ) (t : ℤ) : oc_chi L (n + 1) t = (1 / (L : ℝ)) * ∑ i ∈ Finset.range L, oc_chi L n (t - i) := rfl

lemma oc_chi_df (L n : ℕ) : oc_df (oc_chi L (n + 1)) = fun t => (1 / (L : ℝ)) * (oc_chi L n (t - L) + (-1) * oc_chi L n t) := by
  funext t
  simp only [oc_df, oc_chi_succ]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h := Finset.sum_range_sub (fun i : ℕ => oc_chi L n (t - i)) L
  simp only [Nat.cast_zero, sub_zero] at h
  rw [neg_one_mul, ← sub_eq_add_neg, ← h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; congr 2; ring

lemma oc_weight (hL : L ≠ 0) (hm : 0 < m) (t : ℤ) {i : ℕ} (hi : i ≤ L) :
    Real.exp (-(m / L * |((t - i : ℤ) : ℝ)|)) ≤ Real.exp m * Real.exp (-(m / L * |(t : ℝ)|)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : |(t : ℝ)| ≤ |((t - i : ℤ) : ℝ)| + L := by
    have h2 := abs_add_le ((t - i : ℤ) : ℝ) (i : ℝ)
    have h3 : ((t - i : ℤ) : ℝ) + i = t := by push_cast; ring
    rw [h3, Nat.abs_cast] at h2
    have h4 : (i : ℝ) ≤ L := by exact_mod_cast hi
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ m / L)
  have h3 : m / L * (|((t - i : ℤ) : ℝ)| + L) = m / L * |((t - i : ℤ) : ℝ)| + m := by field_simp
  linarith

/-- The differences of the spline gain `1 / L`. -/
lemma oc_chi_bound (hL : L ≠ 0) (hm : 0 < m) (i : ℕ) : ∀ n, i ≤ n → ∀ t : ℤ,
    |oc_df^[i] (oc_chi L n) t| ≤ Real.exp m ^ (n + 1) * (2 / (L : ℝ)) ^ i * Real.exp (-(m / L * |(t : ℝ)|)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  induction i with
  | zero =>
    intro n _
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    induction n with
    | zero =>
      intro t
      simp only [oc_chi, zero_add, pow_one]
      split_ifs with h
      · rw [abs_one, ← Real.exp_add, Real.one_le_exp_iff]
        have h1 : |(t : ℝ)| ≤ L := by
          rw [abs_of_nonneg (by exact_mod_cast h.1)]; exact_mod_cast h.2.le
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ m / L)
        rw [div_mul_cancel₀ _ hL0.ne'] at h2
        linarith
      · rw [abs_zero]; positivity
    | succ n ih =>
      intro t
      rw [oc_chi_succ, abs_mul, abs_of_pos (by positivity)]
      have h1 : |∑ i ∈ Finset.range L, oc_chi L n (t - i)| ≤
          ∑ _i ∈ Finset.range L, Real.exp m ^ (n + 1 + 1) * Real.exp (-(m / L * |(t : ℝ)|)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (ih (Nat.zero_le _) (t - i)).trans ?_)
        rw [pow_succ _ (n + 1), mul_assoc]
        exact mul_le_mul_of_nonneg_left (oc_weight hL hm t (Finset.mem_range.1 hi).le) (by positivity)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
      field_simp
  | succ i ih =>
    intro n hn t
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, oc_chi_df, oc_df_smul, oc_df_add, oc_df_smul, oc_df_shift]
    simp only []
    rw [abs_mul, abs_of_pos (by positivity)]
    have h1 := ih n (by omega) t
    have h2 := ih n (by omega) (t - L)
    have h3 := oc_weight hL hm t le_rfl
    have h5 := oc_weight (i := 0) hL hm t (Nat.zero_le _)
    simp only [Nat.cast_zero, sub_zero] at h5
    set E := Real.exp m ^ (n + 1) * (2 / (L : ℝ)) ^ i with hE
    have hE0 : 0 ≤ E := by positivity
    have h4 : |oc_df^[i] (oc_chi L n) (t - L) + (-1) * oc_df^[i] (oc_chi L n) t| ≤
        2 * (E * (Real.exp m * Real.exp (-(m / L * |(t : ℝ)|)))) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_one, one_mul, two_mul]
      exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left h3 hE0)) (h1.trans (mul_le_mul_of_nonneg_left h5 hE0))
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    rw [hE]; ring

/-- The translates of the spline by `L` sum to one. -/
lemma oc_chi_sum (hL : L ≠ 0) (n : ℕ) : ∀ t : ℤ, HasSum (fun i : ℤ => oc_chi L n (t + i * L)) 1 := by
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL
  have hLp : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  induction n with
  | zero =>
    intro t
    have h1 : oc_chi L 0 (t + -(t / L) * L) = 1 := by
      have h2 : t + -(t / L) * L = t % L := by rw [Int.emod_def]; ring
      rw [h2, oc_chi]
      exact ite_eq_left ⟨Int.emod_nonneg _ hL', Int.emod_lt_of_pos _ hLp⟩
    rw [← h1]
    refine hasSum_single (-(t / L)) fun i hi => ?_
    simp only [oc_chi]
    refine ite_eq_right fun h => hi ?_
    have h3 := Int.ediv_eq_zero_of_lt h.1 h.2
    rw [Int.add_mul_ediv_right _ _ hL'] at h3
    omega
  | succ n ih =>
    intro t
    have h1 := (hasSum_sum (s := Finset.range L) fun i _ => ih (t - i)).mul_left (1 / (L : ℝ))
    have h2 : 1 / (L : ℝ) * ∑ _i ∈ Finset.range L, (1 : ℝ) = 1 := by
      have : (L : ℝ) ≠ 0 := by exact_mod_cast hL
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    rw [h2] at h1
    refine h1.congr_fun fun i => ?_
    rw [oc_chi_succ]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; ring

/-! ### The periodic sum -/

lemma oc_line_sum (hL : L ≠ 0) (hm : 0 < m) (t : ℤ) :
    Summable (fun i : ℤ => Real.exp (-(m / L * |((t + i * L : ℤ) : ℝ)|))) ∧
      ∑' i : ℤ, Real.exp (-(m / L * |((t + i * L : ℤ) : ℝ)|)) ≤ Real.exp m * (1 + 2 / m) := by
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL
  have hLp : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  obtain ⟨h1, h2⟩ := summable_exp_int hm
  have h3 : Summable fun i : ℤ => Real.exp m * Real.exp (-(m * |((t / L + i : ℤ) : ℝ)|)) :=
    ((Equiv.addLeft (t / (L : ℤ))).summable_iff.2 h1).mul_left _
  have h4 : ∀ i : ℤ, Real.exp (-(m / L * |((t + i * L : ℤ) : ℝ)|)) ≤ Real.exp m * Real.exp (-(m * |((t / L + i : ℤ) : ℝ)|)) := fun i => by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h5 : ((t / L + i : ℤ) : ℝ) * L = ((t + i * L : ℤ) : ℝ) + -((t % L : ℤ) : ℝ) := by
      have h6 : (t / L + i) * L = (t + i * L) + -(t % L) := by rw [Int.emod_def]; ring
      exact_mod_cast h6
    have h6 : |((t / L + i : ℤ) : ℝ)| * L ≤ |((t + i * L : ℤ) : ℝ)| + L := by
      have h7 : |((t / L + i : ℤ) : ℝ)| * L = |((t / L + i : ℤ) : ℝ) * L| := by rw [abs_mul, abs_of_pos hL0]
      rw [h7, h5]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_neg, abs_of_nonneg (by exact_mod_cast Int.emod_nonneg t hL')]
      exact_mod_cast (Int.emod_lt_of_pos t hLp).le
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ m / L)
    have h8 : m / L * (|((t / L + i : ℤ) : ℝ)| * L) = m * |((t / L + i : ℤ) : ℝ)| := by field_simp
    have h9 : m / L * (|((t + i * L : ℤ) : ℝ)| + L) = m / L * |((t + i * L : ℤ) : ℝ)| + m := by field_simp
    linarith
  have h5 := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) h4 h3
  refine ⟨h5, (h5.tsum_le_tsum h4 h3).trans ?_⟩
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact ((Equiv.addLeft (t / (L : ℤ))).tsum_eq fun n : ℤ => Real.exp (-(m * |(n : ℝ)|))).le.trans h2

/-- The sum of the kernel over the coarse steps in the direction 0. -/
noncomputable def oc_per (L : ℕ) (γ : BKer) (x : LatticeSite) : ℝ := ∑' n : ℤ, γ (x + n • oc_vec L 0)

lemma oc_per_bound (hL : L ≠ 0) (hm : 0 < m) (h : Pt (m / L) C γ) (x : LatticeSite) :
    |oc_per L γ x| ≤ C * (Real.exp m * (1 + 2 / m)) * Real.exp (-(m / L * |(x.2 : ℝ)|)) := by
  obtain ⟨h1, h2⟩ := oc_line_sum hL hm x.1
  have hC := h.nonneg
  refine (Real.norm_eq_abs _).symm.le.trans ((tsum_of_norm_bounded (h1.mul_left (C * Real.exp (-(m / L * |(x.2 : ℝ)|)))).hasSum fun n => ?_).trans ?_)
  · rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
    refine (h _).trans (le_of_eq ?_)
    rw [oc_line0, nrm]; congr 2; ring
  · rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))

lemma oc_per_dd (hL : L ≠ 0) (l : Fin 2) (γ : BKer) (x : LatticeSite) :
    oc_per L (dd l * γ) x = oc_per L γ (x - unitAxisStep l) - oc_per L γ x := by
  unfold oc_per
  rw [← (oc_line_summable hL γ 0 _).tsum_sub (oc_line_summable hL γ 0 _)]
  refine tsum_congr fun n => ?_
  rw [dd_mul_apply]; congr 2; abel

lemma oc_per_sub (hL : L ≠ 0) (f g : BKer) (x : LatticeSite) : oc_per L (f - g) x = oc_per L f x - oc_per L g x := by
  unfold oc_per
  rw [← (oc_line_summable hL f 0 _).tsum_sub (oc_line_summable hL g 0 _)]
  exact tsum_congr fun n => sub_apply _ _ _

lemma oc_per_line (L : ℕ) (γ : BKer) (x : LatticeSite) (n : ℤ) : oc_per L γ (x + n • oc_vec L 0) = oc_per L γ x := by
  unfold oc_per
  rw [← (Equiv.addLeft n).tsum_eq fun i : ℤ => γ (x + i • oc_vec L 0)]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_addLeft, add_smul, add_assoc]

/-! ### The localized periodic sum -/

lemma oc_dd0_pow (i : ℕ) : ∀ (f : BKer) (x : LatticeSite), (dd 0 ^ i * f) x = oc_df^[i] (fun t => f (t, x.2)) x.1 := by
  induction i with
  | zero => intro f x; simp
  | succ i ih =>
    intro f x
    rw [pow_succ, mul_assoc, ih, Function.iterate_succ_apply]
    refine congrArg (fun F => oc_df^[i] F x.1) (funext fun t => ?_)
    rw [dd_mul_apply, oc_df]; simp [unitAxisStep]

lemma oc_per_pow (hL : L ≠ 0) (i : ℕ) (y : ℤ) : ∀ (f : BKer) (t : ℤ),
    oc_df^[i] (fun t => oc_per L f (t, y)) t = oc_per L (dd 0 ^ i * f) (t, y) := by
  induction i with
  | zero => intro f t; simp
  | succ i ih =>
    intro f t
    rw [pow_succ, mul_assoc, ← ih, Function.iterate_succ_apply]
    refine congrArg (fun F => oc_df^[i] F t) (funext fun r => ?_)
    rw [oc_per_dd hL, oc_df]; simp [unitAxisStep]

lemma oc_dd1_pow (hL : L ≠ 0) {χ : ℤ → ℝ} (hψ : ∀ x, ψ x = χ x.1 * oc_per L γ x) (k : ℕ) :
    ∀ x, (dd 1 ^ k * ψ) x = χ x.1 * oc_per L (dd 1 ^ k * γ) x := by
  induction k with
  | zero => simpa using hψ
  | succ k ih =>
    intro x
    rw [pow_succ', mul_assoc, mul_assoc, dd_mul_apply, ih, ih, oc_per_dd hL]
    simp [unitAxisStep]; ring

/-- The constant of the localization. -/
noncomputable def oc_const (m : ℝ) : ℝ := 64 * (Real.exp m ^ 4 * (Real.exp m * (1 + 2 / m)))

lemma oc_loc_sm (hL : L ≠ 0) (hm : 0 < m) (hj : j ≤ 3) (h : Sm L j s m C γ) (hψ : ∀ x, ψ x = oc_chi L 3 x.1 * oc_per L γ x) :
    Sm L j s m (oc_const m * C) ψ := fun i k hik x => by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hC := h.nonneg hL
  rw [mul_assoc, oc_dd0_pow]
  have h1 : (fun t => (dd 1 ^ k * ψ) (t, x.2)) = fun t => oc_chi L 3 t * oc_per L (dd 1 ^ k * γ) (t, x.2) :=
    funext fun t => oc_dd1_pow hL hψ k (t, x.2)
  rw [h1]
  have h2 := oc_leib (ε := 2 / (L : ℝ)) x.1 i (oc_chi L 3) (fun t => oc_per L (dd 1 ^ k * γ) (t, x.2))
    (Real.exp m ^ 4 * Real.exp (-(m / L * |(x.1 : ℝ)|)))
    (C * (1 / (L : ℝ)) ^ (s + k) * (Real.exp m * (1 + 2 / m)) * Real.exp (-(m / L * |(x.2 : ℝ)|)))
    (fun r hr => (oc_chi_bound hL hm r 3 (by omega) x.1).trans (le_of_eq (by ring)))
    (fun r hr t => by
      rw [oc_per_pow hL]
      have h3 := oc_per_bound hL hm (h r k (by omega)) (t, x.2)
      rw [mul_assoc] at h3
      refine h3.trans ?_
      have h4 : (1 / (L : ℝ)) ^ r ≤ (2 / (L : ℝ)) ^ r :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) hL0.le) r
      calc _ = C * (1 / (L : ℝ)) ^ (s + k) * (Real.exp m * (1 + 2 / m)) * Real.exp (-(m / L * |(x.2 : ℝ)|)) * (1 / (L : ℝ)) ^ r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity))
  refine h2.trans ?_
  have h5 : (2 * (2 / (L : ℝ))) ^ i ≤ 64 * (1 / (L : ℝ)) ^ i := by
    rw [show 2 * (2 / (L : ℝ)) = 4 * (1 / L) by ring, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (4 : ℝ) ^ i ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 64 := by norm_num
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  have h6 : Real.exp (-(m / L * nrm x)) = Real.exp (-(m / L * |(x.1 : ℝ)|)) * Real.exp (-(m / L * |(x.2 : ℝ)|)) := by
    rw [← Real.exp_add, nrm]; congr 1; ring
  rw [h6, oc_const]; ring

lemma oc_loc_exists (hL : L ≠ 0) (hm : 0 < m) (h : Pt (m / L) C γ) : ∃ ψ : BKer, ∀ x, ψ x = oc_chi L 3 x.1 * oc_per L γ x := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  refine ⟨⟨fun x => oc_chi L 3 x.1 * oc_per L γ x, ?_⟩, fun _ => rfl⟩
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_)
    ((summable_exp (by positivity : 0 < m / L)).1.mul_left (Real.exp m ^ 4 * (C * (Real.exp m * (1 + 2 / m)))))
  have h1 := oc_chi_bound hL hm 0 3 (Nat.zero_le _) x.1
  simp only [Function.iterate_zero, id_eq, pow_zero, mul_one] at h1
  rw [abs_mul]
  refine (mul_le_mul h1 (oc_per_bound hL hm h x) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have h6 : Real.exp (-(m / L * nrm x)) = Real.exp (-(m / L * |(x.1 : ℝ)|)) * Real.exp (-(m / L * |(x.2 : ℝ)|)) := by
    rw [← Real.exp_add, nrm]; congr 1; ring
  rw [h6]; ring

/-- The localized sum has the same sums in the direction 0 as the kernel. -/
lemma oc_loc_dir0 (hL : L ≠ 0) (hψ : ∀ x, ψ x = oc_chi L 3 x.1 * oc_per L γ x) (x : LatticeSite) :
    ∑' n : ℤ, (γ - ψ) (x + n • oc_vec L 0) = 0 := by
  simp only [sub_apply]
  rw [(oc_line_summable hL γ 0 x).tsum_sub (oc_line_summable hL ψ 0 x)]
  have h1 : ∀ n : ℤ, ψ (x + n • oc_vec L 0) = oc_chi L 3 (x.1 + n * L) * oc_per L γ x := fun n => by
    rw [hψ, oc_per_line, oc_line0]
  simp only [h1]
  rw [tsum_mul_right, (oc_chi_sum hL 3 x.1).tsum_eq, one_mul, oc_per, sub_self]

/-- The sums in the direction 1 of the localized sum are sums over the coarse lattice. -/
lemma oc_loc_dir1 (hL : L ≠ 0) (hψ : ∀ x, ψ x = oc_chi L 3 x.1 * oc_per L γ x) (h : ∀ x, ∑' y, γ (pos L y - x) = 0) (x : LatticeSite) :
    ∑' n : ℤ, ψ (x + n • oc_vec L 1) = 0 := by
  have h1 : ∀ n : ℤ, ψ (x + n • oc_vec L 1) = oc_chi L 3 x.1 * ∑' i : ℤ, γ (pos L (i, n) - -x) := fun n => by
    rw [hψ, oc_per]
    congr 1
    · rw [oc_line1]
    · refine tsum_congr fun i => ?_
      rw [oc_line0, oc_line1]; congr 1
      ext <;> simp [pos] <;> ring
  simp only [h1]
  have h2 : Summable fun y : ℤ × ℤ => γ (pos L y - -x) :=
    γ.summable.comp_injective (i := fun y => pos L y - -x) fun a b hab => @pos_injective L ⟨hL⟩ a b (sub_left_injective hab)
  have h3 : ∑' n : ℤ, ∑' i : ℤ, γ (pos L (i, n) - -x) = 0 := by
    rw [← h (-x), h2.tsum_prod]
    exact Summable.tsum_comm (f := fun i n : ℤ => γ (pos L (i, n) - -x)) h2
  rw [tsum_mul_left, h3, mul_zero]

/-- Second division of `[SharpO4, Lemma A.2]`, with at most three differences. -/
theorem oc_coarse_division {γ : ℕ → ℕ → BKer} (hj : j ≤ 3) (h0 : US j s γ)
    (h : ∀ᶠ L in atTop, ∀ h x, ∑' y, γ L h (pos L y - x) = 0) :
    ∃ H0 H1, US j s H0 ∧ US j s H1 ∧ ∀ᶠ L in atTop, ∀ h, γ L h = H0 L h * up L (dd 0) + H1 L h * up L (dd 1) := by
  have hU := h0
  obtain ⟨m, hm, C, h0⟩ := h0
  have key : ∀ L n : ℕ, ∃ ψ : BKer, L ≠ 0 ∧ HSm L j s m C (γ L) → ∀ x, ψ x = oc_chi L 3 x.1 * oc_per L (γ L n) x := fun L n => by
    by_cases hP : L ≠ 0 ∧ HSm L j s m C (γ L)
    · exact (oc_loc_exists hP.1 hm (hP.2.1 n).pt).imp fun _ h1 _ => h1
    · exact ⟨0, fun h1 => absurd h1 hP⟩
  choose ψ hψ using key
  have hψU : US j s ψ := by
    refine ⟨m, hm, oc_const m * C, ?_⟩
    filter_upwards [h0, eventually_ne_zero] with L h1 hL
    refine ⟨fun n => oc_loc_sm hL hm hj (h1.1 n) (hψ L n ⟨hL, h1⟩), fun n n' hn => ?_⟩
    rw [mul_assoc]
    refine oc_loc_sm hL hm hj (h1.2 n n' hn) fun x => ?_
    rw [sub_apply, hψ L n ⟨hL, h1⟩, hψ L n' ⟨hL, h1⟩, oc_per_sub hL, mul_sub]
  obtain ⟨H0, hH0, e0⟩ := oc_div_dir (hU.sub hψU) 0 (by
    filter_upwards [h0, eventually_ne_zero] with L h1 hL n x using oc_loc_dir0 hL (hψ L n ⟨hL, h1⟩) x)
  obtain ⟨H1, hH1, e1⟩ := oc_div_dir hψU 1 (by
    filter_upwards [h0, eventually_ne_zero, h] with L h1 hL h2 n x using oc_loc_dir1 hL (hψ L n ⟨hL, h1⟩) (h2 n) x)
  refine ⟨H0, H1, hH0, hH1, ?_⟩
  filter_upwards [e0, e1] with L h1 h2 n
  rw [← h1, ← h2, sub_add_cancel]

end BKer

end PCMMassGap
