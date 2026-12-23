-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsRing

/-!
# Block operators, part 2: the two classes of kernels

* `Bd a C f`: the exponential moment of `f` at the rate `a` is at most `C`. This is the class of the operators fine to fine and coarse to
  coarse. It is a Banach algebra norm.
* `Pt r C f`: the pointwise bound `|f x| ≤ C exp (-r |x|₁)`. With `r = m / L` this is the class of the operators from the coarse to the fine
  lattice. `Sm L j s m C` asks in addition that `i` differences gain `L ^ (-i)`, for `i ≤ j`, starting from the size `L ^ (-s)`.

A family is a function of the block size `L` and of the depth `h`. `UB` and `US` say that a family lies in the class with constants that
depend neither on `L` nor on `h`, for all large `L`, and that the difference of the depths `h ≤ h'` carries the factor `L ^ (-h)`. So every
closure rule below gives the bound, the uniformity and the history estimate at the same time.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter

namespace BKer

/-- The norm `|x₁| + |x₂|`. -/
noncomputable def nrm (x : LatticeSite) : ℝ := |(x.1 : ℝ)| + |(x.2 : ℝ)|

lemma nrm_nonneg (x : LatticeSite) : 0 ≤ nrm x := by unfold nrm; positivity
lemma nrm_neg (x : LatticeSite) : nrm (-x) = nrm x := by simp [nrm]
lemma nrm_zero : nrm 0 = 0 := by simp [nrm]
lemma nrm_add_le (x y : LatticeSite) : nrm (x + y) ≤ nrm x + nrm y := by
  simp only [nrm, Prod.fst_add, Prod.snd_add, Int.cast_add]
  linarith [abs_add_le (x.1 : ℝ) y.1, abs_add_le (x.2 : ℝ) y.2]
lemma nrm_le_sub_add (x y : LatticeSite) : nrm x ≤ nrm (x - y) + nrm y := by
  simpa using nrm_add_le (x - y) y
lemma nrm_pos (L : ℕ) (y : LatticeSite) : nrm (pos L y) = L * nrm y := by
  simp only [nrm, pos, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]; ring
lemma nrm_unit (k : Fin 2) : nrm (unitAxisStep k) = 1 := by
  fin_cases k <;> simp [nrm, unitAxisStep]
lemma nrm_int (x : LatticeSite) : ((|x.1| + |x.2| : ℤ) : ℝ) = nrm x := by simp [nrm]

/-! ### Geometric sums -/

lemma summable_exp_int {r : ℝ} (hr : 0 < r) :
    Summable (fun n : ℤ => Real.exp (-(r * |(n : ℝ)|))) ∧ ∑' n : ℤ, Real.exp (-(r * |(n : ℝ)|)) ≤ 1 + 2 / r := by
  have hq : Real.exp (-r) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hq0 := (Real.exp_pos (-r)).le
  have hg := hasSum_geometric_of_lt_one hq0 hq
  let F : ℤ → ℝ := fun n => Real.exp (-(r * |(n : ℝ)|))
  have e1 : (fun n : ℕ => F n) = fun n => Real.exp (-r) ^ n := by
    funext n
    simp only [F, Int.cast_natCast, Nat.abs_cast]
    rw [← Real.exp_nat_mul]; congr 1; ring
  have e2 : (fun n : ℕ => F (-((n : ℤ) + 1))) = fun n => Real.exp (-r) * Real.exp (-r) ^ n := by
    funext n
    have h : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = n + 1 := by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    simp only [F, h]
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h1 : HasSum (fun n : ℕ => F n) (1 - Real.exp (-r))⁻¹ := by rw [e1]; exact hg
  have h2 : HasSum (fun n : ℕ => F (-((n : ℤ) + 1))) (Real.exp (-r) * (1 - Real.exp (-r))⁻¹) := by
    rw [e2]; exact hg.mul_left _
  have h3 : HasSum F _ := HasSum.of_nat_of_neg_add_one h1 h2
  change Summable F ∧ ∑' n, F n ≤ _
  refine ⟨h3.summable, ?_⟩
  rw [h3.tsum_eq]
  have h4 : r * Real.exp (-r) ≤ 1 - Real.exp (-r) := by
    have h5 := Real.add_one_le_exp r
    have h6 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-r)]
  have h5 : Real.exp (-r) * (1 - Real.exp (-r))⁻¹ ≤ 1 / r := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hr]; linarith
  have h6 : (1 - Real.exp (-r))⁻¹ = 1 + Real.exp (-r) * (1 - Real.exp (-r))⁻¹ := by
    have : 1 - Real.exp (-r) ≠ 0 := by linarith
    field_simp; ring
  have h7 : (2 : ℝ) / r = 1 / r + 1 / r := by ring
  linarith

/-- The constant of the exponential sum over the lattice. -/
noncomputable def expSum (r : ℝ) : ℝ := (1 + 2 / r) ^ 2

lemma expSum_nonneg (r : ℝ) : 0 ≤ expSum r := by unfold expSum; positivity

lemma summable_exp {r : ℝ} (hr : 0 < r) :
    Summable (fun x : LatticeSite => Real.exp (-(r * nrm x))) ∧ ∑' x : LatticeSite, Real.exp (-(r * nrm x)) ≤ expSum r := by
  obtain ⟨h1, h2⟩ := summable_exp_int hr
  have h3 : (fun x : LatticeSite => Real.exp (-(r * nrm x))) =
      fun x : ℤ × ℤ => Real.exp (-(r * |(x.1 : ℝ)|)) * Real.exp (-(r * |(x.2 : ℝ)|)) := by
    ext x; rw [← Real.exp_add]; congr 1; simp only [nrm]; ring
  have h4 := h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  rw [h3]
  refine ⟨h4, ?_⟩
  rw [← h1.tsum_mul_tsum h1 h4, expSum, sq]
  exact mul_le_mul h2 h2 (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)

lemma sum_exp_le {r : ℝ} (hr : 0 < r) (S : Finset LatticeSite) : ∑ x ∈ S, Real.exp (-(r * nrm x)) ≤ expSum r :=
  ((summable_exp hr).1.sum_le_tsum S fun _ _ => (Real.exp_pos _).le).trans (summable_exp hr).2

/-! ### Exponential moments -/

/-- The exponential moment of the kernel at the rate `a` is at most `C`. -/
def Bd (a C : ℝ) (f : BKer) : Prop := ∀ S : Finset LatticeSite, ∑ x ∈ S, |f x| * Real.exp (a * nrm x) ≤ C

/-- Pointwise exponential decay at the rate `r`. -/
def Pt (r C : ℝ) (f : BKer) : Prop := ∀ x, |f x| ≤ C * Real.exp (-(r * nrm x))

/-- Decay on the scale `L`, where every one of at most `j` differences gains `1 / L`, starting from `L ^ (-s)`. -/
def Sm (L j s : ℕ) (m C : ℝ) (f : BKer) : Prop :=
  ∀ i k : ℕ, i + k ≤ j → Pt (m / L) (C * (1 / (L : ℝ)) ^ (s + i + k)) (dd 0 ^ i * dd 1 ^ k * f)

variable {a a' C C' A r m : ℝ} {f g : BKer}

lemma Bd.nonneg (h : Bd a C f) : 0 ≤ C := by simpa using h ∅

lemma Bd.summable (h : Bd a C f) : Summable fun x => |f x| * Real.exp (a * nrm x) :=
  summable_of_sum_le (fun x => by positivity) h

lemma Bd.tsum_le (h : Bd a C f) : ∑' x, |f x| * Real.exp (a * nrm x) ≤ C :=
  Real.tsum_le_of_sum_le (fun x => by positivity) h

lemma Bd.mono (h : Bd a C f) (ha : a' ≤ a) (hC : C ≤ C') : Bd a' C' f := fun S =>
  (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha (nrm_nonneg x))) (abs_nonneg _)).trans ((h S).trans hC)

lemma Bd.add (h : Bd a C f) (h' : Bd a C' g) : Bd a (C + C') (f + g) := fun S => by
  refine le_trans ?_ (add_le_add (h S) (h' S))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← add_mul, add_apply]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le

lemma Bd.neg (h : Bd a C f) : Bd a C (-f) := fun S => by simpa using h S

lemma Bd.sub (h : Bd a C f) (h' : Bd a C' g) : Bd a (C + C') (f - g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Bd.star (h : Bd a C f) : Bd a C (star f) := fun S => by
  have h1 := h (S.map (Equiv.neg LatticeSite).toEmbedding)
  rw [Finset.sum_map] at h1
  simpa [nrm_neg] using h1

lemma Bd.zero (a : ℝ) : Bd a 0 0 := fun S => by simp

lemma Bd.cst (a r : ℝ) : Bd a |r| (cst r) := fun S => by
  calc ∑ x ∈ S, |BKer.cst r x| * Real.exp (a * nrm x) ≤ ∑ x ∈ S, if x = 0 then |r| else 0 :=
        Finset.sum_le_sum fun x _ => by rw [cst_apply]; split_ifs with h <;> simp [h, nrm_zero]
    _ ≤ |r| := by rw [Finset.sum_ite_eq']; split_ifs <;> simp

lemma Bd.sh (a : ℝ) (v : LatticeSite) : Bd a (Real.exp (a * nrm v)) (sh v) := fun S => by
  calc ∑ x ∈ S, |BKer.sh v x| * Real.exp (a * nrm x) ≤ ∑ x ∈ S, if x = v then Real.exp (a * nrm v) else 0 :=
        Finset.sum_le_sum fun x _ => by rw [sh_apply]; split_ifs with h <;> simp [h]
    _ ≤ _ := by rw [Finset.sum_ite_eq']; split_ifs <;> simp [Real.exp_nonneg]

lemma Bd.mul (h : Bd a C f) (h' : Bd a C' g) (ha : 0 ≤ a) : Bd a (C * C') (f * g) := fun S => by
  have hC' := h'.nonneg
  have hs : ∀ x ∈ S, Summable fun z => |f z| * Real.exp (a * nrm z) * (|g (x - z)| * Real.exp (a * nrm (x - z))) :=
    fun x _ => by
      refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (h.summable.mul_right C')
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using h' {x - z}
  have h1 : ∀ x ∈ S, |(f * g) x| * Real.exp (a * nrm x) ≤
      ∑' z, |f z| * Real.exp (a * nrm z) * (|g (x - z)| * Real.exp (a * nrm (x - z))) := fun x hx => by
    rw [mul_apply, ← abs_of_pos (Real.exp_pos (a * nrm x)), ← abs_mul, ← tsum_mul_right]
    refine (Real.norm_eq_abs _).symm.le.trans (tsum_of_norm_bounded (hs x hx).hasSum fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : Real.exp (a * nrm x) ≤ Real.exp (a * nrm z) * Real.exp (a * nrm (x - z)) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ha
      linarith [nrm_le_sub_add x z]
    calc |f z| * |g (x - z)| * Real.exp (a * nrm x) ≤
        |f z| * |g (x - z)| * (Real.exp (a * nrm z) * Real.exp (a * nrm (x - z))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ x ∈ S, ∑' z, |f z| * Real.exp (a * nrm z) * (|g (x - z)| * Real.exp (a * nrm (x - z))) := Finset.sum_le_sum h1
    _ = ∑' z, ∑ x ∈ S, |f z| * Real.exp (a * nrm z) * (|g (x - z)| * Real.exp (a * nrm (x - z))) :=
        (Summable.tsum_finsetSum hs).symm
    _ ≤ ∑' z, |f z| * Real.exp (a * nrm z) * C' := by
        refine Summable.tsum_le_tsum (fun z => ?_) (summable_sum hs) (h.summable.mul_right C')
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h3 := h' (S.map (Equiv.subRight z).toEmbedding)
        rw [Finset.sum_map] at h3
        simpa using h3
    _ ≤ _ := by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right h.tsum_le hC'

/-! ### Pointwise decay -/

lemma Pt.nonneg (h : Pt r C f) : 0 ≤ C := by
  have h1 := h 0
  simp only [nrm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
  exact (abs_nonneg _).trans h1

lemma Pt.mono (h : Pt r C f) {r' : ℝ} (hr : r' ≤ r) (hC : C ≤ C') : Pt r' C' f := fun x => by
  refine (h x).trans (mul_le_mul hC ?_ (Real.exp_pos _).le (h.nonneg.trans hC))
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hr (nrm_nonneg x)))

lemma Pt.add (h : Pt r C f) (h' : Pt r C' g) : Pt r (C + C') (f + g) := fun x => by
  rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (h x) (h' x))

lemma Pt.neg (h : Pt r C f) : Pt r C (-f) := fun x => by simpa using h x

lemma Pt.star (h : Pt r C f) : Pt r C (star f) := fun x => by simpa [nrm_neg] using h (-x)

lemma Pt.zero (r : ℝ) : Pt r 0 0 := fun x => by simp

lemma Pt.toBd (h : Pt r C f) {b : ℝ} (hb : b < r) : Bd b (C * expSum (r - b)) f := fun S => by
  have hC := h.nonneg
  calc _ ≤ ∑ x ∈ S, C * Real.exp (-((r - b) * nrm x)) := Finset.sum_le_sum fun x _ => by
        refine (mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le).trans_eq ?_
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_exp_le (by linarith) S) hC

lemma Bd.toPt (h : Bd a C f) : Pt a C f := fun x => by
  have h1 := h {x}
  rw [Finset.sum_singleton] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact h1

/-- The weighted sum behind all module rules: `φ` is the position of the summation site. -/
lemma tsum_weight_le {F : BKer} (hF : Bd a A F) (hg : Pt r C g) (hr : 0 ≤ r) (φ : LatticeSite → LatticeSite)
    (hφ : ∀ y, r * nrm (φ y) ≤ a * nrm y) (x : LatticeSite) :
    |∑' y, F y * g (x - φ y)| ≤ A * C * Real.exp (-(r * nrm x)) := by
  have hC := hg.nonneg
  have h1 : ∀ y, ‖F y * g (x - φ y)‖ ≤ |F y| * Real.exp (a * nrm y) * (C * Real.exp (-(r * nrm x))) := fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : Real.exp (-(r * nrm (x - φ y))) ≤ Real.exp (a * nrm y) * Real.exp (-(r * nrm x)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (nrm_le_sub_add x (φ y)) hr
      linarith [hφ y]
    calc |F y| * |g (x - φ y)| ≤ |F y| * (C * (Real.exp (a * nrm y) * Real.exp (-(r * nrm x)))) :=
          mul_le_mul_of_nonneg_left ((hg _).trans (mul_le_mul_of_nonneg_left h2 hC)) (abs_nonneg _)
      _ = _ := by ring
  refine (tsum_of_norm_bounded (hF.summable.mul_right _).hasSum h1).trans ?_
  rw [tsum_mul_right, mul_assoc]
  exact mul_le_mul_of_nonneg_right hF.tsum_le (by positivity)

lemma Pt.mul_left {F : BKer} (hg : Pt r C g) (hF : Bd a A F) (hr : 0 ≤ r) (ha : r ≤ a) : Pt r (A * C) (F * g) := fun x => by
  rw [mul_apply]
  exact tsum_weight_le hF hg hr id (fun y => mul_le_mul_of_nonneg_right ha (nrm_nonneg y)) x

lemma Pt.up_mul {L : ℕ} (hL : L ≠ 0) {F : BKer} (hg : Pt (m / L) C g) (hF : Bd a A F) (hm : 0 ≤ m) (ha : m ≤ a) :
    Pt (m / L) (A * C) (up L F * g) := fun x => by
  rw [up_mul_apply hL]
  refine tsum_weight_le hF hg (by positivity) (pos L) (fun y => ?_) x
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  rw [nrm_pos, ← mul_assoc, div_mul_cancel₀ _ h0]
  exact mul_le_mul_of_nonneg_right ha (nrm_nonneg y)

/-- The product coarse to fine to coarse: the sum over the fine lattice costs `L ^ 2`. -/
lemma Pt.dn_star_mul {L : ℕ} (hL : L ≠ 0) (hf : Pt (m / L) C f) (hg : Pt (m / L) C' g) (hm : 0 < m) :
    Pt (m / 2) (C * C' * expSum (m / 2) * (L : ℝ) ^ 2) (dn L (Star.star f * g)) := fun y => by
  have hC := hf.nonneg
  have hC' := hg.nonneg
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
  have hL0 : (0 : ℝ) < L := by linarith
  set q : ℝ := m / 2 / L with hq
  have hq0 : 0 < q := by positivity
  have h1 : ∀ z, ‖f z * g (pos L y + z)‖ ≤ C * C' * Real.exp (-(m / 2 * nrm y)) * Real.exp (-(q * nrm z)) := fun z => by
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (hf z) (hg _) (abs_nonneg _) (by positivity)).trans ?_
    have h2 : Real.exp (-(m / L * nrm z)) * Real.exp (-(m / L * nrm (pos L y + z))) ≤
        Real.exp (-(m / 2 * nrm y)) * Real.exp (-(q * nrm z)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h3 : L * nrm y ≤ nrm (pos L y + z) + nrm z := by
        have := nrm_le_sub_add (pos L y) (-z)
        rwa [nrm_neg, sub_neg_eq_add, nrm_pos] at this
      have h4 : m / 2 * nrm y ≤ q * (nrm (pos L y + z) + nrm z) := by
        calc m / 2 * nrm y = q * (L * nrm y) := by rw [hq]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 hq0.le
      have h5 : m / L = 2 * q := by rw [hq]; field_simp
      rw [h5]
      nlinarith [nrm_nonneg z, nrm_nonneg (pos L y + z)]
    calc _ = C * C' * (Real.exp (-(m / L * nrm z)) * Real.exp (-(m / L * nrm (pos L y + z)))) := by ring
      _ ≤ _ := by rw [mul_assoc (C * C')]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨h2, h3⟩ := summable_exp hq0
  rw [dn_apply hL, star_mul_apply]
  refine (tsum_of_norm_bounded (h2.mul_left _).hasSum h1).trans ?_
  rw [tsum_mul_left]
  have h4 : expSum q ≤ expSum (m / 2) * (L : ℝ) ^ 2 := by
    unfold expSum
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have : 2 / q = 2 / (m / 2) * L := by rw [hq]; field_simp
    rw [this, add_mul]; linarith
  calc _ ≤ C * C' * Real.exp (-(m / 2 * nrm y)) * (expSum (m / 2) * (L : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    _ = _ := by ring

end BKer

end PCMMassGap
