-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsNorm

/-!
# Block operators, part 3: uniform families

`UB F` and `US j s G` for families `F, G : ℕ → ℕ → BKer` of the block size and the depth: the bounds of part 2 with constants that do not
depend on the block size and on the depth, and with the factor `L ^ (-h)` for the difference of two depths. The rules below are all that the
construction of `[SharpO4, Lemma 4.2]` uses about norms.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter

namespace BKer

/-- Moment bound of a sequence, with the factor `ρ ^ h` for the difference of the depths `h ≤ h'`. -/
def HBd (ρ a C : ℝ) (F : ℕ → BKer) : Prop :=
  (∀ h, Bd a C (F h)) ∧ ∀ h h', h ≤ h' → Bd a (C * ρ ^ h) (F h' - F h)

/-- The same for the pointwise class. -/
def HSm (L j s : ℕ) (m C : ℝ) (G : ℕ → BKer) : Prop :=
  (∀ h, Sm L j s m C (G h)) ∧ ∀ h h', h ≤ h' → Sm L j s m (C * (1 / (L : ℝ)) ^ h) (G h' - G h)

/-- Uniform families of operators fine to fine or coarse to coarse. -/
def UB (F : ℕ → ℕ → BKer) : Prop := ∃ a > 0, ∃ C, ∀ᶠ L : ℕ in atTop, HBd (1 / (L : ℝ)) a C (F L)

/-- Uniform families of operators coarse to fine, of size `L ^ (-s)`, with `j` differences. -/
def US (j s : ℕ) (G : ℕ → ℕ → BKer) : Prop := ∃ m > 0, ∃ C, ∀ᶠ L : ℕ in atTop, HSm L j s m C (G L)

variable {ρ a a' C C' m m' : ℝ} {F G : ℕ → BKer}

lemma HBd.mono (h : HBd ρ a C F) (ha : a' ≤ a) (hC : C ≤ C') (hρ : 0 ≤ ρ) : HBd ρ a' C' F :=
  ⟨fun n => (h.1 n).mono ha hC, fun n n' hn => (h.2 n n' hn).mono ha (mul_le_mul_of_nonneg_right hC (by positivity))⟩

lemma HBd.add (h : HBd ρ a C F) (h' : HBd ρ a C' G) : HBd ρ a (C + C') (fun n => F n + G n) :=
  ⟨fun n => (h.1 n).add (h'.1 n), fun n n' hn => by
    have := (h.2 n n' hn).add (h'.2 n n' hn)
    rw [← add_mul] at this
    rwa [show F n' + G n' - (F n + G n) = F n' - F n + (G n' - G n) by ring]⟩

lemma HBd.neg (h : HBd ρ a C F) : HBd ρ a C (fun n => -F n) :=
  ⟨fun n => (h.1 n).neg, fun n n' hn => by
    rw [show -F n' - -F n = -(F n' - F n) by ring]; exact (h.2 n n' hn).neg⟩

lemma HBd.star (h : HBd ρ a C F) : HBd ρ a C (fun n => star (F n)) :=
  ⟨fun n => (h.1 n).star, fun n n' hn => by rw [← star_sub]; exact (h.2 n n' hn).star⟩

lemma HBd.mul (h : HBd ρ a C F) (h' : HBd ρ a C' G) (ha : 0 ≤ a) : HBd ρ a (2 * (C * C')) (fun n => F n * G n) := by
  have hC := (h.1 0).nonneg
  have hC' := (h'.1 0).nonneg
  refine ⟨fun n => ((h.1 n).mul (h'.1 n) ha).mono le_rfl (by nlinarith [mul_nonneg hC hC']), fun n n' hn => ?_⟩
  have h1 := ((h.2 n n' hn).mul (h'.1 n') ha).add ((h.1 n).mul (h'.2 n n' hn) ha)
  rw [show F n' * G n' - F n * G n = (F n' - F n) * G n' + F n * (G n' - G n) by ring]
  exact h1.mono le_rfl (le_of_eq (by ring))

lemma HBd.succ (h : HBd ρ a C F) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : HBd ρ a C (fun n => F (n + 1)) :=
  ⟨fun _ => h.1 _, fun n n' hn => (h.2 _ _ (Nat.succ_le_succ hn)).mono le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ hρ1 (Nat.le_succ n)) (h.1 0).nonneg)⟩

lemma HBd.const {f : BKer} (h : Bd a C f) (hρ : 0 ≤ ρ) : HBd ρ a C (fun _ => f) :=
  ⟨fun _ => h, fun _ _ _ => by
    rw [sub_self]; exact (Bd.zero a).mono le_rfl (mul_nonneg h.nonneg (by positivity))⟩

lemma HBd.zeroCase (h : HBd ρ a C F) {f : BKer} (hf : Bd a C' f) (hρ : 0 ≤ ρ) :
    HBd ρ a (C + C') (fun n => if n = 0 then f else F n) := by
  have hC := (h.1 0).nonneg
  have hC' := hf.nonneg
  have h1 : ∀ n, Bd a (C + C') (if n = 0 then f else F n) := fun n => by
    split_ifs
    · exact hf.mono le_rfl (by linarith)
    · exact (h.1 n).mono le_rfl (by linarith)
  refine ⟨h1, fun n n' hn => ?_⟩
  by_cases h0 : n = 0
  · subst h0
    by_cases h0' : n' = 0
    · subst h0'; simp only [sub_self]
      exact (Bd.zero a).mono le_rfl (by positivity)
    · simp only [h0', if_true, if_false, pow_zero, mul_one]
      exact (h.1 n').sub hf
  · have h0' : n' ≠ 0 := fun h2 => h0 (by omega)
    simp only [h0, h0', if_false]
    exact (h.2 n n' hn).mono le_rfl (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma inv_nat_mem (L : ℕ) : 0 ≤ 1 / (L : ℝ) ∧ 1 / (L : ℝ) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos L with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h

/-! ### Rules for `UB` -/

namespace UB

variable {F G : ℕ → ℕ → BKer}

lemma congr (h : UB F) (hFG : ∀ᶠ L in atTop, ∀ h, F L h = G L h) : UB G := by
  obtain ⟨a, ha, C, h⟩ := h
  refine ⟨a, ha, C, ?_⟩
  filter_upwards [h, hFG] with L h1 h2
  rwa [show G L = F L from funext fun n => (h2 n).symm]

lemma add (h : UB F) (h' : UB G) : UB fun L h => F L h + G L h := by
  obtain ⟨a, ha, C, h⟩ := h
  obtain ⟨a', ha', C', h'⟩ := h'
  refine ⟨min a a', lt_min ha ha', C + C', ?_⟩
  filter_upwards [h, h'] with L h1 h2
  exact (h1.mono (min_le_left _ _) le_rfl (inv_nat_mem L).1).add (h2.mono (min_le_right _ _) le_rfl (inv_nat_mem L).1)

lemma neg (h : UB F) : UB fun L h => -F L h := by
  obtain ⟨a, ha, C, h⟩ := h
  exact ⟨a, ha, C, h.mono fun L h1 => h1.neg⟩

lemma sub (h : UB F) (h' : UB G) : UB fun L h => F L h - G L h := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma star (h : UB F) : UB fun L h => star (F L h) := by
  obtain ⟨a, ha, C, h⟩ := h
  exact ⟨a, ha, C, h.mono fun L h1 => h1.star⟩

lemma mul (h : UB F) (h' : UB G) : UB fun L h => F L h * G L h := by
  obtain ⟨a, ha, C, h⟩ := h
  obtain ⟨a', ha', C', h'⟩ := h'
  refine ⟨min a a', lt_min ha ha', 2 * (C * C'), ?_⟩
  filter_upwards [h, h'] with L h1 h2
  exact (h1.mono (min_le_left _ _) le_rfl (inv_nat_mem L).1).mul (h2.mono (min_le_right _ _) le_rfl (inv_nat_mem L).1)
    (lt_min ha ha').le

lemma succ (h : UB F) : UB fun L h => F L (h + 1) := by
  obtain ⟨a, ha, C, h⟩ := h
  exact ⟨a, ha, C, h.mono fun L h1 => h1.succ (inv_nat_mem L).1 (inv_nat_mem L).2⟩

lemma const {f : BKer} (h : ∃ a > 0, ∃ C, Bd a C f) : UB fun _ _ => f := by
  obtain ⟨a, ha, C, h⟩ := h
  exact ⟨a, ha, C, Eventually.of_forall fun L => HBd.const h (inv_nat_mem L).1⟩

lemma cst (r : ℝ) : UB fun _ _ => BKer.cst r := const ⟨1, one_pos, _, Bd.cst 1 r⟩
lemma sh (v : LatticeSite) : UB fun _ _ => BKer.sh v := const ⟨1, one_pos, _, Bd.sh 1 v⟩
lemma zero : UB fun _ _ => 0 := const ⟨1, one_pos, _, Bd.zero 1⟩
lemma one : UB fun _ _ => 1 := sh 0
lemma dd (k : Fin 2) : UB fun _ _ => BKer.dd k := (sh _).sub one
lemma lap : UB fun _ _ => BKer.lap := by
  have h : ∀ k, UB fun _ _ => Star.star (BKer.dd k) * BKer.dd k := fun k => (dd k).star.mul (dd k)
  simpa only [BKer.lap, Fin.sum_univ_two] using (h 0).add (h 1)

lemma sum {ι : Type*} (S : Finset ι) {F : ι → ℕ → ℕ → BKer} (h : ∀ i, UB (F i)) : UB fun L h => ∑ i ∈ S, F i L h := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

lemma zeroCase (h : UB F) {f : BKer} (hf : ∃ a > 0, ∃ C, Bd a C f) : UB fun L h => if h = 0 then f else F L h := by
  obtain ⟨a, ha, C, h⟩ := h
  obtain ⟨a', ha', C', hf⟩ := hf
  refine ⟨min a a', lt_min ha ha', C + C', h.mono fun L h1 => ?_⟩
  exact (h1.mono (min_le_left _ _) le_rfl (inv_nat_mem L).1).zeroCase (hf.mono (min_le_right _ _) le_rfl) (inv_nat_mem L).1

end UB

/-! ### Rules for `US` -/

section Sm

variable {L j s : ℕ} {f g : BKer}

lemma Sm.pt (h : Sm L j s m C f) : Pt (m / L) (C * (1 / (L : ℝ)) ^ s) f := by simpa using h 0 0 (Nat.zero_le _)

lemma Sm.nonneg (hL : L ≠ 0) (h : Sm L j s m C f) : 0 ≤ C := by
  have h1 := h.pt.nonneg
  have h2 : (0 : ℝ) < (1 / (L : ℝ)) ^ s := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
    positivity
  exact nonneg_of_mul_nonneg_left h1 h2

lemma Sm.mono (h : Sm L j s m C f) (hm : m' ≤ m) (hC : C ≤ C') : Sm L j s m' C' f := fun i k hik =>
  (h i k hik).mono (div_le_div_of_nonneg_right hm (Nat.cast_nonneg L)) (mul_le_mul_of_nonneg_right hC (by positivity))

lemma Sm.weaken (h : Sm L j s m C f) (hL : L ≠ 0) {j' s' : ℕ} (hj : j' ≤ j) (hs : s' ≤ s) : Sm L j' s' m C f := fun i k hik =>
  (h i k (hik.trans hj)).mono le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (inv_nat_mem L).1 (inv_nat_mem L).2 (by omega)) (h.nonneg hL))

lemma Sm.add (h : Sm L j s m C f) (h' : Sm L j s m C' g) : Sm L j s m (C + C') (f + g) := fun i k hik => by
  rw [mul_add, add_mul]; exact (h i k hik).add (h' i k hik)

lemma Sm.neg (h : Sm L j s m C f) : Sm L j s m C (-f) := fun i k hik => by
  rw [mul_neg]; exact (h i k hik).neg

lemma Sm.zero (L j s : ℕ) (m : ℝ) : Sm L j s m 0 0 := fun i k _ => by simpa using Pt.zero _

lemma Sm.mul_left (hg : Sm L j s m C g) (hf : Bd a C' f) (hm : 0 ≤ m) (ha : m ≤ a) (hL : L ≠ 0) : Sm L j s m (C' * C) (f * g) :=
  fun i k hik => by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
    rw [show dd 0 ^ i * dd 1 ^ k * (f * g) = f * (dd 0 ^ i * dd 1 ^ k * g) by ring, mul_assoc C']
    exact (hg i k hik).mul_left hf (by positivity) ((div_le_self hm hL1).trans ha)

lemma Sm.up_mul (hg : Sm L j s m C g) (hf : Bd a C' f) (hm : 0 ≤ m) (ha : m ≤ a) (hL : L ≠ 0) :
    Sm L j s m (C' * C) (up L f * g) := fun i k hik => by
  rw [show dd 0 ^ i * dd 1 ^ k * (up L f * g) = up L f * (dd 0 ^ i * dd 1 ^ k * g) by ring, mul_assoc C']
  exact (hg i k hik).up_mul hL hf hm ha

lemma Sm.dd_mul (h : Sm L (j + 1) s m C f) (l : Fin 2) : Sm L j (s + 1) m C (dd l * f) := fun i k hik => by
  fin_cases l
  · have h1 := h (i + 1) k (by omega)
    rw [show s + (i + 1) + k = s + 1 + i + k by ring, show dd 0 ^ (i + 1) * dd 1 ^ k * f = dd 0 ^ i * dd 1 ^ k * (dd 0 * f) by ring] at h1
    exact h1
  · have h1 := h i (k + 1) (by omega)
    rw [show s + i + (k + 1) = s + 1 + i + k by ring, show dd 0 ^ i * dd 1 ^ (k + 1) * f = dd 0 ^ i * dd 1 ^ k * (dd 1 * f) by ring] at h1
    exact h1

lemma HSm.mono {G : ℕ → BKer} (h : HSm L j s m C G) (hm : m' ≤ m) (hC : C ≤ C') : HSm L j s m' C' G :=
  ⟨fun n => (h.1 n).mono hm hC, fun n n' hn => (h.2 n n' hn).mono hm (mul_le_mul_of_nonneg_right hC (by positivity))⟩

end Sm

lemma eventually_ne_zero : ∀ᶠ L : ℕ in atTop, L ≠ 0 := eventually_ne_atTop 0

namespace US

variable {j s : ℕ} {F G G' : ℕ → ℕ → BKer}

lemma congr (h : US j s G) (hG : ∀ᶠ L in atTop, ∀ h, G L h = G' L h) : US j s G' := by
  obtain ⟨m, hm, C, h⟩ := h
  refine ⟨m, hm, C, ?_⟩
  filter_upwards [h, hG] with L h1 h2
  rwa [show G' L = G L from funext fun n => (h2 n).symm]

lemma weaken (h : US j s G) {j' s' : ℕ} (hj : j' ≤ j) (hs : s' ≤ s) : US j' s' G := by
  obtain ⟨m, hm, C, h⟩ := h
  refine ⟨m, hm, C, ?_⟩
  filter_upwards [h, eventually_ne_zero] with L h1 hL
  exact ⟨fun n => (h1.1 n).weaken hL hj hs, fun n n' hn => (h1.2 n n' hn).weaken hL hj hs⟩

lemma add (h : US j s G) (h' : US j s G') : US j s fun L h => G L h + G' L h := by
  obtain ⟨m, hm, C, h⟩ := h
  obtain ⟨m', hm', C', h'⟩ := h'
  refine ⟨min m m', lt_min hm hm', C + C', ?_⟩
  filter_upwards [h, h'] with L h1 h2
  have h1 := h1.mono (min_le_left m m') le_rfl
  have h2 := h2.mono (min_le_right m m') le_rfl
  refine ⟨fun n => (h1.1 n).add (h2.1 n), fun n n' hn => ?_⟩
  rw [add_mul, show G L n' + G' L n' - (G L n + G' L n) = G L n' - G L n + (G' L n' - G' L n) by ring]
  exact (h1.2 n n' hn).add (h2.2 n n' hn)

lemma neg (h : US j s G) : US j s fun L h => -G L h := by
  obtain ⟨m, hm, C, h⟩ := h
  refine ⟨m, hm, C, h.mono fun L h1 => ⟨fun n => (h1.1 n).neg, fun n n' hn => ?_⟩⟩
  rw [show -G L n' - -G L n = -(G L n' - G L n) by ring]; exact (h1.2 n n' hn).neg

lemma sub (h : US j s G) (h' : US j s G') : US j s fun L h => G L h - G' L h := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma zero (j s : ℕ) : US j s fun _ _ => 0 :=
  ⟨1, one_pos, 0, Eventually.of_forall fun L => ⟨fun _ => Sm.zero _ _ _ _, fun _ _ _ => by
    rw [sub_self, zero_mul]; exact Sm.zero _ _ _ _⟩⟩

lemma sum {ι : Type*} (S : Finset ι) {G : ι → ℕ → ℕ → BKer} (h : ∀ i, US j s (G i)) : US j s fun L h => ∑ i ∈ S, G i L h := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero j s
  | insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- A fine operator times an operator coarse to fine. -/
lemma mul_left (h : US j s G) (hF : UB F) : US j s fun L h => F L h * G L h := by
  obtain ⟨m, hm, C, h⟩ := h
  obtain ⟨a, ha, A, hF⟩ := hF
  refine ⟨min m a, lt_min hm ha, 2 * (A * C), ?_⟩
  filter_upwards [h, hF, eventually_ne_zero] with L h1 h2 hL
  have h1 := h1.mono (min_le_left m a) le_rfl
  have hC := (h1.1 0).nonneg hL
  have hA := (h2.1 0).nonneg
  have h0 := (lt_min hm ha).le
  have hle := min_le_right m a
  refine ⟨fun n => ((h1.1 n).mul_left (h2.1 n) h0 hle hL).mono le_rfl (by nlinarith [mul_nonneg hA hC]), fun n n' hn => ?_⟩
  rw [show F L n' * G L n' - F L n * G L n = (F L n' - F L n) * G L n' + F L n * (G L n' - G L n) by ring]
  exact (((h1.1 n').mul_left (h2.2 n n' hn) h0 hle hL).add ((h1.2 n n' hn).mul_left (h2.1 n) h0 hle hL)).mono le_rfl
    (le_of_eq (by ring))

/-- An operator coarse to fine times a coarse operator. -/
lemma up_mul (h : US j s G) (hF : UB F) : US j s fun L h => up L (F L h) * G L h := by
  obtain ⟨m, hm, C, h⟩ := h
  obtain ⟨a, ha, A, hF⟩ := hF
  refine ⟨min m a, lt_min hm ha, 2 * (A * C), ?_⟩
  filter_upwards [h, hF, eventually_ne_zero] with L h1 h2 hL
  have h1 := h1.mono (min_le_left m a) le_rfl
  have hC := (h1.1 0).nonneg hL
  have hA := (h2.1 0).nonneg
  have h0 := (lt_min hm ha).le
  have hle := min_le_right m a
  refine ⟨fun n => ((h1.1 n).up_mul (h2.1 n) h0 hle hL).mono le_rfl (by nlinarith [mul_nonneg hA hC]), fun n n' hn => ?_⟩
  rw [show up L (F L n') * G L n' - up L (F L n) * G L n = up L (F L n' - F L n) * G L n' + up L (F L n) * (G L n' - G L n) by
    rw [map_sub]; ring]
  exact (((h1.1 n').up_mul (h2.2 n n' hn) h0 hle hL).add ((h1.2 n n' hn).up_mul (h2.1 n) h0 hle hL)).mono le_rfl
    (le_of_eq (by ring))

lemma mul_up (h : US j s G) (hF : UB F) : US j s fun L h => G L h * up L (F L h) := by
  simpa only [mul_comm] using h.up_mul hF

/-- A difference on the fine lattice gains `1 / L`. -/
lemma dd_mul (h : US (j + 1) s G) (l : Fin 2) : US j (s + 1) fun L h => dd l * G L h := by
  obtain ⟨m, hm, C, h⟩ := h
  refine ⟨m, hm, C, h.mono fun L h1 => ⟨fun n => (h1.1 n).dd_mul l, fun n n' hn => ?_⟩⟩
  rw [← mul_sub]; exact (h1.2 n n' hn).dd_mul l

lemma star_dd_mul (h : US (j + 1) s G) (l : Fin 2) : US j (s + 1) fun L h => star (dd l) * G L h := by
  have h1 := (h.dd_mul l).mul_left (UB.sh (-unitAxisStep l)).neg
  refine h1.congr (Eventually.of_forall fun L n => ?_)
  have h2 : sh (-unitAxisStep l) * sh (unitAxisStep l) = 1 := by rw [sh_mul_sh, neg_add_cancel, sh_zero]
  rw [← mul_assoc]; congr 1
  simp only [dd, star_sub, star_sh, star_one]; linear_combination -h2

/-- The product coarse to fine to coarse. -/
lemma dn_star_mul {j' s' : ℕ} (h : US j s G) (h' : US j' s' G') (hs : s + s' = 2) : UB fun L h => dn L (star (G L h) * G' L h) := by
  obtain ⟨m, hm, C, h⟩ := h
  obtain ⟨m', hm', C', h'⟩ := h'
  set q := min m m' with hq
  have hq0 : 0 < q := lt_min hm hm'
  refine ⟨q / 4, by positivity, 2 * (C * C' * expSum (q / 2) * expSum (q / 2 - q / 4)), ?_⟩
  filter_upwards [h, h', eventually_ne_zero] with L h1 h2 hL
  have h1 := h1.mono (min_le_left m m') le_rfl
  have h2 := h2.mono (min_le_right m m') le_rfl
  have hC := (h1.1 0).nonneg hL
  have hC' := (h2.1 0).nonneg hL
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have hE1 := expSum_nonneg (q / 2)
  have hE2 := expSum_nonneg (q / 2 - q / 4)
  have key : ∀ {A A' : ℝ} {f g : BKer}, Sm L j s q A f → Sm L j' s' q A' g →
      Bd (q / 4) (A * A' * expSum (q / 2) * expSum (q / 2 - q / 4)) (dn L (Star.star f * g)) := fun {A A' f g} hf hg => by
    have h3 := (hf.pt.dn_star_mul hL hg.pt hq0).toBd (b := q / 4) (by linarith)
    refine h3.mono le_rfl (le_of_eq ?_)
    have h4 : (1 / (L : ℝ)) ^ s * (1 / (L : ℝ)) ^ s' * (L : ℝ) ^ 2 = 1 := by
      rw [← pow_add, hs]; field_simp
    calc _ = A * A' * expSum (q / 2) * expSum (q / 2 - q / 4) * ((1 / (L : ℝ)) ^ s * (1 / (L : ℝ)) ^ s' * (L : ℝ) ^ 2) := by ring
      _ = _ := by rw [h4, mul_one]
  have hK : 0 ≤ C * C' * expSum (q / 2) * expSum (q / 2 - q / 4) := by positivity
  refine ⟨fun n => (key (h1.1 n) (h2.1 n)).mono le_rfl (by linarith), fun n n' hn => ?_⟩
  rw [← map_sub, show Star.star (G L n') * G' L n' - Star.star (G L n) * G' L n =
    Star.star (G L n' - G L n) * G' L n' + Star.star (G L n) * (G' L n' - G' L n) by rw [star_sub]; ring, map_add]
  exact ((key (h1.2 n n' hn) (h2.1 n')).add (key (h1.1 n) (h2.2 n n' hn))).mono le_rfl (le_of_eq (by ring))

/-- Two operators of size `L ^ (-2)`: the product coarse to fine to coarse is of size `L ^ (-2)`. -/
lemma dn_star_mul_small (h : US j 2 G) :
    ∃ C, ∀ᶠ L : ℕ in atTop, ∀ h, Bd 0 (C * (1 / (L : ℝ)) ^ 2) (dn L (star (G L h) * G L h)) := by
  obtain ⟨m, hm, C, h⟩ := h
  refine ⟨C * C * expSum (m / 2) * expSum (m / 2 - 0), ?_⟩
  filter_upwards [h, eventually_ne_zero] with L h1 hL n
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have h3 := ((h1.1 n).pt.dn_star_mul hL (h1.1 n).pt hm).toBd (b := 0) (by linarith)
  refine h3.mono le_rfl (le_of_eq ?_)
  field_simp

end US

end BKer

end PCMMassGap
