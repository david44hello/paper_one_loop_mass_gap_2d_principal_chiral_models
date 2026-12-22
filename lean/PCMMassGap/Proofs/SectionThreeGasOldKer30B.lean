-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldBase30B
import Mathlib

/-!
# Section 3, the gas of one step: the conditional mean on fields that grow like the eighth power

`[SharpO4, (5.37)]`. For a coarse field of size `s (1 + dist)⁸` around the block of `x`, the conditional mean changes
between `x` and `x + z` by at most `(C / L) s (1 + |z|)⁸`, and it differs from an affine function of `z` by at most
`(C / L²) s (1 + |z|)⁸`. For `|z| ≤ L` this is the first and the second fine difference of `P_h`, for longer `z` the
bounded row of `P_h` and the ratio of the weights.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Walks -/

/-- `ℓ¹` length of a displacement. -/
def oldLen (z : ℤ × ℤ) : ℕ := z.1.natAbs + z.2.natAbs

/-- One step towards the origin. -/
lemma old_step_back (z : ℤ × ℤ) (hz : oldLen z ≠ 0) : ∃ (z' : ℤ × ℤ) (e : ℤ × ℤ), (e = (1, 0) ∨ e = (0, 1)) ∧
    oldLen z' + 1 = oldLen z ∧ (z = z' + e ∨ z' = z + e) := by
  obtain ⟨a, b⟩ := z
  unfold oldLen at hz ⊢
  simp only at hz
  rcases lt_trichotomy a 0 with h | h | h
  · exact ⟨(a + 1, b), (1, 0), Or.inl rfl, by simp only; omega, Or.inr (by simp)⟩
  · rcases lt_trichotomy b 0 with h' | h' | h'
    · exact ⟨(a, b + 1), (0, 1), Or.inr rfl, by simp only; omega, Or.inr (by simp)⟩
    · subst h; subst h'; simp at hz
    · exact ⟨(a, b - 1), (0, 1), Or.inr rfl, by simp only; omega, Or.inl (by simp)⟩
  · exact ⟨(a - 1, b), (1, 0), Or.inl rfl, by simp only; omega, Or.inl (by simp)⟩

section Walk

variable {V : Type*} [AddCommGroup V] {B : V → ℝ → Prop} (hadd : ∀ {v w c d}, B v c → B w d → B (v + w) (c + d))
  (hneg : ∀ {v c}, B v c → B (-v) c) (h0 : B 0 0) (hmono : ∀ {v c d}, B v c → c ≤ d → B v d)

include hadd hneg h0

/-- First differences add along a walk. -/
lemma old_walk {φ : ℤ × ℤ → V} {c : ℝ} {n : ℕ}
    (hstep : ∀ w, oldLen w ≤ n → ∀ e : ℤ × ℤ, (e = (1, 0) ∨ e = (0, 1)) → B (φ (w + e) - φ w) c) :
    ∀ (k : ℕ) (z : ℤ × ℤ), oldLen z = k → k ≤ n → B (φ z - φ 0) (k * c) := by
  intro k
  induction k with
  | zero =>
    intro z hz _
    have h1 : z = 0 := by
      unfold oldLen at hz; ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
    rw [h1, sub_self, Nat.cast_zero, zero_mul]; exact h0
  | succ k ih =>
    intro z hz hk
    obtain ⟨z', e, he, hl, h⟩ := old_step_back z (by omega)
    have h1 := ih z' (by omega) (by omega)
    have h2 : B (φ z - φ z') c := by
      rcases h with h | h
      · rw [h]; exact hstep z' (by omega) e he
      · have := hneg (hstep z (by omega) e he)
        rwa [neg_sub, ← h] at this
    have h3 := hadd h1 h2
    rw [show φ z' - φ 0 + (φ z - φ z') = φ z - φ 0 by abel] at h3
    rw [Nat.cast_succ, add_mul, one_mul]; exact h3

include hmono

/-- Second differences: the distance from the affine approximation. -/
lemma old_walk_two {φ : ℤ × ℤ → V} {c : ℝ} {n : ℕ} (hc : 0 ≤ c)
    (hstep : ∀ w, oldLen w ≤ n → ∀ e e' : ℤ × ℤ, (e = (1, 0) ∨ e = (0, 1)) → (e' = (1, 0) ∨ e' = (0, 1)) →
      B (φ (w + e' + e) - φ (w + e') - (φ (w + e) - φ w)) c) :
    ∀ (k : ℕ) (z : ℤ × ℤ), oldLen z = k → k ≤ n →
      B (φ z - φ 0 - (z.1 • (φ (1, 0) - φ 0) + z.2 • (φ (0, 1) - φ 0))) ((k : ℝ) ^ 2 * c) := by
  have hD : ∀ e : ℤ × ℤ, (e = (1, 0) ∨ e = (0, 1)) → ∀ w, oldLen w ≤ n →
      B (φ (w + e) - φ w - (φ e - φ 0)) (oldLen w * c) := by
    intro e he w hw
    have h1 := old_walk hadd hneg h0 (φ := fun w => φ (w + e) - φ w) (c := c) (n := n)
      (fun w hw e' he' => hstep w hw e e' he he') (oldLen w) w rfl hw
    simpa using h1
  intro k
  induction k with
  | zero =>
    intro z hz _
    have h1 : z = 0 := by
      unfold oldLen at hz; ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
    rw [h1]; simpa using h0
  | succ k ih =>
    intro z hz hk
    obtain ⟨z', e, he, hl, h⟩ := old_step_back z (by omega)
    have h1 := ih z' (by omega) (by omega)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    -- the affine part changes by one unit difference
    have hlin : ∀ w : ℤ × ℤ, (w + e).1 • (φ (1, 0) - φ 0) + (w + e).2 • (φ (0, 1) - φ 0) =
        w.1 • (φ (1, 0) - φ 0) + w.2 • (φ (0, 1) - φ 0) + (φ e - φ 0) := by
      intro w
      rcases he with rfl | rfl
      · simp only [Prod.fst_add, Prod.snd_add, add_zero, add_smul, one_smul]; abel
      · simp only [Prod.fst_add, Prod.snd_add, add_zero, add_smul, one_smul]; abel
    have hfin : ∀ w : ℝ, w ≤ ((k : ℝ) + 1) * c → (k : ℝ) ^ 2 * c + w ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * c := fun w hw => by
      push_cast; nlinarith [mul_nonneg hk0 hc]
    rcases h with h | h
    · have h2 := hD e he z' (by omega)
      have h3 := hadd h1 h2
      refine hmono (c := (k : ℝ) ^ 2 * c + oldLen z' * c) ?_ (hfin _ ?_)
      · rw [h, hlin z']
        convert h3 using 1
        abel
      · refine mul_le_mul_of_nonneg_right ?_ hc
        have : oldLen z' = k := by omega
        rw [this]; linarith
    · have h2 := hneg (hD e he z (by omega))
      have h3 := hadd h1 h2
      refine hmono (c := (k : ℝ) ^ 2 * c + oldLen z * c) ?_ (hfin _ ?_)
      · rw [h, hlin z] at h3
        convert h3 using 1
        abel
      · refine mul_le_mul_of_nonneg_right ?_ hc
        rw [hz]; push_cast; linarith

end Walk

/-! ### 2. Weighted rows and the mean -/

section Rows

variable {L : ℕ} [NeZero L] (m : ℕ) [NeZero m] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Row with exponential weight around the fine site `a`. -/
def OldRowLe (L : ℕ) (μ : ℝ) (a : LatticeSite) (A : LatticeSite → ℝ) (c : ℝ) : Prop :=
  ∀ S : Finset LatticeSite, ∑ Y ∈ S, |A Y| * Real.exp (μ * siteDistToCoarse L a Y) ≤ c

variable {μ : ℝ} {a : LatticeSite}

lemma OldRowLe.add {A A' : LatticeSite → ℝ} {c c' : ℝ} (h : OldRowLe L μ a A c) (h' : OldRowLe L μ a A' c') :
    OldRowLe L μ a (A + A') (c + c') := fun S => by
  refine le_trans (Finset.sum_le_sum fun Y _ => ?_) ((Finset.sum_add_distrib).trans_le (add_le_add (h S) (h' S)))
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le

lemma OldRowLe.neg {A : LatticeSite → ℝ} {c : ℝ} (h : OldRowLe L μ a A c) : OldRowLe L μ a (-A) c := fun S => by
  simp only [Pi.neg_apply, abs_neg]; exact h S

lemma old_row_zero : OldRowLe L μ a 0 0 := fun S => by simp

lemma OldRowLe.mono {A : LatticeSite → ℝ} {c c' : ℝ} (h : OldRowLe L μ a A c) (hc : c ≤ c') : OldRowLe L μ a A c' :=
  fun S => (h S).trans hc

lemma OldRowLe.absLe {A : LatticeSite → ℝ} {c : ℝ} (hμ : 0 ≤ μ) (h : OldRowLe L μ a A c) : AbsLe A c :=
  AbsLe.of_exp hμ (fun Y => siteDistToCoarse_nonneg a Y) h

lemma old_site_shift (a a' Y : LatticeSite) :
    siteDistToCoarse L a Y ≤ siteDistToCoarse L a' Y + (|((a.1 - a'.1 : ℤ) : ℝ)| + |((a.2 - a'.2 : ℤ) : ℝ)|) / L := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have key : ∀ (u v w : ℤ), |((u : ℝ) - blockCenterOffset L) / L - w| ≤
      |((v : ℝ) - blockCenterOffset L) / L - w| + |((u - v : ℤ) : ℝ)| / L := fun u v w => by
    have h1 : ((u : ℝ) - blockCenterOffset L) / L - w =
        (((v : ℝ) - blockCenterOffset L) / L - w) + ((u - v : ℤ) : ℝ) / L := by push_cast; ring
    rw [h1]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hL]
  unfold siteDistToCoarse
  rw [add_div]
  linarith [key a.1 a'.1 Y.1, key a.2 a'.2 Y.2]

/-- A change of the center costs `exp(μ d / L)`. -/
lemma OldRowLe.shift {A : LatticeSite → ℝ} {c d : ℝ} (hμ : 0 ≤ μ) {a' : LatticeSite} (h : OldRowLe L μ a' A c)
    (hd : (|((a.1 - a'.1 : ℤ) : ℝ)| + |((a.2 - a'.2 : ℤ) : ℝ)|) / L ≤ d) :
    OldRowLe L μ a A (Real.exp (μ * d) * c) := fun S => by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h S) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  have h1 : Real.exp (μ * siteDistToCoarse L a Y) ≤ Real.exp (μ * d) * Real.exp (μ * siteDistToCoarse L a' Y) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left ((old_site_shift a a' Y).trans (add_le_add_right hd _)) hμ]
  calc _ ≤ |A Y| * (Real.exp (μ * d) * Real.exp (μ * siteDistToCoarse L a' Y)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := by ring

/-- The eighth power against the exponential weight. -/
lemma old_eighth {μ x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) :
    (2 + x) ^ 8 ≤ ((8 : ℕ).factorial : ℝ) / μ ^ 8 * Real.exp (2 * μ) * Real.exp (μ * x) := by
  have h1 := Real.pow_div_factorial_le_exp (μ * (2 + x)) (by positivity) 8
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  calc (2 + x) ^ 8 = μ ^ 8 * (2 + x) ^ 8 / μ ^ 8 := by field_simp
    _ ≤ Real.exp (μ * (2 + x)) * (8 : ℕ).factorial / μ ^ 8 := div_le_div_of_nonneg_right h1 (by positivity)
    _ = _ := by rw [show μ * (2 + x) = 2 * μ + μ * x by ring, Real.exp_add]; ring

/-- The constant of the eighth power. -/
noncomputable def oldEight (μ : ℝ) : ℝ := ((8 : ℕ).factorial : ℝ) / μ ^ 8 * Real.exp (2 * μ)

lemma old_eight_pos {μ : ℝ} (hμ : 0 < μ) : 0 < oldEight μ := by unfold oldEight; positivity

/-- Distance of the block of `x` to a coarse site, in the units of `siteDistToCoarse`. -/
lemma old_block_site (x : TorusSite (m * L)) (Y : LatticeSite) :
    (torusSiteDist m (blockOfFine m L x) (projTorus m Y) : ℝ) ≤ siteDistToCoarse L (liftSite x) Y + 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set c : LatticeSite := (((x.1.val / L : ℕ) : ℤ), ((x.2.val / L : ℕ) : ℤ)) with hc
  have h1 : blockOfFine m L x = 0 + projTorus m c := by
    rw [zero_add]; exact Prod.ext (Int.cast_natCast _).symm (Int.cast_natCast _).symm
  have h2 := torusSiteDist_proj_le (n := m) 0 c Y
  rw [← h1, zero_add] at h2
  have h3 : (torusSiteDist m (blockOfFine m L x) (projTorus m Y) : ℝ) ≤
      |((c.1 : ℤ) : ℝ) - Y.1| + |((c.2 : ℤ) : ℝ) - Y.2| := by
    have h4 : ((latDistNat c Y : ℕ) : ℝ) = |((c.1 : ℤ) : ℝ) - Y.1| + |((c.2 : ℤ) : ℝ) - Y.2| := by
      have := latDistNat_cast c Y
      have h5 : (((latDistNat c Y : ℕ) : ℤ) : ℝ) = ((|c.1 - Y.1| + |c.2 - Y.2| : ℤ) : ℝ) := by rw [this]
      push_cast at h5
      exact h5
    rw [← h4]; exact_mod_cast h2
  have key : ∀ (n : ℕ) (y : ℤ), |(((n / L : ℕ) : ℤ) : ℝ) - y| ≤
      |(((n : ℤ) : ℝ) - blockCenterOffset L) / L - y| + 1 / 2 := fun n y => by
    have h4 : (n : ℝ) = L * ((n / L : ℕ) : ℝ) + ((n % L : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod n L).symm
    have h5 : ((n % L : ℕ) : ℝ) ≤ L - 1 := by
      have h6 : n % L + 1 ≤ L := Nat.mod_lt n (NeZero.pos L)
      have : ((n % L : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast h6
      linarith
    have h7 : (0 : ℝ) ≤ ((n % L : ℕ) : ℝ) := Nat.cast_nonneg _
    have h8 : (((n / L : ℕ) : ℤ) : ℝ) - y = ((((n : ℤ) : ℝ) - blockCenterOffset L) / L - y) +
        (blockCenterOffset L - ((n % L : ℕ) : ℝ)) / L := by
      rw [Int.cast_natCast, Int.cast_natCast, h4]; field_simp; ring
    rw [h8]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, abs_le]
    unfold blockCenterOffset
    constructor <;> linarith
  refine h3.trans ?_
  have k1 := key x.1.val Y.1
  have k2 := key x.2.val Y.2
  have h9 : siteDistToCoarse L (liftSite x) Y = |(((x.1.val : ℤ) : ℝ) - blockCenterOffset L) / L - Y.1| +
      |(((x.2.val : ℤ) : ℝ) - blockCenterOffset L) / L - Y.2| := rfl
  rw [h9]
  simp only [hc]
  linarith

/-- The mean of a coarse field with a kernel on `ℤ²`. -/
noncomputable def oldMeanOf (A : LatticeSite → ℝ) (u : TorusSite m → E) : E := ∑ Y, foldT m A Y • u Y

lemma old_mean_add {A A' : LatticeSite → ℝ} {c c' : ℝ} (h : AbsLe A c) (h' : AbsLe A' c') (u : TorusSite m → E) :
    oldMeanOf m (A + A') u = oldMeanOf m A u + oldMeanOf m A' u := by
  unfold oldMeanOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← add_smul, foldT_add h h']; rfl

lemma old_mean_smul (k : ℝ) (A : LatticeSite → ℝ) (u : TorusSite m → E) :
    oldMeanOf m (k • A) u = k • oldMeanOf m A u := by
  unfold oldMeanOf
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [smul_smul]
  congr 1
  unfold foldT
  exact tsum_mul_left

lemma old_mean_le (hμ : 0 < μ) {x : TorusSite (m * L)} {A : LatticeSite → ℝ} {c s : ℝ} (hs : 0 ≤ s)
    (h : OldRowLe L μ (liftSite x) A c) {u : TorusSite m → E}
    (hu : ∀ Y, ‖u Y‖ ≤ s * (1 + (torusSiteDist m (blockOfFine m L x) Y : ℝ)) ^ 8) :
    ‖oldMeanOf m A u‖ ≤ oldEight μ * c * s := by
  unfold oldMeanOf
  have h1 := foldT_weighted (n := m) (A := A)
    (w := fun Y => (1 + (torusSiteDist m (blockOfFine m L x) Y : ℝ)) ^ 8) (fun _ => by positivity)
    (C := oldEight μ * c) fun S => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h S) (old_eight_pos hμ).le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun Y _ => ?_
      have h2 := old_block_site m x Y
      have h3 := siteDistToCoarse_nonneg (L := L) (liftSite x) Y
      have h4 : (1 + (torusSiteDist m (blockOfFine m L x) (projTorus m Y) : ℝ)) ^ 8 ≤
          (2 + siteDistToCoarse L (liftSite x) Y) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      calc |A Y| * (1 + (torusSiteDist m (blockOfFine m L x) (projTorus m Y) : ℝ)) ^ 8
          ≤ |A Y| * (oldEight μ * Real.exp (μ * siteDistToCoarse L (liftSite x) Y)) :=
            mul_le_mul_of_nonneg_left (h4.trans (old_eighth hμ h3)) (abs_nonneg _)
        _ = _ := by ring
  calc ‖∑ Y, foldT m A Y • u Y‖ ≤ ∑ Y, |foldT m A Y| * (1 + (torusSiteDist m (blockOfFine m L x) Y : ℝ)) ^ 8 * s := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hu Y).trans (le_of_eq (mul_comm _ _))) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h1 hs

/-- The conditional mean read at any lift of a fine site. -/
lemma old_P_lift (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (p : LatticeSite)
    (Y : TorusSite m) : torusP fam h m (projTorus (m * L) p) Y = foldT m (fam.P h p) Y := by
  set k₀ : LatticeSite := (p.1 / ((m * L : ℕ) : ℤ), p.2 / ((m * L : ℕ) : ℤ)) with hk₀
  have hp : p = latAdd (liftSite (projTorus (m * L) p)) (latScale ((m * L : ℕ) : ℤ) k₀) :=
    ((torusLatticeEquiv (m * L)).apply_symm_apply p).symm
  unfold torusP foldT
  rw [← (Equiv.addLeft k₀).tsum_eq fun k => fam.P h p (latAdd (liftSite Y) (latScale (m : ℤ) k))]
  refine tsum_congr fun k => ?_
  have h1 := ((fam_trans_inv hL fam h).2.2 (latScale (m : ℤ) k₀) (liftSite (projTorus (m * L) p))
    (latAdd (liftSite Y) (latScale (m : ℤ) k)))
  rw [← h1, ← latScale_periodMul, ← hp]
  congr 1
  unfold latAdd latScale
  ext <;> simp only [Equiv.coe_addLeft, Prod.fst_add, Prod.snd_add] <;> ring

end Rows

/-! ### 3. The bounds -/

/-- **Conditional mean on growing fields.** The constant does not depend on `L`. -/
theorem old_P_bounds (K : O4Consts) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 6 ≤ L →
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → ∀ (h m : ℕ) [NeZero m]
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : TorusSite m → E) (x : TorusSite (m * L)) (s : ℝ),
      0 ≤ s → (∀ Y, ‖u Y‖ ≤ s * (1 + (torusSiteDist m (blockOfFine m L x) Y : ℝ)) ^ 8) →
      ‖∑ Y, torusP fam h m x Y • u Y‖ ≤ C * s ∧
      ∃ A₁ A₂ : E, ∀ z : LatticeSite,
        ‖∑ Y, (torusP fam h m (x + projTorus (m * L) z) Y - torusP fam h m x Y) • u Y‖ ≤
          C / L * (s * (1 + latNorm z) ^ 8) ∧
        ‖∑ Y, (torusP fam h m (x + projTorus (m * L) z) Y - torusP fam h m x Y) • u Y -
            ((z.1 : ℝ) • A₁ + (z.2 : ℝ) • A₂)‖ ≤ C / (L : ℝ) ^ 2 * (s * (1 + latNorm z) ^ 8) := by
  have hμ := K.m_op_pos
  set μ := K.m_op with hμdef
  have hE := old_eight_pos hμ
  have he1 : 1 ≤ Real.exp μ := Real.one_le_exp hμ.le
  set Q : ℝ := oldEight μ * (Real.exp μ * (K.C0 + K.C1 + K.C2)) with hQ
  have hC0 := K.C0_nonneg
  have hC1 := K.C1_nonneg
  have hC2 := K.C2_nonneg
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨1 + 2 ^ 11 * Q, le_add_of_nonneg_right (by positivity), ?_⟩
  intro L _ hL fam hfam h m _ E _ _ u x s hs hu
  obtain ⟨f1, f2, f3, f4, -⟩ := hfam
  obtain ⟨p0, p1, p2⟩ := fam.P_row_bounds h
  rw [f1, f2] at p0
  rw [f1, f3] at p1
  rw [f1, f4] at p2
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  set a : LatticeSite := liftSite x with ha
  let φ : ℤ × ℤ → LatticeSite → ℝ := fun z => fam.P h (a.1 + z.1, a.2 + z.2)
  have hx : ∀ z : LatticeSite, x + projTorus (m * L) z = projTorus (m * L) (a.1 + z.1, a.2 + z.2) := fun z => by
    conv_lhs => rw [← projTorus_lift (m * L) x]
    unfold projTorus; ext <;> simp [ha]
  have hPz : ∀ (z : LatticeSite) Y, torusP fam h m (x + projTorus (m * L) z) Y = foldT m (φ z) Y := fun z Y => by
    rw [hx, old_P_lift m hL]
  have hP0 : ∀ Y, torusP fam h m x Y = foldT m (φ 0) Y := fun Y => by
    have := hPz 0 Y
    rwa [show projTorus (m * L) (0 : LatticeSite) = 0 by unfold projTorus; ext <;> simp, add_zero] at this
  -- rows around the lift of `x`
  have hdist : ∀ w : ℤ × ℤ, oldLen w ≤ L →
      (|((a.1 - (a.1 + w.1) : ℤ) : ℝ)| + |((a.2 - (a.2 + w.2) : ℤ) : ℝ)|) / L ≤ 1 := fun w hw => by
    rw [div_le_one hL0]
    have h1 : ((oldLen w : ℕ) : ℝ) ≤ L := by exact_mod_cast hw
    unfold oldLen at h1
    push_cast at h1 ⊢
    rw [Nat.cast_natAbs, Nat.cast_natAbs] at h1
    push_cast at h1
    rw [show (a.1 : ℝ) - (a.1 + w.1) = -w.1 by ring, show (a.2 : ℝ) - (a.2 + w.2) = -w.2 by ring, abs_neg, abs_neg]
    exact h1
  have hstep1 : ∀ w, oldLen w ≤ L → ∀ e : ℤ × ℤ, (e = (1, 0) ∨ e = (0, 1)) →
      OldRowLe L μ a (φ (w + e) - φ w) (Real.exp μ * (K.C1 / L)) := by
    intro w hw e he
    have h1 : OldRowLe L μ (a.1 + w.1, a.2 + w.2) (φ (w + e) - φ w) (K.C1 / L) := fun S => by
      have h2 := p1 (a.1 + w.1, a.2 + w.2) e (by rcases he with rfl | rfl <;> simp) S
      simp only [φ, Pi.sub_apply, Prod.fst_add, Prod.snd_add, ← add_assoc]
      exact h2
    have h3 := h1.shift hμ.le (a := a) (hdist w hw)
    rwa [mul_one] at h3
  have hstep2 : ∀ w, oldLen w ≤ L → ∀ e e' : ℤ × ℤ, (e = (1, 0) ∨ e = (0, 1)) → (e' = (1, 0) ∨ e' = (0, 1)) →
      OldRowLe L μ a (φ (w + e' + e) - φ (w + e') - (φ (w + e) - φ w)) (Real.exp μ * (K.C2 / (L : ℝ) ^ 2)) := by
    intro w hw e e' he he'
    have h1 : OldRowLe L μ (a.1 + w.1, a.2 + w.2) (φ (w + e' + e) - φ (w + e') - (φ (w + e) - φ w))
        (K.C2 / (L : ℝ) ^ 2) := fun S => by
      have h2 := p2 (a.1 + w.1, a.2 + w.2) e' (by rcases he' with rfl | rfl <;> simp) e
        (by rcases he with rfl | rfl <;> simp) S
      simp only [φ, Pi.sub_apply, Prod.fst_add, Prod.snd_add, ← add_assoc]
      exact h2
    have h3 := h1.shift hμ.le (a := a) (hdist w hw)
    rwa [mul_one] at h3
  have hrow0 : ∀ z : ℤ × ℤ, OldRowLe L μ (a.1 + z.1, a.2 + z.2) (φ z) K.C0 := fun z S => p0 _ S
  have hrow00 : OldRowLe L μ a (φ 0) K.C0 := by
    have := hrow0 0; simpa using this
  have habs : ∀ z, AbsLe (φ z) K.C0 := fun z => (hrow0 z).absLe hμ.le
  have habs1 : ∀ e : ℤ × ℤ, AbsLe (φ e - φ 0) (K.C0 + K.C0) := fun e => (habs e).sub (habs 0)
  -- the sums as means
  have hsum : ∀ z : LatticeSite, ∑ Y, (torusP fam h m (x + projTorus (m * L) z) Y - torusP fam h m x Y) • u Y =
      oldMeanOf m (φ z - φ 0) u := fun z => by
    unfold oldMeanOf
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [hPz, hP0, foldT_sub (habs z) (habs 0)]; rfl
  have hcomb : ∀ {q : ℝ}, q ≤ K.C0 + K.C1 + K.C2 → oldEight μ * (Real.exp μ * q) ≤ Q := fun {q} hq =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le) hE.le
  constructor
  · have h1 : ∑ Y, torusP fam h m x Y • u Y = oldMeanOf m (φ 0) u := by
      unfold oldMeanOf; exact Finset.sum_congr rfl fun Y _ => by rw [hP0]
    rw [h1]
    refine (old_mean_le m hμ hs hrow00 hu).trans (mul_le_mul_of_nonneg_right ?_ hs)
    calc oldEight μ * K.C0 ≤ oldEight μ * (Real.exp μ * K.C0) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hC0 he1) hE.le
      _ ≤ Q := hcomb (by linarith)
      _ ≤ _ := by linarith
  set A₁ := oldMeanOf m (φ (1, 0) - φ 0) u with hA₁
  set A₂ := oldMeanOf m (φ (0, 1) - φ 0) u with hA₂
  refine ⟨A₁, A₂, fun z => ?_⟩
  rw [hsum z]
  have hn : latNorm z = ((oldLen z : ℕ) : ℝ) := by
    unfold latNorm oldLen; push_cast; rw [Nat.cast_natAbs, Nat.cast_natAbs]; push_cast; rfl
  rw [hn]
  set k := oldLen z with hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hp1 : (k : ℝ) ≤ (1 + (k : ℝ)) ^ 8 := by
    calc (k : ℝ) ≤ 1 + k := by linarith
      _ ≤ (1 + (k : ℝ)) ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have hp2 : (k : ℝ) ^ 2 ≤ (1 + (k : ℝ)) ^ 8 := by
    calc (k : ℝ) ^ 2 ≤ (1 + (k : ℝ)) ^ 2 := pow_le_pow_left₀ hk0 (by linarith) 2
      _ ≤ (1 + (k : ℝ)) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hP8 : 0 ≤ (1 + (k : ℝ)) ^ 8 := by positivity
  have hdecomp : oldMeanOf m (φ z - φ 0) u - ((z.1 : ℝ) • A₁ + (z.2 : ℝ) • A₂) =
      oldMeanOf m (φ z - φ 0 - (z.1 • (φ (1, 0) - φ 0) + z.2 • (φ (0, 1) - φ 0))) u := by
    have h1 : φ z - φ 0 = (φ z - φ 0 - (z.1 • (φ (1, 0) - φ 0) + z.2 • (φ (0, 1) - φ 0))) +
        ((z.1 : ℝ) • (φ (1, 0) - φ 0) + (z.2 : ℝ) • (φ (0, 1) - φ 0)) := by
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]; abel
    have hs1 : ∀ (r : ℝ) e, AbsLe (r • (φ e - φ 0)) (|r| * (K.C0 + K.C0)) := fun r e S => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (habs1 e S) (abs_nonneg _)
    have hs2 : AbsLe ((z.1 : ℝ) • (φ (1, 0) - φ 0) + (z.2 : ℝ) • (φ (0, 1) - φ 0))
        (|(z.1 : ℝ)| * (K.C0 + K.C0) + |(z.2 : ℝ)| * (K.C0 + K.C0)) := (hs1 z.1 (1, 0)).add (hs1 z.2 (0, 1))
    have hs3 : AbsLe (φ z - φ 0 - (z.1 • (φ (1, 0) - φ 0) + z.2 • (φ (0, 1) - φ 0)))
        (K.C0 + K.C0 + (|(z.1 : ℝ)| * (K.C0 + K.C0) + |(z.2 : ℝ)| * (K.C0 + K.C0))) := by
      have := (habs1 z).sub hs2
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
      exact this
    conv_lhs => rw [h1]
    rw [old_mean_add m hs3 hs2, old_mean_add m (hs1 z.1 (1, 0)) (hs1 z.2 (0, 1)), old_mean_smul, old_mean_smul]
    abel
  rcases Nat.le_total k L with hkL | hkL
  · -- short displacements: walks
    have w1 := old_walk (B := OldRowLe L μ a) OldRowLe.add OldRowLe.neg old_row_zero hstep1 k z rfl hkL
    have w2 := old_walk_two (B := OldRowLe L μ a) OldRowLe.add OldRowLe.neg old_row_zero OldRowLe.mono
      (by positivity) hstep2 k z rfl hkL
    constructor
    · refine (old_mean_le m hμ hs w1 hu).trans ?_
      calc oldEight μ * (k * (Real.exp μ * (K.C1 / L))) * s
          = oldEight μ * (Real.exp μ * K.C1) / L * (s * k) := by ring
        _ ≤ (1 + 2 ^ 11 * Q) / L * (s * (1 + (k : ℝ)) ^ 8) := by
            have h1 := hcomb (q := K.C1) (by linarith)
            have h2 : oldEight μ * (Real.exp μ * K.C1) ≤ 1 + 2 ^ 11 * Q := by linarith
            gcongr
    · rw [hdecomp]
      refine (old_mean_le m hμ hs w2 hu).trans ?_
      calc oldEight μ * ((k : ℝ) ^ 2 * (Real.exp μ * (K.C2 / (L : ℝ) ^ 2))) * s
          = oldEight μ * (Real.exp μ * K.C2) / (L : ℝ) ^ 2 * (s * (k : ℝ) ^ 2) := by ring
        _ ≤ (1 + 2 ^ 11 * Q) / (L : ℝ) ^ 2 * (s * (1 + (k : ℝ)) ^ 8) := by
            have h1 := hcomb (q := K.C2) (by linarith)
            have h2 : oldEight μ * (Real.exp μ * K.C2) ≤ 1 + 2 ^ 11 * Q := by linarith
            gcongr
  · -- long displacements: the bounded row and the ratio of the weights
    have hkL' : (L : ℝ) ≤ k := by exact_mod_cast hkL
    have hk1 : (1 : ℝ) ≤ k := hL1.trans hkL'
    have hval : ‖oldMeanOf m (φ z - φ 0) u‖ ≤ 2 ^ 9 * Q / (L : ℝ) ^ 2 * (s * (1 + (k : ℝ)) ^ 8) := by
      -- the row around the lift of `x`, with the eighth power only
      have hz : ‖oldMeanOf m (φ z) u‖ ≤ oldEight μ * K.C0 * (1 + (k : ℝ) / L) ^ 8 * s := by
        unfold oldMeanOf
        have h1 := foldT_weighted (n := m) (A := φ z)
          (w := fun Y => (1 + (torusSiteDist m (blockOfFine m L x) Y : ℝ)) ^ 8) (fun _ => by positivity)
          (C := oldEight μ * K.C0 * (1 + (k : ℝ) / L) ^ 8) fun S => by
            have h2 := mul_le_mul_of_nonneg_left (hrow0 z S) (by positivity : 0 ≤ oldEight μ * (1 + (k : ℝ) / L) ^ 8)
            refine le_trans ?_ (h2.trans (le_of_eq (by ring)))
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun Y _ => ?_
            have h3 := old_block_site m x Y
            have h4 := siteDistToCoarse_nonneg (L := L) (a.1 + z.1, a.2 + z.2) Y
            have h5 := old_site_shift (L := L) a (a.1 + z.1, a.2 + z.2) Y
            have h6 : (|((a.1 - (a.1 + z.1) : ℤ) : ℝ)| + |((a.2 - (a.2 + z.2) : ℤ) : ℝ)|) / L = (k : ℝ) / L := by
              congr 1
              rw [hk]; unfold oldLen
              push_cast
              rw [Nat.cast_natAbs, Nat.cast_natAbs]
              push_cast
              rw [show (a.1 : ℝ) - (a.1 + z.1) = -z.1 by ring, show (a.2 : ℝ) - (a.2 + z.2) = -z.2 by ring, abs_neg,
                abs_neg]
            rw [h6] at h5
            have h7 : 0 ≤ (k : ℝ) / L := by positivity
            set d := siteDistToCoarse L (a.1 + z.1, a.2 + z.2) Y with hd
            have h8 : (1 + (torusSiteDist m (blockOfFine m L x) (projTorus m Y) : ℝ)) ^ 8 ≤
                (1 + (k : ℝ) / L) ^ 8 * (2 + d) ^ 8 := by
              rw [← mul_pow]
              refine pow_le_pow_left₀ (by positivity) ?_ 8
              nlinarith [mul_nonneg h7 h4]
            have h9 := old_eighth hμ h4
            have h10 : 0 ≤ (1 + (k : ℝ) / L) ^ 8 := by positivity
            calc |φ z Y| * (1 + (torusSiteDist m (blockOfFine m L x) (projTorus m Y) : ℝ)) ^ 8
                ≤ |φ z Y| * ((1 + (k : ℝ) / L) ^ 8 * (oldEight μ * Real.exp (μ * d))) :=
                  mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left h9 h10)) (abs_nonneg _)
              _ = _ := by ring
        calc ‖∑ Y, foldT m (φ z) Y • u Y‖ ≤
              ∑ Y, |foldT m (φ z) Y| * (1 + (torusSiteDist m (blockOfFine m L x) Y : ℝ)) ^ 8 * s := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
              rw [norm_smul, Real.norm_eq_abs, mul_assoc]
              exact mul_le_mul_of_nonneg_left ((hu Y).trans (le_of_eq (mul_comm _ _))) (abs_nonneg _)
          _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h1 hs
      have h00 := old_mean_le m hμ hs hrow00 hu
      have hsub : oldMeanOf m (φ z - φ 0) u = oldMeanOf m (φ z) u - oldMeanOf m (φ 0) u := by
        unfold oldMeanOf
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [← sub_smul, foldT_sub (habs z) (habs 0)]; rfl
      rw [hsub]
      refine (norm_sub_le _ _).trans ((add_le_add hz h00).trans ?_)
      have hkL2 : 1 ≤ (k : ℝ) / L := by rwa [le_div_iff₀ hL0, one_mul]
      have h11 : (1 + (k : ℝ) / L) ^ 8 ≤ 2 ^ 8 * ((k : ℝ) / L) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 8
      have h12 : ((k : ℝ) / L) ^ 8 ≤ (1 + (k : ℝ)) ^ 8 / (L : ℝ) ^ 2 := by
        rw [div_pow]
        have h13 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
        have h14 : (k : ℝ) ^ 8 ≤ (1 + (k : ℝ)) ^ 8 := pow_le_pow_left₀ hk0 (by linarith) 8
        exact div_le_div₀ hP8 h14 (by positivity) h13
      have h15 : (1 : ℝ) ≤ ((k : ℝ) / L) ^ 8 := one_le_pow₀ hkL2
      have h16 : oldEight μ * K.C0 ≤ Q := by
        calc oldEight μ * K.C0 ≤ oldEight μ * (Real.exp μ * K.C0) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hC0 he1) hE.le
          _ ≤ Q := hcomb (by linarith)
      have h17 : 0 ≤ oldEight μ * K.C0 := by positivity
      calc oldEight μ * K.C0 * (1 + (k : ℝ) / L) ^ 8 * s + oldEight μ * K.C0 * s
          = oldEight μ * K.C0 * ((1 + (k : ℝ) / L) ^ 8 + 1) * s := by ring
        _ ≤ Q * (2 ^ 9 * ((1 + (k : ℝ)) ^ 8 / (L : ℝ) ^ 2)) * s := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul h16 ?_ (by positivity) hQ0) hs
            linarith
        _ = _ := by ring
    have hA : ∀ e : ℤ × ℤ, (e = (1, 0) ∨ e = (0, 1)) → ‖oldMeanOf m (φ e - φ 0) u‖ ≤ Q / L * s := by
      intro e he
      have h1 := hstep1 0 (by unfold oldLen; simp) e he
      rw [zero_add] at h1
      refine (old_mean_le m hμ hs h1 hu).trans (mul_le_mul_of_nonneg_right ?_ hs)
      calc oldEight μ * (Real.exp μ * (K.C1 / L)) = oldEight μ * (Real.exp μ * K.C1) / L := by ring
        _ ≤ Q / L := div_le_div_of_nonneg_right (hcomb (by linarith)) hL0.le
    have hS8 : 0 ≤ s * (1 + (k : ℝ)) ^ 8 := by positivity
    constructor
    · refine hval.trans (mul_le_mul_of_nonneg_right ?_ hS8)
      refine div_le_div₀ (by positivity) (by linarith) hL0 ?_
      nlinarith
    · have h1 : ‖(z.1 : ℝ) • A₁ + (z.2 : ℝ) • A₂‖ ≤ (k : ℝ) * (Q / L * s) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h2 : (k : ℝ) = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
          rw [hk]; unfold oldLen; push_cast; rw [Nat.cast_natAbs, Nat.cast_natAbs]; push_cast; rfl
        rw [h2, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hA _ (Or.inl rfl)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hA _ (Or.inr rfl)) (abs_nonneg _))
      have h3 : (k : ℝ) * (Q / L * s) ≤ Q / (L : ℝ) ^ 2 * (s * (1 + (k : ℝ)) ^ 8) := by
        calc (k : ℝ) * (Q / L * s) = Q / (L : ℝ) ^ 2 * (s * (k * L)) := by field_simp
          _ ≤ Q / (L : ℝ) ^ 2 * (s * (1 + (k : ℝ)) ^ 8) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hs) (by positivity)
              refine le_trans ?_ hp2
              rw [sq]; exact mul_le_mul_of_nonneg_left hkL' hk0
      refine (norm_sub_le _ _).trans ((add_le_add hval (h1.trans h3)).trans ?_)
      rw [← add_mul, ← add_div]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) hS8

end PCMMassGap
