-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSlotsDef30B
public import PCMMassGap.Proofs.SectionThreeOrbitUnif30B
import Mathlib

/-!
# Section 3, the canonical orbit: bookkeeping of the seven slots

`v1.tex` lines 1190-1225. The bounds of the seven slots are collected, and a contraction for each slot with constants from the earlier slots
gives bounds for all depths.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. The pair norm as a function of its parameter -/

lemma grw_pn_mono {A A' : ℝ} (h : A ≤ A') (x : RPair) : pairNorm A x ≤ pairNorm A' x := by
  unfold pairNorm
  have := mul_le_mul_of_nonneg_right h (abs_nonneg (x.1 - x.2))
  linarith

lemma grw_pn_two (A : ℝ) (x : RPair) : pairNorm (2 * A) x ≤ 2 * pairNorm A x := by
  unfold pairNorm
  have := norm_nonneg x
  linarith

lemma grw_pn_abs {A : ℝ} (hA : 0 ≤ A) (a b : ℝ) : pairNorm A (a, b) ≤ (1 + A) * (|a| + |b|) := by
  have h1 : ‖((a, b) : RPair)‖ ≤ |a| + |b| := by
    rw [Prod.norm_def]
    exact max_le (by simp) (by simp)
  have h2 : |a - b| ≤ |a| + |b| := abs_sub a b
  have h3 := mul_le_mul_of_nonneg_left h2 hA
  unfold pairNorm
  simp only
  linarith

/-! ### 2. Weighted sums -/

section Sums

variable {ι : Type*} {w : ι → ℝ} {A A' β β' : ℝ} {c c' : ι → ℝ}

lemma grw_sum_mono (hw : ∀ p, 0 ≤ w p) (hA : A ≤ A') (hβ : β ≤ β')
    (h : ∀ S : Finset ι, ∑ p ∈ S, pairNorm A' (c p, c' p) * w p ≤ β) (S : Finset ι) :
    ∑ p ∈ S, pairNorm A (c p, c' p) * w p ≤ β' :=
  (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (grw_pn_mono hA _) (hw p)).trans ((h S).trans hβ)

lemma grw_sum_two (hw : ∀ p, 0 ≤ w p) (h : ∀ S : Finset ι, ∑ p ∈ S, pairNorm A (c p, c' p) * w p ≤ β) (S : Finset ι) :
    ∑ p ∈ S, pairNorm (2 * A) (c p, c' p) * w p ≤ 2 * β := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h S) zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (grw_pn_two A _) (hw p)

lemma grw_sum_ex (hw : ∀ p, 0 ≤ w p) (hA : 0 ≤ A) (c c' : WeightedL1 ι w) :
    ∃ β : ℝ, ∀ S : Finset ι, ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * w p ≤ β := by
  refine ⟨(1 + A) * (weightedL1Norm c + weightedL1Norm c'), fun S => ?_⟩
  have h1 : ∑ p ∈ S, |c.coeff p| * w p ≤ weightedL1Norm c :=
    c.summable.sum_le_tsum S fun p _ => mul_nonneg (abs_nonneg _) (hw p)
  have h2 : ∑ p ∈ S, |c'.coeff p| * w p ≤ weightedL1Norm c' :=
    c'.summable.sum_le_tsum S fun p _ => mul_nonneg (abs_nonneg _) (hw p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (grw_pn_abs hA _ _) (hw p)

lemma grw_sum_if {q : Prop} [Decidable q] (hβ : 0 ≤ β) (c c' : WeightedL1 ι w)
    (h : q → ∀ S : Finset ι, ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * w p ≤ β) (S : Finset ι) :
    ∑ p ∈ S, pairNorm A ((if q then c else weightedL1Zero).coeff p, (if q then c' else weightedL1Zero).coeff p) * w p ≤ β := by
  by_cases hq : q
  · simp only [ite_eq_left hq]
    exact h hq S
  · simp only [ite_eq_right hq]
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun p _ => ?_)) hβ
    have : pairNorm A ((weightedL1Zero : WeightedL1 ι w).coeff p, (weightedL1Zero : WeightedL1 ι w).coeff p) = 0 := by
      rw [pairNorm_diag]; exact abs_zero
    rw [this, zero_mul]

end Sums

/-! ### 3. The slots -/

section Book

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ : ℝ}

lemma grw_wc {n : ℕ} (σ : ℝ) (p : (Fin n → Fin M.dim) × (Fin n → LatticeSite)) : 0 ≤ pathWeight σ (pathParam p.2) :=
  (pathWeight_pathParam_pos σ p.2).le

lemma grw_wq (σ : ℝ) (p : LatticeSite × LatticeSite) : 0 ≤ quadPacketWeight σ p := (quadPacketWeight_pos σ p).le

lemma grw_cap_mono {A A' β β' : ℝ} (hA : A ≤ A') (hβ : β ≤ β') {l l' : CanonLists M σ} :
    ∀ s : Fin 7, slt_cap A' β l l' s → slt_cap A β' l l' s
  | ⟨0, _⟩ => fun h => grw_sum_mono (grw_wc σ) hA hβ h
  | ⟨1, _⟩ => fun h => grw_sum_mono (grw_wq σ) hA hβ h
  | ⟨2, _⟩ => fun h => grw_sum_mono (grw_wc σ) hA hβ h
  | ⟨3, _⟩ => fun h => grw_sum_mono (grw_wc σ) hA hβ h
  | ⟨4, _⟩ => fun h => grw_sum_mono (grw_wc σ) hA hβ h
  | ⟨5, _⟩ => fun h => grw_sum_mono (grw_wc σ) hA hβ h
  | ⟨6, _⟩ => fun h => grw_sum_mono (grw_wq σ) hA hβ h

lemma grw_cap_two {A β : ℝ} {l l' : CanonLists M σ} : ∀ s : Fin 7, slt_cap A β l l' s → slt_cap (2 * A) (2 * β) l l' s
  | ⟨0, _⟩ => fun h => grw_sum_two (grw_wc σ) h
  | ⟨1, _⟩ => fun h => grw_sum_two (grw_wq σ) h
  | ⟨2, _⟩ => fun h => grw_sum_two (grw_wc σ) h
  | ⟨3, _⟩ => fun h => grw_sum_two (grw_wc σ) h
  | ⟨4, _⟩ => fun h => grw_sum_two (grw_wc σ) h
  | ⟨5, _⟩ => fun h => grw_sum_two (grw_wc σ) h
  | ⟨6, _⟩ => fun h => grw_sum_two (grw_wq σ) h

/-- Each list has a finite norm, so that each slot has some bound. -/
lemma grw_cap_ex {A : ℝ} (hA : 0 ≤ A) (l l' : CanonLists M σ) : ∀ s : Fin 7, ∃ β, slt_cap A β l l' s
  | ⟨0, _⟩ => grw_sum_ex (grw_wc σ) hA l.P4 l'.P4
  | ⟨1, _⟩ => grw_sum_ex (grw_wq σ) hA l.I2 l'.I2
  | ⟨2, _⟩ => grw_sum_ex (grw_wc σ) hA l.P5 l'.P5
  | ⟨3, _⟩ => grw_sum_ex (grw_wc σ) hA l.I3 l'.I3
  | ⟨4, _⟩ => grw_sum_ex (grw_wc σ) hA l.P6 l'.P6
  | ⟨5, _⟩ => grw_sum_ex (grw_wc σ) hA l.I4 l'.I4
  | ⟨6, _⟩ => grw_sum_ex (grw_wq σ) hA l.J2 l'.J2

/-- All slots together are the bound `PairCap`. -/
theorem slt_cap_iff_proof {A β : ℝ} {l l' : CanonLists M σ} : PairCap A β l l' ↔ ∀ s, slt_cap A β l l' s := by
  constructor
  · intro h s
    match s with
    | ⟨0, _⟩ => exact h.P4
    | ⟨1, _⟩ => exact h.I2
    | ⟨2, _⟩ => exact h.P5
    | ⟨3, _⟩ => exact h.I3
    | ⟨4, _⟩ => exact h.P6
    | ⟨5, _⟩ => exact h.I4
    | ⟨6, _⟩ => exact h.J2
  · intro h
    exact ⟨h ⟨0, by norm_num⟩, h ⟨1, by norm_num⟩, h ⟨2, by norm_num⟩, h ⟨3, by norm_num⟩, h ⟨4, by norm_num⟩,
      h ⟨5, by norm_num⟩, h ⟨6, by norm_num⟩⟩

/-- Bounds of the slots before `s` bound the lists that are cut at `s`. -/
theorem slt_cut_cap_proof {A β : ℝ} (hβ : 0 ≤ β) {l l' : CanonLists M σ} (s : Fin 7) (hs : ∀ t < s, slt_cap A β l l' t) :
    PairCap A β (slt_cut s l) (slt_cut s l') where
  P4 := grw_sum_if hβ l.P4 l'.P4 fun h => hs ⟨0, by norm_num⟩ h
  I2 := grw_sum_if hβ l.I2 l'.I2 fun h => hs ⟨1, by norm_num⟩ h
  P5 := grw_sum_if hβ l.P5 l'.P5 fun h => hs ⟨2, by norm_num⟩ h
  I3 := grw_sum_if hβ l.I3 l'.I3 fun h => hs ⟨3, by norm_num⟩ h
  P6 := grw_sum_if hβ l.P6 l'.P6 fun h => hs ⟨4, by norm_num⟩ h
  I4 := grw_sum_if hβ l.I4 l'.I4 fun h => hs ⟨5, by norm_num⟩ h
  J2 := grw_sum_if hβ l.J2 l'.J2 fun h => hs ⟨6, by norm_num⟩ h

lemma grw_inv_if {n : ℕ} {q : Prop} [Decidable q] {c : ColorList M n σ} (hc : c.IsInvariant T) :
    ColorList.IsInvariant T (if q then c else weightedL1Zero : ColorList M n σ) := by
  by_cases hq : q
  · rw [ite_eq_left hq]; exact hc
  · rw [ite_eq_right hq]
    exact ⟨fun g r a => Finset.sum_eq_zero fun a' _ => mul_zero _, fun g r a => rfl⟩

/-- The cut lists are invariant. -/
theorem slt_cut_inv_proof {l : CanonLists M σ} (hl : l.IsInvariant T) (s : ℕ) : (slt_cut s l).IsInvariant T :=
  ⟨grw_inv_if hl.1, grw_inv_if hl.2.1, grw_inv_if hl.2.2.1, grw_inv_if hl.2.2.2.1, grw_inv_if hl.2.2.2.2⟩

/-! ### 4. Bounds for all depths -/

lemma grw_hist2 {L : ℕ} (hL : 16 ≤ L) (h : ℕ) : ((2 : ℝ) ^ h) ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 := by
  have hL1 : (16 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < (L : ℝ) ^ h := by positivity
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one hp, ← pow_mul, mul_comm h 2, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) h

lemma grw_hist1 {L : ℕ} (hL : 16 ≤ L) (h : ℕ) : (2 : ℝ) ^ h * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (grw_hist2 hL h)
  exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero

/-- One slot, when the step is a contraction up to a constant. -/
lemma grw_slot {L : ℕ} (hL : 16 ≤ L) (lists : ℕ → CanonLists M σ) (s : Fin 7) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hstep : ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A ≤ 2 ^ h → A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ x ν : ℝ,
      slt_cap A x (lists h) (lists (h + 1)) s → slt_cap 0 ν (lists h) (lists (h + 1)) s →
      slt_cap A (x / 4 + B + A * (L : ℝ) ^ (-(h : ℤ)) * D * ν) (lists (h + 1)) (lists (h + 2)) s) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ h : ℕ, slt_cap (2 ^ h) β (lists h) (lists (h + 1)) s := by
  obtain ⟨n0, hn0⟩ := grw_cap_ex (A := 0) le_rfl (lists 0) (lists 1) s
  obtain ⟨x0, hx0⟩ := grw_cap_ex (A := 1) zero_le_one (lists 0) (lists 1) s
  -- first round: the plain norm
  have h1 : ∀ h : ℕ, slt_cap 0 (|n0| + 2 * B) (lists h) (lists (h + 1)) s := fun h => by
    induction h with
    | zero => exact grw_cap_mono le_rfl (by linarith [le_abs_self n0]) s hn0
    | succ h ih =>
      refine grw_cap_mono le_rfl ?_ s (hstep h 0 le_rfl (by positivity) (by norm_num) _ _ ih ih)
      rw [zero_mul, zero_mul, zero_mul]
      linarith [abs_nonneg n0]
  -- second round: the pair norm
  obtain ⟨nu, hnu⟩ : ∃ nu : ℝ, nu = |n0| + 2 * B := ⟨_, rfl⟩
  rw [← hnu] at h1
  have hnu0 : 0 ≤ nu := by rw [hnu]; positivity
  have hE : 0 ≤ D * nu := mul_nonneg hD hnu0
  refine ⟨|x0| + 4 * (B + D * nu), by positivity, fun h => ?_⟩
  induction h with
  | zero =>
    rw [pow_zero]
    exact grw_cap_mono le_rfl (by linarith [le_abs_self x0]) s hx0
  | succ h ih =>
    have h2 := grw_cap_two s (hstep h (2 ^ h) (by positivity) le_rfl (grw_hist2 hL h) _ _ ih (h1 h))
    rw [← pow_succ'] at h2
    refine grw_cap_mono le_rfl ?_ s h2
    have h3 := mul_le_mul_of_nonneg_right (grw_hist1 hL h) hE
    rw [one_mul, ← mul_assoc] at h3
    linarith [abs_nonneg x0]

/-- **Bounds for a whole orbit of lists.** For each slot the step contracts by `1/4` up to a constant that depends on the bounds of the earlier
slots only, and up to a history term with the plain norm of the slot itself. Then all slots are bounded for all depths, in the pair norms with
the parameters `2 ^ h`. The earlier slots may be used at both depths `h` and `h + 1`. -/
theorem slt_orbit_caps_proof {L : ℕ} (hL : 16 ≤ L) (lists : ℕ → CanonLists M σ)
    (hstep : ∀ (s : Fin 7) (β : ℝ), 0 ≤ β → ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A ≤ 2 ^ h →
      A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → (∀ t < s, slt_cap A β (lists h) (lists (h + 1)) t) →
      (∀ t < s, slt_cap A β (lists (h + 1)) (lists (h + 2)) t) → ∀ x ν : ℝ, slt_cap A x (lists h) (lists (h + 1)) s →
      slt_cap 0 ν (lists h) (lists (h + 1)) s →
      slt_cap A (x / 4 + B + A * (L : ℝ) ^ (-(h : ℤ)) * D * ν) (lists (h + 1)) (lists (h + 2)) s) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ h : ℕ, PairCap (2 ^ h) β (lists h) (lists (h + 1)) := by
  have key : ∀ n : ℕ, n ≤ 7 → ∃ β : ℝ, 0 ≤ β ∧ ∀ t : Fin 7, t.val < n → ∀ h : ℕ,
      slt_cap (2 ^ h) β (lists h) (lists (h + 1)) t := fun n => by
    induction n with
    | zero => exact fun _ => ⟨0, le_rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨b, hb, hcap⟩ := ih (by omega)
      obtain ⟨B, D, hB, hD, hs⟩ := hstep ⟨n, by omega⟩ b hb
      obtain ⟨b', hb', hcap'⟩ := grw_slot hL lists ⟨n, by omega⟩ hB hD fun h A hA hA2 hA3 x nu hx hnu =>
        hs h A hA hA2 hA3 (fun t ht => grw_cap_mono hA2 le_rfl t (hcap t ht h))
          (fun t ht => grw_cap_mono (hA2.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ h))) le_rfl t (hcap t ht (h + 1)))
          x nu hx hnu
      refine ⟨max b b', hb.trans (le_max_left _ _), fun t ht h => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h1 | h1
      · exact grw_cap_mono le_rfl (le_max_left _ _) t (hcap t h1 h)
      · have h2 : t = ⟨n, by omega⟩ := Fin.ext h1
        rw [h2]
        exact grw_cap_mono le_rfl (le_max_right _ _) _ (hcap' h)
  obtain ⟨b, hb, hcap⟩ := key 7 le_rfl
  exact ⟨b, hb, fun h => slt_cap_iff_proof.mpr fun s => hcap s s.isLt h⟩

end Book

end PCMMassGap
