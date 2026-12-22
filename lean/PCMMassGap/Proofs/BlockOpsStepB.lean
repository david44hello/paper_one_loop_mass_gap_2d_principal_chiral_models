-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsStepA

/-!
# Block operators, step 1c: invariance of the class

Periodicity and symmetries of one step, the expansion `K' - D = O(|p|⁴)` and the lower bound at real momenta with absolute constants, and the
holomorphy on the strip.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-! ### Reduction to the fundamental cell -/

lemma per_int {α : Type*} {G : ℂ × ℂ → α} (h1 : ∀ z, G (z.1 + 2 * Real.pi, z.2) = G z) (h2 : ∀ z, G (z.1, z.2 + 2 * Real.pi) = G z)
    (k1 k2 : ℤ) (z : ℂ × ℂ) : G (z.1 + 2 * Real.pi * k1, z.2 + 2 * Real.pi * k2) = G z := by
  have p1 : ∀ w, Function.Periodic (fun t : ℂ => G (t, w)) (2 * Real.pi) := fun w t => h1 (t, w)
  have p2 : ∀ w, Function.Periodic (fun t : ℂ => G (w, t)) (2 * Real.pi) := fun w t => h2 (w, t)
  have a1 : G (z.1 + k1 * (2 * Real.pi), z.2 + 2 * Real.pi * k2) = G (z.1, z.2 + 2 * Real.pi * k2) := (p1 _).int_mul k1 z.1
  have a2 : G (z.1, z.2 + k2 * (2 * Real.pi)) = G (z.1, z.2) := (p2 z.1).int_mul k2 z.2
  rw [mul_comm (k1 : ℂ)] at a1
  rw [mul_comm (k2 : ℂ)] at a2
  rw [a1, a2]

lemma exists_red (x : ℝ) : ∃ k : ℤ, |x + 2 * Real.pi * k| ≤ Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨-round (x / (2 * Real.pi)), ?_⟩
  have h1 := abs_sub_round (x / (2 * Real.pi))
  have h2 : x + 2 * Real.pi * ((-round (x / (2 * Real.pi)) : ℤ) : ℝ) = 2 * Real.pi * (x / (2 * Real.pi) - round (x / (2 * Real.pi))) := by
    push_cast; field_simp; ring
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  nlinarith

lemma dZ_per (z : ℂ) : dZ (z + 2 * Real.pi) = dZ z := by
  have h : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨1, by push_cast; ring⟩
  rw [dZ, dZ, mul_add, Complex.exp_add, h, mul_one]

lemma rr_per1 (z : ℂ × ℂ) : rr (z.1 + 2 * Real.pi, z.2) = rr z := by simp only [rr, dZ_per]
lemma rr_per2 (z : ℂ × ℂ) : rr (z.1, z.2 + 2 * Real.pi) = rr z := by simp only [rr, dZ_per]

lemma cos_per (z : ℂ) : Complex.cos (z + 2 * Real.pi) = Complex.cos z := Complex.cos_add_two_pi z

lemma lapZ_per1 (z : ℂ × ℂ) : lapZ (z.1 + 2 * Real.pi, z.2) = lapZ z := by simp only [lapZ, cos_per]
lemma lapZ_per2 (z : ℂ × ℂ) : lapZ (z.1, z.2 + 2 * Real.pi) = lapZ z := by simp only [lapZ, cos_per]

/-- A property that is stable under the periods holds on the strip if it holds on the cell. -/
lemma strip_of_cell {δ : ℝ} {P : ℂ × ℂ → Prop} (h1 : ∀ z, P (z.1 + 2 * Real.pi, z.2) = P z) (h2 : ∀ z, P (z.1, z.2 + 2 * Real.pi) = P z)
    (h : ∀ z ∈ strip δ, Cell Real.pi δ z → P z) : ∀ z ∈ strip δ, P z := fun z hz => by
  obtain ⟨k1, hk1⟩ := exists_red z.1.re
  obtain ⟨k2, hk2⟩ := exists_red z.2.re
  rw [← per_int h1 h2 k1 k2 z]
  have e : ∀ (w : ℂ) (k : ℤ), (w + 2 * Real.pi * k).re = w.re + 2 * Real.pi * k ∧ (w + 2 * Real.pi * k).im = w.im := fun w k => by
    rw [show w + 2 * Real.pi * k = w + ((2 * Real.pi * k : ℝ) : ℂ) by push_cast; ring]
    simp
  have m1 : |(z.1 + 2 * Real.pi * k1).im| < δ := by rw [(e _ _).2]; exact hz.1
  have m2 : |(z.2 + 2 * Real.pi * k2).im| < δ := by rw [(e _ _).2]; exact hz.2
  exact h _ ⟨m1, m2⟩ ⟨⟨by rw [(e _ _).1]; exact hk1, by rw [(e _ _).1]; exact hk2⟩, m1.le, m2.le⟩

/-! ### Symmetries of one step -/

variable {prof : SmoothL5Profile1D}

lemma stepZ_reindex {L : ℕ} {K : ℂ × ℂ → ℂ} {z z' : ℂ × ℂ} (σ τ : ℕ × ℕ → ℕ × ℕ) (hσ : ∀ l ∈ box L, σ l ∈ box L) (hτ : ∀ l ∈ box L, τ l ∈ box L)
    (h1 : ∀ l ∈ box L, τ (σ l) = l) (h2 : ∀ l ∈ box L, σ (τ l) = l)
    (hK : ∀ l ∈ box L, K (ali L z' l) = K (ali L z (σ l))) (hb : ∀ l ∈ box L, betaZ prof L (ali L z' l) = betaZ prof L (ali L z (σ l))) :
    stepZ prof L K z' = stepZ prof L K z := by
  have e1 : (∃ l ∈ box L, K (ali L z' l) = 0) ↔ ∃ l ∈ box L, K (ali L z l) = 0 := by
    constructor
    · rintro ⟨l, hl, h⟩; exact ⟨σ l, hσ l hl, by rw [← hK l hl, h]⟩
    · rintro ⟨l, hl, h⟩; exact ⟨τ l, hτ l hl, by rw [hK _ (hτ l hl), h2 l hl, h]⟩
  have e2 : ∑ l ∈ box L, betaZ prof L (ali L z' l) / K (ali L z' l) = ∑ l ∈ box L, betaZ prof L (ali L z l) / K (ali L z l) :=
    Finset.sum_nbij' σ τ hσ hτ h1 h2 fun l hl => by rw [hK l hl, hb l hl]
  simp only [stepZ, e1, e2]

lemma betaZ_per1 {L : ℕ} (z : ℂ × ℂ) : betaZ prof L (z.1 + 2 * Real.pi, z.2) = betaZ prof L z := by simp only [betaZ, bZ_periodic_sq]
lemma betaZ_per2 {L : ℕ} (z : ℂ × ℂ) : betaZ prof L (z.1, z.2 + 2 * Real.pi) = betaZ prof L z := by simp only [betaZ, bZ_periodic_sq]
lemma betaZ_even1 {L : ℕ} (z : ℂ × ℂ) : betaZ prof L (-z.1, z.2) = betaZ prof L z := by simp only [betaZ, bZ_neg]
lemma betaZ_even2 {L : ℕ} (z : ℂ × ℂ) : betaZ prof L (z.1, -z.2) = betaZ prof L z := by simp only [betaZ, bZ_neg]

/-- The reindexing `j ↦ (j + 1) mod L` and its inverse. -/
lemma shift_index {L : ℕ} (hL : L ≠ 0) {j : ℕ} (hj : j < L) :
    (j + 1) % L < L ∧ ((j + 1) % L + (L - 1)) % L = j ∧ (j + (L - 1)) % L < L ∧ ((j + (L - 1)) % L + 1) % L = j := by
  have hL' : 0 < L := Nat.pos_of_ne_zero hL
  refine ⟨Nat.mod_lt _ hL', ?_, Nat.mod_lt _ hL', ?_⟩
  · rw [Nat.mod_add_mod, show j + 1 + (L - 1) = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rw [Nat.mod_add_mod, show j + (L - 1) + 1 = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma shift_alias {L : ℕ} (hL : L ≠ 0) {j : ℕ} (hj : j < L) (w : ℂ) :
    ∃ k : ℤ, (w + 2 * Real.pi + 2 * Real.pi * j) / L = (w + 2 * Real.pi * ((j + 1) % L : ℕ)) / L + 2 * Real.pi * k := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  by_cases h : j + 1 < L
  · refine ⟨0, ?_⟩
    rw [Nat.mod_eq_of_lt h]; push_cast; ring
  · have h' : j + 1 = L := by omega
    refine ⟨1, ?_⟩
    rw [h', Nat.mod_self]
    have h2 : (j : ℂ) = L - 1 := by rw [← h']; push_cast; ring
    rw [h2]; push_cast; field_simp; ring

/-- The reindexing `j ↦ -j mod L`, an involution. -/
lemma neg_index {L : ℕ} (hL : L ≠ 0) {j : ℕ} (hj : j < L) : (L - j) % L < L ∧ (L - (L - j) % L) % L = j := by
  have hL' : 0 < L := Nat.pos_of_ne_zero hL
  refine ⟨Nat.mod_lt _ hL', ?_⟩
  by_cases h : j = 0
  · subst h; simp
  · rw [Nat.mod_eq_of_lt (show L - j < L by omega), show L - (L - j) = j by omega, Nat.mod_eq_of_lt hj]

lemma neg_alias {L : ℕ} (hL : L ≠ 0) {j : ℕ} (hj : j < L) (w : ℂ) :
    ∃ k : ℤ, (-w + 2 * Real.pi * j) / L = -((w + 2 * Real.pi * ((L - j) % L : ℕ)) / L) + 2 * Real.pi * k := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  by_cases h : j = 0
  · subst h
    exact ⟨0, by simp; ring⟩
  · refine ⟨1, ?_⟩
    rw [Nat.mod_eq_of_lt (show L - j < L by omega), Nat.cast_sub hj.le]
    push_cast; field_simp; ring

section Symm

variable {δ CZ c : ℝ} {L : ℕ} {K : ℂ × ℂ → ℂ}

lemma step_per1 (hL : L ≠ 0) (hK : KClass δ CZ c K) (z : ℂ × ℂ) : stepZ prof L K (z.1 + 2 * Real.pi, z.2) = stepZ prof L K z := by
  have hb : ∀ l ∈ box L, l.1 < L ∧ l.2 < L := fun l hl => by simpa [box] using hl
  have key : ∀ {G : ℂ × ℂ → ℂ}, (∀ z, G (z.1 + 2 * Real.pi, z.2) = G z) → (∀ z, G (z.1, z.2 + 2 * Real.pi) = G z) → ∀ l ∈ box L,
      G (ali L (z.1 + 2 * Real.pi, z.2) l) = G (ali L z ((l.1 + 1) % L, l.2)) := fun {G} g1 g2 l hl => by
    obtain ⟨k, hk⟩ := shift_alias hL (hb l hl).1 z.1
    have := per_int g1 g2 k 0 (ali L z ((l.1 + 1) % L, l.2))
    rw [← this]; simp only [ali]; rw [hk]; simp
  refine stepZ_reindex (fun l => ((l.1 + 1) % L, l.2)) (fun l => ((l.1 + (L - 1)) % L, l.2)) (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_)
    (fun l hl => ?_) (key hK.per1 hK.per2) (key betaZ_per1 betaZ_per2)
  · have := shift_index hL (hb l hl).1
    simp only [box, Finset.mem_product, Finset.mem_range]; exact ⟨this.1, (hb l hl).2⟩
  · have := shift_index hL (hb l hl).1
    simp only [box, Finset.mem_product, Finset.mem_range]; exact ⟨this.2.2.1, (hb l hl).2⟩
  · exact Prod.ext (shift_index hL (hb l hl).1).2.1 rfl
  · exact Prod.ext (shift_index hL (hb l hl).1).2.2.2 rfl

lemma step_per2 (hL : L ≠ 0) (hK : KClass δ CZ c K) (z : ℂ × ℂ) : stepZ prof L K (z.1, z.2 + 2 * Real.pi) = stepZ prof L K z := by
  have hb : ∀ l ∈ box L, l.1 < L ∧ l.2 < L := fun l hl => by simpa [box] using hl
  have key : ∀ {G : ℂ × ℂ → ℂ}, (∀ z, G (z.1 + 2 * Real.pi, z.2) = G z) → (∀ z, G (z.1, z.2 + 2 * Real.pi) = G z) → ∀ l ∈ box L,
      G (ali L (z.1, z.2 + 2 * Real.pi) l) = G (ali L z (l.1, (l.2 + 1) % L)) := fun {G} g1 g2 l hl => by
    obtain ⟨k, hk⟩ := shift_alias hL (hb l hl).2 z.2
    have := per_int g1 g2 0 k (ali L z (l.1, (l.2 + 1) % L))
    rw [← this]; simp only [ali]; rw [hk]; simp
  refine stepZ_reindex (fun l => (l.1, (l.2 + 1) % L)) (fun l => (l.1, (l.2 + (L - 1)) % L)) (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_)
    (fun l hl => ?_) (key hK.per1 hK.per2) (key betaZ_per1 betaZ_per2)
  · have := shift_index hL (hb l hl).2
    simp only [box, Finset.mem_product, Finset.mem_range]; exact ⟨(hb l hl).1, this.1⟩
  · have := shift_index hL (hb l hl).2
    simp only [box, Finset.mem_product, Finset.mem_range]; exact ⟨(hb l hl).1, this.2.2.1⟩
  · exact Prod.ext rfl (shift_index hL (hb l hl).2).2.1
  · exact Prod.ext rfl (shift_index hL (hb l hl).2).2.2.2

lemma step_even1 (hL : L ≠ 0) (hK : KClass δ CZ c K) (z : ℂ × ℂ) : stepZ prof L K (-z.1, z.2) = stepZ prof L K z := by
  have hb : ∀ l ∈ box L, l.1 < L ∧ l.2 < L := fun l hl => by simpa [box] using hl
  have key : ∀ {G : ℂ × ℂ → ℂ}, (∀ z, G (z.1 + 2 * Real.pi, z.2) = G z) → (∀ z, G (z.1, z.2 + 2 * Real.pi) = G z) →
      (∀ z, G (-z.1, z.2) = G z) → ∀ l ∈ box L, G (ali L (-z.1, z.2) l) = G (ali L z ((L - l.1) % L, l.2)) := fun {G} g1 g2 g3 l hl => by
    obtain ⟨k, hk⟩ := neg_alias hL (hb l hl).1 z.1
    have h4 := per_int g1 g2 k 0 (-(ali L z ((L - l.1) % L, l.2)).1, (ali L z ((L - l.1) % L, l.2)).2)
    rw [← g3 (ali L z ((L - l.1) % L, l.2)), ← h4]; simp only [ali]; rw [hk]; simp
  refine stepZ_reindex (fun l => ((L - l.1) % L, l.2)) (fun l => ((L - l.1) % L, l.2)) (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_)
    (fun l hl => ?_) (key hK.per1 hK.per2 hK.even1) (key betaZ_per1 betaZ_per2 betaZ_even1)
  · simp only [box, Finset.mem_product, Finset.mem_range]; exact ⟨(neg_index hL (hb l hl).1).1, (hb l hl).2⟩
  · simp only [box, Finset.mem_product, Finset.mem_range]; exact ⟨(neg_index hL (hb l hl).1).1, (hb l hl).2⟩
  · exact Prod.ext (neg_index hL (hb l hl).1).2 rfl
  · exact Prod.ext (neg_index hL (hb l hl).1).2 rfl

lemma step_even2 (hL : L ≠ 0) (hK : KClass δ CZ c K) (z : ℂ × ℂ) : stepZ prof L K (z.1, -z.2) = stepZ prof L K z := by
  have hb : ∀ l ∈ box L, l.1 < L ∧ l.2 < L := fun l hl => by simpa [box] using hl
  have key : ∀ {G : ℂ × ℂ → ℂ}, (∀ z, G (z.1 + 2 * Real.pi, z.2) = G z) → (∀ z, G (z.1, z.2 + 2 * Real.pi) = G z) →
      (∀ z, G (z.1, -z.2) = G z) → ∀ l ∈ box L, G (ali L (z.1, -z.2) l) = G (ali L z (l.1, (L - l.2) % L)) := fun {G} g1 g2 g3 l hl => by
    obtain ⟨k, hk⟩ := neg_alias hL (hb l hl).2 z.2
    have h4 := per_int g1 g2 0 k ((ali L z (l.1, (L - l.2) % L)).1, -(ali L z (l.1, (L - l.2) % L)).2)
    rw [← g3 (ali L z (l.1, (L - l.2) % L)), ← h4]; simp only [ali]; rw [hk]; simp
  refine stepZ_reindex (fun l => (l.1, (L - l.2) % L)) (fun l => (l.1, (L - l.2) % L)) (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_)
    (fun l hl => ?_) (key hK.per1 hK.per2 hK.even2) (key betaZ_per1 betaZ_per2 betaZ_even2)
  · simp only [box, Finset.mem_product, Finset.mem_range]; exact ⟨(hb l hl).1, (neg_index hL (hb l hl).2).1⟩
  · simp only [box, Finset.mem_product, Finset.mem_range]; exact ⟨(hb l hl).1, (neg_index hL (hb l hl).2).1⟩
  · exact Prod.ext rfl (neg_index hL (hb l hl).2).2
  · exact Prod.ext rfl (neg_index hL (hb l hl).2).2

lemma step_conj (hK : KClass δ CZ c K) (z : ℂ × ℂ) :
    stepZ prof L K ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) = (starRingEnd ℂ) (stepZ prof L K z) := by
  have e1 : ∀ l, ali L ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) l = ((starRingEnd ℂ) (ali L z l).1, (starRingEnd ℂ) (ali L z l).2) := fun l => by
    simp [ali, Complex.conj_ofReal, map_ofNat]
  have e2 : ∀ w : ℂ × ℂ, betaZ prof L ((starRingEnd ℂ) w.1, (starRingEnd ℂ) w.2) = (starRingEnd ℂ) (betaZ prof L w) := fun w => by
    simp only [betaZ, bZ_conj, map_mul, map_pow]
  have e3 : ∀ l, K (ali L ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) l) = (starRingEnd ℂ) (K (ali L z l)) := fun l => by rw [e1, hK.conj]
  have e4 : ∀ l, betaZ prof L (ali L ((starRingEnd ℂ) z.1, (starRingEnd ℂ) z.2) l) = (starRingEnd ℂ) (betaZ prof L (ali L z l)) := fun l => by
    rw [e1, e2]
  simp only [stepZ, e3, e4, map_eq_zero]
  split_ifs
  · simp
  · simp [map_inv₀, map_sum, map_div₀]

end Symm

/-! ### Taylor expansion -/

lemma taylor4 {u : ℂ} (hu : ‖u‖ ≤ 5) : ‖2 - 2 * Complex.cos u - u ^ 2‖ ≤ 486 * ‖u‖ ^ 4 := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (u * Complex.I) 4
  have h2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-u * Complex.I) 4
  simp only [norm_mul, norm_neg, Complex.norm_I, mul_one] at h1 h2
  have h3 : Real.exp ‖u‖ ≤ 243 := by
    have h4 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 : Real.exp 1 ^ 5 ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_three le_rfl) 5
    calc Real.exp ‖u‖ ≤ Real.exp 5 := Real.exp_le_exp.2 hu
      _ ≤ 243 := by rw [h4]; linarith
  have h4 : 2 - 2 * Complex.cos u - u ^ 2 = -((Complex.exp (u * Complex.I) - ∑ m ∈ Finset.range 4, (u * Complex.I) ^ m / m.factorial) +
      (Complex.exp (-u * Complex.I) - ∑ m ∈ Finset.range 4, (-u * Complex.I) ^ m / m.factorial)) := by
    rw [Complex.two_cos]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [h4, norm_neg]
  refine (norm_add_le _ _).trans ?_
  have h5 : 0 ≤ ‖u‖ ^ 4 := by positivity
  nlinarith

namespace Ctx

variable {δ CZ c A : ℝ} {L : ℕ} {K : ℂ × ℂ → ℂ} (X : Ctx prof δ CZ c A L K)

include X

lemma lap_scale {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 4) (h2 : ‖z.2‖ ≤ 4) : ‖(L : ℂ) ^ 2 * lapZ (dv L z) - lapZ z‖ ≤ 972 * ns z ^ 2 := by
  have hL0 := X.L0
  have hL1 : (1 : ℝ) ≤ L := by linarith [X.Lten]
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast X.Lne
  have key : ∀ w : ℂ, ‖w‖ ≤ 4 → ‖(L : ℂ) ^ 2 * (2 - 2 * Complex.cos (w / L)) - (2 - 2 * Complex.cos w)‖ ≤ 972 * ‖w‖ ^ 4 := fun w hw => by
    have hw' : ‖w / L‖ = ‖w‖ / L := by rw [norm_div, Complex.norm_natCast]
    have a1 := taylor4 (u := w) (by linarith)
    have a2 := taylor4 (u := w / L) (by rw [hw']; exact (div_le_self (norm_nonneg _) hL1).trans (by linarith))
    have e : (L : ℂ) ^ 2 * (2 - 2 * Complex.cos (w / L)) - (2 - 2 * Complex.cos w) =
        (L : ℂ) ^ 2 * (2 - 2 * Complex.cos (w / L) - (w / L) ^ 2) - (2 - 2 * Complex.cos w - w ^ 2) := by field_simp; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have a3 : ‖(L : ℂ) ^ 2 * (2 - 2 * Complex.cos (w / L) - (w / L) ^ 2)‖ ≤ 486 * ‖w‖ ^ 4 := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      calc _ ≤ (L : ℝ) ^ 2 * (486 * (‖w‖ / L) ^ 4) := mul_le_mul_of_nonneg_left (by rw [← hw']; exact a2) (by positivity)
        _ = 486 * ‖w‖ ^ 4 / (L : ℝ) ^ 2 := by field_simp
        _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ hL1)
    linarith
  have e : (L : ℂ) ^ 2 * lapZ (dv L z) - lapZ z = ((L : ℂ) ^ 2 * (2 - 2 * Complex.cos (z.1 / L)) - (2 - 2 * Complex.cos z.1)) +
      ((L : ℂ) ^ 2 * (2 - 2 * Complex.cos (z.2 / L)) - (2 - 2 * Complex.cos z.2)) := by simp only [lapZ, dv]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (key _ h1) (key _ h2)).trans ?_)
  unfold ns
  nlinarith [mul_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg ‖z.2‖)]

/-- The constant of the expansion at zero momentum. It does not depend on the class. -/
lemma step_near (hδA : δ * (83521 + 1421 * (1 + 9 * A)) ≤ 1 / 1280) {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 4) δ z) :
    ‖stepZ prof L K z - lapZ z‖ ≤ 20000 * (250669 + 2352 * (1 + 9 * A)) * rr z ^ 2 := by
  have hA := X.hA
  have hL0 := X.L0
  have hCZ := X.hCZ
  have hz' : Cell (Real.pi + 1 / 2) (1 / 10) z := hz.mono (by linarith) (X.hδ1.trans (by norm_num))
  obtain ⟨n1, n2, n3⟩ := cell_norm hz'
  have hn := ns_nonneg z
  have him1 : |z.1.im| ≤ 1 := hz'.2.1.trans (by norm_num)
  have him2 : |z.2.im| ≤ 1 := hz'.2.2.trans (by norm_num)
  have hF := X.F_lower hδA hz
  have hF0 : FZ prof L K z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hF)
  obtain ⟨k1, k2⟩ := X.K_dv hz'
  have hlap : ‖lapZ z‖ ≤ 48 * ns z := by
    have := norm_lapZ_le ((le_abs_self _).trans him1) ((le_abs_self _).trans him2)
    linarith [rr_le_ns z him1 him2]
  have hSig : ‖(1 : ℂ) + SigZ prof L K z‖ ≤ 1 + 9 * A := (norm_add_le _ _).trans (by rw [norm_one]; linarith [X.Sig_bound hz'])
  set κ := (L : ℂ) ^ 2 * K (dv L z) with hκ
  have hκn : ‖κ‖ ≤ 49 * ns z := by rw [hκ, norm_mul, norm_pow, Complex.norm_natCast]; exact k1
  have T1 : ‖(L : ℂ) ^ 2 * (K (dv L z) - lapZ (dv L z))‖ ≤ ns z ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hw := X.mem_strip (X.dv_small hz'.2.1 hz'.2.2).1 (X.dv_small hz'.2.1 hz'.2.2).2
    have h1 := X.hK.near _ hw
    have h2 : rr (dv L z) ^ 2 ≤ (16 * ns z / (L : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (rr_nonneg _) k2 2
    calc _ ≤ (L : ℝ) ^ 2 * (CZ * (16 * ns z / (L : ℝ) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hCZ.le)) (by positivity)
      _ = 256 * CZ / (L : ℝ) ^ 2 * ns z ^ 2 := by field_simp; ring
      _ ≤ 1 * ns z ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]; linarith [X.hL.near]
      _ = _ := one_mul _
  have T2 := X.lap_scale n1 n2
  have T3 : ‖lapZ z * (1 - betaZ prof L (dv L z))‖ ≤ 48 * ns z * (5202 * ns z) := by
    rw [norm_mul, norm_sub_rev]; exact mul_le_mul hlap (X.beta_near hz').2 (norm_nonneg _) (by positivity)
  have T4 : ‖lapZ z * κ * (1 + SigZ prof L K z)‖ ≤ 48 * ns z * (49 * ns z) * (1 + 9 * A) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hlap hκn (norm_nonneg _) (by positivity)) hSig (norm_nonneg _) (by positivity)
  have e : stepZ prof L K z - lapZ z = ((L : ℂ) ^ 2 * (K (dv L z) - lapZ (dv L z)) + ((L : ℂ) ^ 2 * lapZ (dv L z) - lapZ z) +
      lapZ z * (1 - betaZ prof L (dv L z)) - lapZ z * κ * (1 + SigZ prof L K z)) / FZ prof L K z := by
    rw [X.step_eq hz, ← hκ, eq_div_iff hF0, sub_mul, div_mul_cancel₀ _ hF0]
    conv_lhs => rw [FZ, ← hκ]
    rw [hκ]; ring
  have hnum := (norm_sub_le ((L : ℂ) ^ 2 * (K (dv L z) - lapZ (dv L z)) + ((L : ℂ) ^ 2 * lapZ (dv L z) - lapZ z) +
      lapZ z * (1 - betaZ prof L (dv L z))) (lapZ z * κ * (1 + SigZ prof L K z))).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add T1 T2)) T3)) T4)
  have hns : ns z ^ 2 ≤ 625 * rr z ^ 2 := by
    have h1 := ns_le_rr z him1 him2 hz'.1.1 hz'.1.2
    have h2 := pow_le_pow_left₀ hn h1 2
    linarith [show (25 * rr z) ^ 2 = 625 * rr z ^ 2 by ring]
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  have hB : 0 ≤ 250669 + 2352 * (1 + 9 * A) := by positivity
  calc _ ≤ _ := hnum
    _ = (250669 + 2352 * (1 + 9 * A)) * ns z ^ 2 := by ring
    _ ≤ (250669 + 2352 * (1 + 9 * A)) * (625 * rr z ^ 2) := mul_le_mul_of_nonneg_left hns hB
    _ = 20000 * (250669 + 2352 * (1 + 9 * A)) * rr z ^ 2 * (1 / 32) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)

omit X in
lemma lapR_bounds {p : ℝ × ℝ} (h1 : |p.1| ≤ Real.pi) (h2 : |p.2| ≤ Real.pi) :
    2 / 5 * (p.1 ^ 2 + p.2 ^ 2) ≤ lapR p ∧ lapR p ≤ p.1 ^ 2 + p.2 ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have a : 1 / 5 ≤ 2 / Real.pi ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have b1 := Real.cos_le_one_sub_mul_cos_sq h1
  have b2 := Real.cos_le_one_sub_mul_cos_sq h2
  have c1 := Real.one_sub_sq_div_two_le_cos (x := p.1)
  have c2 := Real.one_sub_sq_div_two_le_cos (x := p.2)
  unfold lapR
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg p.1), mul_le_mul_of_nonneg_right a (sq_nonneg p.2)]
  · linarith

/-- The lower bound at real momenta, with a constant that does not depend on the class. -/
lemma step_lower_cell {p : ℝ × ℝ} (h1 : |p.1| ≤ Real.pi) (h2 : |p.2| ≤ Real.pi) :
    1 / (5 * (83521 + 1421 * (1 + 9 * A))) * lapR p ≤ (stepZ prof L K ((p.1 : ℂ), (p.2 : ℂ))).re := by
  have hA := X.hA
  have hL0 := X.L0
  have hL1 : (1 : ℝ) ≤ L := by linarith [X.Lten]
  have hpi := Real.pi_lt_d2
  have hz : Cell (Real.pi + 1 / 4) δ ((p.1 : ℂ), (p.2 : ℂ)) :=
    ⟨⟨by simp only [Complex.ofReal_re]; linarith, by simp only [Complex.ofReal_re]; linarith⟩, by simpa using X.hδ.le, by simpa using X.hδ.le⟩
  have hz' : Cell (Real.pi + 1 / 2) (1 / 10) ((p.1 : ℂ), (p.2 : ℂ)) := hz.mono (by linarith) (X.hδ1.trans (by norm_num))
  obtain ⟨f, hf, hf1⟩ := X.F_real (p := p) (by linarith) (by linarith)
  have hf2 : f ≤ 83521 + 1421 * (1 + 9 * A) := by
    have := X.F_bound hz'
    rw [hf, Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  set q : ℝ × ℝ := (p.1 / L, p.2 / L) with hq
  have e1 : dv L ((p.1 : ℂ), (p.2 : ℂ)) = ((q.1 : ℂ), (q.2 : ℂ)) := by simp [dv, hq]
  obtain ⟨k, hk, _, hk0⟩ := X.K_real q
  have hq1 : |q.1| ≤ Real.pi := by
    simp only [hq, abs_div, Nat.abs_cast]; exact (div_le_self (abs_nonneg _) hL1).trans h1
  have hq2 : |q.2| ≤ Real.pi := by
    simp only [hq, abs_div, Nat.abs_cast]; exact (div_le_self (abs_nonneg _) hL1).trans h2
  obtain ⟨l1, l2⟩ := lapR_bounds hq1 hq2
  obtain ⟨_, l4⟩ := lapR_bounds h1 h2
  have hs : q.1 ^ 2 + q.2 ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / (L : ℝ) ^ 2 := by simp only [hq]; field_simp
  have hp20 : p.1 ^ 2 + p.2 ^ 2 ≤ 20 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at *
    nlinarith [Real.pi_pos]
  have hsmall : CZ * lapR q ≤ 1 / 2 := by
    have h3 : lapR q ≤ 20 / (L : ℝ) ^ 2 := l2.trans (by rw [hs]; exact div_le_div_of_nonneg_right hp20 (by positivity))
    calc CZ * lapR q ≤ CZ * (20 / (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h3 X.hCZ.le
      _ = 20 * CZ / (L : ℝ) ^ 2 := by ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [X.hL.near, X.hCZ]
  have hnear : lapR q / 2 ≤ k := by
    have hw : ((q.1 : ℂ), (q.2 : ℂ)) ∈ strip δ := ⟨by simpa using X.hδ, by simpa using X.hδ⟩
    have h3 := X.hK.near _ hw
    rw [hk, lapZ_ofReal, rr_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
    have h4 := (abs_le.1 h3).1
    nlinarith [lapR_nonneg q]
  have e2 : stepZ prof L K ((p.1 : ℂ), (p.2 : ℂ)) = (((L : ℝ) ^ 2 * k / f : ℝ) : ℂ) := by
    rw [X.step_eq hz, e1, hk, hf]; push_cast; rfl
  rw [e2, Complex.ofReal_re, le_div_iff₀ (by linarith)]
  have h5 : lapR p / 5 ≤ (L : ℝ) ^ 2 * k := by
    have h6 : (L : ℝ) ^ 2 * (2 / 5 * (q.1 ^ 2 + q.2 ^ 2)) = 2 / 5 * (p.1 ^ 2 + p.2 ^ 2) := by rw [hs]; field_simp
    have h7 : (L : ℝ) ^ 2 * (2 / 5 * (q.1 ^ 2 + q.2 ^ 2) / 2) ≤ (L : ℝ) ^ 2 * k := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hB : 0 < 83521 + 1421 * (1 + 9 * A) := by positivity
  calc _ ≤ 1 / (5 * (83521 + 1421 * (1 + 9 * A))) * lapR p * (83521 + 1421 * (1 + 9 * A)) :=
        mul_le_mul_of_nonneg_left hf2 (mul_nonneg (by positivity) (lapR_nonneg p))
    _ = lapR p / 5 := by field_simp
    _ ≤ _ := h5

/-- Holomorphy on the cell. -/
lemma step_diffAt_cell (hδA : δ * (83521 + 1421 * (1 + 9 * A)) ≤ 1 / 1280) {z : ℂ × ℂ} (hz : z ∈ strip δ)
    (h1 : |z.1.re| < Real.pi + 1 / 4) (h2 : |z.2.re| < Real.pi + 1 / 4) : DifferentiableAt ℂ (stepZ prof L K) z := by
  have hz0 : Cell (Real.pi + 1 / 4) δ z := ⟨⟨h1.le, h2.le⟩, hz.1.le, hz.2.le⟩
  have hz' : Cell (Real.pi + 1 / 2) (1 / 10) z := hz0.mono (by linarith) (X.hδ1.trans (by norm_num))
  have hF := X.F_lower hδA hz0
  have hF0 : FZ prof L K z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hF)
  have hU : {w : ℂ × ℂ | |w.1.re| < Real.pi + 1 / 4} ∩ {w | |w.2.re| < Real.pi + 1 / 4} ∩ strip δ ∈ nhds z :=
    (((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))).inter (isOpen_strip δ)).mem_nhds ⟨⟨h1, h2⟩, hz⟩
  have heq : stepZ prof L K =ᶠ[nhds z] fun w => (L : ℂ) ^ 2 * K (dv L w) / FZ prof L K w := by
    filter_upwards [hU] with w hw
    exact X.step_eq ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.1.le, hw.2.2.le⟩
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hdv : DifferentiableAt ℂ (dv L) z := by unfold dv; fun_prop
  have h3 : DifferentiableAt ℂ (fun z => K (dv L z)) z :=
    (X.K_diffAt (X.mem_strip (X.dv_small hz'.2.1 hz'.2.2).1 (X.dv_small hz'.2.1 hz'.2.2).2)).comp z hdv
  exact diffAt_div (h3.const_mul _) (X.F_diffAt hz') hF0

end Ctx

/-- Holomorphy at a point follows from holomorphy at a translate by periods. -/
lemma diffAt_of_per {G : ℂ × ℂ → ℂ} (h1 : ∀ z, G (z.1 + 2 * Real.pi, z.2) = G z) (h2 : ∀ z, G (z.1, z.2 + 2 * Real.pi) = G z)
    (k1 k2 : ℤ) {z : ℂ × ℂ} (h : DifferentiableAt ℂ G (z.1 + 2 * Real.pi * k1, z.2 + 2 * Real.pi * k2)) : DifferentiableAt ℂ G z := by
  have e : G = fun w => G (w.1 + 2 * Real.pi * k1, w.2 + 2 * Real.pi * k2) := funext fun w => (per_int h1 h2 k1 k2 w).symm
  rw [e]
  exact DifferentiableAt.comp z (f := fun w : ℂ × ℂ => (w.1 + 2 * Real.pi * k1, w.2 + 2 * Real.pi * k2)) h (by fun_prop)

end BKer

end PCMMassGap
