-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldScale30B
public import PCMMassGap.Proofs.SectionThreeReserveTorus30B
public import PCMMassGap.Proofs.SectionThreeReserveStack30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsRow30B
import Mathlib

/-!
# Section 3, the gas of one step: size of the tails of the kinetic energies

The coefficients of `GasData.pairPart` for the kernels of `GasData.tailModels`: at least one of the two images lies
beyond the numerical range, so the kernel bound `exp(-m_op d)` pays for the load of the letter.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Folded kernels and the coefficients of a pair of sites -/

/-- Total size of the coefficients of `GasData.pairPart` at `J`. -/
noncomputable def envoCoef {n n' : ℕ} [NeZero n] (k₁ k₂ : TorusSite n → ℝ) (site : TorusSite n → TorusSite n')
    (J : Finset (TorusSite n')) : ℝ :=
  ∑ y, ∑ z, if ({site y, site z} : Finset (TorusSite n')) = J then
    |StepModel.rowWeight ^ 2 / 2 * (k₁ y * k₁ z - k₂ y * k₂ z)| else 0

lemma envoCoef_nonneg {n n' : ℕ} [NeZero n] (k₁ k₂ : TorusSite n → ℝ) (site : TorusSite n → TorusSite n')
    (J : Finset (TorusSite n')) : 0 ≤ envoCoef k₁ k₂ site J := by
  unfold envoCoef
  exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => by split_ifs <;> positivity

/-- A weighted row bound of a function gives decay of its folding. -/
lemma envo_fold_decay {n : ℕ} [NeZero n] {A : LatticeSite → ℝ} {μ C : ℝ} (hμ : 0 ≤ μ) (x : LatticeSite)
    (h : ∀ S : Finset LatticeSite, ∑ z ∈ S, |A z| * Real.exp (μ * latDist x z) ≤ C) (y : TorusSite n) :
    |foldT n A y| ≤ C * Real.exp (-(μ * torusSiteDist n (projTorus n x) y)) := by
  have h1 := foldT_weighted (n := n) (A := A)
    (w := fun y => Real.exp (μ * torusSiteDist n (projTorus n x) y)) (fun _ => (Real.exp_pos _).le) (C := C)
    fun S => (Finset.sum_le_sum fun z _ => by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have h2 := torusL1Dist_projTorus_le (n := n) x z
      rw [torusL1Dist_eq_cast] at h2
      exact mul_le_mul_of_nonneg_left h2 hμ).trans (h S)
  have h2 := (Finset.single_le_sum (f := fun y => |foldT n A y| * Real.exp (μ * torusSiteDist n (projTorus n x) y))
    (fun y _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ y)).trans h1
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h2

/-- **Two cuts of one folded kernel.** If the cuts differ only beyond the distance `ρ`, the difference of the two foldings
is small, and it decays. -/
lemma envo_fold_diff {n : ℕ} [NeZero n] {A : LatticeSite → ℝ} {μ C ρ : ℝ} (hμ : 0 ≤ μ) (x : LatticeSite)
    (h : ∀ S : Finset LatticeSite, ∑ z ∈ S, |A z| * Real.exp (μ * latDist x z) ≤ C) (cut₁ cut₂ : LatticeSite → Prop)
    (hcut : ∀ z, ¬(cut₁ z ↔ cut₂ z) → ρ ≤ latDist x z) (y : TorusSite n) :
    |foldT n (fun p => if cut₁ p then A p else 0) y| ≤ C * Real.exp (-(μ * torusSiteDist n (projTorus n x) y)) ∧
    |foldT n (fun p => if cut₁ p then A p else 0) y - foldT n (fun p => if cut₂ p then A p else 0) y| ≤
      C * Real.exp (-(μ / 2 * ρ)) * Real.exp (-(μ / 2 * torusSiteDist n (projTorus n x) y)) := by
  have hA : AbsLe A C := AbsLe.of_exp hμ (latDist_nonneg' x) h
  constructor
  · refine envo_fold_decay hμ x (fun S => (Finset.sum_le_sum fun z _ => ?_).trans (h S)) y
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  · rw [foldT_sub (AbsLe.of_cut (cut := cut₁) hA) (AbsLe.of_cut (cut := cut₂) hA)]
    refine envo_fold_decay (by positivity) x (fun S => ?_) y
    calc ∑ z ∈ S, |(if cut₁ z then A z else 0) - (if cut₂ z then A z else 0)| * Real.exp (μ / 2 * latDist x z)
        ≤ ∑ z ∈ S, |A z| * Real.exp (μ * latDist x z) * Real.exp (-(μ / 2 * ρ)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : cut₁ z ↔ cut₂ z
          · have h0 : (if cut₁ z then A z else 0) - (if cut₂ z then A z else 0) = 0 := by
              by_cases h1 : cut₁ z
              · rw [ite_eq_left h1, ite_eq_left (hz.mp h1), sub_self]
              · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hz.mpr h2), sub_self]
            rw [h0, abs_zero, zero_mul]; positivity
          · have h1 : |(if cut₁ z then A z else 0) - (if cut₂ z then A z else 0)| ≤ |A z| := by
              by_cases h1 : cut₁ z <;> by_cases h2 : cut₂ z <;> simp [h1, h2]
            have h2 := mul_le_mul_of_nonneg_left (hcut z hz) (by positivity : 0 ≤ μ / 2)
            rw [mul_assoc, ← Real.exp_add]
            refine mul_le_mul h1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
            linarith
      _ ≤ C * Real.exp (-(μ / 2 * ρ)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h S) (Real.exp_pos _).le

/-- **Size of the coefficients at `J`**, for kernels that decay and a difference that is small. Here `d` is the distance
from the row to the sites of `J`. -/
lemma envo_coef_le {n n' : ℕ} [NeZero n] {k₁ k₂ : TorusSite n → ℝ} {site : TorusSite n → TorusSite n'}
    (hs : Function.Injective site) {C ε ν : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (d : TorusSite n' → ℕ)
    (h₁ : ∀ y, |k₁ y| ≤ C * Real.exp (-(ν * d (site y)))) (h₂ : ∀ y, |k₂ y| ≤ C * Real.exp (-(ν * d (site y))))
    (h₁₂ : ∀ y, |k₁ y - k₂ y| ≤ C * ε * Real.exp (-(ν * d (site y)))) (J : Finset (TorusSite n')) :
    envoCoef k₁ k₂ site J ≤ C ^ 2 * ε * Real.exp (-(ν * (∑ w ∈ J, d w : ℕ))) ∧
      (envoCoef k₁ k₂ site J ≠ 0 → J.card ≤ 2) := by
  set P : Finset (TorusSite n × TorusSite n) :=
    Finset.univ.filter fun p => ({site p.1, site p.2} : Finset (TorusSite n')) = J with hP
  have hform : envoCoef k₁ k₂ site J =
      ∑ p ∈ P, |StepModel.rowWeight ^ 2 / 2 * (k₁ p.1 * k₁ p.2 - k₂ p.1 * k₂ p.2)| := by
    unfold envoCoef
    rw [hP, Finset.sum_filter]
    exact (Fintype.sum_prod_type fun p : TorusSite n × TorusSite n =>
      if ({site p.1, site p.2} : Finset (TorusSite n')) = J then
        |StepModel.rowWeight ^ 2 / 2 * (k₁ p.1 * k₁ p.2 - k₂ p.1 * k₂ p.2)| else 0).symm
  rcases P.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · rw [hform, h0, Finset.sum_empty]
    exact ⟨by positivity, fun h => absurd rfl h⟩
  have hJ : J.card ≤ 2 := by
    rw [← (Finset.mem_filter.mp hp₀).2]; exact Finset.card_le_two
  refine ⟨?_, fun _ => hJ⟩
  -- at most four pairs
  have hcard : P.card ≤ 4 := by
    have h1 : P ⊆ (Finset.univ.filter fun y => site y ∈ J) ×ˢ (Finset.univ.filter fun y => site y ∈ J) := by
      intro p hp
      have h2 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, ← h2]
      simp
    have h2 : (Finset.univ.filter fun y => site y ∈ J).card ≤ J.card :=
      Finset.card_le_card_of_injOn site (fun y hy => (Finset.mem_filter.mp hy).2) fun _ _ _ _ h => hs h
    calc P.card ≤ _ := Finset.card_le_card h1
      _ ≤ 2 * 2 := by rw [Finset.card_product]; exact Nat.mul_le_mul (h2.trans hJ) (h2.trans hJ)
  have hterm : ∀ p ∈ P, |StepModel.rowWeight ^ 2 / 2 * (k₁ p.1 * k₁ p.2 - k₂ p.1 * k₂ p.2)| ≤
      C ^ 2 * ε * Real.exp (-(ν * (∑ w ∈ J, d w : ℕ))) / 4 := by
    intro p hp
    have h2 := (Finset.mem_filter.mp hp).2
    have h3 : ∑ w ∈ J, d w ≤ d (site p.1) + d (site p.2) := by
      rw [← h2]
      by_cases h4 : site p.1 = site p.2
      · rw [h4]; simp
      · rw [Finset.sum_pair h4]
    set e₁ := Real.exp (-(ν * d (site p.1)))
    set e₂ := Real.exp (-(ν * d (site p.2)))
    have he₁ : 0 < e₁ := Real.exp_pos _
    have he₂ : 0 < e₂ := Real.exp_pos _
    have h4 : e₁ * e₂ ≤ Real.exp (-(ν * (∑ w ∈ J, d w : ℕ))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h5 : ((∑ w ∈ J, d w : ℕ) : ℝ) ≤ d (site p.1) + d (site p.2) := by exact_mod_cast h3
      have := mul_le_mul_of_nonneg_left h5 hν
      linarith
    have h5 : |k₁ p.1 * k₁ p.2 - k₂ p.1 * k₂ p.2| ≤ 2 * (C ^ 2 * ε) * (e₁ * e₂) := by
      calc |k₁ p.1 * k₁ p.2 - k₂ p.1 * k₂ p.2|
          = |(k₁ p.1 - k₂ p.1) * k₁ p.2 + k₂ p.1 * (k₁ p.2 - k₂ p.2)| := by congr 1; ring
        _ ≤ |k₁ p.1 - k₂ p.1| * |k₁ p.2| + |k₂ p.1| * |k₁ p.2 - k₂ p.2| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul]
        _ ≤ C * ε * e₁ * (C * e₂) + C * e₁ * (C * ε * e₂) := by
            refine add_le_add (mul_le_mul (h₁₂ _) (h₁ _) (abs_nonneg _) (by positivity))
              (mul_le_mul (h₂ _) (h₁₂ _) (abs_nonneg _) (by positivity))
        _ = _ := by ring
    rw [abs_mul, StepModel.rowWeight_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8 / 2)]
    have h6 : 0 ≤ C ^ 2 * ε := by positivity
    have h7 := mul_le_mul_of_nonneg_left h4 h6
    have h8 : 0 ≤ C ^ 2 * ε * (e₁ * e₂) := by positivity
    linarith
  rw [hform]
  have hX : 0 ≤ C ^ 2 * ε * Real.exp (-(ν * (∑ w ∈ J, d w : ℕ))) / 4 := by positivity
  calc _ ≤ P.card • (C ^ 2 * ε * Real.exp (-(ν * (∑ w ∈ J, d w : ℕ))) / 4) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ 4 * (C ^ 2 * ε * Real.exp (-(ν * (∑ w ∈ J, d w : ℕ))) / 4) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hX
    _ = _ := by ring

/-! ### 2. The load is paid by the distance -/

lemma envo_sum_image_le {α β : Type*} [DecidableEq β] (J : Finset α) (φ : α → β) (g : β → ℕ) :
    ∑ Y ∈ J.image φ, g Y ≤ ∑ w ∈ J, g (φ w) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases h : φ a ∈ s.image φ
    · rw [Finset.insert_eq_of_mem h]; exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert h]; exact Nat.add_le_add_left ih _

section Load

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma envo_starLoad_le (x : TorusSite m) (J : Finset (TorusSite m)) {S : ℕ}
    (hJ : J.card ≤ 2) (hS : ∑ Y ∈ J, torusSiteDist m x Y ≤ S) :
    (𝒟.starLoad m x J : ℝ) ≤ 9 + 2 * S / 𝒟.R' := by
  unfold GasData.starLoad
  push_cast
  have h1 : ∑ Y ∈ J, (2 * ((torusSiteDist m x Y / 𝒟.R' : ℕ) : ℝ) + 4) ≤
      2 * (∑ Y ∈ J, (torusSiteDist m x Y : ℝ)) / 𝒟.R' + 4 * J.card := by
    calc _ ≤ ∑ Y ∈ J, (2 * ((torusSiteDist m x Y : ℝ) / 𝒟.R') + 4) := Finset.sum_le_sum fun Y _ => by
          have := Nat.cast_div_le (α := ℝ) (m := torusSiteDist m x Y) (n := 𝒟.R')
          linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJ
  have h3 : 2 * (∑ Y ∈ J, (torusSiteDist m x Y : ℝ)) / 𝒟.R' ≤ 2 * S / 𝒟.R' := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : (∑ Y ∈ J, (torusSiteDist m x Y : ℝ)) ≤ S := by exact_mod_cast hS
    linarith
  linarith

variable {𝒟}

/-- The arithmetic of a tail: `ε` is the gain from the range, `X` the length of a winding, `S` the distance of the sites
that are read. -/
lemma envo_tail_num {A₀ c : ℝ} {n : ℕ} (h : 𝒟.EnvoNums A₀ c n) (hb : 0 < 𝒟.b) (hR' : 0 < 𝒟.R')
    {A C e ε ν k S X : ℝ} {load : ℕ} (hA : |A| * (C ^ 2 * e) ≤ A₀)
    (hε : ε ≤ e * (Real.exp (-(c * 𝒟.R)) * Real.exp (-(c / 4 * X)))) (hν : c / 2 ≤ ν) (hS : 0 ≤ S)
    (hload : (load : ℝ) ≤ 10 + (2 * S + X) / 𝒟.R') (hX : 0 ≤ X) (hk0 : 0 ≤ k)
    (hk : k ≤ C ^ 2 * ε * Real.exp (-(ν * S))) : A * (𝒟.R : ℝ) ^ n * (𝒟.b * k) ≤ 𝒟.tiny load := by
  set w : ℝ := (𝒟.R : ℝ) ^ (3 / 4 : ℝ) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR'0 : (0 : ℝ) < 𝒟.R' := by exact_mod_cast hR'
  have hRn : (0 : ℝ) ≤ (𝒟.R : ℝ) ^ n := by positivity
  have hrate : w / 𝒟.R' ≤ c / 4 := by
    rw [div_le_iff₀ hR'0]; have := h.rate; linarith
  have hfin : (load : ℝ) * w ≤ 20 * w + c / 4 * X + ν * S := by
    calc (load : ℝ) * w ≤ (10 + (2 * S + X) / 𝒟.R') * w := mul_le_mul_of_nonneg_right hload hw0
      _ = 10 * w + (2 * S + X) * (w / 𝒟.R') := by ring
      _ ≤ 10 * w + (2 * S + X) * (c / 4) := by gcongr
      _ ≤ _ := by nlinarith
  set E := Real.exp (-(c * 𝒟.R)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  calc A * (𝒟.R : ℝ) ^ n * (𝒟.b * k) ≤ |A| * (𝒟.R : ℝ) ^ n * (𝒟.b * k) := by
        have := le_abs_self A; gcongr
    _ ≤ |A| * (𝒟.R : ℝ) ^ n * (𝒟.b * (C ^ 2 * (e * (E * Real.exp (-(c / 4 * X)))) * Real.exp (-(ν * S)))) := by
        gcongr
        exact hk.trans (by gcongr)
    _ = 𝒟.b * (|A| * (C ^ 2 * e) * (𝒟.R : ℝ) ^ n) * E * (Real.exp (-(c / 4 * X)) * Real.exp (-(ν * S))) := by ring
    _ ≤ 𝒟.b * (A₀ * (𝒟.R : ℝ) ^ n) * E * (Real.exp (-(c / 4 * X)) * Real.exp (-(ν * S))) := by gcongr
    _ ≤ Real.exp (-(20 * w)) * (Real.exp (-(c / 4 * X)) * Real.exp (-(ν * S))) :=
        mul_le_mul_of_nonneg_right h.tail (by positivity)
    _ = Real.exp (-(20 * w + c / 4 * X + ν * S)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 𝒟.tiny load := Real.exp_le_exp.mpr (neg_le_neg hfin)

end Load

/-! ### 3. The two tails -/

/-- Constants of the tails: `A₀` and the rate `c`. -/
noncomputable def envoTailA (A : ℝ) (L : ℕ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  |A| * (opC fam ^ 2 * Real.exp fam.m_op)

noncomputable def envoTailC (L : ℕ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  fam.m_op / (8000 * L)

lemma envo_kernelRange_ge (R : ℕ) : (R : ℝ) / 1000 - 1 ≤ kernelRange R := by
  unfold kernelRange
  have h : R < 1000 * (R / 1000 + 1) := by omega
  have h1 : (R : ℝ) < 1000 * (((R / 1000 : ℕ) : ℝ) + 1) := by exact_mod_cast h
  linarith

/-- The gain from the range pays for the powers of the scales and for a winding. -/
lemma envo_range_gain {μ L R m : ℝ} (hμ : 0 < μ) (hL : 1 ≤ L) (hR : 0 ≤ R) (hm : 64 * R ≤ m) :
    μ / (8000 * L) * R ≤ μ / 2 * ((R / 1000 - 1) / L) + μ ∧ μ / (8000 * L) * R ≤ μ / 2 * (R / 1000 - 1) + μ ∧
      μ / (8000 * L) * R + μ / (8000 * L) / 4 * m ≤ μ / 2 * (m / 4) := by
  have hL0 : 0 < L := by linarith
  have h1 : μ / (8000 * L) = μ / L / 8000 := by field_simp
  have h2 : 0 < μ / L := by positivity
  have h3 : μ / L ≤ μ := div_le_self hμ.le hL
  have h4 : μ / L * R ≤ μ * R := mul_le_mul_of_nonneg_right h3 hR
  have h5 : μ / 2 * ((R / 1000 - 1) / L) = μ / L * R / 2000 - μ / L / 2 := by
    field_simp; ring
  have h6 : 0 ≤ μ / L * R := by positivity
  have hm0 : 0 ≤ m := by linarith
  have h7 : μ / L * m ≤ μ * m := mul_le_mul_of_nonneg_right h3 hm0
  have h8 : μ * (64 * R) ≤ μ * m := mul_le_mul_of_nonneg_left hm hμ.le
  have h9 : 0 ≤ μ * R := by positivity
  rw [h1, h5]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Size of an input tail.** -/
theorem envo_inTail_coef (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (n : ℕ) (A : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (f : FineRow m 𝒟.L) (J : Finset (TorusSite (m * 𝒟.L))) (far : Bool),
        A * (𝒟.R : ℝ) ^ n * (𝒟.b * envoCoef ((𝒟.tailModels m far).1.kerX m f.2) ((𝒟.tailModels m far).2.kerX m f.2)
          (fineTurn m 𝒟.L f.1) J) ≤ 𝒟.tiny (𝒟.baseLoad m (.inTail f J far)) := by
  refine ((gas_nums M hM T ch K d0 σ 0 (fun _ _ => 1)).and (envo_nums M hM T ch K d0 σ n (envoTailA A) envoTailC
    fun L fam hL => div_pos fam.hm_op (by positivity))).mono fun 𝒟 h m _ hm f J far => ?_
  obtain ⟨h1, h2⟩ := h
  have hR1 : (1 : ℝ) ≤ 𝒟.R := h1.one_le_A.trans h1.A_le_R
  have hR' : 0 < 𝒟.R' := by
    have := h1.one_le_A.trans h1.A_le_R'
    exact_mod_cast (by linarith : (0 : ℝ) < 𝒟.R')
  have hμ : 0 < 𝒟.fam.m_op := 𝒟.fam.hm_op
  have hL1 : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast NeZero.one_le
  have hm64 : 64 * (𝒟.R : ℝ) ≤ m := by exact_mod_cast (h2.per m hm).2
  obtain ⟨g1, g2, g3⟩ := envo_range_gain (R := 𝒟.R) hμ hL1 (by linarith) hm64
  have hmL : (m : ℝ) ≤ m * 𝒟.L := le_mul_of_one_le_right (Nat.cast_nonneg _) hL1
  have hkr : (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R := by
    exact_mod_cast (show kernelRange 𝒟.R ≤ 𝒟.R from Nat.div_le_self _ _)
  set C := opC 𝒟.fam with hCdef
  have hC : 0 ≤ C := (opC_pos 𝒟.fam).le
  -- the lattice kernel
  set x := liftSite f.2.2 with hx
  have hrow : ∀ S : Finset LatticeSite, ∑ z ∈ S, |𝒟.fam.X_ker 𝒟.h (f.2.1, x) z| *
      Real.exp (𝒟.fam.m_op * latDist x z) ≤ C := fun S =>
    (X_ker_row 𝒟.fam 𝒟.h f.2.1 x S).trans (StepModel.opC_half 𝒟.model)
  -- the distance from the row
  set d : TorusSite (m * 𝒟.L) → ℕ := fun w => torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L f.1 f.2.2) w with hd
  have hdy : ∀ y, d (fineTurn m 𝒟.L f.1 y) = torusSiteDist (m * 𝒟.L) (projTorus (m * 𝒟.L) x) y := fun y => by
    rw [hd, hx, projTorus_lift]; exact torusSiteDist_squareAct _ _ _ _
  have hinj : Function.Injective (fineTurn m 𝒟.L f.1) := fun y y' hyy => by
    have h3 : torusSiteDist (m * 𝒟.L) (fineTurn m 𝒟.L f.1 y) (fineTurn m 𝒟.L f.1 y') = torusSiteDist (m * 𝒟.L) y y' :=
      torusSiteDist_squareAct _ _ _ _
    rw [hyy, torusSiteDist_self] at h3
    have h4 := h3.symm
    unfold torusSiteDist at h4
    exact Prod.ext (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_right h4))
      (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_left h4))
  -- the coefficients for a difference beyond `ρ`
  have key : ∀ (c₁ c₂ : ℝ → Prop) (ρ : ℝ), (∀ r : ℝ, ¬(c₁ r ↔ c₂ r) → ρ ≤ r) →
      let k := envoCoef ((𝒟.cutModel c₁).kerX m f.2) ((𝒟.cutModel c₂).kerX m f.2) (fineTurn m 𝒟.L f.1) J
      k ≤ C ^ 2 * Real.exp (-(𝒟.fam.m_op / 2 * ρ)) * Real.exp (-(𝒟.fam.m_op / 2 * (∑ w ∈ J, d w : ℕ))) ∧
        (k ≠ 0 → J.card ≤ 2) := by
    intro c₁ c₂ ρ hρ
    have e1 := fun y => envo_fold_diff (n := m * 𝒟.L) hμ.le x hrow (fun p => c₁ (latDist x p))
      (fun p => c₂ (latDist x p)) (ρ := ρ) (fun z hz => hρ _ hz) y
    have e2 := fun y => envo_fold_diff (n := m * 𝒟.L) hμ.le x hrow (fun p => c₂ (latDist x p))
      (fun p => c₁ (latDist x p)) (ρ := ρ) (fun z hz => hρ _ fun h => hz h.symm) y
    have hweak : ∀ y, C * Real.exp (-(𝒟.fam.m_op * torusSiteDist (m * 𝒟.L) (projTorus (m * 𝒟.L) x) y)) ≤
        C * Real.exp (-(𝒟.fam.m_op / 2 * d (fineTurn m 𝒟.L f.1 y))) := fun y => by
      rw [hdy]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      have : 0 ≤ 𝒟.fam.m_op * (torusSiteDist (m * 𝒟.L) (projTorus (m * 𝒟.L) x) y : ℝ) := by positivity
      linarith
    exact envo_coef_le hinj hC (Real.exp_pos _).le (by positivity) d (fun y => (e1 y).1.trans (hweak y))
      (fun y => (e2 y).1.trans (hweak y)) (fun y => by rw [hdy]; exact (e1 y).2) J
  -- the load
  have hload : J.card ≤ 2 → (𝒟.starLoad m (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 f.2.2))
      (J.image (blockOfFine m 𝒟.L)) : ℝ) ≤ 9 + 2 * (∑ w ∈ J, d w : ℕ) / 𝒟.R' := fun hJ => by
    refine envo_starLoad_le 𝒟 m _ _ (Finset.card_image_le.trans hJ) ((envo_sum_image_le _ _ _).trans ?_)
    exact Finset.sum_le_sum fun w _ => spin_block_dist _ _ _ le_rfl
  set S : ℝ := ((∑ w ∈ J, d w : ℕ) : ℝ) with hS
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hR'0 : (0 : ℝ) < 𝒟.R' := by exact_mod_cast hR'
  have hA₀ : |A| * (C ^ 2 * Real.exp 𝒟.fam.m_op) ≤ max 1 (envoTailA A 𝒟.L 𝒟.fam) := le_max_right _ _
  have hν : envoTailC 𝒟.L 𝒟.fam / 2 ≤ 𝒟.fam.m_op / 2 := by
    unfold envoTailC
    refine div_le_div_of_nonneg_right (div_le_self hμ.le ?_) (by norm_num)
    linarith
  cases far with
  | false =>
    obtain ⟨k1, k2⟩ := key (fun r => 4 * r ≤ m * 𝒟.L) (fun r => r ≤ kernelRange 𝒟.R) (kernelRange 𝒟.R) fun r hr => by
      by_contra hlt
      push Not at hlt
      exact hr ⟨fun _ => hlt.le, fun _ => by linarith⟩
    change A * (𝒟.R : ℝ) ^ n * (𝒟.b * envoCoef ((𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L).kerX m f.2)
      ((𝒟.cutModel fun r => r ≤ kernelRange 𝒟.R).kerX m f.2) (fineTurn m 𝒟.L f.1) J) ≤ _
    by_cases h0 : envoCoef ((𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L).kerX m f.2)
      ((𝒟.cutModel fun r => r ≤ kernelRange 𝒟.R).kerX m f.2) (fineTurn m 𝒟.L f.1) J = 0
    · rw [h0, mul_zero, mul_zero]; exact (Real.exp_pos _).le
    refine envo_tail_num h2 h1.b_pos hR' (X := 0) hA₀ ?_ hν hS0 ?_ le_rfl (envoCoef_nonneg _ _ _ _) k1
    · rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 := mul_le_mul_of_nonneg_left (envo_kernelRange_ge 𝒟.R) (by positivity : 0 ≤ 𝒟.fam.m_op / 2)
      unfold envoTailC
      linarith
    · have h3 := hload (k2 h0)
      change ((𝒟.starLoad m _ _ + 0 : ℕ) : ℝ) ≤ _
      rw [add_zero, add_zero]
      linarith
  | true =>
    obtain ⟨k1, k2⟩ := key (fun _ => True) (fun r => 4 * r ≤ m * 𝒟.L) (m * 𝒟.L / 4) fun r hr => by
      by_contra hlt
      push Not at hlt
      exact hr ⟨fun _ => by linarith, fun _ => trivial⟩
    change A * (𝒟.R : ℝ) ^ n * (𝒟.b * envoCoef ((𝒟.cutModel fun _ => True).kerX m f.2)
      ((𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L).kerX m f.2) (fineTurn m 𝒟.L f.1) J) ≤ _
    by_cases h0 : envoCoef ((𝒟.cutModel fun _ => True).kerX m f.2)
      ((𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L).kerX m f.2) (fineTurn m 𝒟.L f.1) J = 0
    · rw [h0, mul_zero, mul_zero]; exact (Real.exp_pos _).le
    refine envo_tail_num h2 h1.b_pos hR' (X := m) hA₀ ?_ hν hS0 ?_ (Nat.cast_nonneg _) (envoCoef_nonneg _ _ _ _) k1
    · rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 := mul_le_mul_of_nonneg_left hmL (by positivity : 0 ≤ 𝒟.fam.m_op / 2)
      unfold envoTailC
      linarith
    · have h3 := hload (k2 h0)
      have h4 := Nat.cast_div_le (α := ℝ) (m := m) (n := 𝒟.R')
      change ((𝒟.starLoad m _ _ + (m / 𝒟.R' + 1) : ℕ) : ℝ) ≤ _
      push_cast
      rw [add_div]
      push_cast at h3
      linarith

/-- **Size of an output tail.** -/
theorem envo_outTail_coef (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ)
    (n : ℕ) (A : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (E : CoarseRow m) (J : Finset (TorusSite m)) (far : Bool),
        A * (𝒟.R : ℝ) ^ n * (𝒟.b * envoCoef ((𝒟.tailModels m far).1.kerX' m E.2) ((𝒟.tailModels m far).2.kerX' m E.2)
          (coarseTurn m E.1) J) ≤ 𝒟.tiny (𝒟.baseLoad m (.outTail E J far)) := by
  refine ((gas_nums M hM T ch K d0 σ 0 (fun _ _ => 1)).and (envo_nums M hM T ch K d0 σ n (envoTailA A) envoTailC
    fun L fam hL => div_pos fam.hm_op (by positivity))).mono fun 𝒟 h m _ hm E J far => ?_
  obtain ⟨h1, h2⟩ := h
  have hR1 : (1 : ℝ) ≤ 𝒟.R := h1.one_le_A.trans h1.A_le_R
  have hR' : 0 < 𝒟.R' := by
    have := h1.one_le_A.trans h1.A_le_R'
    exact_mod_cast (by linarith : (0 : ℝ) < 𝒟.R')
  have hμ : 0 < 𝒟.fam.m_op := 𝒟.fam.hm_op
  have hL1 : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast NeZero.one_le
  have hL0 : (0 : ℝ) < 𝒟.L := by linarith
  have hm64 : 64 * (𝒟.R : ℝ) ≤ m := by exact_mod_cast (h2.per m hm).2
  obtain ⟨g1, g2, g3⟩ := envo_range_gain (R := 𝒟.R) hμ hL1 (by linarith) hm64
  have hmL : (m : ℝ) ≤ m * 𝒟.L := le_mul_of_one_le_right (Nat.cast_nonneg _) hL1
  have hkr : (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R := by
    exact_mod_cast (show kernelRange 𝒟.R ≤ 𝒟.R from Nat.div_le_self _ _)
  set C := opC 𝒟.fam with hCdef
  have hC : 0 ≤ C := (opC_pos 𝒟.fam).le
  set x := liftSite E.2.2 with hx
  have hrow : ∀ S : Finset LatticeSite, ∑ z ∈ S, |𝒟.fam.X_ker (𝒟.h + 1) (E.2.1, x) z| *
      Real.exp (𝒟.fam.m_op * latDist x z) ≤ C := fun S =>
    (X_ker_row 𝒟.fam (𝒟.h + 1) E.2.1 x S).trans (StepModel.opC_half 𝒟.model)
  set d : TorusSite m → ℕ := fun w => torusSiteDist m (coarseTurn m E.1 E.2.2) w with hd
  have hdy : ∀ y, d (coarseTurn m E.1 y) = torusSiteDist m (projTorus m x) y := fun y => by
    rw [hd, hx, projTorus_lift]; exact torusSiteDist_squareAct _ _ _ _
  have hinj : Function.Injective (coarseTurn m E.1) := fun y y' hyy => by
    have h3 : torusSiteDist m (coarseTurn m E.1 y) (coarseTurn m E.1 y') = torusSiteDist m y y' :=
      torusSiteDist_squareAct _ _ _ _
    rw [hyy, torusSiteDist_self] at h3
    have h4 := h3.symm
    unfold torusSiteDist at h4
    exact Prod.ext (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_right h4))
      (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_left h4))
  have key : ∀ (c₁ c₂ : ℝ → Prop) (ρ : ℝ), (∀ r : ℝ, ¬(c₁ (𝒟.L * r) ↔ c₂ (𝒟.L * r)) → ρ ≤ r) →
      let k := envoCoef ((𝒟.cutModel c₁).kerX' m E.2) ((𝒟.cutModel c₂).kerX' m E.2) (coarseTurn m E.1) J
      k ≤ C ^ 2 * Real.exp (-(𝒟.fam.m_op / 2 * ρ)) * Real.exp (-(𝒟.fam.m_op / 2 * (∑ w ∈ J, d w : ℕ))) ∧
        (k ≠ 0 → J.card ≤ 2) := by
    intro c₁ c₂ ρ hρ
    have e1 := fun y => envo_fold_diff (n := m) hμ.le x hrow (fun p => c₁ (𝒟.L * latDist x p))
      (fun p => c₂ (𝒟.L * latDist x p)) (ρ := ρ) (fun z hz => hρ _ hz) y
    have e2 := fun y => envo_fold_diff (n := m) hμ.le x hrow (fun p => c₂ (𝒟.L * latDist x p))
      (fun p => c₁ (𝒟.L * latDist x p)) (ρ := ρ) (fun z hz => hρ _ fun h => hz h.symm) y
    have hweak : ∀ y, C * Real.exp (-(𝒟.fam.m_op * torusSiteDist m (projTorus m x) y)) ≤
        C * Real.exp (-(𝒟.fam.m_op / 2 * d (coarseTurn m E.1 y))) := fun y => by
      rw [hdy]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      have : 0 ≤ 𝒟.fam.m_op * (torusSiteDist m (projTorus m x) y : ℝ) := by positivity
      linarith
    exact envo_coef_le hinj hC (Real.exp_pos _).le (by positivity) d (fun y => (e1 y).1.trans (hweak y))
      (fun y => (e2 y).1.trans (hweak y)) (fun y => by rw [hdy]; exact (e1 y).2) J
  have hload : J.card ≤ 2 → (𝒟.starLoad m (coarseTurn m E.1 E.2.2) J : ℝ) ≤
      9 + 2 * (∑ w ∈ J, d w : ℕ) / 𝒟.R' := fun hJ => envo_starLoad_le 𝒟 m _ _ hJ le_rfl
  set S : ℝ := ((∑ w ∈ J, d w : ℕ) : ℝ) with hS
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hR'0 : (0 : ℝ) < 𝒟.R' := by exact_mod_cast hR'
  have hA₀ : |A| * (C ^ 2 * Real.exp 𝒟.fam.m_op) ≤ max 1 (envoTailA A 𝒟.L 𝒟.fam) := le_max_right _ _
  have hν : envoTailC 𝒟.L 𝒟.fam / 2 ≤ 𝒟.fam.m_op / 2 := by
    unfold envoTailC
    refine div_le_div_of_nonneg_right (div_le_self hμ.le ?_) (by norm_num)
    linarith
  cases far with
  | false =>
    obtain ⟨k1, k2⟩ := key (fun r => 4 * r ≤ m * 𝒟.L) (fun r => r ≤ kernelRange 𝒟.R) (kernelRange 𝒟.R / 𝒟.L)
      fun r hr => by
        by_contra hlt
        push Not at hlt
        rw [lt_div_iff₀ hL0] at hlt
        exact hr ⟨fun _ => by linarith, fun _ => by linarith⟩
    change A * (𝒟.R : ℝ) ^ n * (𝒟.b * envoCoef ((𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L).kerX' m E.2)
      ((𝒟.cutModel fun r => r ≤ kernelRange 𝒟.R).kerX' m E.2) (coarseTurn m E.1) J) ≤ _
    by_cases h0 : envoCoef ((𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L).kerX' m E.2)
      ((𝒟.cutModel fun r => r ≤ kernelRange 𝒟.R).kerX' m E.2) (coarseTurn m E.1) J = 0
    · rw [h0, mul_zero, mul_zero]; exact (Real.exp_pos _).le
    refine envo_tail_num h2 h1.b_pos hR' (X := 0) hA₀ ?_ hν hS0 ?_ le_rfl (envoCoef_nonneg _ _ _ _) k1
    · rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (envo_kernelRange_ge 𝒟.R) hL0.le)
        (by positivity : 0 ≤ 𝒟.fam.m_op / 2)
      unfold envoTailC
      linarith
    · have h3 := hload (k2 h0)
      change ((𝒟.starLoad m _ _ + 0 : ℕ) : ℝ) ≤ _
      rw [add_zero, add_zero]
      linarith
  | true =>
    obtain ⟨k1, k2⟩ := key (fun _ => True) (fun r => 4 * r ≤ m * 𝒟.L) (m / 4) fun r hr => by
      by_contra hlt
      push Not at hlt
      refine hr ⟨fun _ => ?_, fun _ => trivial⟩
      nlinarith
    change A * (𝒟.R : ℝ) ^ n * (𝒟.b * envoCoef ((𝒟.cutModel fun _ => True).kerX' m E.2)
      ((𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L).kerX' m E.2) (coarseTurn m E.1) J) ≤ _
    by_cases h0 : envoCoef ((𝒟.cutModel fun _ => True).kerX' m E.2)
      ((𝒟.cutModel fun r => 4 * r ≤ m * 𝒟.L).kerX' m E.2) (coarseTurn m E.1) J = 0
    · rw [h0, mul_zero, mul_zero]; exact (Real.exp_pos _).le
    refine envo_tail_num h2 h1.b_pos hR' (X := m) hA₀ ?_ hν hS0 ?_ (Nat.cast_nonneg _) (envoCoef_nonneg _ _ _ _) k1
    · rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      unfold envoTailC
      linarith
    · have h3 := hload (k2 h0)
      have h4 := Nat.cast_div_le (α := ℝ) (m := m) (n := 𝒟.R')
      change ((𝒟.starLoad m _ _ + (m / 𝒟.R' + 1) : ℕ) : ℝ) ≤ _
      push_cast
      rw [add_div]
      push_cast at h3
      linarith

end PCMMassGap
