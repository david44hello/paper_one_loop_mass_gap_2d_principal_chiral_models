-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Choose.Sum
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.CutoffIntegralAndT
public import PCMMassGap.Proofs.DiscreteTrigAndParseval

/-!
# Section 2.1–2.2 Concrete Grid Cutoff Fourier Expansion, Discrete Derivatives & Riemann Sum

Proves directly in Lean, with zero external assumptions, all quantitative properties of the
concrete periodic cutoff `gridCutoff S m x = ((1 - cos^{2m}(π x₁/S))(1 - cos^{2m}(π x₂/S)))²`:
1. **`gridCutoff_boundary` & `gridCutoff_bounds`**: vanishes on `x₁ = 0` or `x₂ = 0`, and lies in `[0, 1]`.
2. **`cos_even_pow_fourier`**: exact binomial expansion
   `(Real.cos θ)^(2m) = ∑_{j=0}^{2m} (C(2m,j) / 2^{2m}) cos((2j - 2m) θ)` with nonnegative weights
   summing to `1` (`v1.tex:706`).
3. **`cutoffFactor1D_sq_fourier`**: exact 1D finite Fourier expansion of
   `(cutoffFactor1D m t)² = (1 - cos^{2m}(π t))²` over `k ∈ [-2m, 2m]` with `ℓ¹` norm `≤ 4` (`v1.tex:706`).
4. **`gridCutoff_avg_sq_sub_cutoffIntegral`**: exact 2D Riemann-sum error
   `|((S : ℝ) ^ 2)⁻¹ * ∑_x (gridCutoff S m x) ^ 2 - cutoffIntegral m| ≤ 16 * Real.pi * m / S`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory intervalIntegral

/-! ### 1. Boundary Vanishing and `[0, 1]` Range of `gridCutoff` -/

/-- Smooth periodic cutoff `χ(x) = ((1 - cos^{2m}(π x₁/S))(1 - cos^{2m}(π x₂/S)))²` on
`Fin S × Fin S` (`[Liu, §6.6]`). -/
noncomputable def gridCutoff (S m : ℕ) (x : Fin S × Fin S) : ℝ :=
  ((1 - (Real.cos (Real.pi * (x.1 : ℕ) / (S : ℝ))) ^ (2 * m)) *
   (1 - (Real.cos (Real.pi * (x.2 : ℕ) / (S : ℝ))) ^ (2 * m))) ^ 2

/-- `gridCutoff S m` vanishes on the boundary `x₁ = 0` or `x₂ = 0`. -/
public lemma gridCutoff_boundary (S m : ℕ) (x : Fin S × Fin S)
    (hx : x.1.1 = 0 ∨ x.2.1 = 0) :
    gridCutoff S m x = 0 := by
  unfold gridCutoff
  rcases hx with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Pointwise `[0, 1]` bounds on `gridCutoff S m`. -/
public lemma gridCutoff_bounds (S m : ℕ) (x : Fin S × Fin S) :
    0 ≤ gridCutoff S m x ∧ gridCutoff S m x ≤ 1 := by
  unfold gridCutoff
  have hc1 : 0 ≤ (Real.cos (Real.pi * (x.1 : ℕ) / (S : ℝ))) ^ (2 * m) ∧
      (Real.cos (Real.pi * (x.1 : ℕ) / (S : ℝ))) ^ (2 * m) ≤ 1 := by
    constructor
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    · rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg _) (by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (x.1 : ℕ) / (S : ℝ)),
          sq_nonneg (Real.sin (Real.pi * (x.1 : ℕ) / (S : ℝ)))])
  have hc2 : 0 ≤ (Real.cos (Real.pi * (x.2 : ℕ) / (S : ℝ))) ^ (2 * m) ∧
      (Real.cos (Real.pi * (x.2 : ℕ) / (S : ℝ))) ^ (2 * m) ≤ 1 := by
    constructor
    · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    · rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg _) (by
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (x.2 : ℕ) / (S : ℝ)),
          sq_nonneg (Real.sin (Real.pi * (x.2 : ℕ) / (S : ℝ)))])
  have hf1 : 0 ≤ 1 - (Real.cos (Real.pi * (x.1 : ℕ) / (S : ℝ))) ^ (2 * m) ∧
      1 - (Real.cos (Real.pi * (x.1 : ℕ) / (S : ℝ))) ^ (2 * m) ≤ 1 := ⟨by linarith, by linarith⟩
  have hf2 : 0 ≤ 1 - (Real.cos (Real.pi * (x.2 : ℕ) / (S : ℝ))) ^ (2 * m) ∧
      1 - (Real.cos (Real.pi * (x.2 : ℕ) / (S : ℝ))) ^ (2 * m) ≤ 1 := ⟨by linarith, by linarith⟩
  have hprod : 0 ≤ (1 - (Real.cos (Real.pi * (x.1 : ℕ) / (S : ℝ))) ^ (2 * m)) *
      (1 - (Real.cos (Real.pi * (x.2 : ℕ) / (S : ℝ))) ^ (2 * m)) ∧
      (1 - (Real.cos (Real.pi * (x.1 : ℕ) / (S : ℝ))) ^ (2 * m)) *
      (1 - (Real.cos (Real.pi * (x.2 : ℕ) / (S : ℝ))) ^ (2 * m)) ≤ 1 :=
    ⟨mul_nonneg hf1.1 hf2.1, by nlinarith⟩
  exact ⟨sq_nonneg _, by nlinarith⟩

/-! ### 2. Exact Binomial Fourier Representation of `(cos θ)^(2m)` (`v1.tex:706`) -/

/-- Exact binomial Fourier identity for `(Real.cos θ) ^ (2 * m)`:
`(Real.cos θ) ^ (2 * m) = ∑ j ∈ Finset.range (2 * m + 1), (C(2m, j) / 2^(2m)) * cos((2j - 2m) θ)`. -/
public theorem cos_even_pow_fourier (m : ℕ) (θ : ℝ) :
    (Real.cos θ) ^ (2 * m) =
      ∑ j ∈ Finset.range (2 * m + 1),
        ((Nat.choose (2 * m) j : ℝ) / (2 : ℝ) ^ (2 * m)) *
          Real.cos (((2 * (j : ℤ) - 2 * (m : ℤ)) : ℝ) * θ) := by
  have hcos : (Real.cos θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp [neg_mul]
  have hpow : ((Real.cos θ : ℂ)) ^ (2 * m) =
      ((Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) ^ (2 * m)) /
        (2 : ℂ) ^ (2 * m) := by
    rw [hcos, div_pow]
  rw [add_pow] at hpow
  have hre := congrArg Complex.re hpow
  have hlhs : (((Real.cos θ : ℂ)) ^ (2 * m)).re = (Real.cos θ) ^ (2 * m) := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hlhs] at hre
  rw [hre]
  have hdiv : ∀ z : ℂ, (z / (2 : ℂ) ^ (2 * m)).re = z.re / (2 : ℝ) ^ (2 * m) := by
    intro z
    have h2 : ((2 : ℂ) ^ (2 * m)) = (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, Complex.div_ofReal_re]
  rw [hdiv, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp :
      Complex.exp ((θ : ℂ) * Complex.I) ^ j * Complex.exp (-((θ : ℂ) * Complex.I)) ^ (2 * m - j) =
      Complex.exp (((((2 * (j : ℤ) - 2 * (m : ℤ)) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hsub : ((2 * m - j : ℕ) : ℂ) = (2 * (m : ℂ)) - (j : ℂ) := by
      have : (2 * m - j : ℕ) + j = 2 * m := Nat.sub_add_cancel hjle
      have hcast : ((2 * m - j : ℕ) : ℂ) + (j : ℂ) = 2 * (m : ℂ) := by exact_mod_cast this
      linear_combination hcast
    rw [hsub]
    push_cast
    ring
  rw [hexp]
  have hchoose : ((Nat.choose (2 * m) j : ℂ)) = (((Nat.choose (2 * m) j : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hchoose, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

/-- The binomial weights `C(2m, j) / 2^(2m)` are nonnegative and sum to `1`. -/
public lemma cos_even_pow_fourier_weights (m : ℕ) :
    (∀ j, 0 ≤ (Nat.choose (2 * m) j : ℝ) / (2 : ℝ) ^ (2 * m)) ∧
    (∑ j ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) j : ℝ) / (2 : ℝ) ^ (2 * m)) = 1 := by
  refine ⟨fun j => by positivity, ?_⟩
  rw [← Finset.sum_div]
  have hsum : (∑ j ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) j : ℝ)) = (2 : ℝ) ^ (2 * m) := by
    have hnat : ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j = 2 ^ (2 * m) :=
      Nat.sum_range_choose (2 * m)
    exact_mod_cast hnat
  rw [hsum, div_self (by positivity)]

/-! ### 3. 1D & 2D Fourier `ℓ¹` Representation of `gridCutoff S m` (`v1.tex:706`) -/

/-- Exact complex 1D Fourier representation of `(1 - (cos(π t))^(2m))²` over integer frequencies
`k ∈ [-2m, 2m]` with `ℓ¹` weight sum `≤ 4`. -/
public lemma cutoffFactor1D_sq_fourier (m : ℕ) :
    ∃ c : ℤ → ℝ,
      (∀ t : ℝ, (cutoffFactor1D m t) ^ 2 =
        ∑ k ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)), c k * Real.cos (2 * Real.pi * (k : ℝ) * t)) ∧
      (∑ k ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)), |c k|) ≤ 4 := by
  -- First express `cutoffFactor1D m t = 1 - cos^{2m}(π t)` on `[-m, m]` with `ℓ¹` norm `≤ 2`.
  let a : ℤ → ℝ := fun k =>
    (if k = 0 then (1 : ℝ) else 0) -
    (if -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then
      (Nat.choose (2 * m) (Int.toNat (k + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m)
    else 0)
  let I1 : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let I2 : Finset ℤ := Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))
  have ha_rep : ∀ t : ℝ, cutoffFactor1D m t = ∑ k ∈ I1, a k * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
    intro t
    unfold cutoffFactor1D
    rw [cos_even_pow_fourier m (Real.pi * t)]
    have hzero_mem : (0 : ℤ) ∈ I1 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1_eq : (1 : ℝ) = ∑ k ∈ I1, (if k = 0 then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd hzero_mem h
    have hcos_eq :
        (∑ j ∈ Finset.range (2 * m + 1),
          ((Nat.choose (2 * m) j : ℝ) / (2 : ℝ) ^ (2 * m)) *
            Real.cos (((2 * (j : ℤ) - 2 * (m : ℤ)) : ℝ) * (Real.pi * t))) =
        ∑ k ∈ I1,
          (if -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then
            (Nat.choose (2 * m) (Int.toNat (k + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m)
          else 0) * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
      refine Finset.sum_bij (fun j _ => (j : ℤ) - (m : ℤ)) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq
        omega
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hlo, hhi⟩
        refine ⟨Int.toNat (k + (m : ℤ)), Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hlt := Finset.mem_range.mp hj
        have hcond : -(m : ℤ) ≤ (j : ℤ) - (m : ℤ) ∧ (j : ℤ) - (m : ℤ) ≤ (m : ℤ) := ⟨by omega, by omega⟩
        have hnat : Int.toNat ((j : ℤ) - (m : ℤ) + (m : ℤ)) = j := by omega
        simp only [hcond, and_self, ↓reduceIte, hnat]
        congr 2
        push_cast; ring
    rw [h1_eq, hcos_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a]; ring
  have ha_l1 : (∑ k ∈ I1, |a k|) ≤ 2 := by
    have hpt : ∀ k ∈ I1, |a k| ≤
        (if k = 0 then (1 : ℝ) else 0) +
        (Nat.choose (2 * m) (Int.toNat (k + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hlo, hhi⟩
      dsimp only [a]
      simp only [hlo, hhi, and_self, ↓reduceIte]
      have h1 : |((if k = 0 then (1 : ℝ) else 0) -
          (Nat.choose (2 * m) (Int.toNat (k + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m))| ≤
          |(if k = 0 then (1 : ℝ) else 0)| +
          |(Nat.choose (2 * m) (Int.toNat (k + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m)| :=
        abs_sub _ _
      have h2 : |(if k = 0 then (1 : ℝ) else 0)| = if k = 0 then (1 : ℝ) else 0 := by
        split_ifs <;> simp
      have h3 : |(Nat.choose (2 * m) (Int.toNat (k + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m)| =
          (Nat.choose (2 * m) (Int.toNat (k + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m) :=
        abs_of_nonneg (by positivity)
      linarith only [h1, h2, h3]
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hsum_le
    have hzero_mem : (0 : ℤ) ∈ I1 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum1 : (∑ k ∈ I1, if k = 0 then (1 : ℝ) else 0) = 1 := by simp [hzero_mem]
    have hsum2 : (∑ k ∈ I1, (Nat.choose (2 * m) (Int.toNat (k + (m : ℤ))) : ℝ) / (2 : ℝ) ^ (2 * m)) = 1 := by
      rw [← (cos_even_pow_fourier_weights m).2]
      refine Finset.sum_bij (fun k _ => Int.toNat (k + (m : ℤ))) ?_ ?_ ?_ ?_
      · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hlo, hhi⟩; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        rcases Finset.mem_Icc.mp hk₁ with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp hk₂ with ⟨h2, _⟩
        omega
      · intro j hj
        have hlt := Finset.mem_range.mp hj
        refine ⟨(j : ℤ) - (m : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    linarith only [hsum_le, hsum1, hsum2]
  -- Square using `cos(α) cos(β) = (cos(α + β) + cos(α - β)) / 2`
  let c : ℤ → ℝ := fun n =>
    ∑ k ∈ I1, ∑ l ∈ I1,
      (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0))
  refine ⟨c, ?_, ?_⟩
  · intro t
    rw [ha_rep t, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hpair : ∀ k ∈ I1, ∀ l ∈ I1,
        a k * Real.cos (2 * Real.pi * (k : ℝ) * t) * (a l * Real.cos (2 * Real.pi * (l : ℝ) * t)) =
        ∑ n ∈ I2,
          (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) *
            Real.cos (2 * Real.pi * (n : ℝ) * t) := by
      intro k hk l hl
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
      have hadd_mem : k + l ∈ I2 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsub_mem : k - l ∈ I2 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsplit : ∀ n ∈ I2,
          (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) *
            Real.cos (2 * Real.pi * (n : ℝ) * t) =
          (if k + l = n then (a k * a l / 2) * Real.cos (2 * Real.pi * (n : ℝ) * t) else 0) +
          (if k - l = n then (a k * a l / 2) * Real.cos (2 * Real.pi * (n : ℝ) * t) else 0) := by
        intro n _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hs1 : (∑ n ∈ I2, if k + l = n then (a k * a l / 2) * Real.cos (2 * Real.pi * (n : ℝ) * t) else 0) =
          (a k * a l / 2) * Real.cos (2 * Real.pi * ((k + l : ℤ) : ℝ) * t) := by
        rw [Finset.sum_eq_single (k + l)]
        · simp
        · intro n _ hne; exact ite_eq_right (fun h => hne h.symm)
        · intro h; exact absurd hadd_mem h
      have hs2 : (∑ n ∈ I2, if k - l = n then (a k * a l / 2) * Real.cos (2 * Real.pi * (n : ℝ) * t) else 0) =
          (a k * a l / 2) * Real.cos (2 * Real.pi * ((k - l : ℤ) : ℝ) * t) := by
        rw [Finset.sum_eq_single (k - l)]
        · simp
        · intro n _ hne; exact ite_eq_right (fun h => hne h.symm)
        · intro h; exact absurd hsub_mem h
      rw [hs1, hs2]
      have htrig : Real.cos (2 * Real.pi * ((k + l : ℤ) : ℝ) * t) +
          Real.cos (2 * Real.pi * ((k - l : ℤ) : ℝ) * t) =
          2 * Real.cos (2 * Real.pi * (k : ℝ) * t) * Real.cos (2 * Real.pi * (l : ℝ) * t) := by
        have h1 : 2 * Real.pi * ((k + l : ℤ) : ℝ) * t =
            2 * Real.pi * (k : ℝ) * t + 2 * Real.pi * (l : ℝ) * t := by push_cast; ring
        have h2 : 2 * Real.pi * ((k - l : ℤ) : ℝ) * t =
            2 * Real.pi * (k : ℝ) * t - 2 * Real.pi * (l : ℝ) * t := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
      linear_combination -(a k * a l / 2) * htrig
    calc (∑ k ∈ I1, ∑ l ∈ I1,
          a k * Real.cos (2 * Real.pi * (k : ℝ) * t) * (a l * Real.cos (2 * Real.pi * (l : ℝ) * t)))
        = ∑ k ∈ I1, ∑ l ∈ I1, ∑ n ∈ I2,
            (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) *
              Real.cos (2 * Real.pi * (n : ℝ) * t) :=
          Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => hpair k hk l hl
      _ = ∑ n ∈ I2, ∑ k ∈ I1, ∑ l ∈ I1,
            (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) *
              Real.cos (2 * Real.pi * (n : ℝ) * t) := by
          rw [Finset.sum_comm]
          have h2 : ∀ k ∈ I1,
              (∑ l ∈ I1, ∑ n ∈ I2,
                (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) *
                  Real.cos (2 * Real.pi * (n : ℝ) * t)) =
              ∑ n ∈ I2, ∑ l ∈ I1,
                (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) *
                  Real.cos (2 * Real.pi * (n : ℝ) * t) := fun _ _ => Finset.sum_comm
          rw [Finset.sum_comm]
          calc (∑ k ∈ I1, ∑ l ∈ I1, ∑ n ∈ I2,
                (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) *
                  Real.cos (2 * Real.pi * (n : ℝ) * t))
              = ∑ k ∈ I1, ∑ n ∈ I2, ∑ l ∈ I1,
                  (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) *
                    Real.cos (2 * Real.pi * (n : ℝ) * t) := Finset.sum_congr rfl h2
            _ = ∑ n ∈ I2, ∑ k ∈ I1, ∑ l ∈ I1,
                  (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) *
                    Real.cos (2 * Real.pi * (n : ℝ) * t) := Finset.sum_comm
      _ = ∑ n ∈ I2, c n * Real.cos (2 * Real.pi * (n : ℝ) * t) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only [c]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
  · -- `ℓ¹` norm bound `∑ |c n| ≤ (∑ |a k|)² ≤ 4`
    have htri : ∀ n ∈ I2, |c n| ≤
        ∑ k ∈ I1, ∑ l ∈ I1,
          (|a k| * |a l| / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) := by
      intro n _
      dsimp only [c]
      calc |∑ k ∈ I1, ∑ l ∈ I1,
            (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0))|
          ≤ ∑ k ∈ I1, |∑ l ∈ I1,
              (a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ I1, ∑ l ∈ I1,
              |(a k * a l / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0))| :=
            Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ I1, ∑ l ∈ I1,
              (|a k| * |a l| / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            have hind : 0 ≤ (if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            rw [abs_mul, abs_of_nonneg hind, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (∑ n ∈ I2, |c n|)
        ≤ ∑ n ∈ I2, ∑ k ∈ I1, ∑ l ∈ I1,
            (|a k| * |a l| / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum htri
      _ = ∑ k ∈ I1, ∑ l ∈ I1, ∑ n ∈ I2,
            (|a k| * |a l| / 2) * ((if k + l = n then (1 : ℝ) else 0) + (if k - l = n then (1 : ℝ) else 0)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ I1, ∑ l ∈ I1, |a k| * |a l| := by
          refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
          have hadd_mem : k + l ∈ I2 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsub_mem : k - l ∈ I2 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have hs1 : (∑ n ∈ I2, if k + l = n then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single (k + l)]
            · simp
            · intro n _ hne; exact ite_eq_right (fun h => hne h.symm)
            · intro h; exact absurd hadd_mem h
          have hs2 : (∑ n ∈ I2, if k - l = n then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single (k - l)]
            · simp
            · intro n _ hne; exact ite_eq_right (fun h => hne h.symm)
            · intro h; exact absurd hsub_mem h
          rw [hs1, hs2]; ring
      _ = (∑ k ∈ I1, |a k|) * (∑ l ∈ I1, |a l|) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ 4 := by
          have hnn : 0 ≤ ∑ k ∈ I1, |a k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith

/-! ### 4. Exact 2D Riemann-Sum Bound `|S⁻² ∑_x gridCutoff² - cutoffIntegral m| ≤ 16 π m / S` -/

/-- Derivative bound for 1D `g(t) = (1 - (cos(π t))^(2m))⁴`: `|g(t) - g(s)| ≤ 8 π m |t - s|`. -/
private lemma cutoffFactor1D_pow4_lipschitz (m : ℕ) (s t : ℝ) :
    |(cutoffFactor1D m t) ^ 4 - (cutoffFactor1D m s) ^ 4| ≤ 8 * Real.pi * (m : ℝ) * |t - s| := by
  let g : ℝ → ℝ := fun u => (cutoffFactor1D m u) ^ 4
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g
        (4 * (cutoffFactor1D m u) ^ 3 *
          (2 * (m : ℝ) * (Real.cos (Real.pi * u)) ^ (2 * m - 1) * (Real.sin (Real.pi * u) * Real.pi))) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi u := by
      simpa using (hasDerivAt_id u).const_mul Real.pi
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x)) (-Real.sin (Real.pi * u) * Real.pi) u :=
      (Real.hasDerivAt_cos (Real.pi * u)).comp u h1
    have h3 : HasDerivAt (fun x : ℝ => (Real.cos (Real.pi * x)) ^ (2 * m))
        ((2 * m : ℕ) * (Real.cos (Real.pi * u)) ^ (2 * m - 1) * (-Real.sin (Real.pi * u) * Real.pi)) u :=
      h2.pow (2 * m)
    have h4 : HasDerivAt (cutoffFactor1D m)
        (0 - (2 * m : ℕ) * (Real.cos (Real.pi * u)) ^ (2 * m - 1) * (-Real.sin (Real.pi * u) * Real.pi)) u :=
      (hasDerivAt_const u (1 : ℝ)).sub h3
    have h5 := h4.pow 4
    convert h5 using 1
    push_cast; ring
  have hg_bound : ∀ u : ℝ,
      ‖4 * (cutoffFactor1D m u) ^ 3 *
        (2 * (m : ℝ) * (Real.cos (Real.pi * u)) ^ (2 * m - 1) * (Real.sin (Real.pi * u) * Real.pi))‖ ≤
        8 * Real.pi * (m : ℝ) := by
    intro u
    rw [Real.norm_eq_abs]
    have hf : |cutoffFactor1D m u| ≤ 1 := by
      unfold cutoffFactor1D
      have h0 : 0 ≤ (Real.cos (Real.pi * u)) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
      have h1 : (Real.cos (Real.pi * u)) ^ (2 * m) ≤ 1 := by
        rw [pow_mul]
        exact pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u), sq_nonneg (Real.sin (Real.pi * u))])
      rw [abs_of_nonneg (by linarith)]; linarith
    have hf3 : |cutoffFactor1D m u| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hf
    have hc : |Real.cos (Real.pi * u)| ^ (2 * m - 1) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    have hs : |Real.sin (Real.pi * u)| ≤ 1 := Real.abs_sin_le_one _
    have hpi : 0 < Real.pi := Real.pi_pos
    calc |4 * (cutoffFactor1D m u) ^ 3 *
          (2 * (m : ℝ) * (Real.cos (Real.pi * u)) ^ (2 * m - 1) * (Real.sin (Real.pi * u) * Real.pi))|
        = 8 * Real.pi * (m : ℝ) *
            (|cutoffFactor1D m u| ^ 3 * (|Real.cos (Real.pi * u)| ^ (2 * m - 1) * |Real.sin (Real.pi * u)|)) := by
          simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
          ring
      _ ≤ 8 * Real.pi * (m : ℝ) * (1 * (1 * 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hf3 (mul_le_mul hc hs (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
      _ = 8 * Real.pi * (m : ℝ) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hg_deriv u).hasDerivWithinAt)
    (fun u _ => hg_bound u)
    convex_univ (Set.mem_univ s) (Set.mem_univ t)
  simpa only [g, Real.norm_eq_abs] using hmvt

/-- Exact 2D Riemann-sum bound comparing the discrete `S × S` grid average of `(gridCutoff S m)²`
to `cutoffIntegral m`:
`|((S : ℝ) ^ 2)⁻¹ * ∑ x : Fin S × Fin S, (gridCutoff S m x) ^ 2 - cutoffIntegral m| ≤ 16 * Real.pi * m / S`. -/
public theorem gridCutoff_avg_sq_sub_cutoffIntegral {S : ℕ} (hS : 0 < S) (m : ℕ) :
    |((S : ℝ) ^ 2)⁻¹ * (∑ x : Fin S × Fin S, (gridCutoff S m x) ^ 2) - cutoffIntegral m| ≤
      16 * Real.pi * (m : ℝ) / (S : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  let g : ℝ → ℝ := fun u => (cutoffFactor1D m u) ^ 4
  have hg_cont : Continuous g := by
    dsimp only [g, cutoffFactor1D]
    continuity
  have hg_01 : ∀ u : ℝ, 0 ≤ g u ∧ g u ≤ 1 := by
    intro u
    dsimp only [g, cutoffFactor1D]
    have h0 : 0 ≤ (Real.cos (Real.pi * u)) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    have h1 : (Real.cos (Real.pi * u)) ^ (2 * m) ≤ 1 := by
      rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u), sq_nonneg (Real.sin (Real.pi * u))])
    have hf : 0 ≤ 1 - (Real.cos (Real.pi * u)) ^ (2 * m) ∧ 1 - (Real.cos (Real.pi * u)) ^ (2 * m) ≤ 1 :=
      ⟨by linarith, by linarith⟩
    exact ⟨by positivity, pow_le_one₀ hf.1 hf.2⟩
  -- Factor 2D integral `cutoffIntegral m = (∫_0^1 g)^2`
  have hint_sq : cutoffIntegral m = (∫ u in (0 : ℝ)..1, g u) ^ 2 := by
    unfold cutoffIntegral cutoffChi
    have hpt : ∀ x y : ℝ, ((cutoffFactor1D m x * cutoffFactor1D m y) ^ 2) ^ 2 = g x * g y := by
      intro x y; dsimp only [g]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, sq]
  -- Factor 2D discrete sum `((S : ℝ)^2)⁻¹ * ∑_x gridCutoff² = (S⁻¹ * ∑_j g(j/S))^2`
  have hsum_sq : ((S : ℝ) ^ 2)⁻¹ * (∑ x : Fin S × Fin S, (gridCutoff S m x) ^ 2) =
      ((S : ℝ)⁻¹ * ∑ j : Fin S, g ((j : ℕ) / (S : ℝ))) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hpt : ∀ (j₁ j₂ : Fin S), (gridCutoff S m (j₁, j₂)) ^ 2 =
        g ((j₁ : ℕ) / (S : ℝ)) * g ((j₂ : ℕ) / (S : ℝ)) := by
      intro j₁ j₂
      unfold gridCutoff
      dsimp only [g, cutoffFactor1D]
      have h1 : Real.pi * ((j₁ : ℕ) : ℝ) / (S : ℝ) = Real.pi * (((j₁ : ℕ) : ℝ) / (S : ℝ)) := by ring
      have h2 : Real.pi * ((j₂ : ℕ) : ℝ) / (S : ℝ) = Real.pi * (((j₂ : ℕ) : ℝ) / (S : ℝ)) := by ring
      rw [h1, h2]; ring
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  -- 1D Riemann sum error `|S⁻¹ ∑_j g(j/S) - ∫_0^1 g| ≤ 8 π m / S`
  have h1d : |((S : ℝ)⁻¹ * ∑ j : Fin S, g ((j : ℕ) / (S : ℝ))) - ∫ u in (0 : ℝ)..1, g u| ≤
      8 * Real.pi * (m : ℝ) / (S : ℝ) := by
    have hsplit_int : ∫ u in (0 : ℝ)..1, g u =
        ∑ j ∈ Finset.range S, ∫ u in ((j : ℝ) / (S : ℝ))..(((j + 1 : ℕ) : ℝ) / (S : ℝ)), g u := by
      have hrec : ∀ k : ℕ,
          ∫ u in (0 : ℝ)..((k : ℝ) / (S : ℝ)), g u =
          ∑ j ∈ Finset.range k, ∫ u in ((j : ℝ) / (S : ℝ))..(((j + 1 : ℕ) : ℝ) / (S : ℝ)), g u := by
        intro k
        induction k with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
      have hS_one : ((S : ℝ) / (S : ℝ)) = 1 := div_self hS_pos.ne'
      simpa [hS_one] using hrec S
    have hsum_range : (S : ℝ)⁻¹ * (∑ j : Fin S, g ((j : ℕ) / (S : ℝ))) =
        ∑ j ∈ Finset.range S, ∫ _u in ((j : ℝ) / (S : ℝ))..(((j + 1 : ℕ) : ℝ) / (S : ℝ)),
          g ((j : ℝ) / (S : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => g ((j : ℝ) / (S : ℝ))) S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : (((j + 1 : ℕ) : ℝ) / (S : ℝ)) - ((j : ℝ) / (S : ℝ)) = (S : ℝ)⁻¹ := by
        push_cast; field_simp [hS_pos.ne']; ring
      rw [hlen]
    rw [hsum_range, hsplit_int, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range S,
          ((∫ _u in ((j : ℝ) / (S : ℝ))..(((j + 1 : ℕ) : ℝ) / (S : ℝ)), g ((j : ℝ) / (S : ℝ))) -
           ∫ u in ((j : ℝ) / (S : ℝ))..(((j + 1 : ℕ) : ℝ) / (S : ℝ)), g u)|
        ≤ ∑ j ∈ Finset.range S,
            |(∫ _u in ((j : ℝ) / (S : ℝ))..(((j + 1 : ℕ) : ℝ) / (S : ℝ)), g ((j : ℝ) / (S : ℝ))) -
             ∫ u in ((j : ℝ) / (S : ℝ))..(((j + 1 : ℕ) : ℝ) / (S : ℝ)), g u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range S, (8 * Real.pi * (m : ℝ) / (S : ℝ)) * (S : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
            (hg_cont.intervalIntegrable _ _)]
          have hle : ((j : ℝ) / (S : ℝ)) ≤ (((j + 1 : ℕ) : ℝ) / (S : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ hS_pos.le
            push_cast; linarith
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (j : ℝ) / (S : ℝ)) (b := ((j + 1 : ℕ) : ℝ) / (S : ℝ))
            (C := 8 * Real.pi * (m : ℝ) / (S : ℝ))
            (f := fun u => g ((j : ℝ) / (S : ℝ)) - g u) ?_
          · rw [Real.norm_eq_abs] at hnorm
            have hlen : |(((j + 1 : ℕ) : ℝ) / (S : ℝ)) - ((j : ℝ) / (S : ℝ))| = (S : ℝ)⁻¹ := by
              have h1 : (((j + 1 : ℕ) : ℝ) / (S : ℝ)) - ((j : ℝ) / (S : ℝ)) = (S : ℝ)⁻¹ := by
                push_cast; field_simp [hS_pos.ne']; ring
              rw [h1, abs_of_pos (inv_pos.mpr hS_pos)]
            rwa [hlen] at hnorm
          · intro u hu
            rw [Set.uIoc_of_le hle] at hu
            rw [Real.norm_eq_abs]
            have hlip := cutoffFactor1D_pow4_lipschitz m u ((j : ℝ) / (S : ℝ))
            have hdist : |((j : ℝ) / (S : ℝ)) - u| ≤ (S : ℝ)⁻¹ := by
              have hu1 : ((j : ℝ) / (S : ℝ)) < u := hu.1
              have hu2 : u ≤ (((j + 1 : ℕ) : ℝ) / (S : ℝ)) := hu.2
              rw [abs_of_nonpos (by linarith)]
              have hlen : (((j + 1 : ℕ) : ℝ) / (S : ℝ)) - ((j : ℝ) / (S : ℝ)) = (S : ℝ)⁻¹ := by
                push_cast; field_simp [hS_pos.ne']; ring
              linarith
            have hstep := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 8 * Real.pi * (m : ℝ))
            have hrhs : 8 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹ = 8 * Real.pi * (m : ℝ) / (S : ℝ) := by ring
            linarith only [hlip, hstep, hrhs]
      _ = 8 * Real.pi * (m : ℝ) / (S : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hS_pos.ne']
  -- Combine `|a² - b²| = |a + b| * |a - b| ≤ 2 * |a - b|`
  set a := (S : ℝ)⁻¹ * ∑ j : Fin S, g ((j : ℕ) / (S : ℝ))
  set b := ∫ u in (0 : ℝ)..1, g u
  have ha01 : 0 ≤ a ∧ a ≤ 1 := by
    dsimp only [a]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (hg_01 _).1)
    · calc (S : ℝ)⁻¹ * ∑ j : Fin S, g ((j : ℕ) / (S : ℝ))
          ≤ (S : ℝ)⁻¹ * ∑ _j : Fin S, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hg_01 _).2) (by positivity)
        _ = 1 := by simp [hS_pos.ne']
  have hb01 : 0 ≤ b ∧ b ≤ 1 := by
    dsimp only [b]
    constructor
    · exact intervalIntegral.integral_nonneg (by norm_num) fun u _ => (hg_01 u).1
    · calc ∫ u in (0 : ℝ)..1, g u
          ≤ ∫ _u in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) (hg_cont.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun u _ => (hg_01 u).2
        _ = 1 := by simp
  rw [hsum_sq, hint_sq]
  have hdiff : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (by linarith only [ha01.1, hb01.1])]
  have hab : a + b ≤ 2 := by linarith only [ha01.2, hb01.2]
  calc (a + b) * |a - b| ≤ 2 * (8 * Real.pi * (m : ℝ) / (S : ℝ)) :=
        mul_le_mul hab h1d (abs_nonneg _) (by norm_num)
    _ = 16 * Real.pi * (m : ℝ) / (S : ℝ) := by ring

end PCMMassGap
